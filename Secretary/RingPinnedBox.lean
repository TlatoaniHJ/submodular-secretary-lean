import Secretary.RingPinnedPath

/-! Integrability for the random birth vector, including the
realized jump at its own clock coordinate. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

open Master.History (unit_draws update_meas)
open Residual (birthLaw)
variable {t B : ℝ} {X : FullTest n}

theorem pinned_box {F : ℝ → RaceRow n → ℝ}
    (ht : t ≤ 1)
    (hm : Measurable (fun p : ℝ × RaceRow n => F (min p.1 1) p.2))
    (hb : ∀ v ∈ Ioc start t, ∀ b, ‖F v b‖ ≤ B) :
    Integrable (Function.uncurry F) ((volume.restrict (Ioc start t)).prod (birthLaw n)) := by
  have he : (fun p : ℝ × RaceRow n => F (min p.1 1) p.2)
      =ᵐ[(volume.restrict (Ioc start t)).prod (birthLaw n)] Function.uncurry F := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [min_eq_left (hp.2.trans ht)]
    rfl
  refine (integrable_const B).mono' (hm.aestronglyMeasurable.congr he) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact hb _ hp _

theorem pinnedJump_meas (e : Fin n) {Ω : Type} [MeasurableSpace Ω] {c : Ω → RaceRow n}
    {s : Ω → ℝ} (hc : Measurable c) (hs : Measurable s) (hu : ∀ w, s w ≤ 1) (h : Reads B X) :
    Measurable (fun w => pinnedJump M f (c w) X (s w) e) := by
  have hh (S) : TestFamily (fun _ : Ω => X S) := fixedFamily (h S)
  exact (pinnedView_meas M f (Y:=fun _ => X) (update_meas hc e hs) hs hu hh).sub
    (pinnedView_meas M f (Y:=fun _ => X) (update_meas hc e measurable_const) hs hu hh)

theorem pinnedJump_bound (e : Fin n) (b : RaceRow n) (s : ℝ) (h : Reads B X) :
    ‖pinnedJump M f b X s e‖ ≤ B+B :=
  (norm_sub_le _ _).trans (add_le_add (pinned_bound M f _ s (readAt_test _ _ h))
    (pinned_bound M f _ s (readAt_test _ _ h)))

theorem pinnedJump_realized (e : Fin n) (t : ℝ) (h : Reads B X) :
    Integrable (fun b => if start < b e ∧ b e ≤ t then pinnedJump M f b X (b e) e
      else 0) (birthLaw n) := by
  have hi : Integrable (fun b => pinnedJump M f b X (min (b e) 1) e) (birthLaw n) :=
    Master.bounded (pinnedJump_meas M f e measurable_id
      ((measurable_pi_apply e).min measurable_const) (fun _ => min_le_right _ _) h)
      (fun _ => pinnedJump_bound M f e _ _ h)
  apply (hi.indicator ((measurable_pi_apply e) (measurableSet_Ioc (a:=start) (b:=t)))).congr
  filter_upwards [unit_draws n] with b hb
  simp [Set.indicator,min_eq_left (hb e).2]

end
end Secretary.General.Forecast.Rings
