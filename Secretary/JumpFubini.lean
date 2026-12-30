import Secretary.UniformJump
import Secretary.ClockFubini

/-! Identify each mean birth jump with its intensity under the original law of all calendars. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) {B t : ℝ} {X : StateTest n}

theorem jump_meas {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {s : Ω → ℝ}
    (h : Observes B X) (hc : Measurable c) (hs : Measurable s) :
    Measurable (fun w => jumpAt M f (c w) e X (s w)) := by
  have hd := update_meas hc e (measurable_const (a := (2:ℝ)))
  have hw := stored_meas hs hd
  exact (readout M f h hd hs (update_meas hw e hs)).sub (readout M f h hd hs hw)

theorem jump_bound (h : Observes B X) (s : ℝ) :
    ‖jumpAt M f b e X s‖ ≤ B+B := by
  let c := Function.update b e 2
  exact (norm_sub_le _ _).trans (add_le_add
    (mean_bound M f c ((move_obs e s h).test c) s)
    (mean_bound M f c ((stay_obs s h).test c) s))

theorem jump_int (h : Observes B X) (t : ℝ) :
    Integrable (fun b => if cutoff < b e ∧ b e ≤ t then jumpAt M f b e X (b e) else 0)
      (birthLaw n) := by
  have hi : Integrable (fun b => jumpAt M f b e X (b e)) (birthLaw n) :=
    bounded (jump_meas M f e h measurable_id (measurable_pi_apply e)) (B := B+B)
      fun b => jump_bound M f b e h _
  have he := hi.indicator ((measurable_pi_apply e) (measurableSet_Ioc (a := cutoff) (b := t)))
  apply he.congr
  filter_upwards with b
  simp [Set.indicator]

theorem birth_intensity (hn : 0 < n) (h : Observes B X) {s : ℝ} (hs : s ∈ Set.Ico cutoff 1) :
    (∫ b, jumpAt M f b e X s ∂birthLaw n) = ∫ b, born M f b e s X ∂birthLaw n := by
  have hi : Integrable (fun b => jumpAt M f b e X s) (birthLaw n) :=
    bounded (jump_meas M f e h measurable_id measurable_const) (B := B+B)
      fun b => jump_bound M f b e h _
  rw [← isolate e _ hi (fun b r => jump_update M f b e X s r)
    ⟨cutoff_bounds.1.le.trans hs.1,hs.2⟩]
  apply integral_congr_ae
  filter_upwards with b
  unfold born
  split
  next he =>
    have heq : stored s b e = 2 := by simp [stored,he.not_ge]
    rw [jump_visible M f b e hn ⟨hs.1,hs.2.le⟩ he.le h,
      Function.update_eq_self_iff.mpr heq.symm]
    rfl
  · rfl

theorem birth_average (hn : 0 < n) (h : Observes B X) (ht : t ∈ Set.Ico cutoff 1) :
    IntervalIntegrable (fun s => ∫ b, born M f b e s X ∂birthLaw n) volume cutoff t ∧
    (∫ b, if cutoff < b e ∧ b e ≤ t then jumpAt M f b e X (b e) else 0 ∂birthLaw n) =
      ∫ s in cutoff..t, ∫ b, born M f b e s X ∂birthLaw n := by
  let F := fun s b => jumpAt M f b e X s
  have hm : Measurable (Function.uncurry F) := jump_meas M f e h measurable_snd measurable_fst
  have hi := box (t := t) (B := B+B) hm fun s _ b => jump_bound M f b e h s
  have he : (fun s => ∫ b, F s b ∂birthLaw n) =ᵐ[volume.restrict (Set.uIoc cutoff t)]
      fun s => ∫ b, born M f b e s X ∂birthLaw n := by
    rw [Set.uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact birth_intensity M f e hn h ⟨hs.1.le,hs.2.trans_lt ht.2⟩
  have hi' : IntervalIntegrable (fun s => ∫ b, F s b ∂birthLaw n) volume cutoff t := by
    rw [intervalIntegrable_iff,Set.uIoc_of_le ht.1]
    exact hi.integral_prod_left
  refine ⟨hi'.congr_ae he,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict he]
  exact integrated_jump e F cutoff_bounds.1.le ht.1 ht.2.le (jump_int M f e h t)
    (fun s b r => jump_update M f b e X s r)

end
end Secretary.Master.History
