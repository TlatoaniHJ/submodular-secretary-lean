import Secretary.OnlineJump

/-! Integrate the path equation over all proposal, acceptance and refresh draws while holding the external calendar fixed. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) {t B : ℝ} {X : StateTest n}

def conditional (t : ℝ) (X : StateTest n) :=
  ∫ r, frame M f b r t X ∂rowLaw n

def driftMean (X : StateTest n) (v : ℝ) := conditional M f b v (refreshPart M f v X)

def entry (e : Fin n) (X : StateTest n) (v : ℝ) :=
  ∫ r, missing M f b e r X v ∂rowLaw n

theorem row_meas {Ω : Type} [MeasurableSpace Ω] {F : Ω → Rows n → ℝ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ r, F x r ∂rowLaw n) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν := rowLaw n)).measurable

theorem frame_int (h : Observes B X) (s : ℝ) :
    Integrable (fun r => frame M f b r s X) (rowLaw n) :=
  bounded (frame_meas M f h measurable_const measurable_id measurable_const)
    (fun r => frame_bound M f b r s h)

theorem conditional_meas (h : Observes B X) (s : ℝ) :
    Measurable (fun b => conditional M f b s X) :=
  row_meas (F := fun c r => frame M f c r s X)
    (frame_meas M f h measurable_fst measurable_snd measurable_const)

theorem conditional_bound (h : Observes B X) (s : ℝ) :
    ‖conditional M f b s X‖ ≤ B :=
  mean_norm fun r => frame_bound M f b r s h

theorem conditional_int (h : Observes B X) (s : ℝ) :
    Integrable (fun b => conditional M f b s X) (birthLaw n) :=
  bounded (conditional_meas M f h s) fun c => conditional_bound M f c h s

theorem drift_fubini (h : Observes B X) (ht : cutoff ≤ t) :
    Integrable (fun r => ∫ v in cutoff..t, rate M f b r X v) (rowLaw n) ∧
    (∫ r, (∫ v in cutoff..t, rate M f b r X v) ∂rowLaw n) =
      ∫ v in cutoff..t, driftMean M f b X v := by
  let F := fun p : ℝ × Rows n => rate M f b p.2 X p.1
  have hm : Measurable F := rate_meas M f h measurable_const measurable_snd measurable_fst
  have hi : Integrable F ((volume.restrict (Set.Ioc cutoff t)).prod (rowLaw n)) := by
    apply (integrable_const (n * (2*B/cutoff))).mono' hm.aestronglyMeasurable
    have ha := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc cutoff t))
      (ν := rowLaw n)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ha] with p hp
    exact rate_bound M f b p.2 h p.1 hp.1.le
  simp only [intervalIntegral.integral_of_le ht]
  exact ⟨hi.integral_prod_right,(integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem conditional_equation (hb : Function.Injective b)
    (ht : t ∈ Set.Icc cutoff 1) (h : Observes B X) :
    conditional M f b t X - conditional M f b cutoff X =
      (∑ e ∈ events b cutoff t, entry M f b e X (b e)) +
        ∫ v in cutoff..t, driftMean M f b X v := by
  have hi (e : Fin n) : Integrable (fun r => changeAt M f b r X e) (rowLaw n) :=
    bounded (change_meas M f e h measurable_const measurable_id) (change_bound M f b e h)
  obtain ⟨hj,he⟩ := drift_fubini M f b h ht.1
  have hh : (fun r => frame M f b r t X - frame M f b r cutoff X) =ᵐ[rowLaw n]
      fun r => (∑ e ∈ events b cutoff t, changeAt M f b r X e) +
        ∫ v in cutoff..t, rate M f b r X v := by
    filter_upwards [rows_good n] with r hr
    exact path_equation M f b r hb hr ht h
  unfold conditional
  rw [← integral_sub (frame_int M f b h t) (frame_int M f b h cutoff),integral_congr_ae hh,
    integral_add (integrable_finsetSum _ (fun i _ => hi i)) hj,he,integral_finsetSum _ (fun i _ => hi i)]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨ha,hs⟩ := (mem_events _ _ _ _).mp hi
  exact change_mean M f b i hb ⟨ha,hs.trans ht.2⟩ h

end
end Secretary.Master.History.Online
