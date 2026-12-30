import Secretary.HistoryJoint

/-! Integrability and exchange of the time and birth averages. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {B t : ℝ} {X : StateTest n}

theorem integrated_meas {F : ℝ → (Fin n → ℝ) → ℝ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (fun s => ∫ b, F s b ∂birthLaw n) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν := birthLaw n)).measurable

theorem box {F : ℝ → (Fin n → ℝ) → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hb : ∀ s ∈ Set.Ioc cutoff t, ∀ b, ‖F s b‖ ≤ B) :
    Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc cutoff t)).prod (birthLaw n)) := by
  apply (integrable_const B).mono' hm.aestronglyMeasurable
  have h := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc cutoff t))
    (ν := birthLaw n)).ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [h] with p hp
  exact hb _ hp _

theorem clock_average (h : Observes B X) (ht : cutoff ≤ t) :
    IntervalIntegrable (fun s => ∫ b, clockRate M f b X s ∂birthLaw n) volume cutoff t ∧
    Integrable (fun b => ∫ s in cutoff..t, clockRate M f b X s) (birthLaw n) ∧
    (∫ b, (∫ s in cutoff..t, clockRate M f b X s) ∂birthLaw n) =
      ∫ s in cutoff..t, ∫ b, clockRate M f b X s ∂birthLaw n := by
  let F := fun s b => clockRate M f b X s
  have hm : Measurable (Function.uncurry F) := clock_meas M f h measurable_snd measurable_fst
  have hi := box (t := t) (B := n*(B+B)/cutoff) hm fun _ hs b => clock_bound M f b h hs.1.le
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  simp only [intervalIntegral.integral_of_le ht]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

end
end Secretary.Master.History
