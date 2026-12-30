import Secretary.OnlineAverage
import Secretary.OnlineGap

/-! Resample the row of an individual label independently of all the other rows. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem resample_row (e : Fin n) (F : Rows n → ℝ) (hi : Integrable F (rowLaw n)) :
    (∫ r, F r ∂rowLaw n) =
      ∫ r, ∫ d, F (Function.update r e d) ∂drawLaw n ∂rowLaw n := by
  cases n with
  | zero => exact Fin.elim0 e
  | succ n =>
    let μ := drawLaw (n+1)
    let ν := Measure.pi (fun _ : Fin n => μ)
    have : IsProbabilityMeasure ν := by unfold ν μ; infer_instance
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Draw (n+1)) e).symm
    have hm : MeasurePreserving E (μ.prod ν) (rowLaw (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) e).symm
    have hh (z : Draw (n+1) × (Fin n → Draw (n+1))) (d : Draw (n+1)) :
        Function.update (E z) e d = E (d,z.2) := Fin.update_insertNth e _ _ _
    rw [← hm.integral_comp' F,← hm.integral_comp' (fun r =>
      ∫ d, F (Function.update r e d) ∂drawLaw (n+1))]
    simp only [hh]
    rw [integral_fun_snd (fun c => ∫ d, F (E (d,c)) ∂μ),probReal_univ,one_smul]
    exact integral_prod_symm _ (hm.integrable_comp_of_integrable hi)

variable (b : Fin n → ℝ) (e : Fin n) {B : ℝ} {X : StateTest n}

theorem last_before (he : cutoff < b e) :
    ∃ a, cutoff ≤ a ∧ a < b e ∧ ∀ i, ¬ (a < b i ∧ b i < b e) := by
  let S := univ.filter (fun i => cutoff < b i ∧ b i < b e)
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi,hm⟩ := S.exists_max_image b hn
    obtain ⟨_,hi',hi''⟩ := mem_filter.mp hi
    exact ⟨b i,hi'.le,hi'',fun j hj =>
      hj.1.not_ge (hm j (mem_filter.mpr ⟨mem_univ _,hi'.trans hj.1,hj.2⟩))⟩
  · exact ⟨cutoff,le_rfl,he,fun i hi => hn ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩⟩

theorem change_meas (h : Observes B X) {Ω : Type} [MeasurableSpace Ω]
    {c : Ω → Fin n → ℝ} {q : Ω → Rows n} (hc : Measurable c) (hq : Measurable q) :
    Measurable (fun w => changeAt M f (c w) (q w) X e) := by
  have hs := (measurable_pi_apply e).comp hc
  exact (frame_meas M f h hc hq hs).sub
    (frame_meas M f h (update_meas hc e measurable_const) hq hs)

theorem change_bound (h : Observes B X) (r : Rows n) :
    ‖changeAt M f b r X e‖ ≤ B+B :=
  (norm_sub_le _ _).trans (add_le_add (frame_bound M f _ r _ h) (frame_bound M f _ r _ h))

end
end Secretary.Master.History.Online
