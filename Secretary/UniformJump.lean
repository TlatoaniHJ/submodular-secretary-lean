import Secretary.PastCalendar

/-! Integrating a jump at one uniform birth coordinate. This argument only needs measurability and integrability of the realized jump. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n)

theorem resample (F : (Fin n → ℝ) → ℝ) (hi : Integrable F (birthLaw n)) :
    (∫ b, F b ∂birthLaw n) =
      ∫ u, ∫ b, F (Function.update b e u) ∂birthLaw n ∂unitBirth := by
  cases n with
  | zero => exact Fin.elim0 e
  | succ n =>
    let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) e).symm
    have hm : MeasurePreserving E (unitBirth.prod (birthLaw n)) (birthLaw (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitBirth) e).symm
    have he (u : ℝ) : (∫ b, F (Function.update b e u) ∂birthLaw (n+1)) =
        ∫ c, F (E (u,c)) ∂birthLaw n := by
      have hh (z : ℝ × (Fin n → ℝ)) : Function.update (E z) e u = E (u,z.2) :=
        Fin.update_insertNth e _ _ _
      rw [← hm.integral_comp' (fun b => F (Function.update b e u))]
      simp only [hh,integral_fun_snd (fun c => F (E (u,c))),probReal_univ,one_smul]
    simp only [he]
    rw [← hm.integral_comp' F]
    exact integral_prod _ (hm.integrable_comp_of_integrable hi)

theorem integrated_jump (G : ℝ → (Fin n → ℝ) → ℝ) {p t : ℝ}
    (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1)
    (hi : Integrable (fun b => if p < b e ∧ b e ≤ t then G (b e) b else 0) (birthLaw n))
    (h : ∀ s b u, G s (Function.update b e u) = G s b) :
    (∫ b, if p < b e ∧ b e ≤ t then G (b e) b else 0 ∂birthLaw n) =
      ∫ s in p..t, ∫ b, G s b ∂birthLaw n := by
  rw [resample e _ hi]
  let H := fun s => ∫ b, G s b ∂birthLaw n
  have eq (s : ℝ) :
      (∫ b, if p < (Function.update b e s) e ∧ (Function.update b e s) e ≤ t
        then G ((Function.update b e s) e) (Function.update b e s) else 0 ∂birthLaw n) =
        (Set.Ioc p t).indicator H s := by
    by_cases hs : s ∈ Set.Ioc p t
    · simp only [Function.update_self,h,Set.indicator_of_mem hs,hs.1,hs.2,and_self,ite_true,H]
    · simp [show ¬(p < s ∧ s ≤ t) from hs]
  simp only [eq]
  have hh : Set.Ioc p t ⊆ Set.Icc (0:ℝ) 1 := fun s hs =>
    ⟨hp.trans hs.1.le,hs.2.trans ht⟩
  rw [integral_indicator measurableSet_Ioc,unitBirth,Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hh,intervalIntegral.integral_of_le hpt]

theorem isolate (G : (Fin n → ℝ) → ℝ) (hi : Integrable G (birthLaw n))
    (h : ∀ b r, G (Function.update b e r) = G b) {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    (∫ b, if s < b e then G b / (1-s) else 0 ∂birthLaw n) =
      ∫ b, G b ∂birthLaw n := by
  have he (b : Fin n → ℝ) : (if s < b e then G b / (1-s) else 0) =
      (G b - (if b e ≤ s then G b else 0)) / (1-s) := by
    by_cases hb : b e ≤ s
    · simp [hb,hb.not_gt]
    · simp [hb,lt_of_not_ge hb]
  have hj : Integrable (fun b => if b e ≤ s then G b else 0) (birthLaw n) :=
    hi.indicator (measurableSet_le (measurable_pi_apply _) measurable_const)
  simp only [he]
  rw [integral_div,integral_sub hi hj,separate e G s ⟨hs.1,hs.2.le⟩ h,
    div_eq_iff (sub_pos.mpr hs.2).ne']
  ring

end
end Secretary.Master.History
