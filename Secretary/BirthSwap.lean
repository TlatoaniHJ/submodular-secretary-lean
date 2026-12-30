import Secretary.BirthLaw

/-! Exchange an absent coordinate at its uniform birth rate for a
coordinate integrated over all earlier birth times. -/
open MeasureTheory Set
namespace Secretary.Residual
noncomputable section
variable {n : ℕ} (i : Fin n) (t : ℝ)

theorem early (ht : t ∈ Icc (0:ℝ) 1) (F : ℝ → ℝ) :
    (∫ u, if u ≤ t then F u else 0 ∂unitBirth) = ∫ u in (0:ℝ)..t, F u := by
  change (∫ u, (Iic t).indicator F u ∂unitBirth) = _
  have he : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
    ext u
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  rw [integral_indicator measurableSet_Iic,unitBirth,Measure.restrict_restrict
    measurableSet_Iic,he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ht.1]

theorem late (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ u, if t < u then (1:ℝ) else 0 ∂unitBirth) = 1 - t := by
  have hi : Integrable (fun u => if u ≤ t then (1:ℝ) else 0) unitBirth :=
    (integrable_const _).indicator measurableSet_Iic
  have eq (u : ℝ) : (if t < u then (1:ℝ) else 0) = 1 - (if u ≤ t then 1 else 0) := by
    by_cases h : t < u
    · simp [h,h.not_ge]
    · simp [h,le_of_not_gt h]
  simp only [eq]
  rw [integral_sub (integrable_const _) hi,born_time t ht]
  simp

theorem birth_exchange (ht : t ∈ Ico (0:ℝ) 1) (F : (Fin n → ℝ) → ℝ)
    (hF : Integrable F (birthLaw n)) :
    (∫ b, if t < b i then (∫ u in (0:ℝ)..t, F (Function.update b i u)) / (1-t)
      else 0 ∂birthLaw n) =
    ∫ b, if b i ≤ t then F b else 0 ∂birthLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
    have h1 (z : ℝ × (Fin n → ℝ)) : e z i = z.1 :=
      Fin.insertNth_apply_same (α := fun _ => ℝ) i z.1 z.2
    have h2 (z : ℝ × (Fin n → ℝ)) (u : ℝ) : Function.update (e z) i u = e (u,z.2) :=
      Fin.update_insertNth i _ _ _
    have hm : MeasurePreserving e (unitBirth.prod (birthLaw n)) (birthLaw (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitBirth) i).symm
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    let G := fun z : ℝ × (Fin n → ℝ) => if z.1 ≤ t then F (e z) else 0
    have hi : Integrable G (unitBirth.prod (birthLaw n)) :=
      (hm.integrable_comp_of_integrable hF).indicator (measurableSet_le measurable_fst measurable_const)
    let H := fun b : Fin n → ℝ => (∫ u in (0:ℝ)..t, F (e (u,b))) / (1-t)
    rw [← hm.integral_comp' (fun b => if t < b i then
      (∫ u in (0:ℝ)..t, F (Function.update b i u)) / (1-t) else 0),
      ← hm.integral_comp' (fun b => if b i ≤ t then F b else 0)]
    simp only [h1,h2]
    have eq (z : ℝ × (Fin n → ℝ)) : (if t < z.1 then H z.2 else 0) =
        (if t < z.1 then (1:ℝ) else 0) * H z.2 := by simp [ite_mul]
    change (∫ z, if t < z.1 then H z.2 else 0 ∂unitBirth.prod (birthLaw n)) =
      ∫ z, G z ∂unitBirth.prod (birthLaw n)
    simp only [eq]
    rw [integral_prod_mul (fun u => if t < u then (1:ℝ) else 0) H,
      late t ht',integral_prod_symm G hi,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with b
    unfold G H
    rw [mul_div_cancel₀ _ (sub_pos.mpr ht.2).ne',early t ht' (fun u => F (e (u,b)))]

end
end Secretary.Residual
