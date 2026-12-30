import Secretary.Master

/-! Size bias of the total ring count. Conditioning on a distinguished
ring leaves the unmarked Poisson law for the remaining count. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.Master
noncomputable section

theorem size_bias (r : ℝ≥0) (g : ℕ → ℝ) (hg : Integrable g (poissonMeasure r)) :
    Integrable (fun k : ℕ => k * g (k-1)) (poissonMeasure r) ∧
    (∫ k : ℕ, k * g (k-1) ∂poissonMeasure r) = r * ∫ k, g k ∂poissonMeasure r := by
  have he (k : ℕ) (x : ℝ) :
      Real.exp (-r) * (r:ℝ)^(k+1) / (k+1).factorial * (↑(k+1) * x) =
      (r:ℝ) * (Real.exp (-r) * (r:ℝ)^k / k.factorial * x) := by
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  have hi : Integrable (fun k : ℕ => k * g (k-1)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff,← summable_nat_add_iff 1]
    simpa only [norm_mul,Real.norm_natCast,Nat.add_sub_cancel,he] using
      ((integrable_poissonMeasure_iff.mp hg).mul_left (r:ℝ))
  refine ⟨hi,?_⟩
  apply (hasSum_integral_poissonMeasure hi).unique
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [smul_eq_mul,Finset.sum_range_one,Nat.cast_zero,zero_mul,mul_zero,
    sub_zero,Nat.add_sub_cancel,he] using (hasSum_integral_poissonMeasure hg).mul_left (r:ℝ)

open Residual
abbrev Test (m : ℕ) := ℝ × (Fin m → ℝ) → ℝ

/-- Sum over each choice of distinguished ring. Its own coordinate is
separate from the vector of all other coordinates. -/
def pointSum (g : ∀ m, Test m) : (k : ℕ) → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | k+1, u => ∑ i : Fin (k+1), g k (u i, i.removeNth u)

variable (g : ∀ m, Test m)

theorem one_point {m : ℕ} (hi : Integrable (g m) (unitBirth.prod (birthLaw m))) :
    Integrable (pointSum g (m+1)) (birthLaw (m+1)) ∧
    (∫ u, pointSum g (m+1) u ∂birthLaw (m+1)) =
      ((m+1:ℕ):ℝ) * ∫ p, g m p ∂unitBirth.prod (birthLaw m) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ)
  have hp (i : Fin (m+1)) : MeasurePreserving (e i) (birthLaw (m+1))
      (unitBirth.prod (birthLaw m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => unitBirth) i
  have hj (i : Fin (m+1)) : Integrable (fun u => g m (u i, i.removeNth u))
      (birthLaw (m+1)) := (hp i).integrable_comp_of_integrable hi
  have he (i : Fin (m+1)) : (∫ u, g m (u i,i.removeNth u) ∂birthLaw (m+1)) =
      ∫ p, g m p ∂unitBirth.prod (birthLaw m) := (hp i).integral_comp' _
  simp only [pointSum]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i)]
  simp [he]

theorem poisson_points (r : ℝ≥0)
    (hi : ∀ m, Integrable (g m) (unitBirth.prod (birthLaw m)))
    (hg : Integrable (fun m => ∫ p, g m p ∂unitBirth.prod (birthLaw m)) (poissonMeasure r)) :
    (∫ k, ∫ u, pointSum g k u ∂birthLaw k ∂poissonMeasure r) =
      r * ∫ m, ∫ p, g m p ∂unitBirth.prod (birthLaw m) ∂poissonMeasure r := by
  rw [← (size_bias r _ hg).2]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  cases k with
  | zero => simp [pointSum]
  | succ m => exact (one_point g (hi m)).2

end
end Secretary.Master
