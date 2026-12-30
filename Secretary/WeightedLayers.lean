import Secretary.Dyadic

/-! The layer estimate is pointwise in the external clocks. Finite mixtures can be bounded using the mean catch and a common upper bound on interval masses. -/
open Finset
namespace Secretary.Partition.Dyadic
noncomputable section
variable {n : ℕ}


variable {m : ℕ} {ι : Type} [Fintype ι]

theorem average_le {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) : average f ≤ average g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem intensity_le {x y : Fin m → Fin n → ℝ}
    (h : ∀ i j, 0 ≤ x i j ∧ x i j ≤ y i j) : intensity x ≤ intensity y := by
  apply average_le
  intro i
  apply sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (h i j).1 (h i j).2 _

theorem mixed_revenue (A : Kernel m) (p : ℝ) (hp : p ≤ 1)
    (hA : ∀ x : Fin m → Fin n → ℝ,
      revenue A x ≤ tangent p (average fun i => total (x i)) + 1/(n:ℝ) + 3 * intensity x)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (X : ι → Fin m → Fin n → ℝ) (Y : Fin m → Fin n → ℝ)
    (h : ∀ a i j, 0 ≤ X a i j ∧ X a i j ≤ Y i j)
    {δ : ℝ} (ht : ∑ a, w a * average (fun i => total (X a i)) ≤ p + δ) :
    ∑ a, w a * revenue A (X a) ≤ tangent p (p + δ) + 1/(n:ℝ) + 3 * intensity Y := by
  let f := fun a => average (fun i => total (X a i))
  have he (a : ι) : revenue A (X a) ≤ tangent p (f a) + 1/(n:ℝ) + 3 * intensity Y :=
    (hA _).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (intensity_le (h a)) (by norm_num)) _)
  apply le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (he a) (hw a))
  simp only [tangent,mul_add,mul_left_comm _ (1-p),sum_add_distrib,← sum_mul,← mul_sum,hs,
    one_mul]
  rw [← mul_add (1-p) p δ]
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hp)) _) _) _

end
end Secretary.Partition.Dyadic
