import Secretary.Prior

/-! Resampling a single target table under the product law. The multiplier may use all observations, including the selected table itself. The population of surviving targets is fixed before that table is revealed. -/
open Finset
namespace Secretary.Partition
noncomputable section


namespace Prior
variable {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ι → Type} [∀ i, Fintype (γ i)]
variable (P : ∀ i, Prior (γ i)) (m : ℕ)

def tables := product (fun i => (P i).iid m)

theorem table_error (i : ι) (g : (∀ j, Fin m → γ j) → γ i → ℝ)
    (hi : ∀ x y, g (Function.update x i y) = g x)
    {M ε : ℝ} (hb : ∀ x a, 0 ≤ g x a ∧ g x a ≤ M)
    (hm : 0 < m) (he : 0 < ε) (ht : M^2 / m ≤ ε^2) :
    (tables P m).mean (fun x => |empirical (g x) (x i) - (P i).mean (g x)|) ≤ ε := by
  unfold tables
  rw [resample _ i]
  apply upper
  intro x
  simp only [hi,Function.update_self]
  exact absolute_error (P i) hm (hb x) he ht

theorem table_average (i : ι) (g : γ i → ℝ) (hm : 0 < m) :
    (tables P m).mean (fun x => empirical g (x i)) = (P i).mean g := by
  unfold tables
  rw [resample _ i]
  simp only [Function.update_self,empirical_mean _ hm,Prior.const]

theorem adaptive_table (i : ι) (g : (∀ j, Fin m → γ j) → γ i → ℝ)
    (hi : ∀ x y, g (Function.update x i y) = g x)
    {M ε : ℝ} (hb : ∀ x a, 0 ≤ g x a ∧ g x a ≤ M)
    (hm : 0 < m) (he : 0 < ε) (ht : M^2 / m ≤ ε^2)
    (Y : (∀ j, Fin m → γ j) → ℝ) {C : ℝ}
    (hc : 0 ≤ C) (hy : ∀ x, 0 ≤ Y x ∧ Y x ≤ C) :
    (tables P m).mean (fun x => Y x * empirical (g x) (x i)) ≤
      (tables P m).mean (fun x => Y x * (P i).mean (g x)) + C * ε := by
  let e := fun x => empirical (g x) (x i) - (P i).mean (g x)
  have h x : Y x * empirical (g x) (x i) - Y x * (P i).mean (g x) ≤ C * |e x| := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self (e x)) (hy x).1).trans
      (mul_le_mul_of_nonneg_right (hy x).2 (abs_nonneg _))
  have hn := (tables P m).mono h
  rw [sub,scale] at hn
  have ha : (tables P m).mean (fun x => |e x|) ≤ ε := table_error P m i g hi hb hm he ht
  linarith only [hn,mul_le_mul_of_nonneg_left ha hc]

end Prior

end
end Secretary.Partition
