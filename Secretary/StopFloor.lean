import CalendarArithmetic
import Secretary.StopCell

/-! Fixed-point arithmetic for a single step. All divisions in
the executable functions use natural-number quotients. -/
open Finset
namespace Secretary.RankStop

section
variable {I : Type} {S : ℕ}

noncomputable def units (Q : ℕ) (x : ℕ) : ℝ := (x:ℝ)/Q

noncomputable def vector (Q : ℕ) (x : I → ℕ) (i : I) : ℝ := units Q (x i)

theorem units_nonneg (Q x : ℕ) : 0 ≤ units Q x := by unfold units; positivity

theorem floor_le (x y : ℕ) (hy : 0 < y) : ((x/y:ℕ) : ℝ) ≤ (x:ℝ)/y := by
  apply (le_div_iff₀ (by exact_mod_cast hy : (0:ℝ) < y)).mpr
  exact_mod_cast Nat.div_mul_le_self x y

theorem units_scale (x y z : ℕ) (hz : 0 < z) :
    units S (x*y/z) ≤ units S x * ((y:ℝ)/z) := by
  unfold units
  apply (div_le_div_of_nonneg_right (floor_le (x*y) z hz) (Nat.cast_nonneg S)).trans
  rw [Nat.cast_mul]
  exact le_of_eq (by ring)

theorem duration_le (hS : 0 < S) {A B D : ℕ} (hAB : A < B) (hD : 0 < D) :
    units S (duration S A B) ≤ span ((A:ℝ)/D) ((B:ℝ)/D) := by
  apply (units_scale S _ _ (by omega : 0 < B + A)).trans
  have h : (0:ℝ) < S := by exact_mod_cast hS
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  simp only [units, div_self h.ne', one_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
    Nat.cast_sub hAB.le, span]
  rw [← add_div,← sub_div,← mul_div_assoc,div_div_div_cancel_right₀ hd.ne']

theorem decay_le (hS : 0 < S) {A B D : ℕ} (hB : 0 < B) (hD : 0 < D) (R : ℕ) :
    units S (decay S A B R) ≤ (((A:ℝ)/D) / ((B:ℝ)/D))^R := by
  induction R with
  | zero =>
    have h : (0:ℝ) < S := by exact_mod_cast hS
    simp [decay, units, div_self h.ne']
  | succ r ih =>
    rw [decay,pow_succ]
    apply (units_scale _ _ _ hB).trans
    have hd : (0:ℝ) < D := by exact_mod_cast hD
    rw [div_div_div_cancel_right₀ hd.ne'] at ih ⊢
    exact mul_le_mul_of_nonneg_right ih (by positivity)


end
end Secretary.RankStop
