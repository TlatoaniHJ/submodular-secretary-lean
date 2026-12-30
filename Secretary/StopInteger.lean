import Secretary.StopFloor

/-! Integer Taylor terms. The operation F may round down at each
matrix application, before multiplication by the duration. -/
open Finset
namespace Secretary.RankStop

section
variable {I : Type} {S : ℕ}

variable (F : (I → ℕ) → I → ℕ) (x : I → ℕ) (Q τ : ℕ)

def term : ℕ → I → ℕ
  | 0 => x
  | j+1 => let y := F (term j)
           fun i => y i * τ / (Q * (j+1))

theorem term_next (hS : 0 < S) (y j : ℕ) :
    ((j:ℝ)+1) * units S (y * τ / (S * (j+1))) ≤ units S τ * units S y := by
  have h : (0:ℝ) < S := by exact_mod_cast hS
  apply (mul_le_mul_of_nonneg_left (units_scale y τ (S*(j+1)) (by positivity))
    (by positivity : (0:ℝ) ≤ j+1)).trans
  simp only [units, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact le_of_eq (by field_simp)

variable {M : (I → ℝ) →ₗ[ℝ] (I → ℝ)} {a b : ℝ}

theorem integer_terms (hS : 0 < S)
    (hF : ∀ y, vector S (F y) ≤ M (vector S y)) (hτ : units S τ ≤ span a b) (r : ℕ) :
    Terms (fun j => vector S (term F x S τ j)) M a b r := by
  constructor
  · exact fun _ _ _ => units_nonneg _ _
  · intro j _ i
    apply (term_next τ hS (F (term F x S τ j) i) j).trans
    exact mul_le_mul hτ (hF (term F x S τ j) i) (units_nonneg _ _)
      ((units_nonneg _ _).trans hτ)

def total (r : ℕ) (i : I) := ∑ j ∈ range (r+1), term F x Q τ j i

theorem vector_total (r : ℕ) :
    vector Q (total F x Q τ r) = ∑ j ∈ range (r+1), vector Q (term F x Q τ j) := by
  ext i
  simp [total,vector,units,Finset.sum_apply,Finset.sum_div]

def integerCell (A B R r : ℕ) (i : I) :=
  total F x Q (duration Q A B) r i * decay Q A B R / Q

theorem integerCell_lower {A B D : ℕ} (hS : 0 < S) (hA : 0 < A) (hB : A < B) (hD : 0 < D)
    (hm : Monotone M) (hF : ∀ y, vector S (F y) ≤ M (vector S y))
    {X : ℝ → I → ℝ} {R : ℕ} (h : FlowCell M R ((A:ℝ)/D) ((B:ℝ)/D) X)
    (hx : vector S x ≤ X ((A:ℝ)/D)) (r : ℕ) :
    vector S (integerCell F x S A B R r) ≤ X ((B:ℝ)/D) := by
  have ha : (0:ℝ) < (A:ℝ)/D := by positivity
  have hb : (A:ℝ)/D < (B:ℝ)/D :=
    div_lt_div_of_pos_right (by exact_mod_cast hB) (by positivity)
  have hs := integer_terms F x _ hS hF (duration_le hS hB hD) r
  have he := cell_lower M R hm ha hb h hx hs
  rw [← vector_total] at he
  apply le_trans _ he
  intro i
  simp only [Pi.smul_apply,smul_eq_mul,vector,integerCell]
  apply (units_scale _ _ _ hS).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (decay_le hS (hA.trans hB) hD R) (units_nonneg _ _)


end
end Secretary.RankStop
