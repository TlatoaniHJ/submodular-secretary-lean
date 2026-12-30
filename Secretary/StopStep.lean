import Secretary.StopOrdinary

/-! Each integer transition lies below the corresponding real linear
map, for all rows, clock cells and input vectors. -/
namespace Secretary.RankStop

section
variable {k : ℕ}

theorem units_add (S x y : ℕ) : units S (x+y) = units S x + units S y := by
  simp [units,add_div]

theorem units_mul (S x y : ℕ) : units S (x*y) = x * units S y := by
  simp [units,mul_div_assoc]

theorem units_div (S x y : ℕ) (hy : 0 < y) : units S (x/y) ≤ units S x / y := by
  unfold units
  rw [div_right_comm (x:ℝ)]
  exact div_le_div_of_nonneg_right (floor_le x y hy) (Nat.cast_nonneg S)

theorem ordinary_lower (l : Row k → ℕ) (S B D : ℕ) (hD : 0 < D) (x : Slot k → ℕ) :
    vector S (ordinaryStep l B D x) ≤ ordinaryMatrix l B D (vector S x) := by
  intro i
  change units S (ordinaryStep l B D x i) ≤ ordinaryRate l B D (vector S x) i
  simp only [ordinaryStep,ordinaryRate,vector]
  split_ifs with hm hd hl
  · rw [units_add,units_mul,units_mul]
  · rw [units_add,units_add,units_mul,units_mul]
    simp [units]
  · rw [units_add,units_add,units_mul,units_mul]
    apply add_le_add_right
    rw [mul_div_assoc]
    exact units_scale _ _ _ hD
  · rw [units_add,units_add,units_mul,units_mul]
    apply add_le_add_right
    apply (units_div _ _ _ (by omega)).trans
    rw [units_add,units_mul,units_mul]

def ordinaryCell (l : Row k → ℕ) (S B D r : ℕ) (x : Slot k → ℕ) :=
  computeCell recordGrid (ordinaryStep l (B+1) D) x S B (B+1) (2*k) r

theorem ordinaryCell_lower (l : Row k → ℕ) {S B D : ℕ} (hS : 0 < S)
    (hB : 0 < B) (hD : 0 < D) {X : ℝ → Slot k → ℝ}
    (h : FlowCell (ordinaryMatrix l (B+1) D) (2*k) ((B:ℝ)/D) ((↑(B+1:ℕ):ℝ)/D) X)
    {x : Slot k → ℕ} (hx : vector S x ≤ X ((B:ℝ)/D)) (r : ℕ) :
    vector S (ordinaryCell l S B D r x) ≤ X ((↑(B+1:ℕ):ℝ)/D) := by
  rw [ordinaryCell,computeCell_eq _ _ _ _ recordGrid_eq]
  exact integerCell_lower _ _ hS hB (Nat.lt_succ_self B) hD (ordinary_mono _ _ _)
    (ordinary_lower _ _ _ _ hD) h hx r


end
end Secretary.RankStop
