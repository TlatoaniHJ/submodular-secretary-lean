import Secretary.StopGrid

/-! The executable recurrence stores the partial sum and current
term in nested vectors. Reading the table gives the same result as
evaluating the specification at each index. -/
namespace Secretary.RankStop

section
variable {k : ℕ}

theorem lookup_table (x : Slot k → ℕ) : lookup (table x) = x := by
  ext i
  simp [lookup, table]

theorem sumTable_eq (l : Row k → ℕ) (Q B D : ℕ) (x : Table k) (r : ℕ) :
    let p := sumTable (Vector.ofFn l) Q B D x r
    (lookup p.1, lookup p.2) =
      partialSum recordGrid (ordinaryStep l (B+1) D) (lookup x) Q (duration Q B (B+1)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only at ih ⊢
    rw [partialSum, ← ih, sumTable]
    simp only [lookup_table, recordGrid_eq]
    rw [show (Vector.ofFn l).get = l from funext (Vector.get_ofFn l)]

theorem stepTable_eq (l : Row k → ℕ) (Q B D r : ℕ) (x : Table k) :
    lookup (stepTable l Q B D r x) = ordinaryCell l Q B D r (lookup x) := by
  unfold stepTable ordinaryCell computeCell
  rw [← sumTable_eq]
  simp only [lookup_table, recordGrid_eq]

theorem runTable_eq (Q D a : ℕ) (l : ℕ → Row k → ℕ) (r : ℕ → ℕ) (n : ℕ) :
    lookup (runTable Q D a l r n) = ordinaryGrid Q D a l r n := by
  induction n with
  | zero => rw [runTable,lookup_table,ordinaryGrid]
  | succ n ih => rw [runTable,stepTable_eq,ih,ordinaryGrid]


end
end Secretary.RankStop
