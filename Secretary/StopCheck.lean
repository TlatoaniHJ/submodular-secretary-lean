import CalendarArithmetic

/-! Finite check of the integer rank-calendar certificates for
budgets 25 through 91. Only the arithmetic assertion uses native
evaluation. The comparison to real-valued flows is in StopBound. -/
namespace Secretary.RankStop

theorem grid_check : ∀ i : Fin 67,
    32337 * precision (i.val+25) ≤ gridTotal (i.val+25) * 100000 := by
  native_decide

end Secretary.RankStop
