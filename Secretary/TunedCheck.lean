import Secretary.TunedPlan

/-! One finite test for the seven tuned rank schedules. -/
namespace Secretary.RankStop

theorem tuned_check : ∀ i : Fin 7,
    32337 * 10000000000000 ≤
      planTotal (tunedPlan (i.val+18)) 10000000000000 (orderAt (i.val+18)) * 100000 := by
  native_decide

end Secretary.RankStop
