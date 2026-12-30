import Secretary.MixData

/-! Check every profile for budgets 14 through 15. -/
namespace Secretary.RankStop

theorem mix_check_14 : ∀ i : Fin 2,
    mixPass (i.val+14) (middleLottery (i.val+14)) = true := by
  native_decide

end Secretary.RankStop
