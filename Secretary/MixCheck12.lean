import Secretary.MixData

/-! Check every profile for budgets 12 through 13. -/
namespace Secretary.RankStop

theorem mix_check_12 : ∀ i : Fin 2,
    mixPass (i.val+12) (middleLottery (i.val+12)) = true := by
  native_decide

end Secretary.RankStop
