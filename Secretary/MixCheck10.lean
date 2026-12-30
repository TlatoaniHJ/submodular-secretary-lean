import Secretary.MixData

/-! Check every profile for budgets 10 through 11. -/
namespace Secretary.RankStop

theorem mix_check_10 : ∀ i : Fin 2,
    mixPass (i.val+10) (middleLottery (i.val+10)) = true := by
  native_decide

end Secretary.RankStop
