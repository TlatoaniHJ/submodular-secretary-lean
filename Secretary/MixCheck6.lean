import Secretary.MixData

/-! Check every profile for budgets 6 through 9. -/
namespace Secretary.RankStop

theorem mix_check_6 : ∀ i : Fin 4,
    mixPass (i.val+6) (middleLottery (i.val+6)) = true := by
  native_decide

end Secretary.RankStop
