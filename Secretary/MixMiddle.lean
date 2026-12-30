import Secretary.MixLottery
import Secretary.MixCheck6
import Secretary.MixCheck10
import Secretary.MixCheck12
import Secretary.MixCheck14
import Secretary.ShortMiddle

/-! Close the intermediate range and assemble the single family for
all public sizes and budgets. -/
namespace Secretary.RankStop

theorem mix_check (k : ℕ) (h : 6 ≤ k) (h' : k ≤ 15) :
    mixPass k (middleLottery k) = true := by
  by_cases h₁ : k < 10
  · have ht := mix_check_6 ⟨k-6,by omega⟩
    simpa only [Nat.sub_add_cancel h] using ht
  by_cases h₂ : k < 12
  · have ht := mix_check_10 ⟨k-10,by omega⟩
    simpa only [Nat.sub_add_cancel (by omega : 10 ≤ k)] using ht
  by_cases h₃ : k < 14
  · have ht := mix_check_12 ⟨k-12,by omega⟩
    simpa only [Nat.sub_add_cancel (by omega : 12 ≤ k)] using ht
  have ht := mix_check_14 ⟨k-14,by omega⟩
  simpa only [Nat.sub_add_cancel (by omega : 14 ≤ k)] using ht

theorem middle_witness (n k : ℕ) (h : 6 ≤ k) (h' : k ≤ 15) :
    Nonempty (Budget.Witness n k True) :=
  lottery_witness n (by omega) (by omega) (middleLottery k) (mix_check k h h')

theorem all_budgets : Secretary.EveryKGuarantee :=
  everyK_of_middle (fun n k h h' _ => middle_witness n k h h')

end Secretary.RankStop
