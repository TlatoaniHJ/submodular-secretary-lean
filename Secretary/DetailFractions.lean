import Secretary.DetailMatrix

/-! Exact numerators for the hypergeometric and binomial averages.
Only the eventual application of these fractions to a column is rounded. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

open Finset (range sum_congr sum_div)

theorem fastChoose_eq (n m : ℕ) : fastChoose n m = n.choose m := by
  induction m generalizing n with
  | zero => simp [fastChoose]
  | succ m ih =>
    cases n with
    | zero => simp [fastChoose]
    | succ n =>
      rw [fastChoose,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (by omega)]

theorem natSum_eq (n : ℕ) (g : ℕ → ℕ) :
    (natSum n g : ℝ) = ∑ i ∈ range (n+1), (g i : ℝ) := by
  rw [natSum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Nat.cast_sum]

theorem hypNum_eq (k a c : ℕ) (g : ℕ → ℕ) (r : ℝ) :
    (hypNum k a c g : ℝ) / ((k.choose c:ℝ)*r) =
      hyp k a c (fun i => (g i:ℝ)/r) := by
  rw [hypNum,natSum_eq,div_mul_eq_div_div_swap,Finset.sum_div,hyp]
  simp only [fastChoose_eq,Nat.cast_mul,mul_div_assoc]

theorem binNum_eq (B D v : ℕ) (h : B ≤ D) (hD : 0 < D) (g : ℕ → ℕ) :
    (binNum B D v g:ℝ) / (D:ℝ)^v = binomial (tick D B) v (fun i => (g i:ℝ)) := by
  have hp : (D:ℝ) ≠ 0 := by positivity
  have ht : 1-tick D B = ((D-B:ℕ):ℝ) / D := by
    rw [Nat.cast_sub h,sub_div,div_self hp,tick]
  rw [binNum,natSum_eq,sum_div,binomial,ht]
  apply sum_congr rfl
  intro b hb
  have hh : b ≤ v := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  simp only [fastChoose_eq,Nat.cast_mul,Nat.cast_pow,tick,div_pow]
  rw [show (D:ℝ)^v = (D:ℝ)^b * (D:ℝ)^(v-b) by rw [← pow_add,Nat.add_sub_of_le hh]]
  ring

variable (d : Detail k) (L B D : ℕ)

theorem firstFrac_pos (hD : 0 < D) (z : Entry k) : 0 < (firstFrac d L B D z).2 := by
  have hc (c : Row k) : 0 < k.choose c.val := Nat.choose_pos (by omega)
  have hu := d.positive
  cases z with
  | mass => exact Nat.zero_lt_one
  | safe c => simp only [firstFrac,fastChoose_eq]; exact Nat.mul_pos (hc c) hD
  | gain c =>
    simp only [firstFrac,fastChoose_eq]
    exact Nat.mul_pos (Nat.mul_pos (hc c) (pow_pos hD _)) hu

theorem firstFrac_eq (hL : 0 < L) (hb : B < D) (z : Entry k) :
    ((firstFrac d L B D z).1:ℝ) / (firstFrac d L B D z).2 =
      openingRate d L (tick D B) (tick D (B+1)) z := by
  have hD : 0 < D := by omega
  have hp : (D:ℝ) ≠ 0 := by positivity
  cases z with
  | mass => simp [firstFrac,openingRate]
  | safe c =>
    simp only [firstFrac,openingRate,protect,fastChoose_eq,Nat.cast_mul,hypNum_eq]
    apply congrArg (hyp k d.a c.val)
    funext i
    have h : B+1 ≤ L*D := hb.trans_le (Nat.le_mul_of_pos_left _ hL)
    split
    · rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp]
    · rw [Nat.cast_sub h,Nat.cast_mul,sub_div,mul_div_cancel_right₀ _ hp,tick]
  | gain c =>
    simp only [firstFrac,openingRate,fill,fastChoose_eq,Nat.cast_mul,Nat.cast_pow]
    rw [div_mul_eq_div_div,hypNum_eq]
    simp only [binNum_eq B D _ hb.le hD]


end
end Secretary.RankStop
