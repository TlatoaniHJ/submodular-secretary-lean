import Secretary.DetailFractions

/-! The integer transition is dominated by the shifted matrix. The
case of a disabled rank has no incoming term at all. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

theorem rememberEntry_eq {α : Type} (g : Entry k → α) : rememberEntry g = g := by
  funext z
  cases z <;> simp [rememberEntry]

theorem packDetails_eq (x : Address k → ℕ) : packDetails x = x := by
  funext i
  simp [packDetails,rememberEntry_eq]

variable (d : Detail k) (Q : ℕ) {L B D : ℕ}

theorem firstIn_lower (hL : 0 < L) (hb : B < D) (x : Entry k → ℕ) (z : Entry k) :
    units Q (x .mass * (firstFrac d L B D z).1 / (firstFrac d L B D z).2) ≤
      feed d 0 L (tick D B) (tick D (B+1)) (vector Q x) z := by
  apply (units_scale _ _ _ (firstFrac_pos d L B D (by omega) z)).trans
  rw [firstFrac_eq d L B D hL hb]
  simp [feed,massPart,survivalPart,rewardPart,hL.ne',vector,mul_comm]

theorem laterIn_lower (hL : 0 < L) (hb : B < D) (x : Entry k → ℕ)
    (j : Row k) (hj : j.val ≠ 0) (z : Entry k) :
    units Q (nextIn L B D x z) ≤
      feed d j L (tick D B) (tick D (B+1)) (vector Q x) z := by
  have hD : 0 < D := by omega
  have hk : 0 < k := by omega
  cases z with
  | mass => simp [nextIn,feed,massPart,survivalPart,rewardPart,hL.ne',hj,vector,units_mul]
  | safe c =>
    simp only [nextIn,feed,massPart,survivalPart,rewardPart,hL.ne',hj,ite_false,vector,
      Entry.count,zero_mul,add_zero,units_add,units_mul]
    apply add_le_add_left
    apply (units_scale _ _ _ hD).trans
    rw [Nat.cast_sub hb,sub_div,div_self (by positivity : (D:ℝ) ≠ 0),tick,mul_comm]
  | gain c =>
    simp only [nextIn,feed,massPart,survivalPart,rewardPart,hL.ne',hj,ite_false,vector,
      Entry.count,zero_mul,zero_add,units_add]
    have hm : 0 < max c.val L := hL.trans_le (le_max_right _ _)
    apply add_le_add
    · rw [mul_comm _ (units Q _)]
      exact units_scale _ _ _ (Nat.mul_pos hk hm)
    split
    · rw [units_mul]
    · rw [mul_comm _ (units Q _)]
      exact units_scale _ _ _ hm

theorem detailStep_lower (l : Row k → ℕ) (hb : B < D) (x : Address k → ℕ) :
    vector Q (detailStep d l B D x) ≤
      detailMatrix d l (tick D B) (tick D (B+1)) (vector Q x) := by
  intro i
  change units Q (detailStep d l B D x i) ≤
    detailShift d l (tick D B) (tick D (B+1)) (vector Q x) i
  simp only [detailStep,detailShift,rememberEntry_eq,units_add,units_mul,vector]
  apply add_le_add_right
  unfold detailIn
  split
  next h => rw [h,feed_idle]; simp [units]
  next h =>
    have hp := Nat.pos_of_ne_zero h
    split
    next hj =>
      have hj' : before i.1 = 0 := Fin.ext hj
      have he : incoming l i.1 = l 0 := by
        unfold incoming at *
        split at h
        · exact (h rfl).elim
        next ha => rw [ite_eq_right ha,hj']
      rw [hj',he]
      rw [he] at hp
      exact firstIn_lower d Q hp hb (fun z => x (0,z)) i.2
    next hj =>
      exact laterIn_lower d Q hp hb (fun z => x (before i.1,z)) _ hj i.2


end
end Secretary.RankStop
