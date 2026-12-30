import Secretary.DetailFeed

/-! Generator on the refined coordinates. The previous row is
used exactly when the new stop moves the list into the target row. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

variable (d : Detail k)

def detailIn (r : Row k → ℕ) (a b : ℝ) (x : Address k → ℝ) (i : Address k) :=
  feed d (before i.1) (incoming r i.1) a b (fun z => x (before i.1,z)) i.2

def detailRate (r : Row k → ℕ) (t : ℝ) (x : Address k → ℝ) (i : Address k) :=
  detailDrift x i + detailIn d r t t x i - r i.1 * x i

variable (r : Row k → ℕ) (l : List Stop)

theorem detail_loss (t : ℝ) (i : Address k) :
    (r i.1 : ℝ) * detailRow d l t i = rowRank r l * detailRow d l t i := by
  by_cases h : i.1.val = l.length
  · rw [rowRank_eq _ _ _ h]
  · simp [detailRow,h]

theorem detail_entry (t : ℝ) (i : Address k) :
    detailIn d r t t (detailRow d l t) i =
      if i.1.val = l.length+1 then
        feed d (before i.1) (rowRank r l) t t (detailColumn d l t) i.2 else 0 := by
  unfold detailIn
  by_cases h0 : i.1.val = 0
  · simp [incoming,h0,feed_idle]
  simp only [incoming,h0,ite_false]
  by_cases h : i.1.val = l.length+1
  · have he : (before i.1).val = l.length := by simp [before,h]
    simp only [h,ite_true,rowRank_eq _ _ _ he,detailRow,he]
  · have he : (before i.1).val ≠ l.length := by simp only [before]; omega
    simp only [h,ite_false,detailRow,he]
    exact feed_zero _ _ _ _ _ _

theorem detail_jump (e : Stop) (he : 0 < e.time) (hr : rowRank r l = e.rank)
    (i : Address k) :
    detailRate d r e.time (detailRow d l e.time) i =
      detailDrift (detailRow d l e.time) i + e.rank *
        (detailRow d (l ++ [e]) e.time i - detailRow d l e.time i) := by
  rw [detailRate,detail_loss,detail_entry,hr,mul_sub,← add_sub_assoc]
  apply congrArg (· - _)
  congr 1
  by_cases h : i.1.val = l.length+1
  · have he' : (before i.1).val = l.length := by simp [before,h]
    rw [ite_eq_left h,feed_eq d _ l he' e he]
    simp [detailRow,h]
  · simp [detailRow,h]

theorem detail_idle (t : ℝ) (hr : rowRank r l = 0) (i : Address k) :
    detailRate d r t (detailRow d l t) i = detailDrift (detailRow d l t) i := by
  rw [detailRate,detail_loss,detail_entry,hr]
  simp [feed_idle]

variable (p : Plan k) (i : Address k)

theorem detail_conditional (hk : 0 < k) {t : ℝ}
    (ht : cutoffTime p < t) (ht' : t ≤ 1) :
    detailRate d (p.row (cellIndex p t)) t (detailRow d l t) i / t =
      detailDrift (detailRow d l t) i / t +
        (intensityCap p:ℝ) * ∫ u, jump p (detailObservation d i) l (t,u) ∂unitBirth := by
  by_cases hr : 0 < stopRank p l t
  · have he : eligible p l t := ⟨ht,ht',hr⟩
    obtain ⟨htm,hra⟩ := offered_eq p he
    have heq := detail_jump d (p.row (cellIndex p t)) l (offered p l t)
      (by rw [htm]; exact (cutoffTime_pos p).trans ht) hra.symm i
    rw [htm,hra] at heq
    rw [heq,jump_rate p (detailObservation d i) hk l he,add_div,div_mul_eq_mul_div]
    rfl
  · have he : ¬eligible p l t := fun h => hr h.2.2
    rw [detail_idle _ _ _ _ (Nat.eq_zero_of_not_pos hr)]
    simp [jump,visit,he]


end
end Secretary.RankStop
