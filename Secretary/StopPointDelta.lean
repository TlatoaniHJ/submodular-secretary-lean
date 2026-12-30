import Secretary.StopEventBill

/-! A change at one clock point, resolved into the state before
the purchase and the label occupying its slot. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


variable (b : Fin n → ℝ) (V : Potential n)

open scoped Classical in
theorem eventBill_sum (l : List Stop) (e : ℝ × ℝ) :
    weightAt f (visible b) l [] r *
      (predict f (visible b) (if eligible p l e.1 ∧ e.2 ≤ keepProb p l e.1
          then [offered p l e.1] else []) (V (visible b e.1)) r - V (visible b e.1) r) =
      ∑ i : Fin n, ∑ A : Items n, eventBill p f A r i b l e * onPurchase A r i V := by
  by_cases he : eligible p l e.1 ∧ e.2 ≤ keepProb p l e.1
  · let G := live f r.toFinset (visible b e.1) (stopRank p l e.1)
    obtain ⟨ht,hr⟩ := offered_eq p he.1
    simp only [he,and_self,ite_true]
    rw [predict_step]
    simp only [options,ht,hr,add_sub_cancel_left,predict]
    rw [Finset.sum_div,mul_sum,← sum_subset (subset_univ G) (f := fun i =>
        ∑ A : Items n, eventBill p f A r i b l e * onPurchase A r i V) ?_]
    · apply sum_congr rfl
      intro i hi
      rw [sum_eq_single ((visible b e.1).erase i)]
      · have hm := (live_mem _ _ _ _ _ hi).1
        have hp : proposedAt p f ((visible b e.1).erase i) r i l e.1 b := ⟨rfl,hi⟩
        simp only [eventBill,he.1,he.2,hp,and_self,ite_true,onPurchase,insert_erase hm]
        ring
      · intro A _ ha
        simp [eventBill,proposedAt,Ne.symm ha]
      · simp
    · intro i _ hi
      have hx : i ∉ live f r.toFinset (visible b e.1) (stopRank p l e.1) := hi
      simp [eventBill,proposedAt,hx]
  · simp [eventBill,he,predict]

open scoped Classical in
theorem pointDelta_eq (w : Events ℝ) (e : ℝ × ℝ) :
    pointDelta p b (projection f b V) w e =
      ∑ i : Fin n, ∑ A : Items n, ∑ u ∈ sequences n k,
        pointBill p f A u i b w e * onPurchase A u i V := by
  let l := picks p w
  let d := if eligible p l e.1 ∧ e.2 ≤ keepProb p l e.1 then [offered p l e.1] else []
  have he : visit p (picks p w) e = l ++ d := by
    unfold visit d
    dsimp only [l]
    split <;> simp
  have hl : 0 + l.length ≤ k := by rw [zero_add]; exact picks_len p w
  unfold pointDelta projection
  rw [he,predict_append,predict_weights _ _ _ _ _ hl,predict_weights _ _ _ _ _ hl,
    ← sum_sub_distrib]
  simp only [← mul_sub,d,l,eventBill_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_comm

end
end Secretary.RankStop
