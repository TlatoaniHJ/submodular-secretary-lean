import Secretary.StopAcceptance

/-! The acceptance probability is determined by the allowed oracle
answers and respects the budget on every input. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)

variable {g : Objective n}

theorem supply_local (h : Knows f g (insert x S) r) (z : Trial n) :
    supply p f S r x z = supply p g S r x z := by
  unfold supply roomAt
  split
  next he =>
    apply weightAt_local h
    intro e hv
    rw [absent_visible _ _ e.hi,← he]
    exact (erase_subset_erase x (Calendar.visible_mono _
      (pathAt_times p _ _ _ hv).2)).trans (subset_insert _ _)
  rfl

theorem demand_local (h : Knows f g (insert x S) r) (z : Trial n) :
    demand p f S r x z = demand p g S r x z := by
  let A := visible z.2.2 z.1
  by_cases hs : A.erase x = S
  · have ha : A ⊆ insert x S := by
      rw [← hs]
      intro i hi
      by_cases he : i = x
      · simp [he]
      exact mem_insert_of_mem (mem_erase.mpr ⟨he,hi⟩)
    have hw := weightAt_local h (visible z.2.2) (pathAt p z.1 z.2.1)
      (fun e he => (Calendar.visible_mono _ (pathAt_times p _ _ e he).2).trans ha) []
    have hL := h.live_eq (List.suffix_refl r) ha
    have hp : proposedAt p f S r x (pathAt p z.1 z.2.1) z.1 z.2.2 ↔
        proposedAt p g S r x (pathAt p z.1 z.2.1) z.1 z.2.2 := by
      unfold proposedAt
      dsimp [A] at hL
      rw [hL]
    unfold demand buyAt
    rw [hw]
    split <;> split <;> first | rfl | tauto
  · simp [demand,buyAt,proposedAt,show (visible z.2.2 z.1).erase x ≠ S from hs]

theorem acceptProb_local (h : Knows f g (insert x S) r) :
    acceptProb p f S r x = acceptProb p g S r x := by
  rw [acceptProb,acceptProb,arrivals,arrivals,purchases,purchases,
    funext (demand_local p f S r x h),funext (supply_local p f S r x h)]

theorem demand_cap (hr : k ≤ r.length) (z : Trial n) : demand p f S r x z = 0 := by
  unfold demand buyAt
  split
  next h =>
    have hl := stopRank_active p _ _ h.1.2.2
    have hz : weightAt f (visible z.2.2) (pathAt p z.1 z.2.1) [] r = 0 := by
      by_contra he
      have hh := (weightAt_support _ _ he).2
      simp only [List.length_nil,zero_add] at hh
      exact (hl.trans_le hr).not_ge hh
    rw [hz,zero_div]
  rfl

theorem acceptProb_cap (hr : k ≤ r.length) : acceptProb p f S r x = 0 := by
  simp [acceptProb,purchases,demand_cap p f S r x hr]

end
end Secretary.RankStop
