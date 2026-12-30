import Secretary.StopTree

/-! Exact query count after each step and preservation of the
extension table in the compiled policy. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


def machine (g : Objective n) (z : Fin n → ℝ) :
    ExecutionState (treePolicy p n).compile :=
  ⟨((⟨z,r,g⟩ : Register n),(r.length+1) * S.card + 1),S,r.toFinset⟩

variable (z : Fin n → ℝ) {g : Objective n}

theorem cache_next (h : Knows f g S r) :
    Knows f (nextCache p f S r x g z) (insert x S) (extend p f S r x z) := by
  have hc := knows_column f S r x h
  unfold nextCache extend
  dsimp only
  split
  · exact knows_row f _ _ _ (mem_insert_self _ _) hc
  · exact hc

theorem length_next (hr : r.length ≤ k) : (extend p f S r x z).length ≤ k := by
  unfold extend
  split
  next h => exact h.1
  exact hr

theorem subset_next (hr : r.toFinset ⊆ S) : (extend p f S r x z).toFinset ⊆ insert x S := by
  unfold extend
  split
  · rw [List.toFinset_cons]; exact insert_subset_insert _ hr
  · exact hr.trans (subset_insert _ _)

theorem count_next (hx : x ∉ S) :
    (r.length+1) * S.card + 1 + callsNow p f S r x z =
      ((extend p f S r x z).length+1) * (insert x S).card + 1 := by
  unfold callsNow extend
  rw [card_insert_of_notMem hx]
  split <;> simp <;> ring

theorem machine_step (hx : x ∉ S) (hr : r.toFinset ⊆ S) (h : Knows f g S r) :
    SubmodularSecretary.advance (treePolicy p n).compile k f (machine p S r g z) x =
      machine p (insert x S) (extend p f S r x z) (nextCache p f S r x g z) z := by
  unfold SubmodularSecretary.advance
  have he := action_eval p f S r x z hr h
  unfold observe at he
  simp only [machine,QueryPolicy.compile,treePolicy,erase_insert hx,he,count_next p f S r x z hx]
  by_cases ht : takeNow p f S r x z
  · have hc : r.toFinset.card < k := r.toFinset_card_le.trans_lt ht.1
    simp [ht,hc,extend]
  · simp [ht,extend]

end
end Secretary.RankStop
