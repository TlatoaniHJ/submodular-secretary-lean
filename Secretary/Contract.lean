import Secretary.OwnerLoss

/-! Marginal rank decreases under contraction. The second lemma
allows replacement of a set by any other set with the same nonloops
in a given contraction. -/
open Finset SubmodularSecretary
namespace Secretary
variable {n : ℕ} (M : Constraint n)

theorem Constraint.rank_increment {S T : Items n} (h : S ⊆ T) (X : Items n) :
    M.rank (T ∪ X) + M.rank S ≤ M.rank (S ∪ X) + M.rank T := by
  induction X using Finset.induction_on with
  | empty => simp [add_comm]
  | @insert i X hi ih =>
    rw [union_insert,union_insert]
    have hu := M.rank_mono (subset_insert i (S ∪ X))
    by_cases ht : i ∈ T ∪ X
    · rw [insert_eq_of_mem ht]; omega
    have hs : S ∪ X ⊆ T ∪ X := union_subset_union h Subset.rfl
    obtain ⟨_,hb,_⟩ := Arrival.nominee_basis M univ ∅ (S ∪ X) (fun _ => 0)
      (empty_subset _) (subset_univ _) M.empty
    rw [hb.rank_add (fun he => ht (hs he))]
    have hle := M.rank_insert_le (T ∪ X) i
    split
    · omega
    next hno =>
      rw [hb.closed_above hs ht hno]
      omega

theorem Constraint.loop_rank (A S T : Items n) (ha : M.indep A = true)
    (h : ∀ i, i ∉ A → M.indep (insert i A) = true → (i ∈ S ↔ i ∈ T)) :
    M.rank (A ∪ S) = M.rank (A ∪ T) := by
  have bound (U W : Items n) (hw : ∀ i, i ∉ A → M.indep (insert i A) = true →
      i ∈ U → i ∈ W) : M.rank (A ∪ U) ≤ M.rank (A ∪ W) := by
    have hl := Payments.rank_loss_bound M A (A ∪ U) (A ∪ W) ∅ ha subset_union_left
    simpa using hl (by
      intro i hu hn hi
      have he : i ∉ A := fun hx => hn (mem_union_left _ hx)
      exact (hn (mem_union_right _ (hw i he hi ((mem_union.mp hu).resolve_left he)))).elim)
  exact le_antisymm (bound S T fun i hn hi => (h i hn hi).mp)
    (bound T S fun i hn hi => (h i hn hi).mpr)

end Secretary
