import Secretary.Spanning
import Secretary.Payments

/-! Deterministic residual rank inequalities. X can be any fixed
exterior set. Marginal values are capped at the comparator value. -/
open Finset SubmodularSecretary
namespace Secretary
noncomputable section
variable {n : ℕ} (M : Constraint n) (A S X : Items n)

theorem Constraint.rank_insert_le (x : Fin n) : M.rank (insert x S) ≤ M.rank S + 1 := by
  by_cases hx : x ∈ S
  · rw [insert_eq_of_mem hx]; omega
  obtain ⟨_,d,_⟩ := Arrival.nominee_basis M S ∅ S (fun _ => 0) (empty_subset _) Subset.rfl M.empty
  rw [d.rank_add hx]
  split <;> omega

theorem Constraint.rank_lower (hi : M.indep A = true) (h : A ⊆ S) : A.card ≤ M.rank S := by
  obtain ⟨_,d,_⟩ := Arrival.nominee_basis M S ∅ S (fun _ => 0) (empty_subset _) Subset.rfl M.empty
  rw [← d.card]
  exact d.largest h hi

namespace Residual
open Arrival Payments
variable (f : Objective n) (V z : ℝ)

def high := (S \ A).filter fun i => i ∈ X ∧ z ≤ gain f V A i

def rank := M.rank (A ∪ high A S X f V z) - A.card

theorem nominees_bound (v : Fin n → ℝ) (ha : A ⊆ S) (hi : M.indep A = true) :
    (((nominees A S v).run M S).1 ∩ high A S X f V z).card ≤ rank M A S X f V z := by
  let Y := high A S X f V z
  have hy : A ∪ Y ⊆ S := union_subset ha (filter_subset _ _ |>.trans sdiff_subset)
  have ht := nominees_restrict M S A v (subset_union_left : A ⊆ A ∪ Y) hy Subset.rfl hi
  have hc := (nominee_basis M S A (A ∪ Y) v subset_union_left hy hi).2.2
  exact (card_le_card ((inter_subset_inter Subset.rfl subset_union_right).trans ht)).trans_eq hc

theorem birth (i : Fin n) :
    rank M A (insert i S) X f V z ≤ rank M A S X f V z + 1 := by
  have h : A ∪ high A (insert i S) X f V z ⊆ insert i (A ∪ high A S X f V z) := by
    intro j hj
    simp only [high,mem_filter,mem_sdiff,mem_union,mem_insert] at *
    tauto
  have ht := (M.rank_mono h).trans (M.rank_insert_le _ i)
  unfold rank
  omega

/-- At a high exterior purchase the count increases by one and
the residual rank drops by at least one. Other purchases can only
decrease the residual rank. -/
theorem purchase (hm : MonotoneObjective f) (hs : Submodular f) (i : Fin n)
    (hi : i ∉ A) (hI : M.indep (insert i A) = true) :
    (if i ∈ high A S X f V z then 1 else 0) + rank M (insert i A) S X f V z ≤
      rank M A S X f V z := by
  have h : high (insert i A) S X f V z ⊆ high A S X f V z := by
    intro j hj
    obtain ⟨hj',hx,hg⟩ := mem_filter.mp hj
    obtain ⟨hjs,hja⟩ := mem_sdiff.mp hj'
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjs,fun h => hja (mem_insert_of_mem h)⟩,
      hx,hg.trans (diminishing f V hm hs (subset_insert i A) j)⟩
  have hc := card_insert_of_notMem hi
  have hlo := M.rank_lower _ _ hI
    (subset_union_left : insert i A ⊆ insert i A ∪ high (insert i A) S X f V z)
  unfold rank
  split
  next hy =>
    have ht := M.rank_mono (union_subset
      (insert_subset (mem_union_right A hy) subset_union_left)
      (h.trans subset_union_right))
    omega
  · have hsub : insert i A ∪ high (insert i A) S X f V z ⊆ insert i (A ∪ high A S X f V z) := by
      rw [insert_union]
      exact insert_subset_insert _ (union_subset_union Subset.rfl h)
    have ht := (M.rank_mono hsub).trans (M.rank_insert_le _ i)
    omega

end Residual
end
end Secretary
