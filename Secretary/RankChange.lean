import Secretary.OwnerLoss

/-! Decompose the sampled high rank loss at a purchase into the
contraction step and the loss of high marginals. Among the current
nominees, only a set of size at most the sampled rank can incur the
contraction charge. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival Residual Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ)
variable (A S D : Items n)

def spanned (U : Items n) (x : Fin n) := M.rank (insert x U) = M.rank U
instance (U : Items n) (x : Fin n) : Decidable (spanned M U x) := by
  unfold spanned
  infer_instance

theorem spanned_count (U C : Items n) (hi : M.indep C = true)
    (hc : ∀ i ∈ C, spanned M U i) : C.card ≤ M.rank U := by
  obtain ⟨_,hb,_⟩ := nominee_basis M univ ∅ U (fun _ => 0) (empty_subset _) (subset_univ _) M.empty
  rw [← hb.card]
  by_contra! h
  obtain ⟨x,hx,hI⟩ := M.exchange hb.2.1 hi h
  obtain ⟨hx,hB⟩ := mem_sdiff.mp hx
  have hd := hc x hx
  unfold spanned at hd
  have ht := M.rank_lower _ _ hI (insert_subset_insert x hb.1)
  rw [card_insert_of_notMem hB,hb.card,hd] at ht
  omega

def blocked (T : Items n) :=
  (roster M f A T).filter (spanned M (A ∪ high A S D f V z))

theorem contraction_bound (T : Items n) (ha : A ⊆ T) (hi : M.indep A = true) :
    (blocked M f V z A S D T).card ≤ rank M A S D f V z := by
  let B := blocked M f V z A S D T
  let U := A ∪ high A S D f V z
  have hB : B ⊆ roster M f A T := filter_subset _ _
  obtain ⟨hs,hg,_⟩ := nominee_basis M univ A T (fun i => f (insert i A)) ha (subset_univ _) hi
  have hd : Disjoint A B := disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hs (hB h'))).2 h)
  have hi' : M.indep (A ∪ B) = true := M.hereditary (union_subset_union Subset.rfl hB) hg.2.1
  have h : (A ∪ B).card ≤ M.rank U := by
    apply spanned_count M _ _ hi'
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact congrArg M.rank (insert_eq_of_mem (mem_union_left _ h))
    · exact (mem_filter.mp h).2
  rw [card_union_of_disjoint hd] at h
  exact Nat.le_sub_of_add_le' h

theorem rank_change (hm : MonotoneObjective f) (hf : Submodular f)
    (x : Fin n) (hx : x ∉ A) (hi : M.indep (insert x A) = true) :
    rank M A S D f V z = rank M (insert x A) S D f V z +
      (if spanned M (A ∪ high A S D f V z) x then 1 else 0) +
      secondLoss M f V z A S D x := by
  have h1 := M.rank_mono (union_subset_union (subset_insert x A)
    (Subset.refl (high A S D f V z)))
  have h2 := M.rank_mono (union_subset_union (Subset.refl (insert x A))
    (second_subset f V z A S D x hm hf))
  have h3 := M.rank_lower _ _ hi (subset_union_left :
    insert x A ⊆ insert x A ∪ high (insert x A) S D f V z)
  have h4 := M.rank_insert_le (A ∪ high A S D f V z) x
  unfold rank secondLoss
  rw [card_insert_of_notMem hx] at h3 ⊢
  simp only [insert_union] at h1 h2 h3 ⊢
  split <;> rename_i h <;> unfold spanned at h <;> omega

end
end Secretary.Payments
