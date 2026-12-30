import Secretary.Pathwise

/-! The part of a sampled rank drop caused by lower marginals, after
the buyer has already been contracted. A basis extending the current
purchases can lose only nonloops in the new contraction. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival Residual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ)
variable (A S D : Items n) (x : Fin n)

theorem rank_loss_bound (B U W L : Items n) (hi : M.indep B = true)
    (hu : B ⊆ U)
    (h : ∀ i ∈ U, i ∉ W → M.indep (insert i B) = true → i ∈ L) :
    M.rank U ≤ M.rank W + L.card := by
  let G := ((nominees B U (fun _ => 0)).run M univ).1
  obtain ⟨_,hb,_⟩ := nominee_basis M univ B U (fun _ => 0) hu (subset_univ _) hi
  have hsub : B ∪ G ⊆ ((B ∪ G) ∩ W) ∪ L := by
    intro i hi'
    by_cases hx : i ∈ W
    · exact mem_union_left _ (mem_inter.mpr ⟨hi',hx⟩)
    · exact mem_union_right _ (h i (hb.1 hi') hx
        (M.hereditary (insert_subset hi' subset_union_left) hb.2.1))
  rw [← hb.card]
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_right (M.rank_lower _ _ (M.hereditary inter_subset_left hb.2.1)
    inter_subset_right) _

def secondLoss :=
  M.rank (insert x A ∪ high A S D f V z) -
    M.rank (insert x A ∪ high (insert x A) S D f V z)

theorem second_subset (hm : MonotoneObjective f) (hf : Submodular f) :
    high (insert x A) S D f V z ⊆ high A S D f V z := by
  intro i hi
  obtain ⟨hi,hd,hg⟩ := mem_filter.mp hi
  obtain ⟨hs,ha⟩ := mem_sdiff.mp hi
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,fun h => ha (mem_insert_of_mem h)⟩,hd,
    hg.trans (diminishing f V hm hf (subset_insert _ _) i)⟩

theorem owner_loss (O : List (Fin n)) (hi : M.indep (insert x A) = true) :
    secondLoss M f V z A S (ownerSet f V z O ∅) x ≤ (lost M f V z O A x ∩ S).card := by
  apply Nat.sub_le_iff_le_add'.mpr
  apply rank_loss_bound M (insert x A) _ _ _ hi subset_union_left
  intro i hu hw hi'
  have hn : i ∉ insert x A := fun h => hw (mem_union_left _ h)
  obtain ⟨hs,hp,hg⟩ := mem_filter.mp ((mem_union.mp hu).resolve_left hn)
  have hs' := (mem_sdiff.mp hs).1
  have hlow : i ∉ active f V z O (insert x A) := by
    intro h
    exact hw (mem_union_right _ (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hs',hn⟩,hp,(mem_filter.mp h).2⟩))
  exact mem_inter.mpr ⟨mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,hg⟩,hlow⟩,hn,hi'⟩,hs'⟩

end
end Secretary.Payments
