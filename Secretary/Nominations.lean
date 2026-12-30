import Secretary.Tally

/-! A single uniform mark buys any given high exterior nominee with
probability 1/n. The number of those nominees is at most the residual
rank in the very same realized state. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Arrival Payments Coupling Calendar Residual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

def purchases : Tally n where
  labels _ L := highBuys X f V z L
  congr _ _ _ h := high_eq f X V z h

def candidates : Tally n where
  labels S L := roster M f (bought L) S ∩ high (bought L) S X f V z
  congr _ _ _ h := by simp only [bought,h]

theorem candidate_bound (S : Items n) (L : Log n)
    (ha : bought L ⊆ S) (hi : M.indep (bought L) = true) :
    ((candidates M f X V z).labels S L).card ≤ rank M (bought L) S X f V z := by
  let A := bought L
  let Y := high A S X f V z
  let v := fun i => f (insert i A)
  have hy : A ∪ Y ⊆ S := union_subset ha ((filter_subset _ _).trans sdiff_subset)
  have ht := nominees_restrict M univ A v (subset_union_left : A ⊆ A ∪ Y)
    hy (subset_univ _) hi
  have hc := (nominee_basis M univ A (A ∪ Y) v subset_union_left
    (subset_univ _) hi).2.2
  exact (card_le_card ((inter_subset_inter Subset.rfl subset_union_right).trans ht)).trans_eq hc

theorem high_increment (S : Items n) (L : Log n) (t : ℝ) (i : Fin n)
    (hi : i ∈ S \ bought L) :
    (highBuys X f V z (L ++ [(t,i)])).card =
      (highBuys X f V z L).card + if i ∈ high (bought L) S X f V z then 1 else 0 := by
  classical
  apply le_antisymm (last_high f S X V z L t i hi)
  have hs : highBuys X f V z L ⊆ highBuys X f V z (L ++ [(t,i)]) := by
    intro j hj
    obtain ⟨hx,w,a,ys,he,hz⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hx,w,a,ys ++ [(t,i)],by rw [he,List.append_assoc,List.cons_append],hz⟩
  split
  next h =>
    have hn : i ∉ highBuys X f V z L := by
      intro h'
      obtain ⟨_,w,a,ys,he,_⟩ := mem_filter.mp h'
      exact (mem_sdiff.mp hi).2 (by simp [he,bought])
    obtain ⟨_,hx,hz⟩ := mem_filter.mp h
    have h' : i ∈ highBuys X f V z (L ++ [(t,i)]) := mem_filter.mpr ⟨hx,L,t,[],rfl,hz⟩
    rw [← card_insert_of_notMem hn]
    exact card_le_card (insert_subset h' hs)
  · simpa using card_le_card hs

variable (l : List ℝ) (t : ℝ) (b : Fin n → ℝ) (u : Marks n l)
variable (ho : l.Pairwise (· ≤ ·)) (hl : ∀ a ∈ l, a ≤ t)

include ho hl in
theorem state :
    let L := run M f (visible b) l ∅ u
    bought L ⊆ visible b t ∧ M.indep (bought L) = true := by
  exact ⟨seen M f (visible b) l ∅ ho (visible_mono _) (fun _ _ => empty_subset _) M.empty u t hl,
    by simpa only [empty_union] using (feasible M f (visible b) l ∅ ho (visible_mono _)
      (fun _ _ => empty_subset _) M.empty u)⟩

include ho hl in
theorem value_increment (i : Fin n) :
    let L := run M f (visible b) l ∅ u
    (purchases f X V z).value M f t (l ++ [t]) b (appendMark n t l (u,i)) =
      (purchases f X V z).value M f t l b u +
      if i ∈ (candidates M f X V z).labels (visible b t) L then 1 else 0 := by
  let L := run M f (visible b) l ∅ u
  obtain ⟨ha,hi⟩ := state M f l t b u ho hl
  simp only [Tally.value,purchases,candidates,run_append,empty_union]
  by_cases h : i ∈ roster M f (bought L) (visible b t)
  · have hj := (chosen M f _ _ ha hi (show ring (roster M f (bought L) (visible b t)) i =
      some i by simp [ring,h])).1
    dsimp only [L] at h
    simp only [ring,h,ite_true,mem_inter,true_and]
    exact_mod_cast high_increment f X V z (visible b t) L t i hj
  · dsimp only [L] at h; simp [ring,h]

end
end Secretary.Master
