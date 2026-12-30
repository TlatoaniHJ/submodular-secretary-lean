import Model

/-! Public colors as a unit-capacity matroid, and weighted directed
cuts as nonnegative submodular objectives. -/
open Finset SubmodularSecretary
namespace Secretary.Partition
noncomputable section
variable {n : ℕ} (c : Parts n)

theorem exchange {S T : Items n} (hs : Feasible c S) (ht : Feasible c T)
    (hlt : S.card < T.card) : ∃ x ∈ T \ S, Feasible c (insert x S) := by
  have h : ¬ T.image c ⊆ S.image c := by
    intro h
    have hle := card_le_card h
    rw [card_image_of_injOn ht,card_image_of_injOn hs] at hle
    exact hlt.not_ge hle
  obtain ⟨i,hi,hn⟩ := not_subset.mp h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have he : x ∉ S := fun e => hn (mem_image_of_mem _ e)
  refine ⟨x,mem_sdiff.mpr ⟨hx,he⟩,?_⟩
  rw [Feasible,coe_insert,Set.injOn_insert (show x ∉ (S : Set (Fin n)) from he)]
  exact ⟨hs, fun ⟨a,ha,heq⟩ => hn (mem_image.mpr ⟨a,ha,heq⟩)⟩

open scoped Classical in
def matroid : Constraint n where
  indep S := decide (Feasible c S)
  empty := by simp [Feasible]
  hereditary := by
    intro S T h ht
    have hh : Feasible c T := of_decide_eq_true ht
    exact decide_eq_true (show Feasible c S from Set.InjOn.mono h hh)
  exchange := by
    intro S T hs ht h
    simp only [decide_eq_true_eq] at hs ht ⊢
    exact exchange c hs ht h

@[simp] theorem indep_iff (S : Items n) : (matroid c).indep S = true ↔ Feasible c S := by
  simp [matroid]

theorem loopless (i : Fin n) : (matroid c).indep {i} = true := by
  simp [Feasible]

theorem best_exists (f : Objective n) : ∃ O, Best c f O := by
  classical
  have h : (univ.filter (Feasible c)).Nonempty := ⟨∅,by simp [Feasible]⟩
  obtain ⟨O,ho,hmax⟩ := exists_max_image _ f h
  exact ⟨O,(mem_filter.mp ho).2, fun S hS => hmax S (mem_filter.mpr ⟨mem_univ _,hS⟩)⟩

theorem cut_properties {f : Objective n} (h : CutSum f) :
    Normalized f ∧ Nonnegative f ∧ Submodular f := by
  obtain ⟨a,b,ha,hb,hf⟩ := h
  refine ⟨by simp [Normalized,hf], ?_, ?_⟩
  · intro S
    rw [hf]
    exact sum_nonneg fun i _ => add_nonneg (ha i) (sum_nonneg fun j _ => hb i j)
  intro A B
  let r := fun (i : Fin n) (S : Items n) => a i + ∑ j ∈ univ \ S, b i j
  have expand (S : Items n) : f S = ∑ i, if i ∈ S then r i S else 0 := by
    rw [hf,← sum_filter]
    simp [r]
  simp only [expand,← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  have hr : Antitone (r i) := by
    intro U V hUV
    apply add_le_add_right
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hb i j)
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h => (mem_sdiff.mp hx).2 (hUV h)⟩
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA,hB]
  · unfold r
    rw [sdiff_union_distrib,sdiff_inter_distrib_right]
    have hz : (∑ x ∈ (univ \ A) ∪ (univ \ B), b i x) +
        (∑ x ∈ (univ \ A) ∩ (univ \ B), b i x) =
        (∑ x ∈ univ \ A, b i x) + ∑ x ∈ univ \ B, b i x := sum_union_inter
    linarith
  · exact hr subset_union_left
  · exact hr subset_union_right

end
end Secretary.Partition
