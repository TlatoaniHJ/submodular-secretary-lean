import Secretary.Balance

/-! The owners at one threshold are the elements whose capped credits
along the ordered comparator reach that threshold. Only high nonloops
outside this set are exteriors. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
noncomputable section
variable {n : ℕ} (f : Objective n) (V z : ℝ)

def ownerSet : List (Fin n) → Items n → Items n
  | [], _ => ∅
  | x::xs, A =>
    let P := ownerSet xs (insert x A)
    if z ≤ gain f V A x then insert x P else P

theorem owner_subset (O : List (Fin n)) (A : Items n) :
    ownerSet f V z O A ⊆ O.toFinset := by
  induction O generalizing A with
  | nil => simp [ownerSet]
  | cons x xs ih =>
    simp only [ownerSet,List.toFinset_cons]
    split
    · exact insert_subset_insert x (ih _)
    · exact (ih _).trans (subset_insert _ _)

theorem owner_count (O : List (Fin n)) (A : Items n) (hd : O.Nodup) (hz : 0 < z) :
    owners f V O A z = ((ownerSet f V z O A).card : ℝ) := by
  induction O generalizing A with
  | nil => simp [ownerSet,owners]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hd
    have h : x ∉ ownerSet f V z xs (insert x A) :=
      fun h => hx (List.mem_toFinset.mp (owner_subset f V z xs _ h))
    by_cases hg : z ≤ gain f V A x
    · simp [ownerSet,owners,layer,Set.indicator,hz,hg,ih _ hd,h,add_comm]
    · simp [ownerSet,owners,layer,Set.indicator,hz,hg,ih _ hd]

def exterior (M : Constraint n) (O : List (Fin n)) :=
  univ.filter fun i => M.indep {i} = true ∧ z ≤ gain f V ∅ i ∧ i ∉ ownerSet f V z O ∅

theorem high_nonloop (M : Constraint n) (O : List (Fin n)) (hm : MonotoneObjective f)
    (hf : Submodular f) (A : Items n) (i : Fin n) (hi : M.indep (insert i A) = true)
    (hg : z ≤ gain f V A i) :
    i ∈ ownerSet f V z O ∅ ∪ exterior f V z M O := by
  by_cases hx : i ∈ ownerSet f V z O ∅
  · exact mem_union_left _ hx
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      M.hereditary (singleton_subset_iff.mpr (mem_insert_self ..)) hi,
      hg.trans (diminishing f V hm hf (empty_subset _) i),hx⟩)

end
end Secretary.Payments
