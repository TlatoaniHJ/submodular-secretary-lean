import Secretary.StopCoin

/-! Split the uniform list of unseen labels by its first element. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)



def orders (A : Items n) := A.toList.permutations.toFinset

theorem orders_card (A : Items n) : (orders A).card = A.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ A.nodup_toList),
    List.length_permutations,length_toList]

theorem mem_orders (A : Items n) (l : List (Fin n)) :
    l ∈ orders A ↔ l.Nodup ∧ l.toFinset = A := by
  rw [orders,List.mem_toFinset,List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.mpr A.nodup_toList,?_⟩
    ext
    rw [List.mem_toFinset,h.mem_iff,mem_toList]
  · rintro ⟨h,rfl⟩
    exact (List.perm_ext_iff_of_nodup h (nodup_toList _)).mpr (by simp)

theorem orders_split {A : Items n} (ha : A.Nonempty) (g : List (Fin n) → ℝ) :
    ∑ l ∈ orders A, g l = ∑ i ∈ A, ∑ u ∈ orders (A.erase i), g (i :: u) := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun z _ => z.1 :: z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,u⟩ h
    obtain ⟨hi,hu⟩ := mem_sigma.mp h
    obtain ⟨hn,he⟩ := (mem_orders _ _).mp hu
    rw [mem_orders,List.nodup_cons,List.toFinset_cons,he,insert_erase hi]
    exact ⟨⟨fun hh => notMem_erase i A (he ▸ List.mem_toFinset.mpr hh),hn⟩,rfl⟩
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  · intro l hl
    obtain ⟨hn,rfl⟩ := (mem_orders _ _).mp hl
    cases l with
    | nil => simp at ha
    | cons i u =>
      obtain ⟨hi,hu⟩ := List.nodup_cons.mp hn
      refine ⟨⟨i,u⟩,mem_sigma.mpr ⟨by simp,?_⟩,rfl⟩
      rw [mem_orders]
      simp [hu,hi]

theorem orders_perms (g : List (Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), g ((List.finRange n).map π) = ∑ l ∈ orders univ, g l := by
  let a := fun π : Equiv.Perm (Fin n) => (List.finRange n).map π
  have ha : Function.Injective a := fun _ _ h =>
    Equiv.ext fun i => List.map_inj_left.mp h i (List.mem_finRange i)
  have hs : univ.image a ⊆ orders univ := by
    intro l hl
    obtain ⟨π,_,rfl⟩ := mem_image.mp hl
    apply (mem_orders _ _).mpr
    refine ⟨(List.nodup_finRange n).map π.injective,?_⟩
    ext i
    rw [List.mem_toFinset]
    exact iff_of_true (List.mem_map.mpr ⟨π.symm i,List.mem_finRange _,π.apply_symm_apply _⟩)
      (mem_univ i)
  have he := eq_of_subset_of_card_le hs (by
    simp [card_image_of_injective _ ha,orders_card,Fintype.card_perm])
  rw [← he,sum_image ha.injOn]

end
end Secretary.RankStop
