import Secretary.Shares

/-! A size-k optimum on the analysis ground set, including k dummy
labels. No query or arrival of a dummy is required by this construction. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Profiles
noncomputable section
variable {n : ℕ} (k : ℕ) (f : Objective n)

def realPart (S : Items (n+k)) : Items n := univ.filter fun i => Fin.castAdd k i ∈ S

def pad (S : Items (n+k)) := f (realPart k S)

theorem pad_submodular (h : Submodular f) : Submodular (pad k f) := by
  intro A B
  have hu : realPart k (A ∪ B) = realPart k A ∪ realPart k B := by
    ext; simp [realPart]
  have hi : realPart k (A ∩ B) = realPart k A ∩ realPart k B := by
    ext; simp [realPart]
  simp only [pad,hu,hi]
  exact h _ _

theorem cast_injective : Function.Injective (Fin.castAdd k : Fin n → Fin (n+k)) := by
  intro x y h
  exact Fin.ext (congrArg (@Fin.val (n+k)) h)

theorem padded_optimum :
    ∃ O : Items (n+k), O.card = k ∧ IsOptimum k (pad k f) O ∧ pad k f O = optimum k f := by
  let s : Finset (Items n) := univ.powerset.filter fun S => S.card ≤ k
  have hs : s.Nonempty := ⟨∅,by simp [s]⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image s f hs
  have hc : A.card ≤ k := (mem_filter.mp hA).2
  have he : f A = optimum k f := le_antisymm (le_optimum _ _ _ hc) (by
    unfold optimum
    apply sup'_le
    exact hm)
  let X := A.image (Fin.castAdd k)
  let D := (univ : Items k).image (Fin.natAdd n)
  have hd : Function.Injective (Fin.natAdd n : Fin k → Fin (n+k)) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  have hd' : k ≤ (X ∪ D).card := by
    have hd'' : D.card = k := by simp [D,card_image_of_injective _ hd]
    exact hd''.ge.trans (card_le_card subset_union_right)
  have hx : X.card ≤ k := card_image_le.trans hc
  obtain ⟨O,hxo,hos,hko⟩ := exists_subsuperset_card_eq subset_union_left hx hd'
  have hp : realPart k O = A := by
    ext i
    simp only [realPart,mem_filter,mem_univ,true_and]
    constructor
    · intro hi
      rcases mem_union.mp (hos hi) with h|h
      · obtain ⟨j,hj,heq⟩ := mem_image.mp h
        exact (cast_injective k heq) ▸ hj
      · obtain ⟨j,_,heq⟩ := mem_image.mp h
        have hv : n + j.val = i.val := congrArg Fin.val heq
        omega
    · exact fun h => hxo (mem_image_of_mem _ h)
  have he' : pad k f O = optimum k f := by rw [pad,hp,he]
  refine ⟨O,hko,⟨hko.le,?_⟩,he'⟩
  intro T hT
  have ht : (realPart k T).image (Fin.castAdd k) ⊆ T := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  have hr := card_le_card ht
  rw [card_image_of_injective _ (cast_injective k)] at hr
  rw [he']
  exact le_optimum k f _ (hr.trans hT)

theorem core (hk : 1 ≤ k) (hf : Nonnegative f) (hs : Submodular f) :
    ∃ (O : Items (n+k)) (q : Fin (n+k) → ℝ), O.card = k ∧ IsOptimum k (pad k f) O ∧
      Shares (pad k f) O q ∧ Payments.Mass (height O q) (optimum k f) := by
  obtain ⟨O,hc,ho,he⟩ := padded_optimum k f
  obtain ⟨q,hq⟩ := shares_exist (f := pad k f) (fun _ => hf _) (pad_submodular k f hs)
    (show O.Nonempty from card_pos.mp (by omega))
  exact ⟨O,q,hc,ho,hq,he ▸ hq.mass ho⟩

end
end Secretary.Profiles
