import Secretary.Track
import Secretary.Contract

/-! Comparing the loss of the tracked union to the actual sampled
loss. Contracting the post-purchase set discards precisely the
irrelevant loops and can only reduce the loss of rank. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (d : Track n) (S : Items n) (x : Fin n)

def base := d.P ∩ S
def middle := base d S ∪ d.B
def whole := middle d S ∪ (d.Z ∩ S)

theorem tracked (h : Valid M f V z O d) (i : Fin n)
    (ha : i ∉ d.A) (hi : M.indep (insert i d.A) = true) :
    i ∈ whole d S ↔
      i ∈ high d.A S (ownerSet f V z O ∅ ∪ exterior f V z M O) f V z := by
  have hb : i ∉ d.B := fun he => ha (mem_inter.mp (h.buyers he)).1
  obtain ⟨hp,hz⟩ := h.live i ha hi
  simp only [whole,middle,base,high,mem_union,mem_inter,mem_filter,mem_sdiff,hp,hz,
    active,hb,ha]
  tauto

theorem nested (h : Valid M f V z O d) (hx : x ∉ d.A)
    (hi : M.indep (insert x d.A) = true) (hs : x ∈ S) :
    whole (move M f V z O d x) S ⊆ whole d S := by
  apply union_subset
  · apply union_subset
    · exact ((inter_subset_inter sdiff_subset Subset.rfl).trans subset_union_left).trans
        subset_union_left
    · have hb : d.B ⊆ whole d S := subset_union_right.trans subset_union_left
      simp only [move]
      split
      next he =>
        exact insert_subset (mem_union_right _ (mem_inter.mpr ⟨(h.live x hx hi).2.mpr he,hs⟩)) hb
      exact hb
  · exact (inter_subset_inter ((filter_subset _ _).trans (erase_subset _ _))
      Subset.rfl).trans subset_union_right

theorem loss_bound (hm : MonotoneObjective f) (hf : Submodular f)
    (h : Valid M f V z O d) (hx : x ∉ d.A)
    (hi : M.indep (insert x d.A) = true) (hs : x ∈ S) :
    secondLoss M f V z d.A S (ownerSet f V z O ∅ ∪ exterior f V z M O) x +
      M.rank (whole (move M f V z O d x) S) ≤ M.rank (whole d S) := by
  let D := ownerSet f V z O ∅ ∪ exterior f V z M O
  let A := insert x d.A
  let e := move M f V z O d x
  have h1 : M.rank (A ∪ high d.A S D f V z) = M.rank (A ∪ whole d S) := by
    apply M.loop_rank _ _ _ hi
    intro i hn hI
    exact (tracked M f V z O d S h i (fun ha => hn (mem_insert_of_mem ha))
      (M.hereditary (insert_subset_insert _ (subset_insert _ _)) hI)).symm
  have h2 : M.rank (A ∪ high A S D f V z) = M.rank (A ∪ whole e S) := by
    apply M.loop_rank _ _ _ hi
    intro i hn hI
    exact (tracked M f V z O e S (valid_move M f V z O d x hm hf h hi) i hn hI).symm
  have hn := nested M f V z O d S x h hx hi hs
  have hr := M.rank_increment hn A
  rw [union_comm _ A,union_comm _ A] at hr
  change (M.rank (A ∪ high d.A S D f V z) - M.rank (A ∪ high A S D f V z)) +
    M.rank (whole e S) ≤ M.rank (whole d S)
  rw [h1,h2]
  have hh := M.rank_mono hn
  unfold e
  omega

end
end Secretary.Payments.Track
