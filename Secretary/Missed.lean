import Secretary.BasisRank

/-! The rank lost when unpurchased owners are sampled is counted
by a fixed-order scan after contracting the purchased owners and Q. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (d : Track n) (U S : Items n)

def held := d.P ∩ d.A
def free := d.P \ d.A
def anchored (W : Items n) := held d ∪ d.B ∪ W

def missed (W : Items n) :=
  (free d ∩ S) \ counted M (anchored d W) (free d ∩ S)

theorem missed_mono (W : Items n) (hu : U ⊆ S) : missed M d U W ⊆ missed M d S W := by
  intro i hi
  have h := inter_subset_inter (Subset.rfl : free d ⊆ _) hu
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨h hx,fun hc => hn
    (scan_restrict M (anchored d W) _ _ h (mem_inter.mpr ⟨hc,hx⟩))⟩

theorem anchored_rank (h : Valid M f V z O d) (W : Items n)
    (ha : Disjoint d.A W) (hi : M.indep (d.A ∪ W) = true) :
    M.rank (anchored d W) = (held d).card + d.B.card + W.card := by
  have hb : d.B ⊆ d.A := h.buyers.trans inter_subset_left
  have hc : held d ∪ d.B ⊆ d.A := union_subset inter_subset_right hb
  have hd : Disjoint (held d) d.B := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp (mem_inter.mp (h.buyers hy)).2).2.2.2 (h.owners (mem_inter.mp hx).1)
  rw [anchored,independent_rank M _ (M.hereditary (union_subset_union hc Subset.rfl) hi),
    card_union_of_disjoint (ha.mono_left hc),card_union_of_disjoint hd]

theorem missed_count (W : Items n) (ha : d.A ⊆ S)
    (hr : M.rank (anchored d W) = (held d).card + d.B.card + W.card) :
    extraRank M d S W + j M d S + ((missed M d S W).card : ℝ) =
      (d.B.card : ℝ) + W.card := by
  have hP : base d S = held d ∪ (free d ∩ S) := by
    ext i
    simp only [base,held,free,mem_inter,mem_union,mem_sdiff]
    have : i ∈ d.A → i ∈ S := fun hi => ha hi
    tauto
  have hd : Disjoint (held d) (free d ∩ S) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).1).2 (mem_inter.mp hx).2
  have he : anchored d W ∪ (free d ∩ S) = middle d S ∪ W := by
    rw [middle,hP,anchored]
    ac_rfl
  have hc := scan_size M (anchored d W) (free d ∩ S)
  rw [he,hr] at hc
  have hs : counted M (anchored d W) (free d ∩ S) ⊆ free d ∩ S := filter_subset _ _
  have ht : M.rank (middle d S ∪ W) + (missed M d S W).card =
      (base d S).card + d.B.card + W.card := by
    have hh := card_sdiff_add_card_eq_card hs
    have hp := congrArg Finset.card hP
    rw [card_union_of_disjoint hd] at hp
    unfold missed
    omega
  have hcast : (M.rank (middle d S ∪ W) : ℝ) + (missed M d S W).card =
      ((base d S).card : ℝ) + d.B.card + W.card := by exact_mod_cast ht
  unfold extraRank j
  linarith only [hcast]

end
end Secretary.Payments.Track
