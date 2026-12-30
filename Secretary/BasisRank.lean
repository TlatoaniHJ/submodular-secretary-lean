import Secretary.LateBirth

/-! Moving from the visible tracked exteriors to their greedy basis W.
The discarded rank is nonnegative and can only fall as more owners
are contracted. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (d : Track n) (U S : Items n)

def extraRank (W : Items n) : ℝ :=
  (M.rank (middle d S ∪ W) : ℝ) - M.rank (middle d S)

def excess (W : Items n) := q M d U - extraRank M d U W

theorem excess_nonneg {W : Items n} (hw : W ⊆ d.Z ∩ U) : 0 ≤ excess M d U W := by
  unfold excess q whole extraRank
  exact sub_nonneg.mpr (sub_le_sub (by
    exact_mod_cast M.rank_mono (union_subset_union (Subset.rfl : middle d U ⊆ _) hw)) le_rfl)

theorem excess_bound {W : Items n} (hw : W ⊆ d.Z ∩ U) (hs : U ⊆ S) :
    visibleRank M d U S ≤ extraRank M d S W + excess M d U W := by
  have hb : middle d U ∪ W ⊆ middle d S ∪ W :=
    union_subset_union (union_subset_union (inter_subset_inter Subset.rfl hs) Subset.rfl) Subset.rfl
  have hh := M.rank_increment hb (d.Z ∩ U)
  rw [union_assoc,union_eq_right.mpr hw,union_assoc,union_eq_right.mpr hw] at hh
  have he : (M.rank (middle d S ∪ (d.Z ∩ U)) : ℝ) + M.rank (middle d U ∪ W) ≤
      M.rank (middle d U ∪ (d.Z ∩ U)) + (M.rank (middle d S ∪ W) : ℝ) := by
    exact_mod_cast hh
  unfold visibleRank excess q whole extraRank
  linarith only [he]

theorem counted_unspanned (D W : Items n) (x : Fin n) (hx : x ∈ counted M D W) :
    ¬ spanned M D x := by
  intro he
  have ht := scan_restrict M D W {x} (singleton_subset_iff.mpr (mem_filter.mp hx).1)
  have h := (mem_filter.mp (ht (mem_inter.mpr ⟨hx,mem_singleton_self x⟩))).2
  rw [filter_singleton,ite_eq_right (lt_irrefl _),union_empty] at h
  exact h he

theorem gains_bound {C W : Items n} (hw : W ⊆ d.Z ∩ U) (hc : C ⊆ W)
    (hr : C ⊆ roster M f d.A U) :
    extraRank M d S W ≤ gains M f d U S + ((W.card : ℝ) - C.card) := by
  let D := counted M (middle d S) W
  have hs : D ⊆ W := filter_subset _ _
  have ht (i : Fin n) (hi : i ∈ D ∩ C) : transfer M d S i = 1 := by
    have hh := (mem_inter.mp hi).1
    exact ite_eq_left ⟨(mem_inter.mp (hw (hs hh))).1,counted_unspanned M _ W i hh⟩
  have hh : ((D ∩ C).card : ℝ) ≤ gains M f d U S := by
    calc
      _ = ∑ i ∈ D ∩ C, transfer M d S i := by
        rw [sum_congr rfl ht]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (inter_subset_right.trans hr)
        intro i _ _
        unfold transfer
        split <;> norm_num
  have he : D.card + C.card ≤ (D ∩ C).card + W.card := by
    have h1 := card_le_card (sdiff_subset_sdiff hs (Subset.rfl : C ⊆ C))
    have h2 := card_sdiff_add_card_inter D C
    have h3 := card_sdiff_add_card_eq_card hc
    omega
  have hcast : (D.card : ℝ) + C.card ≤ ((D ∩ C).card : ℝ) + W.card := by exact_mod_cast he
  have hcount : extraRank M d S W = D.card := by
    symm
    apply eq_sub_of_add_eq
    exact_mod_cast scan_size M (middle d S) W
  rw [hcount]
  linarith only [hh,hcast]

end
end Secretary.Payments.Track
