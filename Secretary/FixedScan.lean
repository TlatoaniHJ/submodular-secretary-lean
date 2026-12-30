import Secretary.Erasure

/-! A fixed-order rank scan. If the scan is restricted to a smaller
set, every formerly counted element that remains is still counted. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (B X Y : Items n)

def counted := X.filter fun i => ¬ spanned M (B ∪ X.filter (· < i)) i

theorem scan_size : (counted M B X).card + M.rank B = M.rank (B ∪ X) := by
  induction X using Finset.induction_on_max with
  | empty => simp [counted]
  | insert a X ha ih =>
    have he : a ∉ X := fun h => (lt_irrefl _) (ha a h)
    have horig (i : Fin n) (hi : i ∈ X) :
        (insert a X).filter (· < i) = X.filter (· < i) := by
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha i hi).le)]
    have hnew : (insert a X).filter (· < a) = X := by
      rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem ha]
    have hh : counted M B (insert a X) =
        if spanned M (B ∪ X) a then counted M B X else insert a (counted M B X) := by
      ext i
      by_cases hi : i = a
      · subst i
        split <;> rename_i h <;> simp [counted,hnew,h,he]
      by_cases hx : i ∈ X
      · split <;> simp [counted,hi,hx,horig i hx]
      · split <;> simp [counted,hi,hx]
    rw [hh,union_insert]
    split
    next hs => rw [show M.rank (insert a (B ∪ X)) = M.rank (B ∪ X) from hs,ih]
    next hs =>
      have hle := M.rank_insert_le (B ∪ X) a
      have hge := M.rank_mono (subset_insert a (B ∪ X))
      rw [card_insert_of_notMem (show a ∉ counted M B X from fun h => he (mem_filter.mp h).1)]
      unfold spanned at hs
      omega

theorem scan_restrict (hs : Y ⊆ X) : counted M B X ∩ Y ⊆ counted M B Y := by
  intro i hi
  obtain ⟨h,hy⟩ := mem_inter.mp hi
  refine mem_filter.mpr ⟨hy,?_⟩
  intro he
  have hsub : B ∪ Y.filter (· < i) ⊆ B ∪ X.filter (· < i) :=
    union_subset_union Subset.rfl (filter_subset_filter _ hs)
  have hl := M.rank_increment hsub {i}
  simp only [union_singleton] at hl
  have hh := M.rank_mono (subset_insert i (B ∪ X.filter (· < i)))
  apply (mem_filter.mp h).2
  unfold spanned at he ⊢
  omega

variable (d : Track n) (U S : Items n)

def picked := counted M (middle d S) (d.Z ∩ S)
def visibleRank : ℝ :=
  (M.rank (middle d S ∪ (d.Z ∩ U)) : ℝ) - M.rank (middle d S)

theorem picked_size : ((picked M d S).card : ℝ) = q M d S := by
  apply eq_sub_of_add_eq
  exact_mod_cast scan_size M (middle d S) (d.Z ∩ S)

theorem early_bound (hu : U ⊆ S) :
    ((picked M d S ∩ U).card : ℝ) ≤ visibleRank M d U S := by
  have hs : picked M d S ∩ U ⊆ counted M (middle d S) (d.Z ∩ U) := by
    apply Subset.trans _ (scan_restrict M _ (d.Z ∩ S) _ (inter_subset_inter Subset.rfl hu))
    intro i hi
    obtain ⟨hp,hu⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hp,mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hp).1).1,hu⟩⟩
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (Nat.add_le_add_right (card_le_card hs) _).trans_eq
    (scan_size M (middle d S) (d.Z ∩ U))

end
end Secretary.Payments.Track
