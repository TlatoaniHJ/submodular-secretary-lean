import Secretary.Coupling

/-! A birth which raises the residual rank in a deleted history
can be charged to a high purchase or a coloop of the full history. -/
open Finset SubmodularSecretary
namespace Secretary.Residual
open Arrival Payments Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (A S X : Items n) (f : Objective n) (V z : ℝ)

/-- Rank drops on erasure precisely at the indispensable elements
of the restriction in the contraction by A. -/
def forced := S.filter fun i => rank M A (S.erase i) X f V z < rank M A S X f V z

theorem forced_bound (hi : M.indep A = true) :
    (forced M A S X f V z).card ≤ rank M A S X f V z := by
  let Y := high A S X f V z
  let G := ((nominees A (A ∪ Y) (fun _ => 0)).run M univ).1
  obtain ⟨hg,hb,hc⟩ := nominee_basis M univ A (A ∪ Y) (fun _ => 0)
    subset_union_left (subset_univ _) hi
  refine (card_le_card (t := G) ?_).trans_eq hc
  intro i hi'
  obtain ⟨_,hlt⟩ := mem_filter.mp hi'
  by_contra h
  have ht : A ∪ G ⊆ A ∪ high A (S.erase i) X f V z := by
    apply union_subset subset_union_left
    intro j hj
    have hji : j ≠ i := fun he => h (he ▸ hj)
    obtain ⟨hy,ha⟩ := mem_sdiff.mp (hg hj)
    have hj' := (mem_union.mp hy).resolve_left ha
    obtain ⟨hs,hx⟩ := mem_filter.mp hj'
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨hji,(mem_sdiff.mp hs).1⟩,ha⟩,hx⟩)
  exact (not_le.mpr hlt) (Nat.sub_le_sub_right
    (hb.card.ge.trans (M.rank_lower _ _ hb.2.1 ht)) _)

variable (L D : Log n) (x : Fin n)

open scoped Classical in
/-- High exterior purchases, represented as a set of labels. -/
def highBuys := X.filter fun i => ∃ w t ys, L = w ++ (t,i) :: ys ∧ z ≤ gain f V (bought w) i

def exposed : Prop := x ∈ X ∧ z ≤ gain f V (bought D) x ∧
  rank M (bought D) (S.erase x) X f V z < rank M (bought D) S X f V z

def charged := highBuys X f V z L ∪ forced M (bought L) S X f V z

theorem charged_bound (hi : M.indep (bought L) = true) :
    (charged M S X f V z L).card ≤
      (highBuys X f V z L).card + rank M (bought L) S X f V z :=
  (card_union_le _ _).trans (Nat.add_le_add_left (forced_bound _ _ _ _ _ _ _ hi) _)

theorem charge (hm : MonotoneObjective f) (hs : Submodular f) (hx : x ∈ S)
    (hd : sync x L D) (he : exposed M S X f V z D x) :
    x ∈ charged M S X f V z L := by
  classical
  obtain ⟨hx',hz,hr⟩ := he
  rcases hd with rfl | ⟨w,t,ys,zs,rfl,rfl⟩
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,hr⟩)
  · have hw : bought w ⊆ bought (w ++ zs) := by simp [bought]
    exact mem_union_left _ (mem_filter.mpr ⟨hx',w,t,ys,rfl,
      hz.trans (diminishing f V hm hs hw x)⟩)

end
end Secretary.Residual
