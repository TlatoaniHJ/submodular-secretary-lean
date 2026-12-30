import Secretary.Residual

/-! A clock permutation for deletion. An inactive clock is a null
event. Labels in the deleted run keep their own clocks. The full
run swaps at most two labels to couple the next purchase. -/
open Finset SubmodularSecretary
namespace Secretary.Coupling
open Arrival
noncomputable section
variable {n : ℕ} (x : Fin n)

def ring (G : Items n) (i : Fin n) := if i ∈ G then some i else none

theorem pair {G D : Items n} (hx : x ∉ D) (hs : G ⊆ insert x D)
    (hc : D.card ≤ G.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ring G (σ i) = some x ∨ ring G (σ i) = ring D i := by
  by_cases h : D ⊆ G
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    by_cases hi : i ∈ G
    · rcases mem_insert.mp (hs hi) with rfl|hd
      · left; simp [ring,hi]
      · right; simp [ring,hi,hd]
    · right; simp [ring,hi,mt (@h i) hi]
  obtain ⟨y,hy,hy'⟩ := not_subset.mp h
  have hne : y ≠ x := fun he => hx (he ▸ hy)
  have hsub : G ⊆ insert x (D.erase y) := by
    intro i hi
    rcases mem_insert.mp (hs hi) with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_erase.mpr ⟨fun he => hy' (he ▸ hi),h⟩))
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_insert_of_notMem (fun h => hx (mem_of_mem_erase h)),card_erase_add_one hy]
    exact hc)
  refine ⟨Equiv.swap x y,fun i => ?_⟩
  by_cases hix : i = x
  · subst i
    right; simp [ring,hy',hx]
  by_cases hiy : i = y
  · subst i
    left; simp [ring,heq]
  right
  rw [Equiv.swap_apply_of_ne_of_ne hix hiy,heq]
  simp [ring,hix,hiy]

variable (M : Constraint n) (f : Objective n) (A S : Items n)

def roster := ((nominees A S (fun i => f (insert i A))).run M univ).1

theorem match_clock (ha : A ⊆ S.erase x) (hi : M.indep A = true) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, ring (roster M f A S) (σ i) = some x ∨
      ring (roster M f A S) (σ i) = ring (roster M f A (S.erase x)) i := by
  let v := fun i => f (insert i A)
  have hd := nominee_basis M univ A (S.erase x) v ha (subset_univ _) hi
  have hg := nominee_basis M univ A S v (ha.trans (erase_subset _ _)) (subset_univ _) hi
  apply pair
  · exact fun h => notMem_erase x S (mem_sdiff.mp (hd.1 h)).1
  · intro i h
    by_cases hne : i = x
    · exact mem_insert.mpr (Or.inl hne)
    have h' := mem_erase.mpr ⟨hne,(mem_sdiff.mp (hg.1 h)).1⟩
    exact mem_insert.mpr (Or.inr
      (nominees_restrict M univ A v ha (erase_subset _ _) (subset_univ _) hi
        (mem_inter.mpr ⟨h,h'⟩)))
  · exact hd.2.2.le.trans ((Nat.sub_le_sub_right (M.rank_mono (erase_subset _ _)) _).trans
      hg.2.2.ge)

theorem chosen {i j : Fin n} (ha : A ⊆ S) (hi : M.indep A = true)
    (h : ring (roster M f A S) i = some j) :
    j ∈ S \ A ∧ M.indep (insert j A) = true := by
  have hj : j ∈ roster M f A S := by
    unfold ring at h
    split at h
    next hj => rwa [← Option.some.inj h]
    · contradiction
  have hG := nominee_basis M univ A S (fun i => f (insert i A)) ha (subset_univ _) hi
  exact ⟨hG.1 hj,M.hereditary
    (insert_subset (mem_union_right A hj) subset_union_left) hG.2.1.2.1⟩

end
end Secretary.Coupling
