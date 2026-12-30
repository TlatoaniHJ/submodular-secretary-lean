import Secretary.RankChange

/-! At the sampling horizon the high nominees form a basis of the
sampled high owners and exteriors, contracted by the purchases. The
oracle sorts by the original objective, while the analysis uses capped
credits. Optimality makes the two thresholds agree on every nominee. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival Residual Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n))
variable (A S D : Items n) (z : ℝ)

def winners := (roster M f A S).filter fun i => z ≤ gain f (f O.toFinset) A i

theorem sampled_basis (ho : Optimal M f O) (ha : A ⊆ S) (hi : M.indep A = true) :
    let U := (S \ A).filter fun i => z + f A ≤ f (insert i A)
    Basis M (A ∪ U) (A ∪ winners M f O A S z) := by
  have he : winners M f O A S z =
      (roster M f A S).filter (fun i => z + f A ≤ f (insert i A)) := by
    ext i
    by_cases h : i ∈ roster M f A S
    · have hI := (chosen M f A S ha hi (show ring (roster M f A S) i = some i by
        simp [ring,h])).2
      simp only [winners,mem_filter,gain,cap,min_eq_left (ho _ hI),min_eq_left (ho _ hi),
        le_sub_iff_add_le]
    · simp [winners,h]
  rw [he]
  exact nominees_high M univ A (fun i => f (insert i A)) (z + f A) ha (subset_univ _) hi

theorem winners_disjoint (ha : A ⊆ S) (hi : M.indep A = true) :
    Disjoint A (winners M f O A S z) := by
  apply disjoint_left.mpr
  intro i h h'
  exact (mem_sdiff.mp ((nominee_basis M univ A S (fun i => f (insert i A)) ha
    (subset_univ _) hi).1 (mem_filter.mp h').1)).2 h

theorem sampled_le (ho : Optimal M f O) (ha : A ⊆ S) (hi : M.indep A = true) :
    rank M A S D f (f O.toFinset) z ≤ (winners M f O A S z).card := by
  let U := (S \ A).filter fun i => z + f A ≤ f (insert i A)
  have ht : high A S D f (f O.toFinset) z ⊆ U := by
    intro i h
    obtain ⟨hs,_,hg⟩ := mem_filter.mp h
    rw [gain,cap,cap,min_eq_left (ho _ hi),le_sub_iff_add_le] at hg
    exact mem_filter.mpr ⟨hs,hg.trans (min_le_left _ _)⟩
  have hb := (sampled_basis M f O A S z ho ha hi).card
  rw [card_union_of_disjoint (winners_disjoint M f O A S z ha hi)] at hb
  unfold rank
  exact Nat.sub_le_iff_le_add'.mpr
    ((M.rank_mono (union_subset_union Subset.rfl ht)).trans_eq hb.symm)

def population := ownerSet f (f O.toFinset) z O ∅ ∪ exterior f (f O.toFinset) z M O

theorem sampled_eq (ho : Optimal M f O) (hm : MonotoneObjective f) (hf : Submodular f)
    (ha : A ⊆ S) (hi : M.indep A = true) :
    rank M A S (population M f O z) f (f O.toFinset) z = (winners M f O A S z).card := by
  apply le_antisymm (sampled_le M f O A S _ z ho ha hi)
  have hs : winners M f O A S z ⊆ high A S (population M f O z) f (f O.toFinset) z := by
    intro i h
    obtain ⟨hw,hg⟩ := mem_filter.mp h
    obtain ⟨ht,hI⟩ := chosen M f A S ha hi (show ring (roster M f A S) i = some i by
      simp [ring,hw])
    exact mem_filter.mpr ⟨ht,high_nonloop f _ z M O hm hf A i hI hg,hg⟩
  have hb := M.rank_lower _ _ (sampled_basis M f O A S z ho ha hi).2.1
    (union_subset_union (Subset.refl A) hs)
  rw [card_union_of_disjoint (winners_disjoint M f O A S z ha hi)] at hb
  exact Nat.le_sub_of_add_le' hb

theorem initial_high (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : D ⊆ population M f O z) :
    rank M ∅ S D f (f O.toFinset) z = M.rank (D ∩ S) := by
  have he : high ∅ S D f (f O.toFinset) z = D ∩ S := by
    ext i
    simp only [high,sdiff_empty,mem_filter,mem_inter]
    refine ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,?_⟩⟩
    rcases mem_union.mp (hd h.1) with hp|hx
    · exact owner_high f _ z O ∅ hm hf i hp
    · exact (mem_filter.mp hx).2.2.1
  simp [rank,he]

end
end Secretary.Payments
