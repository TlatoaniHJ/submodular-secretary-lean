import Secretary.MissedGrowth

/-! The rank of Q = B ∪ W after contraction of sampled owners is
its cardinality less the number missed by the owner scan. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Allocation
variable (O : List (Fin n)) (z : ℝ)

def size (s : ℝ) :=
  historyCost M f O z s + R M f (outside M f O z) (f O.toFinset) z s

theorem rank_eq (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) (hst : s ≤ t) :
    joint M f O z t s + eta M f O z t s = size M f O z s := by
  have hb : mean M f (Late.buyers M f O z) t s = historyCost M f O z s :=
    buyer_mean M f (f O.toFinset) z O hn s hs
  unfold joint Virtual.value eta size
  rw [← hb,← width_mean M f O z hn t s hs,← mean_add,← mean_add,← mean_add]
  let V := f O.toFinset
  have he (L : Log n) (U S : Items n) (ha : bought L ⊆ U) (hi : M.indep (bought L) = true)
      (hu : U ⊆ S) :
      let r : Snapshot M f O z := Recorder.save L
      (basisPart M f O z + lift (Virtual.get M f O z (j M)) + loss M f O z) r U S =
        (Late.buyers M f O z + width M f O z) r U S := by
    let d := Track.record M f V z O L
    let W := basis M f V z O d U
    have hv := valid_record M f V z O L hm hf hi
    have hA : d.A ⊆ U := by unfold d; rwa [Track.selected]
    have hw := basis_bounds M f V z O d U hv hA
    have hd : Disjoint d.A W := disjoint_left.mpr fun i hi hw' =>
      unbought M f V z O L i (mem_inter.mp (hw.2.1 hw')).1
        (by rw [← Track.selected M f V z O L]; exact hi)
    have h := missed_count M d S W (hA.trans hu)
      (anchored_rank M f V z O d hv W hd hw.2.2.2)
    unfold W at h
    rw [hw.2.2.1] at h
    exact h
  exact le_antisymm (cross M f _ _ t s hst (fun L U S a b c => (he L U S a b c).le))
    (cross M f _ _ t s hst (fun L U S a b c => (he L U S a b c).ge))

theorem eta_nonneg (t s : ℝ) (hst : s ≤ t) : 0 ≤ eta M f O z t s := by
  rw [← mean_zero M f t s]
  apply cross M f _ _ t s hst
  intro L U S _ _ _
  exact Nat.cast_nonneg _

theorem joint_nonneg (hi : M.indep O.toFinset = true) (hm : MonotoneObjective f)
    (hf : Submodular f) (t s : ℝ) (hst : s ≤ t) : 0 ≤ joint M f O z t s := by
  unfold joint Virtual.value
  rw [← mean_zero M f t s,← mean_add]
  apply cross M f _ _ t s hst
  intro L U S _ hL _
  let V := f O.toFinset
  let d := Track.record M f V z O L
  let W := basis M f V z O d U
  have hv := valid_record M f V z O L hm hf hL
  have hp : base d S ⊆ O.toFinset :=
    inter_subset_left.trans (hv.owners.trans (owner_subset f V z O ∅))
  have hh : base d S ⊆ middle d S ∪ W := subset_union_left.trans subset_union_left
  have he : ((base d S).card : ℝ) ≤ M.rank (middle d S ∪ W) :=
    Nat.cast_le.mpr (M.rank_lower _ _ (M.hereditary hp hi) hh)
  change 0 ≤ extraRank M d S W + j M d S
  unfold extraRank j
  linarith only [he]

theorem eta_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    eta M f O z s s ≤ s * size M f O z s := by
  have hp := cutoff_bounds.1.le.trans hs.1
  have hg := growth M f O z hm hf 1 s hp hs.2 le_rfl
  rw [one_mul] at hg
  rw [← rank_eq M f O z hn hm hf 1 s hs hs.2]
  exact hg.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (joint_nonneg M f O z hi hm hf 1 s hs.2)) hp)

end
end Secretary.Master.Posterior
