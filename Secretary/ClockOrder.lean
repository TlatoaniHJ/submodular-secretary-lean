import Secretary.OnlineTrack

/-! For a fixed vector of clock draws, one permutation puts the labels in the chronological order used by initialization. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

def clocks (c : Fin n → ℝ) :=
  ((List.finRange n).map c).mergeSort (· ≤ ·)

theorem sorted_clocks (c : Fin n → ℝ) : (clocks c).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; exact hab.trans hbc)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _)
    ((List.finRange n).map c)
  simpa only [clocks,decide_eq_true_eq] using h

theorem label_order (c : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), (List.finRange n).map (c ∘ σ) = clocks c := by
  let l := ordered univ (-c)
  have hperm : l.Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup (ordered_nodup _ _) (List.nodup_finRange n)).mpr
    intro x
    simp [ordered_mem]
  have hs : (l.map c).Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    apply (ordered_pairwise _ _).imp
    intro i j h
    rcases h with h|h
    · exact le_of_lt (neg_lt_neg_iff.mp h)
    · exact (neg_inj.mp h.1).le
  have he : l.map c = clocks c :=
    List.Perm.eq_of_pairwise' hs (sorted_clocks c)
      ((hperm.map c).trans (List.mergeSort_perm _ _).symm)
  have hl : l.length = n := by simpa using hperm.length_eq
  let g : Fin n → Fin n := fun i => l.get (i.cast hl.symm)
  have hg : (List.finRange n).map g = l := by
    apply List.ext_get (by simp [hl])
    intro i h₁ h₂
    simp [g]
  have hu : Function.Surjective g := by
    intro i
    have hi : i ∈ (List.finRange n).map g := by rw [hg]; exact hperm.mem_iff.mpr (by simp)
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hi
    exact ⟨j,hj⟩
  refine ⟨Equiv.ofBijective g (Finite.surjective_iff_bijective.mp hu),?_⟩
  change (List.finRange n).map (c ∘ g) = _
  rw [← List.map_map,hg,he]

end
end Secretary.Master.History.Online
