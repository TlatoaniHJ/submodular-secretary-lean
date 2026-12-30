import Secretary.StopMachine

/-! The semantic run driven by the independent coins agrees with
the counted run on every permutation, for every objective. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


variable (z : Fin n → ℝ)

def play : List (Fin n) → Items n → Purchases n → Purchases n
  | [], _, u => u
  | i :: l, A, u => play l (insert i A) (extend p f A u i z)

theorem machine_run (l : List (Fin n)) (hl : l.Nodup) (hS : ∀ i ∈ l, i ∉ S)
    (hr : r.toFinset ⊆ S) (hc : r.length ≤ k) {g : Objective n} (h : Knows f g S r) :
    (play p f z l S r).length ≤ k ∧ ∃ T a,
      l.foldl (SubmodularSecretary.advance (treePolicy p n).compile k f) (machine p S r g z) =
        machine p T (play p f z l S r) a z := by
  induction l generalizing S r g with
  | nil => exact ⟨hc,S,g,rfl⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have ht (j : Fin n) (hj : j ∈ l) : j ∉ insert i S := by
      rw [mem_insert]
      exact not_or.mpr ⟨fun he => hi (he ▸ hj),hS j (by simp [hj])⟩
    rw [List.foldl_cons,machine_step p f S r i z (hS i (by simp)) hr h,play]
    exact ih _ _ hl ht (subset_next p f S r i z hr) (length_next p f S r i z hc)
      (cache_next p f S r i z h)

theorem machine_perm (π : Equiv.Perm (Fin n)) :
    output (treePolicy p n).compile k f z π =
      (play p f z ((List.finRange n).map π) ∅ []).toFinset ∧
    (treePolicy p n).queries k f z π ≤ (k+1)*n+1 := by
  have hl := (List.nodup_finRange n).map π.injective
  obtain ⟨hc,T,a,he⟩ := machine_run p f ∅ [] z _ hl (by simp) (by simp) (by simp)
    (knows_initial f)
  change runList (treePolicy p n).compile k f z ((List.finRange n).map π) =
    machine p T _ a z at he
  rw [output,QueryPolicy.queries,he]
  refine ⟨rfl,Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right hc 1) ?_) 1⟩
  exact (card_le_univ T).trans (by simp)

theorem tree_calls : (treePolicy p n).QueryBound k ((k+1)*n+1) :=
  fun f z π => (machine_perm p f z π).2

end
end Secretary.RankStop
