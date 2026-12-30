import Secretary.StopTreeValue
import Secretary.BudgetLarge

/-! A single counted witness per size and budget for the ordinary
calendar. The record of queries is that of the same policy whose
expectation was evaluated in the permutation model. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


theorem ordinary_witness {D : Prop} (h₁ : 25 ≤ k) (h₂ : k < 92) :
    Nonempty (Budget.Witness n k D) := by
  apply Budget.fromTree (birthLaw n) (treePolicy (ordinaryPlan h₁) n)
    (tree_admissible (ordinaryPlan h₁))
  · simp only [Budget.limit,show k < 100 by omega,ite_true]
    exact tree_calls _
  · intro _ g hn hf
    rw [tree_expected]
    exact ordinary_future g h₁ h₂ hn hf

theorem everyK_of_small (h : ∀ n k, 3 ≤ k → k < 25 → k ≤ n →
    Nonempty (Budget.Witness n k True)) : EveryKGuarantee := by
  apply Budget.everyK_of_moderate
  intro n k h₁ h₂ hn
  by_cases hl : 25 ≤ k
  · exact ordinary_witness hl h₂
  · exact h n k h₁ (by omega) hn

end
end Secretary.RankStop
