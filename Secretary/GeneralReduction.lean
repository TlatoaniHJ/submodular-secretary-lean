import Model
import Secretary.GeneralValue

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.General

/-- The expected positive-purchase bound is still needed only for
nonempty independent comparators with value above the fallback. -/
def PositiveBound : Prop :=
  ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
    ∀ O, M.indep O = true → O.Nonempty → f ∅ < 0.28121 * f O →
      0.28121 * f O ≤ positiveExpected M f

theorem guarantee_of_positive (h : PositiveBound) : GeneralMatroidGuarantee := by
  refine ⟨algorithm, fun n => ⟨(resources n).1, ?_, (resources n).2⟩⟩
  intro M f hf hs
  refine ⟨payoff_integrable M f, ?_⟩
  intro O hi
  apply le_trans _ (expected_dominates M f hf hs)
  by_cases hx : f ∅ < 0.28121 * f O
  · have hn : O.Nonempty := by
      by_contra! he
      rw [he] at hx
      linarith [hf ∅]
    exact le_max_of_le_right (h n M f hf hs O hi hn hx)
  · exact le_max_of_le_left (not_lt.mp hx)

end Secretary.General
