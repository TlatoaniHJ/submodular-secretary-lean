import Secretary.TunedCheck

/-! Assemble the tuned calendar with the other counted witnesses. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


theorem tuned_witness {D : Prop} (h₁ : 18 ≤ k) (h₂ : k < 25) :
    Nonempty (Budget.Witness n k D) := by
  have hn := tuned_check ⟨k-18, by omega⟩
  dsimp only at hn
  rw [Nat.sub_add_cancel h₁] at hn
  exact plan_witness (tunedPlan k) (by omega) (by omega)
    (Q := 10000000000000) (by decide) (orderAt k) hn

theorem everyK_of_short (h : ∀ n k, 3 ≤ k → k < 18 → k ≤ n →
    Nonempty (Budget.Witness n k True)) : EveryKGuarantee := by
  apply everyK_of_small
  intro n k h₁ h₂ hn
  by_cases hl : 18 ≤ k
  · exact tuned_witness hl h₂
  · exact h n k h₁ (by omega) hn


end
end Secretary.RankStop
