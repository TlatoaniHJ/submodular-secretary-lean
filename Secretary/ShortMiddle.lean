import Secretary.ShortCheck
import Secretary.TunedMiddle

/-! Use the same plan for the refined arithmetic and the online policy. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


theorem short_witness_aux {D : Prop} (hk : 0 < k) (h100 : k < 100)
    (h : ∀ a : Fin k, ∀ v : Fin 2, 3233700000000 ≤ shortSum k a v) :
    Nonempty (Budget.Witness n k D) := by
  apply profile_witness (shortPlan k) hk h100 (cap := 1) (by decide)
  rintro u a v ⟨hu,hua,ha,hv⟩
  apply le_trans _ (planRate_compare _ hu hua ha v)
  let d : Detail k := ⟨a,a,v,hu.trans hua,ha⟩
  apply le_trans _ (detailTotal_lower d _ hk (Q := 10000000000000) (by decide) (orderAt k))
  have hn : 3233700000000 ≤ detailTotal d 10000000000000 (shortPlan k).den
      (shortPlan k).first (shortPlan k).row (orderAt k) := by
    cases a with
    | zero => omega
    | succ a => exact h ⟨a,ha⟩ ⟨v,by omega⟩
  unfold units
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < ↑(10000000000000:ℕ))).mpr
  norm_num
  exact_mod_cast hn

theorem short_index (k : ℕ) (hk : (3 ≤ k ∧ k ≤ 5) ∨ (16 ≤ k ∧ k ≤ 17)) :
    ∃ i, shortBudget i = k := by
  rcases hk with h|h
  · exact ⟨⟨k-3, by omega⟩, by unfold shortBudget; dsimp; split <;> omega⟩
  · exact ⟨⟨k-13, by omega⟩, by unfold shortBudget; dsimp; split <;> omega⟩

theorem short_witness {D : Prop} (hk : (3 ≤ k ∧ k ≤ 5) ∨ (16 ≤ k ∧ k ≤ 17)) :
    Nonempty (Budget.Witness n k D) := by
  apply short_witness_aux (by omega) (by omega)
  obtain ⟨i,rfl⟩ := short_index k hk
  exact short_check i

theorem everyK_of_middle (h : ∀ n k, 6 ≤ k → k ≤ 15 → k ≤ n →
    Nonempty (Budget.Witness n k True)) : EveryKGuarantee := by
  apply everyK_of_short
  intro n k h₁ h₂ hn
  by_cases hm : 6 ≤ k ∧ k ≤ 15
  · exact h n k hm.1 hm.2 hn
  exact short_witness (by omega)


end
end Secretary.RankStop
