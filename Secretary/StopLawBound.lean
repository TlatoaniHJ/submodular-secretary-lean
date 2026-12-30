import Secretary.StopCellRate

/-! The expected value guarantee for the ordinary random calendar.
The expectation is over an independent marked clock, uniform birth
times, and rank choices. The online implementation is separate. -/
open SubmodularSecretary
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


theorem ordinary_evolution (h : 25 ≤ k) :
    MeanEvolution (pathLaw (ordinaryPlan h)) (pathAt (ordinaryPlan h)) k where
  start := Filter.Eventually.of_forall (pathAt_start (ordinaryPlan h))
  finish := Filter.Eventually.of_forall (pathAt_valid (ordinaryPlan h) 1)
  integrable t i := pathRow_integrable (ordinaryPlan h) i t
  regular B ha hb i := cell_regular (ordinaryPlan h) i (by omega) ha hb
  balance B ha hb i := cell_balance (ordinaryPlan h) i (by omega) ha hb

theorem ordinary_calendar (h₁ : 25 ≤ k) (h₂ : k < 92)
    {n : ℕ} {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    {O : Items n} (ho : O.card = k) :
    (32337:ℝ)/100000 * f O ≤
      ∫ w, scheduleValue f (pathAt (ordinaryPlan h₁) 1 w) ∂pathLaw (ordinaryPlan h₁) :=
  calendar_of_evolution _ _ h₁ h₂ (ordinary_evolution h₁) hn hf
    (scheduleValue_integrable f (pathAt_meas _ measurable_const measurable_id)) ho

end
end Secretary.RankStop
