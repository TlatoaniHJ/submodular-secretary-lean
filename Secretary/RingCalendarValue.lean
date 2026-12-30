import Secretary.RingCalendarMean
import Secretary.RingReplayRatio

/-! The actual counted rule's positive payoff is exactly the terminal
calendar functional. The remaining comparison is between two laws on
histories, with no online implementation assumptions. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

open Master.History (Observes StateTest)
open Residual (birthLaw)

def logPay : StateTest n := fun _ l => f (closeLog f (∅,∅) l).2

def calendarValue := ∫ b, byCalendar M f b (logPay f) ∂birthLaw n

theorem logPay_obs : ∃ B, Observes B (logPay f) := by
  obtain ⟨A,_,ha⟩ := Finset.univ.exists_max_image (fun A => ‖f A‖) Finset.univ_nonempty
  refine ⟨‖f A‖,?_,fun _ l => ha _ (Finset.mem_univ _)⟩
  intro Ω _ b l _ hl
  obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
  simp only [logPay,hq]
  exact measurable_const

variable {f}

theorem positiveExpected_calendar (hn : Nonnegative f) (hf : Submodular f) :
    positiveExpected M f = calendarValue M (zeroed f) := by
  obtain ⟨_,h⟩ := logPay_obs (zeroed f)
  rw [positiveExpected_log M f hn hf]
  exact calendar_mean M hn hf h

theorem guarantee_of_calendar
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n),
      Nonnegative f → Submodular f → G M (zeroed f) 1 ≤ calendarValue M (zeroed f)) :
    GeneralMatroidGuarantee := by
  apply guarantee_of_transfer
  intro n M f hn hf
  rw [positiveExpected_calendar M hn hf]
  exact h n M f hn hf

end
end Secretary.General.Forecast.Rings
