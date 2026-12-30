import Secretary.RingCalendarOffers

/-! The observable law of the counted secretary algorithm solves the
history equation. The independent replay is not used in the derivation. -/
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

open Master.History (unit_draws)
open Residual (birthLaw)
variable {f} {t B : ℝ} {X : FullTest n}

theorem calendarFlow_eq (hn : Nonnegative f) (hf : Submodular f)
    (ht : t ∈ Ico start 1) (h : Reads B X) :
    calendarFlow M (zeroed f) X t =
      calendarLaw M (zeroed f) t (generator M (zeroed f) t X) := by
  let Z := offerRate M (zeroed f) t X
  let R := refreshRate M (zeroed f) t X
  have hz := offerRate_reads M (zeroed f) ht.2.le h
  have hr : Reads (n * ((B+B)*start⁻¹)) R :=
    fun S => refreshRate_obs M (zeroed f) S ht.1 h
  have hi (i : Fin n) := calendarView_int M hn hf t (hz i)
  have he : (fun b => calendarView M (zeroed f) b t (generator M (zeroed f) t X))
      =ᵐ[birthLaw n] fun b => (∑ i, calendarView M (zeroed f) b t (Z i)) +
        calendarView M (zeroed f) b t R := by
    filter_upwards [unit_draws n,Master.no_ties n] with b hb hd
    rw [generator_offers,calendarView_add M hn hf hb hd t (Reads.sum Finset.univ hz) hr,
      calendarView_sum M hn hf hb hd t Finset.univ hz]
  unfold calendarFlow calendarLaw
  rw [integral_congr_ae he,
    integral_add (integrable_finsetSum _ (fun i _ => hi i)) (calendarView_int M hn hf t hr),
    integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => mean_offerRate M hn hf i ht h)

theorem calendar_equation (hn : Nonnegative f) (hf : Submodular f) :
    HistoryEquation M (zeroed f) (calendarLaw M (zeroed f)) := by
  intro t B X ht h
  refine (calendar_average M hn hf ht h).trans ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht.1]
  intro v hv
  exact calendarFlow_eq M hn hf ⟨hv.1,hv.2.trans_lt ht.2⟩ h

theorem transfer_of_replay (hn : Nonnegative f) (hf : Submodular f)
    (hr : HistoryEquation M (zeroed f) (replayLaw M (zeroed f))) :
    G M (zeroed f) 1 = positiveExpected M f :=
  transfer_of_equations hn hf (calendar_equation M hn hf) hr

end
end Secretary.General.Forecast.Rings
