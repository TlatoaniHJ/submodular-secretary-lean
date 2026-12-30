import Secretary.RingCalendarMeas

/-! The calendar law satisfies the probability bound at every time
by comparison with the actual prefix, without accumulating one-step
bounds along the whole chronological list. -/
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

open Master.History (Observes StateTest unit_draws)
open Residual (birthLaw)
variable {f} {X : FullTest n} {B : ℝ} {b : RaceRow n}

theorem calendarView_bound (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (t : ℝ) (h : Reads B X) : ‖calendarView M (zeroed f) b t X‖ ≤ B := by
  let xs := agendaTo b t
  let S := arrived b t
  have ho := finish_obs M (zeroed f) t S (lastSeen b xs) (h S)
  exact (congrArg norm (fixed_scheduled (M:=M) hn hf hb hd (agendaTo_nodup b t)
    (agendaTo_prefix b t) ho).symm).trans_le (fixedMean_bound M f b xs ho)

theorem calendarView_int (hn : Nonnegative f) (hf : Submodular f)
    (t : ℝ) (h : Reads B X) :
    Integrable (fun c => calendarView M (zeroed f) c t X) (birthLaw n) := by
  have hm := calendarView_meas M (zeroed f) (Y:=fun _ => X) measurable_id
    (measurable_const (a:=t)) (fun S => fixedFamily (h S))
  refine (integrable_const B).mono' hm.aestronglyMeasurable ?_
  filter_upwards [unit_draws n,Master.no_ties n] with c hb hd
  exact calendarView_bound M hn hf hb hd t h

theorem calendarLaw_bound (hn : Nonnegative f) (hf : Submodular f)
    (t : ℝ) (h : Reads B X) : ‖calendarLaw M (zeroed f) t X‖ ≤ B := by
  unfold calendarLaw
  refine (norm_integral_le_of_norm_le_const (C:=B) ?_).trans_eq (by rw [probReal_univ,mul_one])
  filter_upwards [unit_draws n,Master.no_ties n] with c hb hd
  exact calendarView_bound M hn hf hb hd t h

theorem calendarLaw_meas {Ω : Type} [MeasurableSpace Ω] {t : Ω → ℝ} {Y : Ω → FullTest n}
    (ht : Measurable t) (hy : ∀ S, TestFamily (fun w => Y w S)) :
    Measurable (fun w => calendarLaw M f (t w) (Y w)) := by
  have hh (S) : TestFamily (fun p : Ω × RaceRow n => Y p.1 S) :=
    fun hp hc hl => hy S hp.fst hc hl
  have hm := calendarView_meas M f (Y:=fun p : Ω × RaceRow n => Y p.1)
    measurable_snd (ht.comp measurable_fst) hh
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=birthLaw n)).measurable

theorem calendarLaw_payoff (hn : Nonnegative f) (hf : Submodular f) :
    calendarLaw M (zeroed f) 1 (terminal (zeroed f)) = positiveExpected M f :=
  (calendar_terminal M (zeroed f)).trans (positiveExpected_calendar M hn hf).symm

end
end Secretary.General.Forecast.Rings
