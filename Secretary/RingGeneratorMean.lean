import Secretary.RingGenerator

/-! Expectations of the online generator are integrable on every
closed interval from the end of sampling to a time strictly below one. -/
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

open Master.History (StateTest Path)
variable {Ω : Type} [MeasurableSpace Ω] {z : Ω → Seeds n}
    {t : Ω → ℝ} {X : FullTest n} {B : ℝ}

theorem variableSchedule_meas (hz : Measurable z) (ht : Measurable t) (hu : ∀ w, t w ≤ 1) :
    Measurable (fun w => schedule (t w) (z w)) := by
  have he (w) : schedule (t w) (z w) =
      (schedule 1 (z w)).filter (through (z w) (t w)) := by
    rw [schedule,schedule,filter_sort,raw_filter _ (hu w)]
  simp only [he]
  exact along (f:=fun w l => l.filter (through (z w) (t w))) ((schedule_meas 1).comp hz)
    (fun l => (through_meas l).comp (hz.prodMk ht))

theorem variableSlots_meas (q : State n) (l : List (Slot n)) (hz : Measurable z)
    (Y : Ω → Calendar.Log n → ℝ)
    (hy : ∀ L : Ω → Calendar.Log n, Path L → Measurable (fun w => Y w (L w))) :
    Measurable (fun w => Y w (recordSlots M f (z w) q l)) := by
  induction l generalizing q Y with
  | nil => exact hy _ .nil
  | cons a l ih =>
    have hm : MeasurableSet {w | a.1 ∈ choices M f (shown (z w) (time (z w) a)) q} :=
      measurableSet_setOfPred.mpr ((measurable_of_countable
        (fun V => a.1 ∈ choices M f V q)).comp ((shown_meas (time_meas a)).comp hz))
    have h₁ := ih (takeBuyer f q a.1) (fun w L => Y w ((time (z w) a,a.1)::L))
      (fun L hl => hy _ (.cons a.1 ((time_meas a).comp hz) hl))
    simp only [recordSlots,apply_ite (Y _)]
    exact Measurable.ite hm h₁ (ih q Y hy)

theorem variableReplay_meas {Y : Ω → FullTest n}
    (hz : Measurable z) (ht : Measurable t) (hu : ∀ w, t w ≤ 1)
    (h : ∀ S, TestFamily (fun w => Y w S)) :
    Measurable (fun w => replayView M f (t w) (Y w) (z w)) := by
  have hb := seedBirths_meas.comp hz
  apply Arrival.select_real _ (arrived_meas hb ht)
    (fun S w => Y w S (projectBirths S (seedBirths (z w))) (replayLog M f (z w) (t w)))
  intro S
  exact along (f:=fun w l => Y w S (projectBirths S (seedBirths (z w)))
    (recordSlots M f (z w) (∅,∅) l)) (variableSchedule_meas hz ht hu)
    (fun l => variableSlots_meas M f _ l hz
      (fun w => Y w S (projectBirths S (seedBirths (z w))))
      (fun _ hl => h S measurable_id ((project_meas _).comp hb) hl))

theorem replayLaw_meas {Y : Ω → FullTest n}
    (ht : Measurable t) (hu : ∀ w, t w ≤ 1) (h : ∀ S, TestFamily (fun w => Y w S)) :
    Measurable (fun w => replayLaw M f (t w) (Y w)) := by
  have hh (S) : TestFamily (fun p : Ω × Seeds n => Y p.1 S) :=
    fun hp hc hl => h S hp.fst hc hl
  have hm := variableReplay_meas M f (Y:=fun p : Ω × Seeds n => Y p.1)
    measurable_snd (ht.comp measurable_fst) (fun p => hu p.1) hh
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=joint n)).measurable

variable {T : ℝ}

theorem replayGenerator_int (ht : T ∈ Ico start 1) (h : Reads B X) :
    IntervalIntegrable (fun s => replayLaw M f s (generator M f s X)) volume start T := by
  have hu : Measurable (fun s : ℝ => min s 1) := measurable_id.min measurable_const
  have hm := replayLaw_meas M f (Y:=fun s => generator M f (min s 1) X) hu
    (fun _ => min_le_right _ _) (fun S => generator_family M f S hu h)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine (integrableOn_congr_fun (g:=fun s => replayLaw M f (min s 1)
    (generator M f (min s 1) X)) ?_ measurableSet_Icc).mpr ?_
  · intro s hs
    dsimp only
    rw [min_eq_left (hs.2.trans ht.2.le)]
  refine (integrable_const (generatorBound n T * B)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simp only [min_eq_left (hs.2.trans ht.2.le)]
  exact replayLaw_bound M f s (generator_reads M f hs ht.2 h)

theorem calendarGenerator_int {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    (ht : T ∈ Ico start 1) (h : Reads B X) :
    IntervalIntegrable (fun s => calendarLaw M (zeroed f) s
      (generator M (zeroed f) s X)) volume start T := by
  have hm := calendarLaw_meas M (f:=zeroed f) (Y:=fun s => generator M (zeroed f) s X)
    measurable_id (fun S => generator_family M (zeroed f) S measurable_id h)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine (integrable_const (generatorBound n T * B)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact calendarLaw_bound M hn hf s (generator_reads M (zeroed f) hs ht.2 h)

end
end Secretary.General.Forecast.Rings
