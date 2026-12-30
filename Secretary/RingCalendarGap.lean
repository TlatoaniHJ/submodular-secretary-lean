import Secretary.RingPaused

/-! Integrate the refresh contribution up to the next arrival,
including the case of no further arrivals. -/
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

variable {f} {b : RaceRow n} {a t B : ℝ} {X : FullTest n}

def calendarDrift (f : Objective n) (b : RaceRow n) (X : FullTest n) (t : ℝ) :=
  calendarView M f b t (refreshRate M f t X)

theorem agenda_gap (hat : a ≤ t) (hg : ∀ i, ¬ (a < b i ∧ b i ≤ t)) :
    agendaTo b t = agendaTo b a := by
  apply List.filter_congr
  intro i _
  simp only [decide_eq_decide]
  exact ⟨fun h => le_of_not_gt (fun hi => hg i ⟨hi,h⟩),fun h => h.trans hat⟩

theorem calendarDrift_meas {Ω : Type} [MeasurableSpace Ω] {c : Ω → RaceRow n}
    {s : Ω → ℝ} (hc : Measurable c) (hs : Measurable s) (h : Reads B X) :
    Measurable (fun w => calendarDrift M f (c w) X (s w)) :=
  calendarView_meas M f (Y:=fun w => refreshRate M f (s w) X)
    hc hs (fun S => refreshRate_family M f S hs h)

theorem calendarDrift_bound (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (ht : start ≤ t) (h : Reads B X) :
    ‖calendarDrift M (zeroed f) b X t‖ ≤ n * ((B+B)*start⁻¹) :=
  calendarView_bound M hn hf hb hd t (fun S => refreshRate_obs M (zeroed f) S ht h)

theorem calendarDrift_int (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (ht : start ≤ t) (h : Reads B X) :
    IntervalIntegrable (calendarDrift M (zeroed f) b X) volume start t := by
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  refine (integrable_const (n * ((B+B)*start⁻¹))).mono'
    (calendarDrift_meas M (f:=zeroed f) measurable_const measurable_id h).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact calendarDrift_bound M hn hf hb hd hv.1.le h

theorem calendar_gap (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (ha : start ≤ a) (hat : a ≤ t) (h : Reads B X)
    (hg : ∀ i, ¬ (a < b i ∧ b i < t)) :
    paused M (zeroed f) b (agendaTo b a) t X - calendarView M (zeroed f) b a X =
      ∫ v in a..t, calendarDrift M (zeroed f) b X v := by
  let xs := agendaTo b a
  have hx := agendaTo_nodup b a
  have hp := agendaTo_prefix b a
  have hs := lastSeen_ge b xs
  have hl := lastSeen_le b xs a ha (fun i => (agendaTo_mem b a i).mp)
  have h₁ := paused_forward M hn hf hb hd hx hp hl h
  have h₂ := paused_forward M hn hf hb hd hx hp (hl.trans hat) h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (paused_integrable M hn hf hb hd hx hp hs hl h)
    (paused_integrable M hn hf hb hd hx hp ha hat h)] at h₂
  rw [calendar_paused]
  have he : (∫ v in a..t, calendarDrift M (zeroed f) b X v) =
      ∫ v in a..t, paused M (zeroed f) b xs v (refreshRate M (zeroed f) v X) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hat]
    intro v hv
    rw [calendarDrift,calendar_paused,
      agenda_gap hv.1.le (fun i hi => hg i ⟨hi.1,hi.2.trans_lt hv.2⟩)]
  rw [he]
  linarith only [h₁,h₂]

end
end Secretary.General.Forecast.Rings
