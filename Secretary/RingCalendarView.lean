import Secretary.RingReplayView

/-! Observe the arrival calendar up to any given time. A virtual
refresh across the final gap leaves all purchases unchanged. -/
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
variable (b : RaceRow n) (t : ℝ)

def agendaTo := (agenda b).filter (fun i => decide (b i ≤ t))

theorem agendaTo_mem (i : Fin n) : i ∈ agendaTo b t ↔ b i ≤ t := by
  simp [agendaTo,agenda,Arrival.ordered_mem]

theorem agendaTo_set : (agendaTo b t).toFinset = arrived b t := by
  ext i
  rw [List.mem_toFinset,agendaTo_mem,arrived_iff]

theorem agendaTo_nodup : (agendaTo b t).Nodup :=
  (Arrival.ordered_nodup _ _).sublist List.filter_sublist

theorem agendaTo_prefix : (agendaTo b t).map b <+: orderedTimes b := by
  rw [← agenda_clocks]
  have hh := agenda_sorted b
  unfold agendaTo
  generalize agenda b = l at hh ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.pairwise_cons] at hh
    by_cases ht : b i ≤ t
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left ht,List.map_cons]
      obtain ⟨ys,hy⟩ := ih hh.2
      exact ⟨ys,by rw [List.cons_append,hy]⟩
    · have he : l.filter (fun i => decide (b i ≤ t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        have h := hh.1 (b j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
        simpa using ht ∘ h.trans
      simp [ht,he]

def finish (S : Items n) (s t : ℝ) (X : StateTest n) :=
  if h : 0 < n then
    if s < t then waitTest M f S ⟨0,h⟩ s t X else X
  else X

def calendarView (X : FullTest n) :=
  let xs := agendaTo b t
  let S := arrived b t
  scheduleMean M f b xs (finish M f S (lastSeen b xs) t (X S))

def calendarLaw (t : ℝ) (X : FullTest n) :=
  ∫ b, calendarView M f b t X ∂birthLaw n

theorem finish_obs (S : Items n) (s : ℝ) {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Observes B (finish M f S s t X) := by
  unfold finish
  split
  · split
    · exact waitTest_obs M f S _ s t h
    · exact h
  · exact h

theorem wait_logPay (S : Items n) (e : Fin n) (s : ℝ) :
    waitTest M f S e s t (logPay f) = logPay f := by
  funext c l
  simp only [waitTest,gapAverage,earlyAverage,readBirths,lateAverage,rowAverage,rowTest,logPay,
    integral_const,probReal_univ,one_smul,ite_self]

theorem finish_logPay (S : Items n) (s : ℝ) :
    finish M f S s t (logPay f) = logPay f := by
  unfold finish
  split
  · rw [wait_logPay,ite_self]
  · rfl

theorem schedule_sample (xs : List (Fin n)) (hs : ∀ i ∈ xs, b i ≤ start) (X : StateTest n) :
    scheduleMean M f b xs X = X (projectBirths xs.toFinset b) [] := by
  induction xs using List.reverseRecOn generalizing X with
  | nil =>
    have he : retainBirths ∅ 0 = retainBirths ∅ b := by ext; simp [retainBirths]
    simp [scheduleMean,projectBirths,General.visible,he]
  | append_singleton ys i ih =>
    have ht := hs i (by simp)
    rw [schedule_snoc,onArrival,ite_eq_left ht,ih (fun j hj => hs j (by simp [hj])),
      atEntry,project_insert,Function.update_eq_self,
      show (ys ++ [i]).toFinset = insert i ys.toFinset by simp]

theorem calendarView_start (X : FullTest n) :
    calendarView M f b start X = sampleView X b := by
  have hh : start ≤ lastSeen b (agendaTo b start) := by
    generalize agendaTo b start = xs
    induction xs using List.reverseRecOn with
    | nil => simp [lastSeen]
    | append_singleton => rw [lastSeen,List.reverseRecOn_concat]; exact le_max_left _ _
  rw [calendarView,schedule_sample _ _ _ _ (fun i => (agendaTo_mem b start i).mp),agendaTo_set]
  simp only [finish,ite_eq_right hh.not_gt,dite_eq_ite,ite_self,sampleView]

theorem calendar_initial {B : ℝ} {X : FullTest n} (h : Reads B X) :
    calendarLaw M f start X = replayLaw M f start X := by
  simp only [calendarLaw,calendarView_start,replayLaw_start M f h]

theorem calendar_terminal : calendarLaw M f 1 (terminal f) = calendarValue M f := by
  apply integral_congr_ae
  filter_upwards [Master.History.unit_draws n] with b hb
  have he : agendaTo b 1 = agenda b :=
    List.filter_eq_self.mpr (fun i _ => decide_eq_true (hb i).2)
  simp only [calendarView,he,terminal,finish_logPay,byCalendar]

end
end Secretary.General.Forecast.Rings
