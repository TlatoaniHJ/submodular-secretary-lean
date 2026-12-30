import Secretary.RingCalendarValue

/-! The time-stamped purchase log of the independent-clock replay.
It records every successful nomination, including purchases of value zero. -/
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

open Master.History (StateTest Observes Path)
variable (z : Seeds n)

def seedBirths : RaceRow n := fun i => (z i).1

def recordSlots (q : State n) : List (Slot n) → Calendar.Log n
  | [] => []
  | a::l =>
    if a.1 ∈ choices M f (shown z (time z a)) q then
      (time z a,a.1)::recordSlots (takeBuyer f q a.1) l
    else recordSlots q l

def replayLog (t : ℝ) := recordSlots M f z (∅,∅) (schedule t z)

theorem recordSlots_state (q : State n) (l : List (Slot n)) :
    closeLog f q (recordSlots M f z q l) = l.foldl (step M f z) q := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [recordSlots,List.foldl_cons,step,purchase]
    split
    · exact ih (takeBuyer f q a.1)
    · exact ih q

theorem replayLog_state (t : ℝ) :
    closeLog f (∅,∅) (replayLog M f z t) = replay M f t z :=
  recordSlots_state M f z _ _

theorem recordSlots_sublist (q : State n) (l : List (Slot n)) :
    (recordSlots M f z q l).Sublist (l.map (fun a => (time z a,a.1))) := by
  induction l generalizing q with
  | nil => exact List.Sublist.refl _
  | cons a l ih =>
    rw [recordSlots,List.map_cons]
    split
    · exact (ih _).cons_cons _
    · exact (ih _).cons _

theorem replayLog_order (t : ℝ) : InOrder (replayLog M f z t) := by
  apply List.Pairwise.sublist (recordSlots_sublist M f z (∅,∅) (schedule t z))
  exact List.pairwise_map.mpr (chronological t z)

theorem replayLog_times (t : ℝ) {a : ℝ × Fin n} (ha : a ∈ replayLog M f z t) :
    (z a.2).1 ≤ horizon a.1 ∧ a.1 ∈ Ioc start t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ((recordSlots_sublist M f z _ _).subset ha)
  exact (mem_schedule.mp hi).2

theorem seed_visible (t : ℝ) :
    General.visible Finset.univ (seedBirths z) t = shown z t := rfl

theorem recordSlots_consistent {l : List (Slot n)} {q : State n}
    (ho : l.Pairwise (earlier z))
    (hq : ∀ a ∈ l, q.1 ⊆ shown z (time z a))
    (hv : ∀ a ∈ l, a.1 ∈ shown z (time z a)) :
    consistentLog M f Finset.univ (seedBirths z) q (recordSlots M f z q l) := by
  induction l generalizing q with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨hle,ho⟩ := List.pairwise_cons.mp ho
    have ht := fun b hb => hq b (List.mem_cons_of_mem a hb)
    have hh := fun b hb => hv b (List.mem_cons_of_mem a hb)
    rw [recordSlots]
    split
    next hp =>
      have he := Arrival.nominees_ext M (hq a (by simp)) Finset.Subset.rfl
        (u:=fun i => f (insert i q.2)) (fun _ _ => rfl)
      rw [consistentLog,atPurchase,seed_visible,← he]
      refine ⟨hp,ih ho (q:=takeBuyer f q a.1) ?_ hh⟩
      intro b hb
      exact Finset.insert_subset (shown_mono z (hle b hb) (hv a (by simp))) (ht b hb)
    next => exact ih ho ht hh

theorem replayLog_consistent (t : ℝ) :
    consistentLog M f Finset.univ (seedBirths z) (∅,∅) (replayLog M f z t) :=
  recordSlots_consistent M f z (chronological t z) (fun _ _ => Finset.empty_subset _)
    (fun _ ha => shown_mem.mpr (mem_schedule.mp ha).2.1)

theorem recordSlots_meas (q : State n) (l : List (Slot n))
    (Y : Seeds n → Calendar.Log n → ℝ)
    (hy : ∀ L : Seeds n → Calendar.Log n, Path L → Measurable (fun w => Y w (L w))) :
    Measurable (fun w => Y w (recordSlots M f w q l)) := by
  induction l generalizing q Y with
  | nil => exact hy _ .nil
  | cons a l ih =>
    have hm : MeasurableSet {w : Seeds n | a.1 ∈ choices M f (shown w (time w a)) q} :=
      measurableSet_setOfPred.mpr ((measurable_of_countable
        (fun V => a.1 ∈ choices M f V q)).comp (shown_meas (time_meas a)))
    have h₁ := ih (takeBuyer f q a.1) (fun w L => Y w ((time w a,a.1)::L))
      (fun L hl => hy _ (.cons a.1 (time_meas a) hl))
    simp only [recordSlots,apply_ite (Y _)]
    exact Measurable.ite hm h₁ (ih q Y hy)

theorem replayLog_meas (t : ℝ) (Y : Seeds n → Calendar.Log n → ℝ)
    (hy : ∀ L : Seeds n → Calendar.Log n, Path L → Measurable (fun w => Y w (L w))) :
    Measurable (fun w => Y w (replayLog M f w t)) :=
  along (f:=fun w l => Y w (recordSlots M f w (∅,∅) l)) (schedule_meas t)
    (fun l => recordSlots_meas M f _ l Y hy)

theorem seedBirths_meas : Measurable (seedBirths (n:=n)) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i).fst)

end
end Secretary.General.Forecast.Rings
