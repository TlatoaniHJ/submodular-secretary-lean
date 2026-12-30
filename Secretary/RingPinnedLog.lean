import Secretary.RingCalendarEquation

/-! Keep all ring times and counts fixed while replacing the birth
coordinates. Removing a single point now recovers the entire log
strictly before that point, including its purchase times. -/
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

variable (b : RaceRow n) (z : Seeds n)

def pinned : Seeds n := fun i => (b i,(z i).2)

theorem pinned_meas {Ω : Type} [MeasurableSpace Ω] {c : Ω → RaceRow n}
    {w : Ω → Seeds n} (hc : Measurable c) (hw : Measurable w) :
    Measurable (fun u => pinned (c u) (w u)) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp hc).prodMk
    ((measurable_pi_apply i).comp hw).snd

theorem pinned_time (a : Slot n) : time (pinned b z) a = time z a := rfl

theorem pinned_shown (t : ℝ) :
    shown (pinned b z) t = General.visible Finset.univ b t := rfl

theorem pinned_remove (i : Fin n) (j : ℕ) :
    pinned b (remove i j z) = remove i j (pinned b z) := by
  funext k
  by_cases h : k = i
  · simp [pinned,remove,h]
  simp [pinned,remove,Function.update_of_ne h]

theorem pinned_fresh (hz : Fresh z) : Fresh (pinned b z) := by
  intro a ha i
  rw [← pinned_remove]
  exact hz a ha i

theorem recordSlots_snoc (q : State n) (l : List (Slot n)) (a : Slot n) :
    recordSlots M f z q (l ++ [a]) =
      let r := l.foldl (step M f z) q
      if a.1 ∈ choices M f (shown z (time z a)) r then
        recordSlots M f z q l ++ [(time z a,a.1)] else recordSlots M f z q l := by
  induction l generalizing q with
  | nil => simp only [List.nil_append,List.foldl_nil,recordSlots]; split <;> simp_all
  | cons i l ih =>
    simp only [List.cons_append,List.foldl_cons,recordSlots,step,purchase]
    split
    · rw [ih]
      simp only [List.cons_append,takeBuyer]
      split_ifs <;> rfl
    · exact ih q

variable {z} {t : ℝ} {a : Slot n}

theorem replayLog_remove (hz : Fresh z) {l r : List (Slot n)}
    (hl : schedule t z = l ++ a :: r) :
    replayLog M f (remove a.1 a.2 z) (time z a) = recordSlots M f z (∅,∅) l := by
  rw [← prefix_remove hz hl,replayLog]
  let w := remove a.1 a.2 z
  have hh (y : ℝ) : shown w y = shown z y := by
    ext i
    simp only [shown_mem,w,remove_birth]
  have he (m : List (Slot n)) (q : State n) (hm : ∀ i ∈ m, validSlot w i) :
      recordSlots M f w q m = recordSlots M f z q (m.map (liftSlot a)) := by
    induction m generalizing q with
    | nil => rfl
    | cons i m ih =>
      have ht : time w i = time z (liftSlot a i) := lift_time (hm i (by simp))
      simp only [List.map_cons,recordSlots,ht,hh,show (liftSlot a i).1 = i.1 from rfl,
        fun p => ih p (fun j hj => hm j (List.mem_cons_of_mem i hj))]
  exact he _ _ fun _ hi => (mem_schedule.mp hi).1

end
end Secretary.General.Forecast.Rings
