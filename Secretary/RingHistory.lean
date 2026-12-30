import Secretary.RingView

/-! Ordered purchase histories. A purchase is recorded by the states on
either side, so the buyer is the unique new member of the first set. -/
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

abbrev Diary (n : ℕ) := List (State n × State n)

def entry (q r : State n) : Diary n := if q = r then [] else [(q,r)]

def history (l : Record n) : Diary n :=
  List.reverseRec (motive:=fun _ : Record n => Diary n) []
    (fun r a p => p ++ entry (runList M f r) (runList M f (r ++ [a]))) l

theorem history_snoc (l : Record n) (a : Items n × Fin n) :
    history M f (l ++ [a]) = history M f l ++
      entry (runList M f l) (runList M f (l ++ [a])) := by
  rw [history,List.reverseRec_concat]
  rfl

def trace (l : Record n) := (runList M f l,history M f l)

def altered (x : Fin n) (l : Record n) := omitLabel x (reassign M f x l)

theorem sync_history {l : Record n} (hl : Growing l) (x : Fin n)
    (hx : x ∉ (runList M f l).1) :
    history M f (altered M f x l) = history M f l := by
  induction l using List.reverseRecOn with
  | nil => simp [history,altered,omitLabel,reassign]
  | append_singleton l a ih =>
    obtain ⟨S,i⟩ := a
    have hn : x ∉ (runList M f l).1 := by
      rw [run_snoc] at hx
      exact fun h => hx ((serve_grows M f _ _).1 h)
    have he : altered M f x (l ++ [(S,i)]) = altered M f x l ++
        [(S.erase x,perm M f x (runList M f l) S i)] := by
      simp only [altered,reassign_snoc,omitLabel,List.map_append,List.map_singleton]
    have ho : runList M f (altered M f x l) = runList M f l := sync M f hl.snoc.1 x hn
    have hp : runList M f (altered M f x (l ++ [(S,i)])) =
        runList M f (l ++ [(S,i)]) := sync M f hl x hx
    rw [he,history_snoc,← he,ih hl.snoc.1 hn,ho,hp,history_snoc]

theorem view_selected {z w : Seeds n} (hw : agrees z w) (l : List (Slot n)) :
    trace M f (view z w l) = trace M f (marks w (l.filter (keep z w))) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have he : view z w (l ++ [a]) = view z w l ++ [(shown w (time z a),a.1)] :=
      List.map_append
    have hr := congrArg Prod.fst ih
    have hp := congrArg Prod.snd ih
    simp only [trace] at hr hp
    rw [he,List.filter_append]
    by_cases ha : keep z w a = true
    · have hm : marks w (l.filter (keep z w) ++ [a]) =
          marks w (l.filter (keep z w)) ++ [(shown w (time z a),a.1)] := by
        simp only [marks,List.map_append,List.map_singleton,hw.time_eq ha]
      simp only [List.filter_cons,ha,↓reduceIte,List.filter_nil,hm,trace,history_snoc,
        run_snoc,hp,hr]
    have hn : a.1 ∉ shown w (time z a) := fun h => ha (decide_eq_true h)
    simp only [List.filter_cons,ha,Bool.false_eq_true,↓reduceIte,List.filter_nil,
      List.append_nil,trace,history_snoc,run_snoc,serve,hn,entry,hp,hr]

def purchases (s : ℝ) (z : Seeds n) := trace M f (marks z (schedule s z))

theorem purchases_meas (s : ℝ) : Measurable (purchases M f s) :=
  (measurable_of_countable (trace M f)).comp
    (along (f:=marks) (schedule_meas s) marks_meas)

theorem trace_omit {z : Seeds n} (hz : Fresh z) (s : ℝ) (x : Fin n) :
    trace M f (omitLabel x (record s z)) = purchases M f s (hide x z) := by
  rw [purchases,← schedule_filter hz (agrees_hide z x),← view_selected M f (agrees_hide z x)]
  simp only [view,record,marks,omitLabel,List.map_map,Function.comp_def,shown_hide]

theorem omit_invisible {z : Seeds n} {s : ℝ} (x : Fin n) (hx : x ∉ shown z s) :
    omitLabel x (record s z) = record s z := by
  rw [record,marks,omitLabel,List.map_map]
  apply List.map_congr_left
  intro a ha
  have hn : x ∉ shown z (time z a) := fun h => hx (shown_mono z (mem_plan.mp ha).2.2 h)
  simp [hn]

end
end Secretary.General.Forecast.Rings
