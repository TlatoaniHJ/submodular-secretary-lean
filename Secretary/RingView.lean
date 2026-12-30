import Secretary.RingGap

/-! Both replays can be computed from one unconditional list of clock marks.
In the omitted-label run the deleted label never becomes visible. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}

def agrees (z w : Seeds n) := ∀ t i, i ∈ shown w t → w i = z i

def keep (z w : Seeds n) (a : Slot n) := decide (a.1 ∈ shown w (time z a))

def view (z w : Seeds n) (l : List (Slot n)) : Record n :=
  l.map fun a => (shown w (time z a),a.1)

variable {s : ℝ} {z w : Seeds n} {a : Slot n}

theorem agrees.time_eq (hw : agrees z w) (ha : keep z w a = true) :
    time w a = time z a := by
  unfold time
  rw [hw _ _ (of_decide_eq_true ha)]

theorem agrees.mem (hw : agrees z w) :
    a ∈ schedule s w ↔ a ∈ plan s z ∧ keep z w a = true := by
  rw [mem_schedule,mem_plan]
  constructor
  · rintro ⟨hj,hb,ht⟩
    have he := hw _ _ (shown_mem.mpr hb)
    have hh : time w a = time z a := by rw [time,he]; rfl
    rw [he] at hj
    exact ⟨⟨hj,hh ▸ ht⟩,decide_eq_true (hh ▸ shown_mem.mpr hb)⟩
  rintro ⟨⟨hj,ht⟩,ha⟩
  have he : a.1 ∈ shown w (time z a) := of_decide_eq_true ha
  rw [hw.time_eq ha]
  exact ⟨by rw [hw _ _ he]; exact hj,shown_mem.mp he,ht⟩

theorem schedule_filter (hz : Fresh z) (hw : agrees z w) (s : ℝ) :
    (plan s z).filter (keep z w) = schedule s w := by
  have hp := (List.perm_ext_iff_of_nodup ((plan_nodup s z).filter (keep z w))
    (schedule_nodup s w)).mpr (by intro a; rw [List.mem_filter,hw.mem])
  refine hp.eq_of_pairwise (le:=earlier z) ?_ ((plan_order s z).filter _) ?_
  · intro a b ha hb hab hba
    by_contra hne
    exact hz.distinct (a:=b) (b:=a) (mem_plan.mp (hw.mem.mp hb).1).1
      (mem_plan.mp (List.mem_filter.mp ha).1).1 hne (le_antisymm hab hba)
  apply (chronological s w).imp_of_mem
  intro a b ha hb h
  unfold earlier at *
  rwa [hw.time_eq (hw.mem.mp ha).2,hw.time_eq (hw.mem.mp hb).2] at h

variable (M : Constraint n) (f : Objective n)

theorem run_view (hw : agrees z w) (l : List (Slot n)) :
    runList M f (view z w l) = (l.filter (keep z w)).foldl (step M f w) (∅,∅) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [view,List.map_append,List.map_singleton,run_snoc,List.filter_append,List.foldl_append]
    rw [view] at ih
    rw [ih]
    by_cases ha : keep z w a = true
    · have hm : a.1 ∈ shown w (time z a) := of_decide_eq_true ha
      simp [serve,ha,hm,step,hw.time_eq ha]
    have hn : a.1 ∉ shown w (time z a) := fun h => ha (decide_eq_true h)
    simp [serve,ha,hn]

theorem shown_hide (z : Seeds n) (x : Fin n) (t : ℝ) :
    shown (hide x z) t = (shown z t).erase x := by
  ext i
  rw [Finset.mem_erase,shown_mem,shown_mem]
  by_cases hi : i = x
  · have ht : horizon t < 2 :=
      (min_le_right _ freeze).trans_lt ((start_lt.2.2.1.trans start_lt.2.2.2).trans (by norm_num))
    simp [hi,hide,ht.not_ge]
  simp [hi,hide]

theorem agrees_hide (z : Seeds n) (x : Fin n) : agrees z (hide x z) := by
  intro t i hi
  rw [shown_hide,Finset.mem_erase] at hi
  exact Function.update_of_ne hi.1 _ _

theorem agrees_self (z : Seeds n) : agrees z z := fun _ _ _ => rfl

theorem replay_record (hz : Fresh z) (s : ℝ) :
    runList M f (record s z) = replay M f s z := by
  rw [replay,← schedule_filter hz (agrees_self z)]
  exact run_view M f (agrees_self z) _

theorem replay_omit (hz : Fresh z) (s : ℝ) (x : Fin n) :
    runList M f (omitLabel x (record s z)) = replay M f s (hide x z) := by
  rw [replay,← schedule_filter hz (agrees_hide z x),← run_view M f (agrees_hide z x)]
  simp only [view,record,marks,omitLabel,List.map_map,Function.comp_def,shown_hide]

theorem shadow_mean (x : Fin n) (s : ℝ) {g : Seeds n → State n → ℝ}
    (hm : ∀ q, Measurable (fun z => g z q))
    (hb : ∀ z (a : Slot n), g (remove a.1 a.2 z) = g z)
    (hn : ∀ z q, 0 ≤ g z q) :
    (∫ z, g z (shadow M f x (record s z)) ∂joint n) =
      ∫ z, g z (replay M f s (hide x z)) ∂joint n := by
  refine (adaptive_integral (reassign_adaptive M f x)
    (g:=fun z l => g z (runList M f (omitLabel x l))) (fun _ => hm _)
    (fun z a => by rw [hb z a]) (fun _ _ => hn _ _) s).trans ?_
  exact integral_congr_ae (fresh.mono fun z hz => congrArg (g z) (replay_omit M f hz s x))

end
end Secretary.General.Forecast.Rings
