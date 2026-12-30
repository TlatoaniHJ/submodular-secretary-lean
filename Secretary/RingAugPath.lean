import Secretary.RingAugMean

/-! Telescoping the two potentials over the remaining visible marks.
Filtering out invisible marks preserves the full purchase history. -/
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

variable {s t : ℝ} {z : Seeds n} {O : Items n} {d : Fin n → ℝ}

theorem marks_run {l : List (Slot n)} (h : ∀ a ∈ l, a ∈ schedule t z) :
    runList M f (marks z l) = l.foldl (step M f z) (∅,∅) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    have hm := (shown_mem (i:=a.1) (z:=z) (t:=time z a)).mpr
      (mem_schedule.mp (h a (by simp))).2.1
    have h' := ih (fun i hi => h i (by simp [hi]))
    rw [show marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] by simp [marks],
      run_snoc,h',List.foldl_append]
    simp [step,serve,hm]

theorem marks_trace (hz : Fresh z) (s : ℝ) :
    trace M f (marks z (schedule s z)) = trace M f (record s z) := by
  have h := view_selected M f (agrees_self z) (plan s z)
  rw [schedule_filter hz (agrees_self z)] at h
  exact h.symm

theorem augCorr_trace (hz : Fresh z) (s : ℝ) (b : Bool) (T U : Items n) :
    augCorr M f O d b (marks z (schedule s z)) T U = augCorr M f O d b (record s z) T U := by
  have h := marks_trace M f hz s
  have he : runList M f (marks z (schedule s z)) = runList M f (record s z) :=
    congrArg Prod.fst h
  simp only [augCorr,correction,live,held,locked,stored,observed,← buyers_eq,h,he]

variable {f}

theorem aug_suffix (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hz : Fresh z) (ht : t ≤ 1) (b : Bool)
    (l r : List (Slot n)) (hl : schedule t z = l ++ r) (hs : ∀ a ∈ r, s < time z a) :
    augWorth M f O d (runList M f (marks z l)) (shown z t) (suffixOptions O r) -
      augCorr M f O d b (marks z l) (shown z t) (suffixOptions O r) ≤
      augValue M f O d t t z - augCorr M f O d b (record t z) (shown z t) (options O t t z) +
        (∑ a ∈ r.toFinset, postedAt M f O s t (heightFee M f O d) z a) +
        ∑ a ∈ r.toFinset, postedAt M f O s t (orderedFee M f O d) z a := by
  induction r generalizing l with
  | nil =>
    rw [List.append_nil] at hl
    have he : suffixOptions O [] = options O t t z := by
      ext i
      simp [suffixOptions,options,quiet,avoids,active]
    rw [← hl,augCorr_trace M f hz,marks_run M f (t:=t) (fun _ h => h)]
    simp [augValue,replay,he]
  | cons a r ih =>
    have hn := schedule_nodup t z
    rw [hl,List.nodup_append] at hn
    have hne : a ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn.2.1).1
    have hpre : schedule t z = (l ++ [a]) ++ r := by simpa using hl
    have hp := chronological t z
    rw [hpre,List.pairwise_append] at hp
    have hg := growing_marks z _ hp.1
    have hm : marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] := by
      simp [marks]
    rw [hm] at hg
    have ha : a ∈ schedule t z := by rw [hl]; simp
    have hk := aug_integrated M hf hd ho (suffixOptions O r) b hg
      (shown_mono z (mem_schedule.mp ha).2.2.2) (shown_mem.mpr (mem_schedule.mp ha).2.1)
    have he := ih (l ++ [a]) hpre (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    rw [hm] at he
    have hx := hs a (by simp)
    rw [suffixOptions_cons,List.toFinset_cons,Finset.sum_insert hne,Finset.sum_insert hne,
      postedAt_eq M f O _ hz ht hl hx,postedAt_eq M f O _ hz ht hl hx,
      ← marks_run M f (l:=l) (t:=t) (fun j hj => by rw [hl]; simp [hj])]
    dsimp only at hk
    linarith only [he,hk]

theorem aug_path (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hz : Fresh z) (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) (b : Bool) :
    augValue M f O d s t z - augCorr M f O d b (record s z) (shown z t) (options O s t z) ≤
      augValue M f O d t t z - augCorr M f O d b (record t z) (shown z t) (options O t t z) +
        heightSpend M f O d (afterDate s) t z + orderedSpend M f O d (afterDate s) t z := by
  obtain ⟨r,hr⟩ := schedule_prefix z h
  have hh := schedule_suffix hr.symm
  have he := aug_suffix M hf hd ho hz ht b _ _ hr.symm (s:=s) (fun j hj => ((hh j).mp hj).2)
  rw [suffixOptions_eq O hs hh,augCorr_trace M f hz,
    marks_run M f (t:=s) (fun _ h => h)] at he
  exact he.trans (add_le_add (add_le_add le_rfl
    (postedAt_le M f O _ (heightFee_bounded M f O d t) s _ _ hr.symm))
    (postedAt_le M f O _ (orderedFee_bounded M f O d t) s _ _ hr.symm))

end
end Secretary.General.Forecast.Rings
