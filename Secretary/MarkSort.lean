import Secretary.MarkFold

/-! Sort events by time. For pairwise distinct dates every
permutation gives the same ordered list. -/
open MeasureTheory
namespace Secretary.RankStop
noncomputable section
variable {α β Ω : Type} [MeasurableSpace α] [Inhabited α] [MeasurableSpace β] [MeasurableSpace Ω]

def dated (a b : ℝ × α) : Prop := a.1 ≤ b.1

instance : DecidableRel (dated (α := α)) := fun a b => inferInstanceAs (Decidable (a.1 ≤ b.1))
instance : Std.Total (dated (α := α)) := ⟨fun _ _ => le_total _ _⟩
instance : IsTrans (ℝ × α) dated := ⟨fun _ _ _ => le_trans⟩

def timeSort (w : Events α) := w.insertionSort dated

def earlierMarks (w : Events α) (t : ℝ) := timeSort (w.filter (fun e => e.1 < t))

variable {l : Ω → Events α}

theorem timeInsert_meas (hl : Measurable l) {e : Ω → ℝ × α} (he : Measurable e) :
    Measurable (fun ω => (l ω).orderedInsert dated (e ω)) := by
  let g := fun (ω : Ω) (w : Events α) => w.orderedInsert dated (e ω)
  refine list_recursion hl g (fun v => Measurable (fun ω => g ω (v ω)))
    (cons_meas he measurable_const) ?_ (fun _ h => h)
  intro a v ha hv ih
  simp only [g,List.orderedInsert_cons]
  exact Measurable.ite (measurableSet_le he.fst ha.fst)
    (cons_meas he (cons_meas ha hv)) (cons_meas ha ih)

theorem timeSort_meas (hl : Measurable l) :
    Measurable (fun ω => timeSort (l ω)) := by
  refine list_recursion hl (fun _ v => timeSort v)
    (fun v => Measurable (fun ω => timeSort (v ω))) measurable_const ?_ (fun _ h => h)
  exact fun _ _ ha _ ih => timeInsert_meas ih ha

theorem earlierMarks_meas (hl : Measurable l) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => earlierMarks (l ω) (t ω)) :=
  timeSort_meas (select_meas hl (fun ω e => e.1 < t ω) (fun _ he => measurableSet_lt he.fst ht))

omit [Inhabited α] [MeasurableSpace α] in
theorem timeSort_strict {w : Events α} (hw : (w.map Prod.fst).Nodup) :
    (timeSort w).Pairwise (fun e d => e.1 < d.1) := by
  have hp : ((timeSort w).map Prod.fst).Nodup :=
    ((List.perm_insertionSort dated w).map Prod.fst).nodup_iff.mpr hw
  have he := List.pairwise_map.mp hp
  exact ((List.pairwise_insertionSort dated w).and he).imp
    (fun h => lt_of_le_of_ne h.1 h.2)

omit [Inhabited α] [MeasurableSpace α] in
theorem earlierMarks_sorted {w : Events α} (hw : (w.map Prod.fst).Nodup) (t : ℝ) :
    earlierMarks w t = (timeSort w).filter (fun e => e.1 < t) := by
  have hh : (List.map Prod.fst (w.filter (fun e => e.1 < t))).Nodup := by
    exact hw.sublist ((List.filter_sublist (l := w) (p := fun e => e.1 < t)).map Prod.fst)
  have hp := List.perm_insertionSort dated w
  refine List.Perm.eq_of_pairwise ?_ (timeSort_strict hh)
    ((timeSort_strict hw).filter _) ?_
  · exact fun _ _ _ _ he he' => absurd he (not_lt.mpr he'.le)
  · exact (List.perm_insertionSort dated _).trans (hp.filter _).symm

omit [Inhabited α] [MeasurableSpace α] in
theorem earlierMarks_erase (w : Events α) (j : ℕ) (hj : j < w.length) :
    earlierMarks (w.eraseIdx j) w[j].1 = earlierMarks w w[j].1 := by
  rw [List.eraseIdx_eq_take_drop_succ,earlierMarks,List.filter_append,earlierMarks]
  congr 1
  conv_rhs => arg 2; rw [← List.take_append_drop (j+1) w,← List.take_concat_get' w j hj]
  simp only [List.filter_append]
  simp


end
end Secretary.RankStop
