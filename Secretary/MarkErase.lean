import Secretary.MarkList

/-! Remove one point from a finite array and retain its original
index in the sum over marked points. -/
open MeasureTheory
namespace Secretary.RankStop
noncomputable section
variable {α β Ω : Type} [MeasurableSpace α] [Inhabited α] [MeasurableSpace β] [MeasurableSpace Ω]

open scoped ENNReal
theorem erase_meas {l : Ω → List α} (hl : Measurable l) (j : ℕ) :
    Measurable (fun ω => (l ω).eraseIdx j) := by
  refine list_recursion hl (fun _ v => v.eraseIdx j)
    (fun v => ∀ i, Measurable (fun ω => (v ω).eraseIdx i)) ?_ ?_ (fun _ h => h j)
  · intro i
    exact measurable_const
  · intro a v ha hv ih i
    cases i with
    | zero => exact hv
    | succ i => exact cons_meas ha (ih i)

omit [MeasurableSpace α] [Inhabited α] in
theorem erase_ofFn {n : ℕ} (v : Fin (n+1) → α) (j : Fin (n+1)) :
    (List.ofFn v).eraseIdx j = List.ofFn (fun i => v (j.succAbove i)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx,j.isLt]
  intro i hi hj
  have h : i < n := by simpa using hj
  rw [List.getElem_eraseIdx hi]
  split <;> rw [List.getElem_ofFn,List.getElem_ofFn]
  next he =>
    rw [Fin.succAbove_of_castSucc_lt _ _ he]
    rfl
  next he =>
    rw [Fin.succAbove_of_le_castSucc _ _ (show j ≤ (⟨i,h⟩ : Fin n).castSucc from Nat.le_of_not_gt he)]
    rfl

def markSum (F : List α → α → ℝ≥0∞) (l : List α) :=
  ∑ j ∈ Finset.range l.length, F (l.eraseIdx j) (l[j]?.getD default)

variable {F : List α → α → ℝ≥0∞}

theorem markSum_meas (hf : Measurable (Function.uncurry F)) : Measurable (markSum F) :=
  select_nat (length_meas measurable_id) (fun l n =>
    ∑ j ∈ Finset.range n, F (l.eraseIdx j) (l[j]?.getD default)) fun _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        hf.comp ((erase_meas measurable_id j).prodMk (entry_meas measurable_id j))

omit [MeasurableSpace α] in
theorem markSum_ofFn (F : List α → α → ℝ≥0∞) {n : ℕ} (v : Fin (n+1) → α) :
    markSum F (List.ofFn v) =
      ∑ j : Fin (n+1), F (List.ofFn (fun i => v (j.succAbove i))) (v j) := by
  rw [markSum,List.length_ofFn,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [erase_ofFn,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]
  rfl


end
end Secretary.RankStop
