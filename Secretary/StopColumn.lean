import Secretary.StopInflow

/-! Columns for a fixed list of stops, and the action on columns
between and at stops. -/
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def readColumn (k : ℕ) (l : List Stop) (t : ℝ) (z : Column k) : ℝ :=
  if z.val = 0 then 1 else if z.val = 1 then survivor l else normalized k l t (z.val-1)

def countDrift (x : Column k → ℝ) (z : Column k) : ℝ :=
  let c := z.val - 1
  (c-1:ℕ) * x (before z) - c * x z

def inflow (L : ℕ) (t : ℝ) (x : Column k → ℝ) (z : Column k) : ℝ :=
  let c := z.val - 1
  let g := min c L
  if z.val = 0 then L * x 0
  else if z.val = 1 then (L-1:ℕ) * x 1 + (if L = 0 then 0 else (1-t) * x 0)
  else ((L*c-g:ℕ) * x z + g * x 1) / c

theorem column_bounds (k : ℕ) (l : List Stop) (t : ℝ) (z : Column k) :
    readColumn k l t z ∈ Set.Icc (0:ℝ) 1 := by
  unfold readColumn
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · exact survivor_bounds l
  · exact normalized_bounds _ _ _ _

theorem column_inflow (hk : 0 < k) (l : List Stop) (e : Stop) (he : 0 < e.time)
    (z : Column k) :
    e.rank * readColumn k (l ++ [e]) e.time z = inflow e.rank e.time (readColumn k l e.time) z := by
  have h1 : (1 : Column k).val = 1 := rfl
  simp only [inflow,readColumn,Fin.val_zero,h1,one_ne_zero,ite_false,ite_true,
    e.pos.ne',mul_one]
  split_ifs with hz ho
  · simp
  · exact survivor_inflow l e
  · exact normalized_inflow hk l e he (by omega)

theorem previous_column (k : ℕ) (l : List Stop) (t : ℝ) (z : Column k) :
    (z.val-1-1:ℕ) * readColumn k l t (before z) =
      (z.val-1-1:ℕ) * normalized k l t (z.val-1-1) := by
  by_cases h : z.val ≤ 2
  · simp [show z.val-1-1 = 0 by omega]
  · simp only [readColumn,before,show z.val-1 ≠ 0 by omega,
      show z.val-1 ≠ 1 by omega,ite_false]

theorem column_deriv (k : ℕ) (l : List Stop) (z : Column k) {t : ℝ}
    (ht : 0 < t) (hl : ∀ e ∈ l, e.time < t) :
    HasDerivAt (fun s => readColumn k l s z) (countDrift (readColumn k l t) z / t) t := by
  simp only [countDrift, previous_column]
  simp only [readColumn]
  split_ifs with h0 h1
  · simpa [h0] using hasDerivAt_const t (1:ℝ)
  · simpa [h1] using hasDerivAt_const t (survivor l)
  · exact normalized_deriv k l _ ht hl

theorem last_column (hk : 0 < k) (l : List Stop) :
    readColumn k l 1 (lastColumn k) = scheduleScalar l k := by
  simp [readColumn,lastColumn,hk.ne',normalized_terminal hk]


end
end Secretary.RankStop
