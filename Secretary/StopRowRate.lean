import Secretary.StopRow

/-! The generator evaluated on a single schedule. A stop moves the
entire contribution to the next row, and a zero rank causes no jump. -/
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def rowRank (r : Row k → ℕ) (l : List Stop) :=
  if h : l.length ≤ k then r ⟨l.length, Nat.lt_succ_of_le h⟩ else 0

theorem rowRank_eq (r : Row k → ℕ) (l : List Stop) (j : Row k) (hj : j.val = l.length) :
    rowRank r l = r j := by
  have h : l.length ≤ k := hj ▸ Nat.le_of_lt_succ j.isLt
  simp only [rowRank,h,dite_true]
  exact congrArg r (Fin.ext hj.symm)

theorem row_loss (r : Row k → ℕ) (l : List Stop) (t : ℝ) (i : Slot k) :
    (r i.1 : ℝ) * sampleRow k l t i = rowRank r l * sampleRow k l t i := by
  by_cases h : i.1.val = l.length
  · rw [rowRank_eq _ _ _ h]
  · simp [sampleRow,h]

theorem row_entry (r : Row k → ℕ) (l : List Stop) (t : ℝ) (i : Slot k) :
    inflow (incoming r i.1) t (rowAt (sampleRow k l t) (before i.1)) i.2 =
      if i.1.val = l.length+1 then inflow (rowRank r l) t (readColumn k l t) i.2 else 0 := by
  by_cases h0 : i.1.val = 0
  · simp [incoming,h0,inflow_off]
  simp only [incoming,h0,ite_false]
  by_cases h : i.1.val = l.length+1
  · have he : (before i.1).val = l.length := by simp [before,h]
    simp only [h,ite_true,rowRank_eq _ _ _ he]
    congr 1
    ext z
    simp [rowAt,sampleRow,he]
  · have he : (before i.1).val ≠ l.length := by simp only [before]; omega
    simp only [h,ite_false,show rowAt (sampleRow k l t) (before i.1) = 0 by
      ext z
      simp [rowAt,sampleRow,he]]
    exact inflow_zero _ _ _

theorem sampleRate_jump (hk : 0 < k) (r : Row k → ℕ) (l : List Stop)
    (e : Stop) (he : 0 < e.time) (hr : rowRank r l = e.rank) (i : Slot k) :
    changeRate r e.time (sampleRow k l e.time) i =
      aging (sampleRow k l e.time) i + e.rank *
        (sampleRow k (l ++ [e]) e.time i - sampleRow k l e.time i) := by
  rw [changeRate,row_loss,row_entry,hr,← column_inflow hk l e he,aging]
  have hv : (e.rank:ℝ) * sampleRow k (l ++ [e]) e.time i =
      if i.1.val = l.length+1 then
        (e.rank:ℝ) * readColumn k (l ++ [e]) e.time i.2 else 0 := by
    simp [sampleRow,mul_ite]
  rw [← hv]
  ring

theorem sampleRate_idle (r : Row k → ℕ) (l : List Stop)
    (t : ℝ) (hr : rowRank r l = 0) (i : Slot k) :
    changeRate r t (sampleRow k l t) i = aging (sampleRow k l t) i := by
  rw [changeRate,row_loss,row_entry,hr,aging]
  simp [inflow_off]


end
end Secretary.RankStop
