import Secretary.StopShift

/-! Put a fixed schedule into the row indexed by its length. This
accounts for the indicator of the stop count in the averaged system. -/
open Set
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def sampleRow (k : ℕ) (l : List Stop) (t : ℝ) (i : Slot k) :=
  if i.1.val = l.length then readColumn k l t i.2 else 0

def aging (x : Slot k → ℝ) (i : Slot k) := countDrift (rowAt x i.1) i.2

theorem sampleRow_bounds (k : ℕ) (l : List Stop) (t : ℝ) (i : Slot k) :
    sampleRow k l t i ∈ Icc (0:ℝ) 1 := by
  unfold sampleRow
  split
  · exact column_bounds _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem sampleRow_deriv (k : ℕ) (l : List Stop) (i : Slot k) {t : ℝ}
    (ht : 0 < t) (hl : ∀ e ∈ l, e.time < t) :
    HasDerivAt (fun s => sampleRow k l s i) (aging (sampleRow k l t) i / t) t := by
  by_cases h : i.1.val = l.length
  · simpa only [sampleRow,h,ite_true,aging,rowAt,countDrift] using column_deriv k l i.2 ht hl
  · simpa [sampleRow,h,aging,rowAt,countDrift] using hasDerivAt_const t (0:ℝ)

theorem sampleRow_sum (hk : 0 < k) (l : List Stop) (hl : l.length ≤ k) :
    (∑ j : Row k, sampleRow k l 1 (j,lastColumn k)) = scheduleScalar l k := by
  let j : Row k := ⟨l.length,Nat.lt_succ_of_le hl⟩
  rw [Finset.sum_eq_single j]
  · simp [sampleRow,j,last_column hk]
  · intro z _ hz
    simp [sampleRow,show z.val ≠ l.length from fun e => hz (Fin.ext e)]
  · simp

theorem sampleRow_start (k : ℕ) (t : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    sampleRow k [] t = vector Q (gridStart Q) := by
  ext i
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hz : survivor [] = 1 := rfl
  by_cases hj : i.1.val = 0
  · by_cases h0 : i.2.val = 0
    · simp [sampleRow,readColumn,hj,h0,vector,gridStart,units,hp.ne']
    by_cases h1 : i.2.val = 1
    · simp [sampleRow,readColumn,hj,h1,hz,vector,gridStart,units,hp.ne']
    simp [sampleRow,readColumn,hj,h0,h1,vector,gridStart,units,normalized,moments_nil,
      show ¬i.2.val ≤ 1 by omega]
  · simp [sampleRow,vector,gridStart,units,hj]

theorem inflow_zero (L : ℕ) (t : ℝ) (z : Column k) :
    inflow L t 0 z = 0 := by
  simp [inflow]

theorem inflow_off (x : Column k → ℝ) (t : ℝ) (z : Column k) :
    inflow 0 t x z = 0 := by
  simp [inflow]


end
end Secretary.RankStop
