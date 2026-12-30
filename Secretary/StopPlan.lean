import Secretary.MarkFees

/-! Calendar thinning. Use a constant rate k divided by the sampling
cutoff, then retain an event with probability rank / (rate * time).
The definition also covers the grids used by the refined calendars. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)

structure Plan (k : ℕ) where
  den : ℕ
  first : ℕ
  pos : 0 < first
  lt : first < den
  row : ℕ → Row k → ℕ
  bound : ∀ i j, row i j ≤ k
  done : ∀ i, row i ⟨k,Nat.lt_succ_self _⟩ = 0

def ordinaryPlan (hk : 25 ≤ k) : Plan k where
  den := gridSize k
  first := firstTick k
  pos := (firstTick_bounds k).1
  lt := (firstTick_bounds k).2
  row := ranks k
  bound := ranks_le k
  done := fun i => ranks_end k i hk

variable (p : Plan k)

def cutoffTime := tick p.den p.first

theorem cutoffTime_pos : 0 < cutoffTime p := by
  have := p.pos
  have := p.pos.trans p.lt
  unfold cutoffTime tick
  positivity

theorem cutoffTime_lt : cutoffTime p < 1 := by
  have h := p.pos.trans p.lt
  exact (div_lt_one (by positivity : (0:ℝ) < p.den)).mpr (by exact_mod_cast p.lt)

def intensityCap : ℝ≥0 := ⟨(k:ℝ)/cutoffTime p,
  div_nonneg (Nat.cast_nonneg _) (cutoffTime_pos p).le⟩

def cellIndex (t : ℝ) := ⌈t * p.den⌉₊ - 1

theorem cellIndex_eq {i : ℕ} {t : ℝ} (ht : t ∈ Ioc (tick p.den i) (tick p.den (i+1))) :
    cellIndex p t = i := by
  have hd : (0:ℝ) < p.den := by exact_mod_cast p.pos.trans p.lt
  have he : ⌈t * p.den⌉₊ = i+1 :=
    (Nat.ceil_eq_iff (by omega)).mpr ⟨(div_lt_iff₀ hd).mp ht.1,(le_div_iff₀ hd).mp ht.2⟩
  rw [cellIndex,he,Nat.succ_sub_one]

def stopRank (l : List Stop) (t : ℝ) := rowRank (p.row (cellIndex p t)) l

theorem stopRank_le (l : List Stop) (t : ℝ) : stopRank p l t ≤ k := by
  unfold stopRank rowRank
  split
  · exact p.bound _ _
  · exact Nat.zero_le _

theorem stopRank_active (l : List Stop) (t : ℝ) (h : 0 < stopRank p l t) : l.length < k := by
  unfold stopRank rowRank at h
  split at h
  next he =>
    apply lt_of_le_of_ne he
    intro hh
    rw [show (⟨l.length,Nat.lt_succ_of_le he⟩ : Row k) = ⟨k,Nat.lt_succ_self _⟩
      from Fin.ext hh,p.done] at h
    omega
  next => omega

def keepProb (l : List Stop) (t : ℝ) :=
  (stopRank p l t : ℝ) / ((intensityCap p:ℝ) * t)

theorem keepProb_bounds (hk : 0 < k) (l : List Stop) {t : ℝ} (ht : cutoffTime p < t) :
    keepProb p l t ∈ Icc (0:ℝ) 1 := by
  have hc := cutoffTime_pos p
  have hp : (0:ℝ) < (intensityCap p:ℝ) := div_pos (by positivity) hc
  have h := hc.trans ht
  refine ⟨div_nonneg (by positivity) (by positivity),(div_le_one (mul_pos hp h)).mpr ?_⟩
  calc
    _ ≤ (k:ℝ) := by exact_mod_cast stopRank_le p l t
    _ = (intensityCap p:ℝ) * cutoffTime p := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.le hp.le

theorem keepProb_rate (hk : 0 < k) (l : List Stop) (t : ℝ) :
    (intensityCap p:ℝ) * keepProb p l t = (stopRank p l t:ℝ) / t := by
  have hp : (0:ℝ) < (intensityCap p:ℝ) := div_pos (by positivity) (cutoffTime_pos p)
  rw [keepProb,← div_div,← mul_div_assoc,mul_div_cancel₀ _ hp.ne']


end
end Secretary.RankStop
