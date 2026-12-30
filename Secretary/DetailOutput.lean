import Secretary.DetailStep

/-! End-to-end comparison of the finite refined computation with
the profile guarantee for the online policy. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

theorem detailSeries_eq (F : (Address k → ℕ) → Address k → ℕ) (x : Address k → ℕ)
    (Q τ r : ℕ) : detailSeries F x Q τ r = partialSum packDetails F x Q τ r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [detailSeries,partialSum,ih]

variable (d : Detail k) (p : Plan k) {Q B : ℕ}

theorem detailCell_eq (l : Row k → ℕ) (Q B D r : ℕ) (x : Address k → ℕ) :
    detailCell d l Q B D r x = integerCell (detailStep d l B D) x Q B (B+1) (2*k) r := by
  rw [← computeCell_eq packDetails _ _ _ packDetails_eq]
  simp only [detailCell,computeCell]
  rw [show (Vector.ofFn l).get = l from funext (Vector.get_ofFn l),detailSeries_eq]

theorem detailCell_lower (hk : 0 < k) (hQ : 0 < Q)
    (ha : p.first ≤ B) (hb : B < p.den) (r : ℕ)
    {x : Address k → ℕ} (hx : vector Q x ≤ detailMean d p (tick p.den B)) :
    vector Q (detailCell d (p.row B) Q B p.den r x) ≤ detailMean d p (tick p.den (B+1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := tick_bounds p ha hb
  have h₀ := (cutoffTime_pos p).trans_le h₁
  rw [detailCell_eq]
  exact integerCell_lower _ _ hQ (p.pos.trans_le ha) (Nat.lt_succ_self B) (p.pos.trans p.lt)
    (detail_mono d (p.row B) ⟨h₀.le,h₂.trans h₃⟩ h₃)
    (detailStep_lower d Q _ hb) (detail_flow d p hk ha hb) hx r

theorem detailRun_lower (hk : 0 < k) (hQ : 0 < Q) (r : ℕ → ℕ)
    (m : ℕ) (hm : p.first + m ≤ p.den) :
    vector Q (detailRun d Q p.den p.first p.row r m) ≤
      detailMean d p (tick p.den (p.first+m)) := by
  induction m with
  | zero => rw [detailRun,Nat.add_zero,detail_start d p hQ]
  | succ m ih =>
    rw [Nat.add_succ,detailRun]
    exact detailCell_lower d p hk hQ (Nat.le_add_right _ _) (by omega) _
      (ih (by omega))

theorem detailOutput_lower (hk : 0 < k) (hQ : 0 < Q) (r : ℕ → ℕ) :
    units Q (detailOutput d Q p.den p.first p.row r) ≤ planRate p d.u d.a d.v := by
  have hd : (p.den:ℝ) ≠ 0 := by exact_mod_cast (p.pos.trans p.lt).ne'
  have h := detailRun_lower d p hk hQ r (p.den-p.first) (by have := p.lt; omega)
  rw [Nat.add_sub_of_le p.lt.le,tick,div_self hd] at h
  rw [planRate_eq d p]
  unfold detailOutput units
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
    Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => h (j,finalGain k)


end
end Secretary.RankStop
