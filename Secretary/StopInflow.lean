import Secretary.StopNormalizedDrift

/-! The jump multiplied by the old row's rate has the coefficients
of the incoming terms in the ordinary calendar matrix. -/
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

theorem survivor_inflow (l : List Stop) (e : Stop) :
    (e.rank:ℝ) * survivor (l ++ [e]) =
      (e.rank-1:ℕ) * survivor l + (1-e.time) := by
  have h := e.pos
  rw [survivor_snoc,remaining,surv,Nat.cast_sub h,Nat.cast_one]
  field_simp

theorem ratio_min {c L : ℕ} (hc : 0 < c) :
    (L:ℝ) / (max c L : ℕ) = (min c L : ℕ) / (c:ℝ) := by
  rcases le_total c L with h | h
  · rw [max_eq_right h,min_eq_left h]
    have := hc.trans_le h
    rw [div_self (by positivity : (L:ℝ) ≠ 0),div_self (by positivity : (c:ℝ) ≠ 0)]
  · rw [max_eq_left h,min_eq_right h]

theorem normalized_inflow (hk : 0 < k) (l : List Stop) (e : Stop) (he : 0 < e.time)
    {c : ℕ} (hc : 0 < c) :
    (e.rank:ℝ) * normalized k (l ++ [e]) e.time c =
      ((e.rank*c-min c e.rank:ℕ) * normalized k l e.time c +
        (min c e.rank:ℕ) * survivor l) / c := by
  have h : min c e.rank ≤ e.rank*c :=
    (min_le_right _ _).trans (Nat.le_mul_of_pos_right _ hc)
  rw [normalized_snoc hk l e he hc,Nat.cast_sub h,Nat.cast_mul]
  have h' := ratio_min (L := e.rank) hc
  calc
    _ = ((e.rank:ℝ) - e.rank / (max c e.rank : ℕ)) * normalized k l e.time c +
        ((e.rank:ℝ) / (max c e.rank : ℕ)) * survivor l := by ring
    _ = _ := by rw [h']; field_simp


end
end Secretary.RankStop
