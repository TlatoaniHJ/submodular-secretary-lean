import Secretary.StopUnit

/-! Exact drift of the normalized reward between stops. -/
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

theorem normalized_cancel (k : ℕ) (l : List Stop) (t : ℝ) (c : ℕ) :
    (c:ℝ) * normalized k l t c = k * (moments k (plain k) l t c).2 := by
  by_cases hc : c = 0
  · subst c
    have h := moment_bounds k l t 0
    have he : (moments k (plain k) l t 0).2 = 0 :=
      le_antisymm (by simpa using h.2) h.1
    simp [he]
  unfold normalized
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (c:ℝ) ≠ 0)]

theorem normalized_deriv (k : ℕ) (l : List Stop) (c : ℕ) {t : ℝ}
    (ht : 0 < t) (hl : ∀ e ∈ l, e.time < t) :
    HasDerivAt (fun s => normalized k l s c)
      ((((c-1:ℕ):ℝ) * normalized k l t (c-1) - c * normalized k l t c) / t) t := by
  have h := curve_deriv l _ (position_depends k (plain k) l Prod.snd) c ht hl
  by_cases hc : c = 0
  · simpa [hc,normalized] using hasDerivAt_const t (0:ℝ)
  rw [normalized_cancel,normalized_cancel]
  convert h.const_mul ((k:ℝ)/c) using 1
  · rfl
  simp only [moments]
  field_simp

theorem plain_moments_snoc (k : ℕ) (l : List Stop) (e : Stop) (he : 0 < e.time) (c : ℕ) :
    moments k (plain k) (l ++ [e]) e.time c =
      stepPair k e c (moments k (plain k) l e.time c) := by
  by_cases h : l = []
  · subst l
    rw [List.nil_append,moments_first k _ e he,moments_nil]
    rfl
  exact moments_next _ _ _ _ h he _

theorem normalized_snoc (hk : 0 < k) (l : List Stop) (e : Stop) (he : 0 < e.time)
    {c : ℕ} (hc : 0 < c) :
    normalized k (l ++ [e]) e.time c =
      (1 - 1 / (max c e.rank : ℕ)) * normalized k l e.time c +
        survivor l / (max c e.rank : ℕ) := by
  unfold normalized
  rw [plain_moments_snoc _ _ _ he]
  simp only [stepPair,update,hc.ne',ite_false,moment_survivor]
  have h : 0 < max c e.rank := hc.trans_le (le_max_left _ _)
  field_simp


end
end Secretary.RankStop
