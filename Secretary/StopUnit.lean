import Secretary.StopNormalize

/-! The normalized reward is in the unit interval, pathwise before
averaging and also after averaging over the core births. -/
open MeasureTheory Set
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

theorem update_bounds (e : Stop) (c : ℕ) {d x r b : ℝ}
    (hd : d ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (0:ℝ) b) (hr : r ∈ Icc (0:ℝ) b) :
    update e c d x r ∈ Icc (0:ℝ) b := by
  have hu : update e c d 0 0 = 0 := by simp [update]
  have hb : update e c d b b ≤ b := by
    unfold update
    split
    · exact le_rfl
    · have h : d*b ≤ b := mul_le_of_le_one_left (hr.1.trans hr.2) hd.2
      apply (add_le_add_right (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) _).trans
      exact le_of_eq (by ring)
  exact ⟨hu.symm.le.trans (update_mono e c hd.1 hx.1 hr.1),
    (update_mono e c hd.1 hx.2 hr.2).trans hb⟩

theorem plain_bounds (k c : ℕ) (g : ℝ → ℕ) (hg : ∀ t, g t ≤ c) (l : List Stop) :
    (positions k (plain k) g l).2 ∈ Icc (0:ℝ) ((c:ℝ)/k) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨le_rfl, by change (0:ℝ) ≤ _; positivity⟩
  | append_singleton l e ih =>
    rw [plain_snoc]
    apply update_bounds _ _ _ ih
    · exact ⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hg _) (Nat.cast_nonneg k)⟩
    · rw [plain_survivor]
      exact survivor_bounds l

theorem moment_bounds (k : ℕ) (l : List Stop) (t : ℝ) (c : ℕ) :
    (moments k (plain k) l t c).2 ∈ Icc (0:ℝ) ((c:ℝ)/k) := by
  let g := fun b : Fin c → ℝ => (positions k (plain k) (counts t b) l).2
  have h (b : Fin c → ℝ) : g b ∈ Icc (0:ℝ) ((c:ℝ)/k) := by
    apply plain_bounds
    intro s
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hi : Integrable g (Residual.birthLaw c) :=
    curve_integrable l _ (position_depends k (plain k) l Prod.snd) t c
  change (∫ b, g b ∂(Residual.birthLaw c)) ∈ Icc (0:ℝ) ((c:ℝ)/k)
  exact ⟨integral_nonneg (fun b => (h b).1), by
    simpa using integral_mono hi (integrable_const ((c:ℝ)/k)) (fun b => (h b).2)⟩

theorem normalized_bounds (k : ℕ) (l : List Stop) (t : ℝ) (c : ℕ) :
    normalized k l t c ∈ Icc (0:ℝ) 1 := by
  have h := moment_bounds k l t c
  have hn : (0:ℝ) ≤ (k:ℝ)/c := by positivity
  refine ⟨mul_nonneg hn h.1, (mul_le_mul_of_nonneg_left h.2 hn).trans ?_⟩
  by_cases hc : c = 0
  · simp [hc]
  rw [div_mul_div_cancel₀ (by positivity : (c:ℝ) ≠ 0)]
  by_cases hk : k = 0
  · simp [hk]
  rw [div_self (by positivity : (k:ℝ) ≠ 0)]


end
end Secretary.RankStop
