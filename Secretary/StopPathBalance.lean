import Secretary.StopPieces

/-! The pathwise increment is the integral of the drift plus the
sum of changes charged to individual events in the half-open interval. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Observation k) {a b : ℝ}

theorem path_balance (w : Events ℝ) (hw : w.Pairwise (fun e d => e.1 < d.1))
    (ha : 0 < a) (hab : a ≤ b) :
    i.read (upto p w b) b - i.read (upto p w a) a =
      (∫ t in a..b, drift p i w t) + feesInOrder (charge p i a b) w := by
  induction w using List.reverseRecOn with
  | nil => exact balance_past p i [] ha hab (by simp)
  | append_singleton w e ih =>
    obtain ⟨hs,_,he⟩ := List.pairwise_append.mp hw
    have hd : ∀ y ∈ w, y.1 < e.1 := fun y hy => he y hy e (by simp)
    have h₁ : ∀ y ∈ w, y.1 ≤ e.1 := fun y hy => (hd y hy).le
    have h₂ : ∀ y ∈ w ++ [e], y.1 ≤ e.1 := by
      simpa only [List.forall_mem_append,List.forall_mem_singleton,le_refl,and_true] using h₁
    by_cases hl : e.1 ≤ a
    · exact balance_past p i _ ha hab (fun y hy => (h₂ y hy).trans hl)
    have hae := lt_of_not_ge hl
    rw [fees_append _ w e hd,upto_append p w e hae]
    by_cases hr : b < e.1
    · rw [drift_before p i w e hab hr.le,upto_append p w e hr]
      simpa [charge,hr.not_ge] using ih hs
    have heb := le_of_not_gt hr
    have hsplit (v : Events ℝ) (hv : ∀ y ∈ v, y.1 ≤ e.1) :
        (∫ t in a..b, drift p i v t) =
          (∫ t in a..e.1, drift p i v t) +
            (i.read (picks p v) b - i.read (picks p v) e.1) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (drift_integrable p i v ha hae.le)
        (drift_integrable p i v (ha.trans hae) heb),drift_after p i v (ha.trans hae) heb hv]
    specialize ih hs
    rw [hsplit w h₁,upto_eq p w (fun y hy => (h₁ y hy).trans heb)] at ih
    rw [upto_eq p _ (fun y hy => (h₂ y hy).trans heb),hsplit _ h₂,
      drift_before p i w e hae.le le_rfl,picks_append,
      show charge p i a b w e = jump p i (picks p w) e by simp [charge,hae,heb],jump]
    linarith only [ih]

end
end Secretary.RankStop
