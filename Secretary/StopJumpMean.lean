import Secretary.StopDriftMean

/-! Remove the strict-past convention at deterministic times and
average the jumps over the independent retention marks. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Observation k) {a b : ℝ}

def jumpMean (t : ℝ) := (intensityCap p:ℝ) *
  ∫ w, ∫ u, jump p i (pathAt p t w) (t,u) ∂unitBirth ∂pathLaw p

theorem past_path (t : ℝ) :
    ∀ᵐ w ∂pathLaw p, picks p (earlierMarks w t) = pathAt p t w := by
  filter_upwards [timed_distinct unitBirth (intensityCap p),
    timed_avoid unitBirth (intensityCap p) t] with w hw ht
  rw [earlierMarks_sorted hw,pathAt]
  apply congrArg (picks p)
  apply List.filter_congr
  intro e he
  have hn := ht e ((List.perm_insertionSort dated w).mem_iff.mp he)
  simp [lt_iff_le_and_ne,hn]

theorem jump_swap (t : ℝ) :
    (∫ u, ∫ w, jump p i (picks p (earlierMarks w t)) (t,u) ∂pathLaw p ∂unitBirth) =
      ∫ w, ∫ u, jump p i (pathAt p t w) (t,u) ∂unitBirth ∂pathLaw p := by
  trans ∫ u, ∫ w, jump p i (pathAt p t w) (t,u) ∂pathLaw p ∂unitBirth
  · apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => integral_congr_ae ?_
    exact (past_path p t).mono fun w h => congrArg (fun l => jump p i l (t,u)) h
  apply integral_integral_swap
  apply Integrable.of_bound _ 1 (Filter.Eventually.of_forall fun _ => jump_bound p i _ _)
  exact (jump_meas p i (pathAt_meas p measurable_const measurable_snd)
    (measurable_const.prodMk measurable_fst)).aestronglyMeasurable

theorem charge_average (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Integrable (fun w => feesInOrder (charge p i a b) (timeSort w)) (pathLaw p) ∧
      (∫ w, feesInOrder (charge p i a b) (timeSort w) ∂pathLaw p) =
        ∫ t in a..b, jumpMean p i t := by
  obtain ⟨hi,he⟩ := feesInOrder_mean unitBirth (charge p i a b) (intensityCap p)
    (charge_meas p i a b) zero_le_one (charge_bound p i a b)
    (timed_distinct unitBirth (intensityCap p))
  refine ⟨hi,he.trans ?_⟩
  have hr : unitBirth.restrict (Ioc a b) = volume.restrict (Ioc a b) :=
    Measure.restrict_restrict_of_subset fun _ h => ⟨ha.le.trans h.1.le,h.2.trans hb⟩
  rw [intervalIntegral.integral_of_le hab,← hr,← integral_indicator measurableSet_Ioc,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ Ioc a b
  · simp only [charge,ht,ite_true,Set.indicator_of_mem ht,jumpMean]
    exact congrArg ((intensityCap p:ℝ) * ·) (jump_swap p i t)
  simp [charge,ht]

end
end Secretary.RankStop
