import Secretary.StopJumpMean

/-! Expected increments under the marked calendar law. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Observation k) {a b : ℝ}

theorem jumpMean_integrable (hab : a ≤ b) :
    IntervalIntegrable (jumpMean p i) volume a b := by
  have hm : Integrable (fun x : (ℝ × Events ℝ) × ℝ =>
      jump p i (pathAt p x.1.1 x.1.2) (x.1.1,x.2))
      (((volume.restrict (Ioc a b)).prod (pathLaw p)).prod unitBirth) :=
    Integrable.of_bound (jump_meas p i (pathAt_meas p measurable_fst.fst measurable_fst.snd)
      (measurable_fst.fst.prodMk measurable_snd)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => jump_bound p i _ _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact hm.integral_prod_left.integral_prod_left.const_mul _

theorem path_increment (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ w, i.read (pathAt p b w) b ∂pathLaw p) = (∫ w, i.read (pathAt p a w) a ∂pathLaw p) +
      ∫ t in a..b, driftMean p i t + jumpMean p i t := by
  obtain ⟨hd,hd'⟩ := drift_average p i ha hab
  obtain ⟨hj,hj'⟩ := charge_average p i ha hab hb
  rw [intervalIntegral.integral_add (driftMean_integrable p i ha hab)
    (jumpMean_integrable p i hab),← hd',← hj',← integral_add hd hj,
    ← sub_eq_iff_eq_add',← integral_sub (observation_integrable p i b)
      (observation_integrable p i a)]
  exact integral_congr_ae ((timed_distinct unitBirth (intensityCap p)).mono
    fun _ hw => path_balance p i _ (timeSort_strict hw) ha hab)

end
end Secretary.RankStop
