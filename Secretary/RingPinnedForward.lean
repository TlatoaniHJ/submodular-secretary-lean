import Secretary.RingLogCharges

/-! Forward equation of the full log at fixed births. Compensation
integrates the signed jump across all marked points of all clocks. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (b : RaceRow n) {φ : Calendar.Log n → ℝ} {B t : ℝ}

theorem logFee_rate (h : LogTest B φ) (ht : t ≤ 1) :
    (∑ i, feeRate (logFee M f b φ) i t) = pinnedMean M f b (logDrift M f b φ t) t := by
  have hi (i : Fin n) : Integrable (fun z => speed t * logJump M f b φ t i
      (replayLog M f (pinned b z) t)) (joint n) := by
    apply Integrable.const_mul
    have hm : Measurable (fun z => logJump M f b φ t i (replayLog M f (pinned b z) t)) := by
      simpa only [logFee,min_eq_left ht] using (logFee_meas M f b h i).of_uncurry_right (y:=t)
    exact Master.bounded hm (fun z => logJump_bound M f b t i h _)
  simp only [pinnedMean,logDrift,integral_finsetSum _ (fun i _ => hi i),
    feeRate,logFee,min_eq_left ht,integral_const_mul]

theorem pinned_forward (h : LogTest B φ) (ht : t ∈ Icc start 1) :
    IntervalIntegrable (fun y => pinnedMean M f b (logDrift M f b φ y) y) volume start t ∧
    pinnedMean M f b φ t - φ [] =
      ∫ y in start..t, pinnedMean M f b (logDrift M f b φ y) y := by
  have hp := (norm_nonneg _).trans (h.2 [])
  obtain ⟨hi,he⟩ := signedFees_mean ht (add_nonneg hp hp) (logFee_meas M f b h)
    (fun i _ _ => logJump_bound M f b _ i h _)
  have hh : (fun y => ∑ i, feeRate (logFee M f b φ) i y) =ᵐ[volume.restrict (Set.uIoc start t)]
      fun y => pinnedMean M f b (logDrift M f b φ y) y := by
    rw [Set.uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact logFee_rate M f b h (hy.2.trans ht.2)
  refine ⟨hi.congr_ae hh,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hh,← he,pinnedMean]
  have hi' := integral_sub (pinned_int M f b t h) (integrable_const (μ:=joint n) (φ []))
  rw [integral_const,probReal_univ,one_smul] at hi'
  refine hi'.symm.trans (integral_congr_ae ?_)
  filter_upwards [fresh] with z hz
  exact (logCharges_path M f b φ hz ht.2).symm

end
end Secretary.General.Forecast.Rings
