import Secretary.RingLogComparison

/-! Iteration on common observations identifies the exact likelihood
ratio for an extra visible birth. No log density is assumed. -/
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

open Filter Forward
variable (b d : RaceRow n) (e : Fin n) {φ : Calendar.Log n → ℝ} {B t : ℝ}

theorem logDifference_iterate (j : ℕ) (ht : t ∈ Icc start 1) (ha : ExtendsBirth b d e t)
    (h : LogTest B φ) (hc : SharedLog M f d e φ) :
    ‖logDifference M f b d φ t‖ ≤ majorant (logBound n) start B j t := by
  induction j generalizing t B φ with
  | zero =>
    have hd := extra_discount M b d e ht ha
    have hm : ‖Master.History.discount start (extraIntensity M b d) t *
        pinnedMean M f b φ t‖ ≤ B := by
      rw [norm_mul,Real.norm_of_nonneg hd.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans (pinned_bound M f b t h)
    apply (norm_sub_le _ _).trans
    simpa [majorant,two_mul] using add_le_add (pinned_bound M f d t h) hm
  | succ j ih =>
    rw [logDifference_eq M f b d e ht ha h hc,← step_integral]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_) ?_
    · intro s hs
      exact ih ⟨hs.1.le,hs.2.trans ht.2⟩ (ha.before hs.2) (logDrift_test M f d hs.1.le h)
        (shared_drift M f d e hc s)
    · exact (show Continuous (majorant (logBound n) start (logBound n * B) j) by
        unfold majorant; fun_prop).intervalIntegrable _ _

theorem pinned_agreement (ht : t ∈ Icc start 1) (ha : ExtendsBirth b d e t)
    (h : LogTest B φ) (hc : SharedLog M f d e φ) :
    pinnedMean M f d φ t = Master.History.discount start (extraIntensity M b d) t *
      pinnedMean M f b φ t := by
  have hlim : Tendsto (fun j => majorant (logBound n) start B j t) atTop (nhds 0) := by
    have h' := (FloorSemiring.tendsto_pow_div_factorial_atTop
      (logBound n * (t-start))).const_mul (2*B)
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun j => ?_)
    rw [mul_pow]
    unfold majorant
    ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall fun j =>
    logDifference_iterate M f b d e j ht ha h hc)))

theorem extra_discount_eq (ht : t ∈ Icc start 1) :
    Master.History.discount start (extraIntensity M b d) t =
      Real.exp (rankIntegral M Finset.univ b t) * Real.exp (-rankIntegral M Finset.univ d t) := by
  have hu := on_tail le_rfl ht.1 ht.2
  unfold Master.History.discount extraIntensity
  rw [
    intervalIntegral.integral_sub ((rankIntensity_int M Finset.univ d).mono_set hu)
      ((rankIntensity_int M Finset.univ b).mono_set hu),← Real.exp_add,
    neg_sub,sub_eq_add_neg]
  rfl

end
end Secretary.General.Forecast.Rings
