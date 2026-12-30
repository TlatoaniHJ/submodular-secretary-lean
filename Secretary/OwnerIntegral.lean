import Secretary.Weight
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The owner charge is gamma(s) per purchase. Since the purchase
intensity is 1/s, its coefficient in physical time is log(1/s).
An integration by parts moves this coefficient to the sampling horizon. -/
open MeasureTheory Set
namespace Secretary.Master
open Arrival Payments Payments.Weight

theorem log_smooth : ContDiffOn ℝ 1 L (uIcc cutoff 1) := by
  rw [uIcc_of_le cutoff_bounds.2]
  have hp (t : ℝ) (ht : t ∈ Icc cutoff 1) := cutoff_bounds.1.trans_le ht.1
  exact (contDiffOn_const.div contDiffOn_id (fun t ht => (hp t ht).ne')).log
    fun t ht => (one_div_pos.mpr (hp t ht)).ne'

theorem owner_integral {G H : ℝ → ℝ}
    (hg : IntervalIntegrable G volume cutoff 1)
    (hh : IntervalIntegrable (fun t => H t / t^2) volume cutoff 1)
    (he : ∀ t ∈ Icc cutoff 1, H t ≤ t * ∫ s in cutoff..t, G s) :
    (∫ t in cutoff..1, H t / t^2) ≤ ∫ s in cutoff..1, L s * G s := by
  let F := fun t => ∫ s in cutoff..t, G s
  have hF : AbsolutelyContinuousOnInterval F cutoff 1 :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hL := log_smooth.absolutelyContinuousOnInterval
  have hh' := hL.intervalIntegrable_deriv.mul_continuousOn hF.continuousOn
  have heq := hL.integral_deriv_mul_eq_sub hF
  rw [show L 1 = 0 by simp [L],show F cutoff = 0 by simp [F],zero_mul,mul_zero,
    sub_zero,intervalIntegral.integral_add hh'
      (hF.intervalIntegrable_deriv.continuousOn_mul hL.continuousOn)] at heq
  have heq' : (∫ s in cutoff..1, L s * deriv F s) = ∫ s in cutoff..1, L s * G s := by
    rw [intervalIntegral.integral_of_le cutoff_bounds.2,intervalIntegral.integral_of_le cutoff_bounds.2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
      with t h ht
    have hu : t ∈ uIcc cutoff 1 := by
      rw [uIcc_of_le cutoff_bounds.2]; exact Ioc_subset_Icc_self ht
    rw [show deriv F t = G t from (h hu cutoff (by simp)).deriv]
  rw [← heq',show (∫ s in cutoff..1, L s * deriv F s) =
    -(∫ s in cutoff..1, deriv L s * F s) by linarith,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono_on cutoff_bounds.2 hh hh'.neg
  intro t ht
  have hp := cutoff_bounds.1.trans_le ht.1
  simp only [Pi.neg_apply,(derivL hp).deriv]
  convert! div_le_div_of_nonneg_right (he t ht) (sq_nonneg t) using 1
  change -( -(1/t) * F t) = t * F t / t^2
  field_simp

end Secretary.Master
