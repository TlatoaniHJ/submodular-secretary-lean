import Secretary.Balance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The analytic implication in the proof of the per-threshold inequality.
For the triangular integral, integrate by parts with a backward primitive. -/
open Set MeasureTheory
namespace Secretary.Payments
open Arrival
noncomputable section

variable {p : ℝ} {Φ ψ N φ κ D : ℝ → ℝ}

/-- The contribution of the residual rank is nonnegative after weighting. -/
theorem residual_integral (hp : p ≤ 1)
    (hΦ : AbsolutelyContinuousOnInterval Φ p 1)
    (hψ : AbsolutelyContinuousOnInterval ψ p 1)
    (hm : AntitoneOn Φ (Icc p 1)) (hz : ψ p = 0)
    (hn : ∀ x ∈ Icc p 1, 0 ≤ ψ x) :
    Φ 1 * ψ 1 ≤ ∫ x in p..1, Φ x * deriv ψ x := by
  rw [hΦ.integral_mul_deriv_eq_deriv_mul hψ,hz,mul_zero,sub_zero]
  refine le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)
  have h := hΦ.intervalIntegrable_deriv.mul_continuousOn hψ.continuousOn
  have hle : (fun x => deriv Φ x * ψ x) ≤ᵐ[volume.restrict (Icc p 1)] (fun _ => 0) := by
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hder : deriv Φ x ≤ 0 := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hm.derivWithin_nonpos
    exact mul_nonpos_of_nonpos_of_nonneg hder (hn x (Ioo_subset_Icc_self hx))
  simpa using intervalIntegral.integral_mono_ae_restrict hp h intervalIntegrable_const hle

/-- Analytic hypotheses of the weight-function lemma, with κ extended by
zero and φ the purchase coefficient. -/
structure TestWeight (p : ℝ) (φ κ ψ : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval ψ p 1
  start : ψ p = 0
  nonneg : ∀ x ∈ Icc p 1, 0 ≤ ψ x
  finish : 0 < ψ 1
  coeff : ∀ᵐ x ∂volume.restrict (Icc p 1),
    deriv ψ x ≤ κ x ∧ deriv ψ x + (∫ t in x..1, deriv ψ t / t) ≤ φ x

/-- D = (R-K)/s, N' = K/s, Φ = (N+R)/s. The terms for K cancel.
The formula is valid for absolutely continuous paths, including weights
with corners, and requires the coefficient inequalities only a.e. -/
theorem scalar_balance (hp : 0 < p) (hp1 : p ≤ 1)
    (hN : AbsolutelyContinuousOnInterval N p 1) (hz : N p = 0)
    (hΦ : AbsolutelyContinuousOnInterval Φ p 1) (hm : AntitoneOn Φ (Icc p 1))
    (hdata : ∀ᵐ x ∂volume.restrict (Icc p 1),
      0 ≤ deriv N x ∧ 0 ≤ D x ∧ Φ x = N x / x + deriv N x + D x)
    (hψ : TestWeight p φ κ ψ)
    (hi : IntervalIntegrable (fun x => φ x * deriv N x + κ x * D x) volume p 1) :
    Φ 1 * ψ 1 ≤ ∫ x in p..1, φ x * deriv N x + κ x * D x := by
  have hdiv : IntervalIntegrable (fun t => deriv ψ t / t) volume p 1 := by
    simp only [div_eq_mul_inv]
    apply hψ.ac.intervalIntegrable_deriv.mul_continuousOn
    rw [uIcc_of_le hp1]
    exact continuousOn_id.inv₀ fun x hx => (hp.trans_le hx.1).ne'
  let F (x : ℝ) := ∫ t in (1 : ℝ)..x, deriv ψ t / t
  have hF : AbsolutelyContinuousOnInterval F p 1 :=
    hdiv.absolutelyContinuousOnInterval_intervalIntegral (c := 1) (by simp)
  have hid := hN.integral_deriv_mul_eq_sub hF
  rw [hz,zero_mul,sub_zero,show F 1 = 0 by simp [F],mul_zero] at hid
  have hmain := hψ.ac.intervalIntegrable_deriv.continuousOn_mul hΦ.continuousOn
  have hprod := (hN.intervalIntegrable_deriv.mul_continuousOn hF.continuousOn).add
    (hF.intervalIntegrable_deriv.continuousOn_mul hN.continuousOn)
  apply (residual_integral hp1 hΦ hψ.ac hm hψ.start hψ.nonneg).trans
  conv_lhs => rw [← sub_zero (∫ t in p..1, Φ t * deriv ψ t), ← hid,
    ← intervalIntegral.integral_sub hmain hprod]
  apply intervalIntegral.integral_mono_ae_restrict hp1 (hmain.sub hprod) hi
  filter_upwards [hdata,hψ.coeff,ae_restrict_of_ae hdiv.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Icc] with x hx hh hd hx'
  have hder : deriv F x = deriv ψ x / x :=
    (hd (by rwa [uIcc_of_le hp1]) 1 (by simp)).deriv
  have htail : (∫ t in x..1, deriv ψ t / t) = -F x := intervalIntegral.integral_symm _ _
  rw [htail] at hh
  rw [hx.2.2,hder]
  convert! add_le_add (mul_le_mul_of_nonneg_right hh.2 hx.1)
    (mul_le_mul_of_nonneg_right hh.1 hx.2.1) using 1
  ring
end
end Secretary.Payments
