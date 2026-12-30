import Secretary.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Integrating factor for a sampled rank with signed drift G/s and
an additive loss D. Only an interval identity for R is required. -/
open MeasureTheory Set
namespace Secretary.Master

theorem rank_calculus {p t r : ℝ} (hp : 0 < p) (ht : p ≤ t) {R G D : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s => G s / s) volume p t)
    (hd : IntervalIntegrable D volume p t)
    (hr : ∀ s ∈ Icc p t, R s = r + ∫ v in p..s, G v / v)
    (h : ∀ s ∈ Icc p t, 0 ≤ R s + G s + D s) :
    p * r ≤ t * R t + ∫ s in p..t, D s := by
  let F (s : ℝ) := r + ∫ v in p..s, G v / v
  let J (s : ℝ) := s * F s + ∫ v in p..s, D v
  have hi : ContDiffOn ℝ 1 (fun s : ℝ => s) (uIcc p t) := contDiffOn_id
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => r) (uIcc p t) := contDiffOn_const
  have hF : AbsolutelyContinuousOnInterval F p t :=
    hc.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral (c := p) (by simp))
  have hJ : AbsolutelyContinuousOnInterval J p t :=
    (hi.absolutelyContinuousOnInterval.mul hF).add
      (hd.absolutelyContinuousOnInterval_intervalIntegral (c := p) (by simp))
  have hjp : J p = p * r := by simp [J,F]
  have hjt : J t = t * R t + ∫ s in p..t, D s := by
    rw [hr t (right_mem_Icc.mpr ht)]
  rw [← hjp,← hjt,← sub_nonneg,← hJ.integral_deriv_eq_sub,
    intervalIntegral.integral_of_le ht]
  apply integral_nonneg_of_ae
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hg.ae_hasDerivAt_integral,hd.ae_hasDerivAt_integral] with s hg' hd' hs
  have hs' := Ioc_subset_Icc_self hs
  have hu : s ∈ uIcc p t := by rwa [uIcc_of_le ht]
  have hF' : HasDerivAt F (G s / s) s := (hg' hu p (by simp)).const_add r
  have hJ' : HasDerivAt J (1 * F s + s * (G s / s) + D s) s :=
    ((hasDerivAt_id' s).mul hF').add (hd' hu p (by simp))
  change 0 ≤ deriv J s
  rw [hJ'.deriv,one_mul,mul_div_cancel₀ _ (hp.trans hs.1).ne',
    show F s = R s from (hr s hs').symm]
  exact h s hs'

end Secretary.Master
