import Secretary.LogTime
import Secretary.RankCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Integrating a deterministic excess exit rate in a weak equation.
Both rates need only be integrable, including at changes of visible rank. -/
open MeasureTheory Set
namespace Secretary.Master.History
noncomputable section

def discount (p : ℝ) (r : ℝ → ℝ) (s : ℝ) := Real.exp (-(∫ u in p..s, r u))

theorem discounted {p t a : ℝ} (ht : p ≤ t) {r F G H : ℝ → ℝ}
    (hr : IntervalIntegrable r volume p t) (hg : IntervalIntegrable G volume p t)
    (hf : ∀ s ∈ Icc p t, F s = a + ∫ u in p..s, G u)
    (he : ∀ s ∈ Icc p t, G s - r s * F s = H s) :
    IntervalIntegrable (fun s => discount p r s * H s) volume p t ∧
      discount p r t * F t = a + ∫ s in p..t, discount p r s * H s := by
  let X := fun s => a + ∫ u in p..s, G u
  let Z := fun s => -(∫ u in p..s, r u)
  let Y := fun s => Real.exp (Z s) * X s
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => a) (uIcc p t) := contDiffOn_const
  have hx : AbsolutelyContinuousOnInterval X p t :=
    hc.absolutelyContinuousOnInterval.add
      (hg.absolutelyContinuousOnInterval_intervalIntegral (c := p) (by simp))
  have hz : AbsolutelyContinuousOnInterval Z p t := by
    simpa only [Z,Pi.neg_apply,intervalIntegral.integral_neg] using
      hr.neg.absolutelyContinuousOnInterval_intervalIntegral (c := p) (by simp)
  have hex : ContDiff ℝ 1 Real.exp := Real.contDiff_exp
  have hk := isCompact_uIcc.image_of_continuousOn hz.continuousOn
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    hex.locallyLipschitz.locallyLipschitzOn
  have hy : AbsolutelyContinuousOnInterval Y p t :=
    (hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hz).mul hx
  have hd : deriv Y =ᵐ[volume.restrict (uIoc p t)] fun s => discount p r s * H s := by
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_uIoc,uIoc_of_le ht]
    filter_upwards [hg.ae_hasDerivAt_integral,hr.ae_hasDerivAt_integral] with s h₁ h₂ hs
    have hs' := Ioc_subset_Icc_self hs
    have hu : s ∈ uIcc p t := by rwa [uIcc_of_le ht]
    have hx' : HasDerivAt X (G s) s := (h₁ hu p (by simp)).const_add a
    have hz' : HasDerivAt Z (-r s) s := (h₂ hu p (by simp)).neg
    change deriv ((fun x => Real.exp (Z x)) * X) s = _
    rw [(hz'.exp.mul hx').deriv,← he s hs',hf s hs']
    change Real.exp (Z s) * -r s * X s + Real.exp (Z s) * G s =
      Real.exp (Z s) * (G s - r s * X s)
    ring
  refine ⟨hy.intervalIntegrable_deriv.congr_ae hd,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hd,hy.integral_deriv_eq_sub]
  have hyp : Y p = a := by simp [Y,X,Z]
  rw [hyp,add_sub_cancel,hf t (right_mem_Icc.mpr ht)]
  rfl

end
end Secretary.Master.History
