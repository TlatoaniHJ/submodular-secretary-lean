import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Secretary.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Analytic step of the residual-rank argument. Once the instantaneous
growth is bounded by the birth contribution, the quotient by time is
absolutely continuous and nonincreasing. -/
open MeasureTheory Set SubmodularSecretary
namespace Secretary.Residual
noncomputable section

theorem quotient {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {F : ℝ → ℝ}
    (hac : AbsolutelyContinuousOnInterval F p 1)
    (h : ∀ᵐ s ∂volume.restrict (Icc p 1), s * deriv F s ≤ F s) :
    AbsolutelyContinuousOnInterval (fun t => F t / t) p 1 ∧
    AntitoneOn (fun t => F t / t) (Icc p 1) := by
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc p 1) := by
    rw [uIcc_of_le hp1]
    exact contDiffOn_id.inv (fun _ ht => (hp.trans_le ht.1).ne')
  have hreg : AbsolutelyContinuousOnInterval (fun t => F t / t) p 1 := by
    simp only [div_eq_mul_inv]
    exact hac.mul hi.absolutelyContinuousOnInterval
  refine ⟨hreg,?_⟩
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Icc p 1 := Icc_subset_Icc ha.1 hb.2
  have hreg' := hreg.mono (show uIcc a b ⊆ uIcc p 1 by
    rwa [uIcc_of_le hab,uIcc_of_le hp1])
  apply sub_nonpos.mp
  rw [← hreg'.integral_deriv_eq_sub,intervalIntegral.integral_of_le hab]
  apply integral_nonpos_of_ae
  rw [ae_restrict_iff' measurableSet_Icc] at h
  rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [h,hac.ae_differentiableAt] with t ht hd
  intro ht'
  have hm : t ∈ Icc p 1 := hsub (Ioc_subset_Icc_self ht')
  have hpos := hp.trans_le hm.1
  rw [uIcc_of_le hp1] at hd
  change deriv (fun t => F t / t) t ≤ 0
  rw [deriv_fun_div (hd hm) (show DifferentiableAt ℝ (fun u : ℝ => u) t from differentiableAt_id) hpos.ne',deriv_id'',mul_one,mul_comm]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht hm)) (sq_nonneg _)

variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

/-- Mix over random clock lists. Their law can vary with the horizon,
and the law need not be discrete. The derivative estimate remains
a hypothesis about the unconditional process. -/
theorem quotient_of_flow {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hm : MonotoneObjective f) (hs : Submodular f)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (L : ℝ → Ω → List ℝ)
    (F : ℝ → ℝ) (hac : AbsolutelyContinuousOnInterval F p 1)
    (h : ∀ᵐ s ∂volume.restrict (Icc p 1),
      (∀ᵐ ω ∂μ, (L s ω).Pairwise (· ≤ ·)) ∧
      Integrable (fun ω => pressure M f X V z s (L s ω)) μ ∧
      Integrable (fun ω => potential M f X V z s (L s ω)) μ ∧
      deriv F s ≤ (∫ ω, pressure M f X V z s (L s ω) ∂μ) ∧
      F s = ∫ ω, potential M f X V z s (L s ω) ∂μ) :
    AbsolutelyContinuousOnInterval (fun t => F t / t) p 1 ∧
    AntitoneOn (fun t => F t / t) (Icc p 1) := by
  apply quotient hp hp1 hac
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s h₁ ht
  obtain ⟨hl,hi,hj,hd,he⟩ := h₁
  have h0 := hp.le.trans ht.1
  apply (mul_le_mul_of_nonneg_left hd h0).trans
  rw [← integral_const_mul,he]
  exact integral_mono_ae (hi.const_mul _) hj
    (hl.mono fun ω hω => flow M f X V z s (L s ω) hm hs hω ⟨h0,ht.2⟩)

end
end Secretary.Residual
