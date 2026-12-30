import Secretary.RingResidual

/-! Subtract the continuous change from the arrival losses. Only
contraction and the residual pinning charge remain. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t : ℝ)

def earlyBudget (x : ℝ × ℝ) :=
  speed x.1 * rateProcess M f O d u t x + residualRate M f O d u t x

theorem earlyBudget_meas : Measurable (earlyBudget M f O d u t) :=
  ((speed_meas.comp measurable_fst).mul (rateProcess_meas M f O d u t)).add
    (residualRate_meas M f O d u t)

variable {f O d u} {s r : ℝ}

theorem earlyBudget_bound (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hs : s ∈ Icc start u) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖earlyBudget M f O d u t (s,r)‖ ≤ start⁻¹ * (‖speed t‖ * ∑ i, d i) +
      ‖speed t‖ * (start⁻¹ * ∑ _ : Fin n, ∑ i, d i) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (residualRate_bound M t hf hd hu.1 hs.1 hr))
  rw [norm_mul,Real.norm_of_nonneg (speed_bound hs.1).1,rateProcess_eq M f O d u t (hs.2.trans hu.2)]
  exact mul_le_mul (speed_bound hs.1).2 (thinRate_bound M hf hd hu.1 hs.1 hr t)
    (norm_nonneg _) ((speed_bound hs.1).1.trans (speed_bound hs.1).2)

theorem earlyBudget_int (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hs : s ∈ Icc start u) (hr : r ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (fun y => earlyBudget M f O d u t (y,r)) volume s u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
  have hm := (earlyBudget_meas M f O d u t).comp
    (show Measurable (fun y : ℝ => (y,r)) from measurable_id.prodMk measurable_const)
  apply Integrable.of_bound hm.aestronglyMeasurable
    (start⁻¹ * (‖speed t‖ * ∑ i, d i) + ‖speed t‖ * (start⁻¹ * ∑ _ : Fin n, ∑ i, d i))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact earlyBudget_bound M t hf hd hu ⟨hs.1.trans hy.1.le,hy.2⟩ hr

theorem jumpRate_sum (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hs : s ∈ Ioc start u) (hr : r ∈ Icc (0:ℝ) 1) :
    jumpRate M f O d u t r s ≤
      speed s * (∫ z, thinValue M f O d u s t r z ∂joint n) +
      speed s * (∫ z, residualProcess M f O d u t ((s,r),z) ∂joint n) + driftMean M f O d u t r s := by
  have hj (c) := (earlyFee_bounded M t hf hd hu.1 hr).mark_int c s
  have hv := (thinValue_int M hf hd hu.1 ⟨hs.1.le,hs.2.trans hu.2⟩ hr t).const_mul (speed s)
  have hp := (residualProcess_int M t hf hd hu.1 hs.1.le hr).const_mul (speed s)
  have hm := (driftField_meas M f O d u t r).comp
    (show Measurable (fun z : Seeds n => (z,s)) from measurable_id.prodMk measurable_const)
  have hi : Integrable (fun z => driftField M f O d u t r z s) (joint n) :=
    Integrable.of_bound hm.aestronglyMeasurable _
      (Filter.Eventually.of_forall (driftField_bound M t hf hd hu hr (Ioc_subset_Icc_self hs)))
  unfold jumpRate feeRate driftMean
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun c _ => hj c),← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add hv hp,← integral_add (hv.fun_add hp) hi]
  apply integral_mono ((integrable_finsetSum _ (fun c _ => hj c)).const_mul _)
    ((hv.fun_add hp).fun_add hi)
  intro z
  simp only [earlyFee,hs,↓reduceIte,residualProcess,stateAt_eq M f _ (hs.2.trans hu.2),
    driftField_eq M t f O d r hs.2 hu.2]
  exact earlyJump_sum M z _ _ hf hd (replay_valid M f s z).1 (replay_valid M f s z).2
    hs.1.le hs.2 hr

theorem thinRate_change (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (ht : u ≤ t) (hs : s ∈ Icc start u) (hr : r ∈ Icc (0:ℝ) 1) :
    thinRate M f O d u s t r ≤ thinRate M f O d u u t r +
      ∫ y in s..u, earlyBudget M f O d u t (y,r) := by
  have he := early_path_mean M t hf hd hu hr hs ht
  have hj := (jumpRate_int M t hf hd hu.1 hr).mono_set (subregion hs.1 hu.2 hs.2)
  have hi := driftMean_int M t hf hd hu hr hs
  have hp := (speed_positive (hu.1.trans ht)).le
  have h : (∫ y in s..u, speed t * (jumpRate M f O d u t r y - driftMean M f O d u t r y)) ≤
      ∫ y in s..u, earlyBudget M f O d u t (y,r) := by
    apply intervalIntegral.integral_mono_ae_restrict hs.2 ((hj.sub hi).const_mul _)
      (earlyBudget_int M t hf hd hu hs hr)
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hh := jumpRate_sum M t hf hd hu ⟨hs.1.trans_lt hy.1,hy.2⟩ hr
    rw [earlyBudget,rateProcess_eq M f O d u t (hy.2.trans hu.2),thinRate,residualRate,
      mul_left_comm (speed y) (speed t),← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh) hp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub hj hi] at h
  unfold thinRate
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) hp

end
end Secretary.General.Forecast.Rings
