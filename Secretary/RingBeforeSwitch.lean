import Secretary.RingPinPool

/-! The initial nominee gaps give one integrable charge satisfying
both the exterior budget and the entire pre-switch comparison. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {u s t : ℝ}

theorem pinRate_range (hf : Submodular f) (hd : Caps f O d) (hu : u ≤ 1)
    (hs : start ≤ s) (t : ℝ) :
    pinRate M f O d u t s ∈ Icc 0 (nomineeRate M f d s) := by
  have h₀ := (speed_bound hs).1
  unfold pinRate nomineeRate
  split
  next h =>
    exact ⟨mul_nonneg h₀ (integral_nonneg fun z => (pinPool_range M t hf hd h hu z).1),
      mul_le_mul_of_nonneg_left (integral_mono (pinPool_int M t hf hd h hu)
        (nomineesValue_int M f d s) (fun z => (pinPool_range M t hf hd h hu z).2)) h₀⟩
  exact ⟨le_rfl,mul_nonneg h₀ (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => le_max_left _ _)⟩

theorem pinRate_int (hf : Submodular f) (hd : Caps f O d) (hu : u ≤ 1) (t : ℝ) :
    FiniteInt (pinRate M f O d u t) := by
  apply (rate_int M f d).mono_fun' (pinRate_meas M f O d t u).aestronglyMeasurable
  rw [uIoc_of_le span]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  have h := pinRate_range M hf hd hu hy.1.le t
  exact (Real.norm_of_nonneg h.1).le.trans h.2

theorem pinRate_le (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) (hu : u ≤ 1) (t : ℝ) :
    pinRate M f O d u t ≤ᵐ[volume.restrict (Icc start u)] deriv (N M f d) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl hu)
      (N_rate M f d hn hf hd.nonneg)] with y hy he
  exact (pinRate_range M hf hd hu hy.1 t).2.trans_eq he.symm

theorem pinRate_residual (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Ioc start 1)
    (ht : u ≤ t) : ResidualBound M f O d u t (pinRate M f O d u t) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hi := weightedResidual_int M t hf hd hy hu.2
  have hj : IntervalIntegrable (fun r => ∫ z, weightedResidual M f O d u y t r z ∂joint n)
      volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi.integral_prod_left
  rw [le_div_iff₀ (lambda_gt hu.1 hy.1),mul_comm,← intervalIntegral.integral_const_mul,
    pinRate,ite_eq_left hy]
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((residualRate_int M hf hd hu.1.le hy.1 t).const_mul _) (hj.const_mul (speed y))
    (fun _ hr => residualRate_le M t hf hd hu ht hy hr)).trans ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (speed_bound hy.1).1
  refine integral_mono hi.integral_prod_right (pinPool_int M t hf hd hy hu.2) fun z => ?_
  simpa only [intervalIntegral.integral_of_le zero_le_one] using
    residual_integral_le M f O d t hy.2 hu.2 z

theorem before_switch (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Ioc start 1) (ht : u ≤ t) :
    BeforeSwitch M f O d u t (pinRate M f O d u t) :=
  before_of_residual M hf hd hu ht (pinRate_int M hf hd hu.2 t) (pinRate_residual M hf hd hu ht)

end
end Secretary.General.Forecast.Rings
