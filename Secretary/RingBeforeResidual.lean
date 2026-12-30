import Secretary.RingEarlyBudget

/-! Average over the thinning parameter. The remaining pre-switch
hypothesis compares the residual rate to the price of pinning. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s u t : ℝ}

theorem budget_prod (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hs : s ∈ Icc start u) (t : ℝ) :
    Integrable (earlyBudget M f O d u t)
      ((volume.restrict (Ioc s u)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  apply Integrable.of_bound (earlyBudget_meas M f O d u t).aestronglyMeasurable
    (start⁻¹ * (‖speed t‖ * ∑ i, d i) + ‖speed t‖ * (start⁻¹ * ∑ _ : Fin n, ∑ i, d i))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with x hx hr
  exact earlyBudget_bound M t hf hd hu ⟨hs.1.trans hx.1.le,hx.2⟩ (Ioc_subset_Icc_self hr)

theorem thinMean_change (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (ht : u ≤ t) (hs : s ∈ Icc start u) :
    thinMean M f O d u t s ≤ thinMean M f O d u t u +
      ∫ y in s..u, ∫ r in (0:ℝ)..1, earlyBudget M f O d u t (y,r) := by
  have hi := budget_prod M hf hd hu hs t
  have he : (∫ y in s..u, ∫ r in (0:ℝ)..1, earlyBudget M f O d u t (y,r)) =
      ∫ r in (0:ℝ)..1, ∫ y in s..u, earlyBudget M f O d u t (y,r) := by
    simp_rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le zero_le_one]
    exact integral_integral_swap (f:=fun y r => earlyBudget M f O d u t (y,r)) hi
  have hj : IntervalIntegrable (fun r => ∫ y in s..u, earlyBudget M f O d u t (y,r)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hs.2]
    exact hi.integral_prod_right
  have hk := thinRate_int M hf hd hu.1 hu t
  rw [he,thinMean,thinMean,← intervalIntegral.integral_add hk hj]
  exact intervalIntegral.integral_mono_on zero_le_one
    (thinRate_int M hf hd hu.1 ⟨hs.1,hs.2.trans hu.2⟩ t) (hk.add hj)
    fun _ hr => thinRate_change M t hf hd hu ht hs hr

theorem residualRate_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (t : ℝ) :
    IntervalIntegrable (fun r => residualRate M f O d u t (s,r)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have h := (residualRate_meas M f O d u t).comp ((measurable_const (a:=s)).prodMk
    (measurable_id (α:=ℝ)))
  apply Integrable.of_bound h.aestronglyMeasurable
    (‖speed t‖ * (start⁻¹ * ∑ _ : Fin n, ∑ i, d i))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact residualRate_bound M t hf hd hu hs (Ioc_subset_Icc_self hr)

theorem earlyBudget_mean (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : s ∈ Icc start 1) (t : ℝ) :
    (∫ r in (0:ℝ)..1, earlyBudget M f O d u t (s,r)) = speed s * thinMean M f O d u t s +
      ∫ r in (0:ℝ)..1, residualRate M f O d u t (s,r) := by
  simp only [earlyBudget,rateProcess_eq M f O d u t hs.2]
  rw [intervalIntegral.integral_add ((thinRate_int M hf hd hu hs t).const_mul _)
    (residualRate_int M hf hd hu hs.1 t),intervalIntegral.integral_const_mul]
  rfl

def ResidualBound (M : Constraint n) (f : Objective n) (O : Items n) (d : Fin n → ℝ)
    (u t : ℝ) (b : ℝ → ℝ) :=
  ∀ᵐ y ∂volume.restrict (Icc start u),
    (∫ r in (0:ℝ)..1, residualRate M f O d u t (y,r)) ≤ b y / lambdaBar u y

theorem before_of_residual (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Ioc start 1)
    (ht : u ≤ t) {b : ℝ → ℝ} (hb : FiniteInt b) (h : ResidualBound M f O d u t b) :
    BeforeSwitch M f O d u t b := by
  intro s hs
  have hu' := Ioc_subset_Icc_self hu
  have hsub := subregion hs.1 hu.2 hs.2
  have hi : IntervalIntegrable (fun y => ∫ r in (0:ℝ)..1, earlyBudget M f O d u t (y,r))
      volume s u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact (budget_prod M hf hd hu' hs t).integral_prod_left
  have hj := ((thinMean_int M hf hd hu.1.le t).continuousOn_mul speed_cont).mono_set hsub
  have hk : IntervalIntegrable (fun y => b y / lambdaBar u y) volume s u := by
    simp only [div_eq_mul_inv]
    exact (hb.mul_continuousOn ((lambda_cont _).inv₀
      fun _ hy => (lambda_gt hu.1 (member hy).1).ne')).mono_set hsub
  rw [add_assoc,← intervalIntegral.integral_add hj hk]
  refine (thinMean_change M hf hd hu' ht hs).trans (add_le_add le_rfl
    (intervalIntegral.integral_mono_ae_restrict hs.2 hi (hj.add hk) ?_))
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc hs.1 le_rfl) h] with y hy hh
  rw [earlyBudget_mean M hf hd hu.1.le ⟨hs.1.trans hy.1,hy.2.trans hu.2⟩]
  exact add_le_add le_rfl hh

end
end Secretary.General.Forecast.Rings
