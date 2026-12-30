import Secretary.RingOrderedMean

/-! Integrating bounded nonnegative charges at the marked points
of all clocks, including charges that use the future options. -/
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

abbrev Fee (n : ℕ) := Fin n → Seeds n → ℝ → ℝ

structure BoundedFee (F : Fee n) : Prop where
  meas : ∀ c, Measurable (Function.uncurry (F c))
  nonneg : ∀ c z y, 0 ≤ F c z y
  bound : ∃ B : ℝ, ∀ c z y, F c z y ≤ B

variable (F : Fee n)

def posted (z : Seeds n) (a : Slot n) :=
  F a.1 (remove a.1 a.2 z) (time z a)

def onClock (c : Fin n) (z : Seeds n) :=
  ∑ j ∈ Finset.range (z c).2.1, posted F z (c,j)

def fees (z : Seeds n) := ∑ c, onClock F c z

def feeRate (c : Fin n) (y : ℝ) :=
  speed y * ∫ z, F c z y ∂joint n

variable {F} (hf : BoundedFee F)
include hf

theorem BoundedFee.clock_int (c : Fin n) : Integrable (onClock F c) (joint n) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hm : Measurable (fun z : Seeds n => z c) := measurable_pi_apply _
  have he : Measurable (onClock F c) := by
    apply along (a:=fun z : Seeds n => (z c).2.1)
      (f:=fun z k => ∑ j ∈ Finset.range k, posted F z (c,j)) hm.snd.fst
    intro k
    exact Finset.measurable_fun_sum _ fun j _ =>
      (hf.meas c).comp ((remove_meas c j).prodMk (time_meas (c,j)))
  refine ((clock_count_int c).mul_const B).mono' he.aestronglyMeasurable ?_
  filter_upwards with z
  have hn (j : ℕ) : 0 ≤ posted F z (c,j) := hf.nonneg c _ _
  rw [onClock,Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hn j)]
  simpa using (Finset.sum_le_card_nsmul (Finset.range (z c).2.1)
    (fun j => posted F z (c,j)) B (fun j _ => hB c _ _))

theorem BoundedFee.fees_int : Integrable (fees F) (joint n) :=
  integrable_finsetSum _ fun c _ => hf.clock_int c

theorem BoundedFee.mark_int (c : Fin n) (y : ℝ) :
    Integrable (fun z => F c z y) (joint n) := by
  obtain ⟨B,hB⟩ := hf.bound
  apply Integrable.of_bound ((hf.meas c).of_uncurry_right (y:=y)).aestronglyMeasurable B
  filter_upwards with z
  exact (Real.norm_of_nonneg (hf.nonneg c z y)).trans_le (hB c z y)

theorem BoundedFee.rate_int (c : Fin n) : FiniteInt (feeRate F c) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hm : Measurable (fun y => ∫ z, F c z y ∂joint n) :=
    (hf.meas c).stronglyMeasurable.integral_prod_left.measurable
  refine IntervalIntegrable.continuousOn_mul (f:=fun y =>
    ∫ z, F c z y ∂joint n) ?_ speed_cont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le span]
  apply Integrable.of_bound hm.aestronglyMeasurable B
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun z => hf.nonneg c z y)]
  simpa using integral_mono (hf.mark_int c y) (integrable_const B) (fun z => hB c z y)

theorem BoundedFee.mean :
    (∫ z, fees F z ∂joint n) = ∫ y in start..1, ∑ c, feeRate F c y := by
  unfold fees
  rw [integral_finsetSum _ (fun c _ => hf.clock_int c),
    intervalIntegral.integral_finsetSum (fun c _ => hf.rate_int c)]
  exact Finset.sum_congr rfl fun c _ =>
    marked_expectation c (hf.meas c) (hf.nonneg c) (hf.mark_int c)

omit hf


structure TestWeight (χ : ℝ → ℝ) (t : ℝ) : Prop where
  meas : Measurable χ
  nonneg : ∀ y ∈ Ioc start t, 0 ≤ χ y
  bound : ∃ B : ℝ, ∀ y ∈ Ioc start t, χ y ≤ B

def weightedFees (F : Fee n) (χ : ℝ → ℝ) (t : ℝ) : Fee n :=
  fun c z y => if y ∈ Ioc start t then χ y * F c z y else 0

variable {χ : ℝ → ℝ} {t : ℝ}

theorem TestWeight.integrable (hχ : TestWeight χ t) (ht : t ∈ Icc start 1)
    {g : ℝ → ℝ} (hg : FiniteInt g) :
    IntervalIntegrable (fun y => χ y * g y) volume start t := by
  obtain ⟨B,hB⟩ := hχ.bound
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span] at hg
  refine (hg.mono_set (Ioc_subset_Ioc_right ht.2)).bdd_mul hχ.meas.aestronglyMeasurable
    (c:=B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (Real.norm_of_nonneg (hχ.nonneg y hy)).trans_le (hB y hy)

theorem BoundedFee.weighted (hF : BoundedFee F) (hχ : TestWeight χ t) :
    BoundedFee (weightedFees F χ t) := by
  obtain ⟨B,hB⟩ := hF.bound
  obtain ⟨C,hC⟩ := hχ.bound
  refine ⟨fun c => Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    ((hχ.meas.comp measurable_snd).mul (hF.meas c)) measurable_const,?_,⟨max 0 (C*B),?_⟩⟩
  · intro c z y
    unfold weightedFees
    split
    next h => exact mul_nonneg (hχ.nonneg y h) (hF.nonneg _ _ _)
    exact le_rfl
  intro c z y
  unfold weightedFees
  split
  next h =>
    exact le_max_of_le_right (mul_le_mul (hC y h) (hB _ _ _) (hF.nonneg _ _ _) ((hχ.nonneg y h).trans (hC y h)))
  exact le_max_left _ _

theorem BoundedFee.weighted_mean (hF : BoundedFee F) (hχ : TestWeight χ t)
    (ht : t ∈ Icc start 1) :
    (∫ z, fees (weightedFees F χ t) z ∂joint n) =
      ∫ y in start..t, χ y * ∑ c, feeRate F c y := by
  rw [(hF.weighted hχ).mean]
  have he : (fun y => ∑ c, feeRate (weightedFees F χ t) c y) =
      (Ioc start t).indicator (fun y => χ y * ∑ c, feeRate F c y) := by
    funext y
    by_cases h : y ∈ Ioc start t
    · rw [Set.indicator_of_mem h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [feeRate,weightedFees,h,↓reduceIte,integral_const_mul]
      ring
    simp [Set.indicator,h,feeRate,weightedFees]
  rw [he,intervalIntegral.integral_of_le span,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2),
    intervalIntegral.integral_of_le ht.1]


end
end Secretary.General.Forecast.Rings
