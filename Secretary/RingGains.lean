import Secretary.RingPayout
import Secretary.CheckpointCombine

/-! The expected gains have the nominee rates as their almost everywhere derivatives. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def labelRate (i : Fin n) (y : ℝ) :=
  speed y * ∫ z, instant M f d i z y ∂joint n

theorem labelRate_int (i : Fin n) : FiniteInt (labelRate M f d i) := by
  have hm : Measurable (fun y => ∫ z, instant M f d i z y ∂joint n) :=
    (instant_meas M f d i).stronglyMeasurable.integral_prod_left.measurable
  obtain ⟨B,hB⟩ := (Set.finite_range fun p : Items n × State n => award M f d i p.1 p.2).bddAbove
  refine IntervalIntegrable.continuousOn_mul (f:=fun y => ∫ z, instant M f d i z y ∂joint n)
    ?_ speed_cont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le span]
  apply Integrable.of_bound hm.aestronglyMeasurable B
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun z => show 0 ≤ instant M f d i z y from
    award_nonneg M f d i _ _)]
  have hu (z : Seeds n) : instant M f d i z y ≤ B := hB ⟨(shown z y,stateAt M f z y),rfl⟩
  simpa using integral_mono (instant_int M f d i y) (integrable_const B) hu

theorem rate_sum {y : ℝ} (hy : y ≤ 1) :
    (∑ i, labelRate M f d i y) = nomineeRate M f d y := by
  unfold labelRate nomineeRate
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => instant_int M f d i y)]
  simp only [instant,stateAt_eq M f _ hy,award_sum]

theorem rate_int : FiniteInt (nomineeRate M f d) := by
  have hi := IntervalIntegrable.sum Finset.univ (fun i _ => labelRate_int M f d i)
  apply hi.congr
  intro y hy
  rw [uIoc_of_le span] at hy
  rw [Finset.sum_apply,rate_sum M f d hy.2]

theorem cut_integral (i : Fin n) {s : ℝ} (hs : s ∈ Icc start 1) :
    (∫ y in start..1, speed y * ∫ z, cut M f d i s z y ∂joint n) =
      ∫ y in start..s, labelRate M f d i y := by
  have he : (fun y => speed y * ∫ z, cut M f d i s z y ∂joint n) =
      (Ioc start s).indicator (labelRate M f d i) := by
    funext y
    by_cases h : y ∈ Ioc start s <;> simp [Set.indicator,cut,h,labelRate]
  rw [he,intervalIntegral.integral_of_le span,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hs.2),
    intervalIntegral.integral_of_le hs.1]

theorem N_integral (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    {s : ℝ} (hs : s ∈ Icc start 1) :
    N M f d s = ∫ y in start..s, nomineeRate M f d y := by
  rw [N_marked M f d hn hf hd hs.2]
  simp only [cut_integral M f d _ hs]
  have hsub : uIcc start s ⊆ region := by
    rw [uIcc_of_le hs.1,region,uIcc_of_le span]
    exact Icc_subset_Icc_right hs.2
  rw [← intervalIntegral.integral_finsetSum (f:=labelRate M f d)
    (fun i _ => (labelRate_int M f d i).mono_set hsub)]
  apply intervalIntegral.integral_congr
  exact fun y hy => rate_sum M f d (member (hsub hy)).2

theorem N_rate (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) :
    ∀ᵐ t ∂window, deriv (N M f d) t = nomineeRate M f d t := by
  filter_upwards [interior,ae_restrict_of_ae (rate_int M f d).ae_hasDerivAt_integral] with t ht hh
  have ht' : t ∈ region := by
    rw [region,uIcc_of_le span]
    exact Ioo_subset_Icc_self ht
  apply HasDerivAt.deriv
  apply (hh ht' start (by simp)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact N_integral M f d hn hf hd (Ioo_subset_Icc_self hy)

theorem gains (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) :
    ∀ᵐ t ∂window, deriv (G M f) t = nomineeRate M f 0 t ∧
      deriv (N M f d) t = nomineeRate M f d t := by
  rw [G_as_N M f hn]
  exact (N_rate M f 0 hn hf (fun _ => le_rfl)).and (N_rate M f d hn hf hd)

end
end Secretary.General.Forecast.Rings
