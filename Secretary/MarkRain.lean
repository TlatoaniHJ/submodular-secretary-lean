import Secretary.MarkSample

/-! Mecke's identity for an arbitrary mark distribution and a
Poisson number of points, with the points stored as a list. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)

def rain (r : ℝ≥0) := (poissonMeasure r).bind (marks μ)

variable [IsProbabilityMeasure μ] (r : ℝ≥0)

instance rain_probability : IsProbabilityMeasure (rain μ r) := by
  constructor
  rw [rain,Measure.bind_apply MeasurableSet.univ (measurable_of_countable (marks μ)).aemeasurable]
  simp

theorem rain_succ (r : ℝ≥0) (n : ℕ) :
    ((n+1:ℕ) : ℝ≥0∞) * poissonMeasure r {n+1} =
      ENNReal.ofReal r * poissonMeasure r {n} := by
  rw [poissonMeasure_singleton,poissonMeasure_singleton,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul r.coe_nonneg]
  congr 1
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem mark_mecke {F : List α → α → ℝ≥0∞} (hf : Measurable (Function.uncurry F)) :
    (∫⁻ l, markSum F l ∂(rain μ r)) =
      ENNReal.ofReal r * ∫⁻ l, ∫⁻ a, F l a ∂μ ∂(rain μ r) := by
  have h₀ : (∫⁻ l, markSum F l ∂(marks μ 0)) = 0 := by
    rw [marks,lintegral_map (markSum_meas hf) (array_meas 0)]
    simp [markSum]
  have hm : AEMeasurable (marks μ) (poissonMeasure r) := (measurable_of_countable _).aemeasurable
  rw [rain,Measure.lintegral_bind hm (markSum_meas hf).aemeasurable,Measure.lintegral_bind
    hm (Measurable.lintegral_prod_right hf).aemeasurable,
    lintegral_countable',lintegral_countable',tsum_eq_zero_add' ENNReal.summable,h₀,
    zero_mul,zero_add,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [marks_sum μ hf,mul_comm ((n+1:ℕ) : ℝ≥0∞),mul_assoc,rain_succ]
  ac_rfl


end
end Secretary.RankStop
