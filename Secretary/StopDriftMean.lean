import Secretary.StopPathBalance

/-! Integrate the continuous part of the calendar balance. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Observation k) {a b : ℝ}

def driftMean (t : ℝ) := ∫ w, drift p i (timeSort w) t ∂pathLaw p

theorem observation_integrable (t : ℝ) :
    Integrable (fun w => i.read (pathAt p t w) t) (pathLaw p) := by
  have hm := i.measured (pathAt_meas p (measurable_const (a := t)) measurable_id)
    (measurable_const (a := t))
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  refine Filter.Eventually.of_forall fun w => ?_
  obtain ⟨h₀,h₁⟩ := i.bounded (pathAt p t w) t
  exact (Real.norm_of_nonneg h₀).le.trans h₁

theorem pathRow_integrable (j : Slot k) (t : ℝ) :
    Integrable (fun w => sampleRow k (pathAt p t w) t j) (pathLaw p) :=
  observation_integrable p (ordinaryObservation j) t

theorem drift_joint (ha : 0 < a) (b : ℝ) :
    Integrable (Function.uncurry (fun w => drift p i (timeSort w)))
      ((pathLaw p).prod (volume.restrict (Ioc a b))) := by
  apply Integrable.of_bound
    (drift_meas p i (timeSort_meas measurable_fst) measurable_snd).aestronglyMeasurable (k/a)
  exact (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
    fun v hv => drift_bound p i (timeSort v.1) ha hv.1.le

theorem driftMean_integrable (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (driftMean p i) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (drift_joint p i ha b).integral_prod_right

theorem drift_average (ha : 0 < a) (hab : a ≤ b) :
    Integrable (fun w => ∫ t in a..b, drift p i (timeSort w) t) (pathLaw p) ∧
      (∫ w, ∫ t in a..b, drift p i (timeSort w) t ∂volume ∂pathLaw p) =
        ∫ t in a..b, driftMean p i t := by
  simp only [intervalIntegral.integral_of_le hab]
  exact ⟨(drift_joint p i ha b).integral_prod_left,integral_integral_swap (drift_joint p i ha b)⟩

end
end Secretary.RankStop
