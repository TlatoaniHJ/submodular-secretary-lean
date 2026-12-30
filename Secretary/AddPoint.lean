import Secretary.CountLaw

/-! The Poisson add-one formula, with the time of the distinguished
ring integrated separately. The observable may inspect the remaining
configuration, even when its dimension changes. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.Master
open Residual
noncomputable section

theorem bounded {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {B : ℝ} (hm : Measurable f) (hb : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

theorem mean_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) : ‖∫ x, f x ∂μ‖ ≤ B := by
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := f)
    (Filter.Eventually.of_forall hb))

theorem add_point (r : ℝ≥0) (g : ∀ m, Test m)
    (hm : ∀ m, Measurable (g m)) {B : ℝ} (hb : ∀ m p, ‖g m p‖ ≤ B) :
    (∫ k, ∫ u, pointSum g k u ∂birthLaw k ∂poissonMeasure r) =
      r * ∫ a, ∫ m, ∫ u, g m (a,u) ∂birthLaw m ∂poissonMeasure r ∂unitBirth := by
  let G := fun p : ℕ × ℝ => ∫ u, g p.1 (p.2,u) ∂birthLaw p.1
  have hi (m : ℕ) : Integrable (g m) (unitBirth.prod (birthLaw m)) := bounded (hm m) (hb m)
  have hg : Integrable (fun m => ∫ p, g m p ∂unitBirth.prod (birthLaw m)) (poissonMeasure r) :=
    bounded (measurable_of_countable _) fun m => mean_norm (hb m)
  have hG : Measurable G := measurable_from_prod_countable_right fun m =>
    ((hm m).stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  have hI : Integrable G ((poissonMeasure r).prod unitBirth) :=
    bounded hG (B := B) fun _ => mean_norm (fun _ => hb _ _)
  rw [poisson_points g r hi hg]
  congr 1
  simp only [fun m => integral_prod (g m) (hi m)]
  exact (integral_prod G hI).symm.trans (integral_prod_symm G hI)

end
end Secretary.Master
