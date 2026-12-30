import Secretary.MarkRain

/-! Integrability and real-valued versions of the point-removal
identity, allowing jumps of either sign. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)

variable [IsProbabilityMeasure μ] (r : ℝ≥0) {F : List α → α → ℝ}

def markTotal (F : List α → α → ℝ) (l : List α) :=
  ∑ j ∈ Finset.range l.length, F (l.eraseIdx j) (l[j]?.getD default)

theorem markTotal_meas (hf : Measurable (Function.uncurry F)) : Measurable (markTotal F) :=
  select_nat (length_meas measurable_id) (fun l n =>
    ∑ j ∈ Finset.range n, F (l.eraseIdx j) (l[j]?.getD default)) fun _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        hf.comp ((erase_meas measurable_id j).prodMk (entry_meas measurable_id j))

omit [MeasurableSpace α] in
theorem markTotal_nonneg (hn : ∀ l a, 0 ≤ F l a) (l : List α) :
    0 ≤ markTotal F l := Finset.sum_nonneg (fun _ _ => hn _ _)

theorem markTotal_lintegral (hf : Measurable (Function.uncurry F))
    (hn : ∀ l a, 0 ≤ F l a) :
    (∫⁻ l, ENNReal.ofReal (markTotal F l) ∂(rain μ r)) =
      ENNReal.ofReal r * ∫⁻ p, ENNReal.ofReal (Function.uncurry F p) ∂((rain μ r).prod μ) := by
  let g := fun l a => ENNReal.ofReal (F l a)
  have he (l : List α) : ENNReal.ofReal (markTotal F l) = markSum g l :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn _ _)
  simp_rw [he]
  rw [mark_mecke μ r (F := g) hf.ennreal_ofReal,lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
  rfl

theorem markTotal_pos (hf : Measurable (Function.uncurry F))
    (hn : ∀ l a, 0 ≤ F l a) (hi : Integrable (Function.uncurry F) ((rain μ r).prod μ)) :
    Integrable (markTotal F) (rain μ r) ∧
      (∫ l, markTotal F l ∂(rain μ r)) =
        (r:ℝ) * ∫ p, Function.uncurry F p ∂((rain μ r).prod μ) := by
  have ht := (markTotal_meas hf).aestronglyMeasurable (μ := rain μ r)
  have h₁ : 0 ≤ᵐ[rain μ r] markTotal F := Filter.Eventually.of_forall (markTotal_nonneg hn)
  have h₂ : 0 ≤ᵐ[(rain μ r).prod μ] Function.uncurry F :=
    Filter.Eventually.of_forall fun _ => hn _ _
  constructor
  · refine ⟨ht,(hasFiniteIntegral_iff_ofReal h₁).mpr ?_⟩
    rw [markTotal_lintegral μ r hf hn]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal h₂).mp hi.2)
  · rw [integral_eq_lintegral_of_nonneg_ae h₁ ht,
      integral_eq_lintegral_of_nonneg_ae h₂ hi.1,markTotal_lintegral μ r hf hn,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal r.coe_nonneg]

theorem markTotal_mean (hf : Measurable (Function.uncurry F))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ l a, ‖F l a‖ ≤ C) :
    Integrable (markTotal F) (rain μ r) ∧
      (∫ l, markTotal F l ∂(rain μ r)) =
        (r:ℝ) * ∫ a, ∫ l, F l a ∂(rain μ r) ∂μ := by
  let g := fun l a => F l a + C
  let c := fun (_ : List α) (_ : α) => C
  have hi : Integrable (Function.uncurry F) ((rain μ r).prod μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall (fun _ => hb _ _))
  have h₀ : ∀ l a, 0 ≤ g l a := by
    intro l a
    exact neg_le_iff_add_nonneg.mp ((abs_le.mp (hb l a)).1)
  have hj := integrable_const (μ := (rain μ r).prod μ) C
  obtain ⟨hg,eg⟩ := markTotal_pos μ r (F := g) (hf.add_const C) h₀ (hi.add hj)
  obtain ⟨hd,ed⟩ := markTotal_pos μ r (F := c) measurable_const (fun _ _ => hc) hj
  have he : markTotal F = markTotal g - markTotal c := by
    ext l
    simp [markTotal,g,c,Finset.sum_add_distrib]
  rw [he]
  refine ⟨hg.sub hd,?_⟩
  simp only [Pi.sub_apply]
  rw [integral_sub hg hd,eg,ed,← mul_sub,← integral_sub (f := Function.uncurry g) (g := Function.uncurry c) (hi.add hj) hj]
  simpa [Function.uncurry,g,c] using congrArg ((r:ℝ) * ·) (integral_prod_symm _ hi)


end
end Secretary.RankStop
