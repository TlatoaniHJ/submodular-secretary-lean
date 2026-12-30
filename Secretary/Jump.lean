import Secretary.Forward
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! A jump may depend on a fresh random draw. At each fixed time the
transition is a Markov kernel on histories. The sum of its clock rates
bounds the generator, including clocks with a null transition. -/
open MeasureTheory ProbabilityTheory Set
namespace Secretary.Forward
noncomputable section
variable {H ι : Type} [MeasurableSpace H] [Fintype ι]
variable (r : ℝ → ι → H → ℝ) (K : ℝ → ι → Kernel H H)

def jump : Generator H := fun t φ x =>
  ∑ i, r t i x * ((∫ y, φ y ∂K t i x) - φ x)

variable {p T R : ℝ}

theorem bounded_jump [∀ t i, IsMarkovKernel (K t i)]
    (hr : ∀ t ∈ Icc p T, ∀ i, Measurable (r t i))
    (hpos : ∀ t ∈ Icc p T, ∀ i x, 0 ≤ r t i x)
    (htot : ∀ t ∈ Icc p T, ∀ x, ∑ i, r t i x ≤ R) :
    Bounded (jump r K) p T (2*R) := by
  intro t ht c hc φ hφ
  constructor
  · apply Finset.measurable_sum
    intro i _
    exact (hr t ht i).mul
      ((hφ.1.stronglyMeasurable.integral_kernel (κ := K t i)).measurable.sub hφ.1)
  · intro x
    calc
      _ ≤ ∑ i, r t i x * (c+c) := by
        unfold jump
        apply le_trans (norm_sum_le _ _)
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul,Real.norm_of_nonneg (hpos t ht i x)]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (test_bound (K t i x) hφ) (hφ.2 x)))
          (hpos t ht i x)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right (htot t ht x) (add_nonneg hc hc)).trans_eq (by ring)

variable {F G : Generator H} {μ ν : ℝ → Measure H}

/-- The auxiliary generator can be replaced after averaging under
the auxiliary law. Pointwise equality of transitions is unnecessary. -/
theorem Solution.switch (h : Solution F p T μ)
    (he : ∀ t ∈ Ioo p T, ∀ c ≥ 0, ∀ φ, Test c φ →
      (∫ x, F t φ x ∂μ t) = ∫ x, G t φ x ∂μ t) : Solution G p T μ := by
  refine ⟨h.prob,?_⟩
  intro t ht c hc φ hφ
  obtain ⟨hi,ha⟩ := h.weak t ht c hc φ hφ
  have he' : EqOn (fun u => ∫ x, F u φ x ∂μ u) (fun u => ∫ x, G u φ x ∂μ u)
      (uIoo p t) := by
    rw [uIoo_of_le ht.1]
    exact fun u hu => he u ⟨hu.1,hu.2.trans_le ht.2⟩ c hc φ hφ
  exact ⟨hi.congr_uIoo he',ha.trans (intervalIntegral.integral_congr_uIoo he')⟩

theorem compare [∀ t i, IsMarkovKernel (K t i)] (hR : 0 ≤ R)
    (hr : ∀ t ∈ Icc p T, ∀ i, Measurable (r t i))
    (hpos : ∀ t ∈ Icc p T, ∀ i x, 0 ≤ r t i x)
    (htot : ∀ t ∈ Icc p T, ∀ x, ∑ i, r t i x ≤ R)
    (hm : Solution F p T μ) (hn : Solution (jump r K) p T ν) (h0 : μ p = ν p)
    (he : ∀ t ∈ Ioo p T, ∀ c ≥ 0, ∀ φ, Test c φ →
      (∫ x, F t φ x ∂μ t) = ∫ x, jump r K t φ x ∂μ t) :
    EqOn μ ν (Icc p T) :=
  fun t ht => unique (by positivity : 0 ≤ 2 * R) (bounded_jump r K hr hpos htot)
    (hm.switch he) hn h0 t ht

end
end Secretary.Forward
