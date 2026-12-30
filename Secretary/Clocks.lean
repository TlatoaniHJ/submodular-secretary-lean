import Secretary.Jump

/-! Truncation for the birth clocks and the nominee or empty-position
clocks. The latter can use any rate at most 1/t. -/
open MeasureTheory ProbabilityTheory Set Finset
namespace Secretary.Forward
noncomputable section
variable {H : Type} [MeasurableSpace H] {n m : ℕ}
variable (r : ℝ → Fin n ⊕ Fin m → H → ℝ) {p : ℝ}

structure Rates (p : ℝ) : Prop where
  measurable : ∀ t ∈ Ico p 1, ∀ i, Measurable (r t i)
  nonneg : ∀ t ∈ Ico p 1, ∀ i x, 0 ≤ r t i x
  birth : ∀ t ∈ Ico p 1, ∀ i x, r t (.inl i) x ≤ 1 / (1 - t)
  other : ∀ t ∈ Ico p 1, ∀ i x, r t (.inr i) x ≤ 1 / t

theorem rate_bound (hp : 0 < p) (hr : Rates r p)
    {T : ℝ} (hT : T < 1) (t : ℝ) (ht : t ∈ Icc p T) (x : H) :
    ∑ i, r t i x ≤ (n:ℝ)/(1-T) + (m:ℝ)/p := by
  have h : t ∈ Ico p 1 := ⟨ht.1,ht.2.trans_lt hT⟩
  rw [Fintype.sum_sum_type]
  apply add_le_add
  · have h1 (i : Fin n) : r t (.inl i) x ≤ 1/(1-T) :=
      (hr.birth t h i x).trans (one_div_le_one_div_of_le (sub_pos.mpr hT)
        (sub_le_sub_left ht.2 1))
    simpa [div_eq_mul_inv] using sum_le_sum (s := univ) (fun i _ => h1 i)
  · have h1 (i : Fin m) : r t (.inr i) x ≤ 1/p :=
      (hr.other t h i x).trans (one_div_le_one_div_of_le hp ht.1)
    simpa [div_eq_mul_inv] using sum_le_sum (s := univ) (fun i _ => h1 i)

variable (K : ℝ → Fin n ⊕ Fin m → Kernel H H) [∀ t i, IsMarkovKernel (K t i)]

/-- Identification at all times strictly below one, once the two
forward equations and the averaged transition identity hold. -/
theorem before_one {F : Generator H} {μ ν : ℝ → Measure H} (hp : 0 < p) (hr : Rates r p)
    (hm : ∀ T ∈ Ico p 1, Solution F p T μ)
    (hn : ∀ T ∈ Ico p 1, Solution (jump r K) p T ν) (h0 : μ p = ν p)
    (he : ∀ t ∈ Ioo p 1, ∀ c ≥ 0, ∀ φ, Test c φ →
      (∫ x, F t φ x ∂μ t) = ∫ x, jump r K t φ x ∂μ t) :
    EqOn μ ν (Ico p 1) := by
  intro t ht
  have h : Icc p t ⊆ Ico p 1 := fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩
  have hR : 0 ≤ (n:ℝ)/(1-t) + (m:ℝ)/p :=
    add_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr ht.2).le)
      (div_nonneg (Nat.cast_nonneg _) hp.le)
  exact compare r K hR (fun u hu => hr.measurable u (h hu))
    (fun u hu => hr.nonneg u (h hu)) (rate_bound r hp hr ht.2)
    (hm t ht) (hn t ht) h0 (fun u hu => he u ⟨hu.1,hu.2.trans ht.2⟩)
    (show t ∈ Icc p t from ⟨ht.1,le_rfl⟩)

end
end Secretary.Forward
