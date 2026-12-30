import Secretary.MarkErase

/-! Sample n independent points, each with its own mark. Removing
any one coordinate leaves the product law on the other points. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)

theorem array_meas (n : ℕ) : Measurable (List.ofFn (α := α) (n := n)) :=
  ofFn_meas _ _ measurable_id

def marks (n : ℕ) : Measure (List α) :=
  (Measure.pi fun _ : Fin n => μ).map List.ofFn

instance marks_probability [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (marks μ n) := by
  constructor
  rw [marks,Measure.map_apply (array_meas n) MeasurableSet.univ,Set.preimage_univ,measure_univ]

variable [IsProbabilityMeasure μ] {F : List α → α → ℝ≥0∞}

theorem extract_mark (hf : Measurable (Function.uncurry F)) {n : ℕ} (j : Fin (n+1)) :
    (∫⁻ v, F (List.ofFn fun i => v (j.succAbove i)) (v j)
        ∂(Measure.pi fun _ : Fin (n+1) => μ)) =
      ∫⁻ l, ∫⁻ a, F l a ∂μ ∂(marks μ n) := by
  let g := fun p : α × (Fin n → α) => F (List.ofFn p.2) p.1
  have hg : Measurable g := hf.comp (((array_meas n).comp measurable_snd).prodMk measurable_fst)
  have he := measurePreserving_piFinSuccAbove (fun _ => μ) j
  refine (he.lintegral_comp hg).trans ?_
  rw [lintegral_prod_symm g hg.aemeasurable,marks,
    lintegral_map (Measurable.lintegral_prod_right hf) (array_meas n)]

theorem marks_sum (hf : Measurable (Function.uncurry F)) (n : ℕ) :
    (∫⁻ l, markSum F l ∂(marks μ (n+1))) =
      ((n+1:ℕ):ℝ≥0∞) * ∫⁻ l, ∫⁻ a, F l a ∂μ ∂(marks μ n) := by
  rw [marks,lintegral_map (markSum_meas hf) (array_meas (n+1))]
  simp only [markSum_ofFn]
  let g := fun (j : Fin (n+1)) (v : Fin (n+1) → α) =>
    F (List.ofFn (fun i => v (j.succAbove i))) (v j)
  have hg (j : Fin (n+1)) : Measurable (g j) :=
    hf.comp ((ofFn_meas n (fun (v : Fin (n+1) → α) i => v (j.succAbove i))
      (Measurable.of_eval (fun _ => measurable_pi_apply _))).prodMk (measurable_pi_apply _))
  rw [lintegral_finsetSum _ (fun j _ => hg j)]
  simp only [g,extract_mark μ hf,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]


end
end Secretary.RankStop
