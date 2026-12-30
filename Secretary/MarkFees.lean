import Secretary.MarkSort

/-! Charges that depend on an event and the strictly earlier
events. The point-removal formula computes their expectation without
conditioning on a zero-probability event. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)

open Residual (unitBirth)
variable (F : Events α → ℝ × α → ℝ)

def priorFee (w : Events α) (e : ℝ × α) := F (earlierMarks w e.1) e

def feesInOrder (w : Events α) : ℝ :=
  (w.map (fun e => F (w.filter (fun y => y.1 < e.1)) e)).sum

theorem priorFee_meas (hf : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (priorFee F)) :=
  hf.comp ((earlierMarks_meas measurable_fst measurable_snd.fst).prodMk measurable_snd)

omit [MeasurableSpace α] in
theorem priorFee_total (w : Events α) (hw : (w.map Prod.fst).Nodup) :
    markTotal (priorFee F) w = feesInOrder F (timeSort w) := by
  have hm (g : ℝ × α → ℝ) : (w.map g).sum = ∑ j : Fin w.length, g (w.get j) := by
    simpa only [List.ofFn_get] using
      (show ((List.ofFn w.get).map g).sum = ∑ j : Fin w.length, g (w.get j) by
        rw [List.map_ofFn,List.sum_ofFn]; rfl)
  have hp : List.Perm (timeSort w) w := List.perm_insertionSort dated w
  rw [feesInOrder,(hp.map _).sum_eq,hm,
    markTotal,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [List.getElem?_eq_getElem j.isLt]
  change priorFee F (w.eraseIdx j) w[j.val] = _
  rw [priorFee,earlierMarks_erase w j j.isLt,earlierMarks_sorted hw]
  rfl

variable [IsProbabilityMeasure μ] (r : ℝ≥0)

theorem feesInOrder_mean (hf : Measurable (Function.uncurry F))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ l a, ‖F l a‖ ≤ C)
    (hd : ∀ᵐ w ∂(timedLaw μ r), (w.map Prod.fst).Nodup) :
    Integrable (fun w => feesInOrder F (timeSort w)) (timedLaw μ r) ∧
      (∫ w, feesInOrder F (timeSort w) ∂(timedLaw μ r)) =
        (r:ℝ) * ∫ t, ∫ a, ∫ w, F (earlierMarks w t) (t,a) ∂(timedLaw μ r) ∂μ ∂unitBirth := by
  have hh := priorFee_meas F hf
  obtain ⟨hi,he⟩ := markTotal_mean (unitBirth.prod μ) r hh hc (fun _ _ => hb _ _)
  have ha : markTotal (priorFee F) =ᵐ[timedLaw μ r] fun w => feesInOrder F (timeSort w) :=
    hd.mono (fun w hw => priorFee_total F w hw)
  have hu : Integrable (Function.uncurry (priorFee F)) ((timedLaw μ r).prod (unitBirth.prod μ)) :=
    Integrable.of_bound hh.aestronglyMeasurable C (Filter.Eventually.of_forall (fun _ => hb _ _))
  refine ⟨hi.congr ha,(integral_congr_ae ha.symm).trans (he.trans ?_)⟩
  exact congrArg ((r:ℝ) * ·) (integral_prod _ hu.integral_prod_right)


end
end Secretary.RankStop
