import Secretary.RingSchedule

/-! The point-removal identity for one Poisson clock. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open scoped ENNReal

/-- Remove one clock point and compact the remaining indices. -/
def removePoint (j : ℕ) (w : Clock) :=
  pack (w.1 - 1) (fun i => w.2 (if i.val < j then i.val else i.val + 1))

theorem removePoint_meas (j : ℕ) : Measurable (removePoint j) := by
  apply along (a:=fun w : Clock => w.1 - 1)
    (f:=fun w k => pack k fun i => w.2 (if i.val < j then i.val else i.val+1))
  · exact (measurable_of_countable (fun a : ℕ => a - 1)).comp measurable_fst
  intro k
  exact (pack_meas k).comp (Measurable.of_eval fun _ => measurable_snd.eval)

theorem removePoint_pack {k : ℕ} (j : Fin (k+1)) (v : Fin (k+1) → ℝ) :
    removePoint j.val (pack (k+1) v) = pack k (fun i => v (j.succAbove i)) := by
  change pack k (fun i => (pack (k+1) v).2 (if i.val < j.val then i.val else i.val+1)) = _
  apply congrArg (pack k)
  funext i
  by_cases h : i.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [ite_eq_left h,pack,dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    simp only [ite_eq_right h,pack,dite_eq_left (Nat.succ_lt_succ i.isLt)]
    rfl

variable {F : Clock → ℝ → ℝ≥0∞}

def pointSum (F : Clock → ℝ → ℝ≥0∞) (w : Clock) :=
  ∑ j ∈ Finset.range w.1, F (removePoint j w) (w.2 j)

theorem pointSum_meas (hf : Measurable (Function.uncurry F)) : Measurable (pointSum F) := by
  apply along (a:=Prod.fst) (f:=fun w k => ∑ j ∈ Finset.range k, F (removePoint j w) (w.2 j))
    measurable_fst
  intro k
  exact Finset.measurable_fun_sum _ fun j _ =>
    hf.comp ((removePoint_meas j).prodMk measurable_snd.eval)

theorem removePoint_mean (hf : Measurable (Function.uncurry F)) {k : ℕ} (j : Fin (k+1)) :
    (∫⁻ v, F (removePoint j (pack (k+1) v)) ((pack (k+1) v).2 j)
      ∂Measure.pi (fun _ : Fin (k+1) => pointLaw)) =
    ∫⁻ w, ∫⁻ y, F w y ∂pointLaw ∂given k := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) j
  let g := fun p : ℝ × (Fin k → ℝ) => F (pack k p.2) p.1
  have hg : Measurable g := hf.comp (((pack_meas k).comp measurable_snd).prodMk measurable_fst)
  have he (v : Fin (k+1) → ℝ) :
      F (removePoint j (pack (k+1) v)) ((pack (k+1) v).2 j) = g (e v) := by
    rw [removePoint_pack]
    simp only [pack,dite_eq_left j.isLt]
    rfl
  have hm : MeasurePreserving e (Measure.pi (fun _ : Fin (k+1) => pointLaw))
      (pointLaw.prod (Measure.pi (fun _ : Fin k => pointLaw))) :=
    measurePreserving_piFinSuccAbove _ j
  simp only [he]
  rw [hm.lintegral_comp hg,lintegral_prod_symm g hg.aemeasurable,given,
    lintegral_map (Measurable.lintegral_prod_right hf) (pack_meas k)]

theorem given_sum (hf : Measurable (Function.uncurry F)) (k : ℕ) :
    (∫⁻ w, pointSum F w ∂given (k+1)) =
    ((k+1:ℕ) : ℝ≥0∞) * ∫⁻ w, ∫⁻ y, F w y ∂pointLaw ∂given k := by
  rw [given,lintegral_map (pointSum_meas hf) (pack_meas (k+1))]
  let g := fun (j : Fin (k+1)) (v : Fin (k+1) → ℝ) =>
    F (removePoint j (pack (k+1) v)) ((pack (k+1) v).2 j)
  have hg (j : Fin (k+1)) : Measurable (g j) :=
    hf.comp (((removePoint_meas j).comp (pack_meas _)).prodMk (pack_meas _).snd.eval)
  have he (v : Fin (k+1) → ℝ) : pointSum F (pack (k+1) v) = ∑ j, g j v :=
    Finset.sum_range _
  simp only [he]
  rw [lintegral_finsetSum _ (fun j _ => hg j)]
  simp only [g,removePoint_mean hf,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem mass_succ (k : ℕ) :
    ((k+1:ℕ) : ℝ≥0∞) * poissonMeasure rate {k+1} =
    ENNReal.ofReal mass * poissonMeasure rate {k} := by
  have hm := mass_pos
  rw [poissonMeasure_singleton,poissonMeasure_singleton,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul hm.le]
  congr 1
  change ((k+1:ℕ):ℝ) * (Real.exp (-mass) * mass^(k+1) / ((k+1).factorial:ℝ)) =
    mass * (Real.exp (-mass) * mass^k / (k.factorial:ℝ))
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem mecke (hf : Measurable (Function.uncurry F)) :
    (∫⁻ w, pointSum F w ∂clockLaw) =
      ENNReal.ofReal mass * ∫⁻ w, ∫⁻ y, F w y ∂pointLaw ∂clockLaw := by
  have h₀ : (∫⁻ w, pointSum F w ∂given 0) = 0 := by
    rw [given,lintegral_map (pointSum_meas hf) (pack_meas 0)]
    simp [pointSum,pack]
  rw [clockLaw,Measure.lintegral_bind (measurable_of_countable given).aemeasurable
    (pointSum_meas hf).aemeasurable,Measure.lintegral_bind
      (measurable_of_countable given).aemeasurable (Measurable.lintegral_prod_right hf).aemeasurable,
    lintegral_countable',lintegral_countable',tsum_eq_zero_add' ENNReal.summable,h₀,zero_mul,
    zero_add,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [given_sum hf,mul_comm ((k+1:ℕ) : ℝ≥0∞),mul_assoc,mass_succ]
  ac_rfl

end
end Secretary.General.Forecast.Rings
