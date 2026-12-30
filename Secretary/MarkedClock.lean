import Secretary.RingMecke

/-! Point removal at a marked label, with the other labels and all births retained. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open scoped ENNReal
variable {n : ℕ} (i : Fin n) {F : Seeds n → ℝ → ℝ≥0∞}

def remove (i : Fin n) (j : ℕ) (z : Seeds n) :=
  Function.update z i ((z i).1,removePoint j (z i).2)

theorem remove_meas (j : ℕ) : Measurable (remove i j) := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  apply Measurable.of_eval
  intro k
  by_cases h : k = i
  · simp only [h,remove,Function.update_self]
    exact hm.fst.prodMk ((removePoint_meas j).comp hm.snd)
  simp only [remove,Function.update_of_ne h]
  exact measurable_pi_apply k

def markedSum (i : Fin n) (F : Seeds n → ℝ → ℝ≥0∞) (z : Seeds n) :=
  ∑ j ∈ Finset.range (z i).2.1, F (remove i j z) (time z (i,j))

theorem marked_meas (hf : Measurable (Function.uncurry F)) : Measurable (markedSum i F) := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  apply along (a:=fun z : Seeds n => (z i).2.1)
    (f:=fun z k => ∑ j ∈ Finset.range k, F (remove i j z) (time z (i,j))) hm.snd.fst
  intro k
  exact Finset.measurable_fun_sum _ fun j _ =>
    hf.comp ((remove_meas i j).prodMk (time_meas (i,j)))

theorem marked_average (hf : Measurable (Function.uncurry F)) :
    (∫⁻ z, markedSum i F z ∂joint n) =
      ENNReal.ofReal mass * ∫⁻ z, ∫⁻ y, F z y ∂pointLaw ∂joint n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Seed) i).symm
    have hm : MeasurePreserving e (law.prod (joint n)) (joint (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => law) i).symm
    have he (a : Seed) (z : Seeds n) : e (a,z) i = a :=
      Fin.insertNth_apply_same (α:=fun _ => Seed) i a z
    have hu (a : Seed) (z : Seeds n) (j : ℕ) :
        remove i j (e (a,z)) = e ((a.1,removePoint j a.2),z) := by
      rw [remove,he]
      exact Fin.update_insertNth i _ _ _
    have hg : Measurable (fun z => ∫⁻ y, F z y ∂pointLaw) :=
      Measurable.lintegral_prod_right hf
    rw [← hm.lintegral_comp (marked_meas i hf),← hm.lintegral_comp hg,
      lintegral_prod_symm (fun a => markedSum i F (e a)) ((marked_meas i hf).comp e.measurable).aemeasurable,
      lintegral_prod_symm (fun a => ∫⁻ y, F (e a) y ∂pointLaw) (hg.comp e.measurable).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    have ha : Measurable (fun a : Seed => e (a,z)) :=
      e.measurable.comp (measurable_id.prodMk measurable_const)
    rw [law,lintegral_prod (fun a => markedSum i F (e (a,z))) ((marked_meas i hf).comp ha).aemeasurable,
      lintegral_prod (fun a => ∫⁻ y, F (e (a,z)) y ∂pointLaw) (hg.comp ha).aemeasurable,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun b => ?_
    simp only [markedSum,time,he,hu]
    exact mecke (F:=fun w y => F (e ((b,w),z)) y)
      (hf.comp ((ha.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))

theorem marked_density (hf : Measurable (Function.uncurry F)) :
    (∫⁻ z, markedSum i F z ∂joint n) =
      ∫⁻ y in Ioc start 1, ENNReal.ofReal (speed y) * ∫⁻ z, F z y ∂joint n := by
  have hg : Measurable (fun y => ∫⁻ z, F z y ∂joint n) := Measurable.lintegral_prod_left hf
  rw [marked_average i hf,lintegral_lintegral_swap hf.aemeasurable,pointLaw,
    lintegral_withDensity_eq_lintegral_mul _ (speed_meas.div_const mass).ennreal_ofReal hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply,← mul_assoc,← ENNReal.ofReal_mul mass_pos.le,
    mul_div_cancel₀ _ mass_pos.ne']

theorem marked_expectation {f : Seeds n → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hp : ∀ z y, 0 ≤ f z y) (hi : ∀ y, Integrable (fun z => f z y) (joint n)) :
    (∫ z, ∑ j ∈ Finset.range (z i).2.1, f (remove i j z) (time z (i,j)) ∂joint n) =
      ∫ y in start..1, speed y * ∫ z, f z y ∂joint n := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  have ha : Measurable (fun z : Seeds n =>
      ∑ j ∈ Finset.range (z i).2.1, f (remove i j z) (time z (i,j))) := by
    apply along (a:=fun z : Seeds n => (z i).2.1)
      (f:=fun z k => ∑ j ∈ Finset.range k, f (remove i j z) (time z (i,j))) hm.snd.fst
    intro k
    exact Finset.measurable_fun_sum _ fun j _ =>
      hf.comp ((remove_meas i j).prodMk (time_meas (i,j)))
  have hb : Measurable (fun y => ∫ z, f z y ∂joint n) :=
    hf.stronglyMeasurable.integral_prod_left.measurable
  have hc : 0 ≤ᵐ[volume.restrict (Ioc start 1)] (fun y => speed y * ∫ z, f z y ∂joint n) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact mul_nonneg (speed_positive hy.1.le).le (integral_nonneg fun z => hp z y)
  rw [intervalIntegral.integral_of_le span,integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => Finset.sum_nonneg fun _ _ => hp _ _)
      ha.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae hc
      (speed_meas.mul hb).aestronglyMeasurable]
  have he := marked_density i (F:=fun z y => ENNReal.ofReal (f z y)) hf.ennreal_ofReal
  congr 1
  refine Eq.trans ?_ (he.trans ?_)
  · apply lintegral_congr
    intro z
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _ _)
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [ENNReal.ofReal_mul (speed_positive hy.1.le).le,ofReal_integral_eq_lintegral_ofReal
      (hi y) (Filter.Eventually.of_forall fun z => hp z y)]

end
end Secretary.General.Forecast.Rings
