import Secretary.RingSpan

/-! A measurable contraction charge for each marked point. The
integrability bound uses the full number of points on its clock. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

theorem clock_count_int (i : Fin n) :
    Integrable (fun z : Seeds n => ((z i).2.1 : ℝ)) (joint n) := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  refine ⟨((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hm.snd.fst).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)).mpr ?_⟩
  have h := marked_average i (F:=fun _ _ => 1) measurable_const
  simp only [ENNReal.ofReal_natCast]
  simpa [markedSum] using h.trans_lt (by simp)

variable (H G : Items n → Items n)

def tollAt (i : Fin n) (t : ℝ) (z : Seeds n) (y : ℝ) :=
  toll M f H G (runList M f (record (min y 1) z)) (shown z y) (shown z t) i

theorem tollAt_meas (i : Fin n) (t : ℝ) :
    Measurable (Function.uncurry (tollAt M f H G i t)) :=
  (measurable_of_countable (fun p : Record n × Items n × Items n =>
    toll M f H G (runList M f p.1) p.2.1 p.2.2 i)).comp
    (record_joint.prodMk (shown_joint.prodMk
      ((shown_meas (t:=fun _ => t) measurable_const).comp measurable_fst)))

theorem tollAt_bounds (i : Fin n) (t : ℝ) (z : Seeds n) (y : ℝ) :
    tollAt M f H G i t z y ∈ Icc (0:ℝ) 1 := by
  unfold tollAt toll
  split <;> simp

theorem tollAt_int (i : Fin n) (t y : ℝ) :
    Integrable (fun z => tollAt M f H G i t z y) (joint n) := by
  apply Integrable.of_bound ((tollAt_meas M f H G i t).of_uncurry_right
    (y:=y)).aestronglyMeasurable 1
  filter_upwards with z
  have h := tollAt_bounds M f H G i t z y
  exact (Real.norm_of_nonneg h.1).trans_le h.2

def tollCut (i : Fin n) (t x u : ℝ) (z : Seeds n) (y : ℝ) :=
  if y ∈ Ioc x u then tollAt M f H G i t z y else 0

theorem tollCut_meas (i : Fin n) (t x u : ℝ) :
    Measurable (Function.uncurry (tollCut M f H G i t x u)) :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    (tollAt_meas M f H G i t) measurable_const

theorem tollCut_bounds (i : Fin n) (t x u : ℝ) (z : Seeds n) (y : ℝ) :
    tollCut M f H G i t x u z y ∈ Icc (0:ℝ) 1 := by
  unfold tollCut
  split
  · exact tollAt_bounds M f H G i t z y
  simp

def eventToll (t x u : ℝ) (z : Seeds n) (a : Slot n) :=
  tollCut M f H G a.1 t x u (remove a.1 a.2 z) (time z a)

def clockToll (i : Fin n) (t x u : ℝ) (z : Seeds n) :=
  ∑ j ∈ Finset.range (z i).2.1, eventToll M f H G t x u z (i,j)

theorem clockToll_int (i : Fin n) (t x u : ℝ) :
    Integrable (clockToll M f H G i t x u) (joint n) := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  have he : Measurable (clockToll M f H G i t x u) := by
    apply along (a:=fun z : Seeds n => (z i).2.1)
      (f:=fun z k => ∑ j ∈ Finset.range k, eventToll M f H G t x u z (i,j)) hm.snd.fst
    intro k
    exact Finset.measurable_fun_sum _ fun j _ =>
      (tollCut_meas M f H G i t x u).comp ((remove_meas i j).prodMk (time_meas (i,j)))
  refine (clock_count_int i).mono' he.aestronglyMeasurable ?_
  filter_upwards with z
  have hb (j : ℕ) : eventToll M f H G t x u z (i,j) ∈ Icc (0:ℝ) 1 :=
    tollCut_bounds M f H G i t x u _ _
  rw [clockToll,Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => (hb j).1)]
  simpa using (Finset.sum_le_card_nsmul (Finset.range (z i).2.1)
    (fun j => eventToll M f H G t x u z (i,j)) 1 (fun j _ => (hb j).2))

def tollRate (i : Fin n) (t y : ℝ) :=
  speed y * ∫ z, tollAt M f H G i t z y ∂joint n

theorem tollRate_int (i : Fin n) (t : ℝ) : FiniteInt (tollRate M f H G i t) := by
  have hm : Measurable (fun y => ∫ z, tollAt M f H G i t z y ∂joint n) :=
    (tollAt_meas M f H G i t).stronglyMeasurable.integral_prod_left.measurable
  refine IntervalIntegrable.continuousOn_mul (f:=fun y =>
    ∫ z, tollAt M f H G i t z y ∂joint n) ?_ speed_cont
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le span]
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards with y
  rw [Real.norm_of_nonneg (integral_nonneg fun z => (tollAt_bounds M f H G i t z y).1)]
  simpa using integral_mono (tollAt_int M f H G i t y) (integrable_const (1:ℝ))
    (fun z => (tollAt_bounds M f H G i t z y).2)

theorem clockToll_mean (i : Fin n) (t : ℝ) {x u : ℝ} (hx : start ≤ x) (h : x ≤ u) (hu : u ≤ 1) :
    (∫ z, clockToll M f H G i t x u z ∂joint n) = ∫ y in x..u, tollRate M f H G i t y := by
  have hi (y) : Integrable (fun z => tollCut M f H G i t x u z y) (joint n) := by
    by_cases hy : y ∈ Ioc x u
    · simp only [tollCut,hy,↓reduceIte]
      exact tollAt_int M f H G i t y
    simp only [tollCut,hy,↓reduceIte]
    exact integrable_const _
  refine (marked_expectation i (tollCut_meas M f H G i t x u)
    (fun z y => (tollCut_bounds M f H G i t x u z y).1) hi).trans ?_
  have he : (fun y => speed y * ∫ z, tollCut M f H G i t x u z y ∂joint n) =
      (Ioc x u).indicator (tollRate M f H G i t) := by
    funext y
    by_cases hy : y ∈ Ioc x u <;> simp [Set.indicator,tollCut,hy,tollRate]
  rw [he,intervalIntegral.integral_of_le span,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hx hu),intervalIntegral.integral_of_le h]

end
end Secretary.General.Forecast.Rings
