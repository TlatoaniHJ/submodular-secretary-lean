import Secretary.RingThinStart

/-! Measurability of thinned extensions. The greedy scan depends on
the weights only through a finite matrix of comparisons. -/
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

variable (O : Items n) (d : Fin n → ℝ)

theorem coinMean_meas (l : List (Fin n)) (F : Objective n) (A : Items n) :
    Measurable (fun p => coinMean l p F A) := by
  induction l generalizing A with
  | nil => exact measurable_const
  | cons j l ih =>
    have h := measurable_pi_apply (X:=fun _ : Fin n => ℝ) j
    exact ((measurable_const.sub h).mul (ih A)).add (h.mul (ih (insert j A)))

theorem thinWeight_meas :
    Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      thinWeight f O d x.1.1 x.1.2 x.2) := by
  apply measurable_from_prod_countable_right
  intro a
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ O \ a.2
  · simp only [thinWeight,h,↓reduceIte]
    exact coinMean_meas _ _ _
  simp [thinWeight,h]

theorem packing_meas :
    Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      packing M x.1.1 x.1.2 x.2) := by
  apply measurable_from_prod_countable_right
  rintro ⟨A,T⟩
  let cmp := fun (v : Fin n → ℝ) i j => decide (v j < v i ∨ (v i = v j ∧ i ≤ j))
  have hm : Measurable cmp := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    have hv := fun k => measurable_pi_apply (X:=fun _ : Fin n => ℝ) k
    have h : MeasurableSet {v : Fin n → ℝ | v j < v i ∨ (v i = v j ∧ i ≤ j)} :=
      (measurableSet_lt (hv j) (hv i)).union
        ((measurableSet_eq_fun (hv i) (hv j)).inter (MeasurableSet.const _))
    simp only [cmp,show ∀ b : Prop, ∀ [d : Decidable b], decide b =
      (if b then true else false) by intro b d; by_cases hb : b <;> simp [hb]]
    exact Measurable.ite h measurable_const measurable_const
  exact (measurable_of_countable (fun c : Fin n → Fin n → Bool =>
    ((Arrival.scan A (((A ∪ T) \ A).toList.mergeSort c) ∅).run M Finset.univ).1)).comp hm

theorem worth_meas :
    Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      worth M x.1.1 x.1.2 x.2) := by
  have h : Measurable (fun x : Items n × (Fin n → ℝ) => ∑ i ∈ x.1, x.2 i) := by
    apply measurable_from_prod_countable_right
    exact fun S => Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  exact h.comp ((packing_meas M).prodMk measurable_snd)

theorem thinProb_joint (u : ℝ) :
    Measurable (fun x : (ℝ × ℝ) × Seed => thinProb x.1.1 u x.1.2 x.2) := by
  let g := fun (a : ℝ × ℝ) (y : ℝ) =>
    (Ioc (min a.1 u) u).indicator (intensity a.2) y
  have hm : Measurable (Function.uncurry g) := by
    have h : MeasurableSet {x : (ℝ × ℝ) × ℝ | x.2 ∈ Ioc (min x.1.1 u) u} :=
      (measurableSet_lt (measurable_fst.fst.min measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite h (Measurable.ite
      (measurableSet_le measurable_fst.snd (horizon_cont.measurable.comp measurable_snd))
      (horizon_cont.measurable.comp measurable_snd).inv measurable_const) measurable_const
  have he : Measurable (fun a : ℝ × ℝ => survival (min a.1 u) u a.2) := by
    have e : (fun a : ℝ × ℝ => survival (min a.1 u) u a.2) =
        (fun a => Real.exp (-(∫ y, g a y))) := by
      funext a
      simp only [g,survival,integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (min_le_right _ _)]
    rw [e]
    exact Real.continuous_exp.measurable.comp
      (hm.stronglyMeasurable.integral_prod_right.measurable.neg)
  exact measurable_const.sub ((measurable_const.sub measurable_fst.snd).mul
    (he.comp (measurable_fst.fst.prodMk measurable_snd.fst)))

def thinProcess (u t : ℝ) (x : (ℝ × ℝ) × Seeds n) :=
  let q := stateAt M f x.2 x.1.1
  let w := thinWeight f O d (options O x.1.1 t x.2) q.2 (thinProb x.1.1 u x.1.2 ∘ x.2)
  worth M q.1 (O ∩ shown x.2 t) w

theorem thinProcess_meas (u t : ℝ) : Measurable (thinProcess M f O d u t) := by
  have hxs : Measurable (fun x : (ℝ × ℝ) × Seeds n => (x.2,x.1.1)) :=
    measurable_snd.prodMk measurable_fst.fst
  have hs := (stateAt_meas M f).comp hxs
  have hp : Measurable (fun x : (ℝ × ℝ) × Seeds n => thinProb x.1.1 u x.1.2 ∘ x.2) := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun x : (ℝ × ℝ) × Seeds n => (x.1,x.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (thinProb_joint u).comp h
  have hv : Measurable (fun x : (ℝ × ℝ) × Seeds n => shown x.2 t) :=
    (shown_meas (t:=fun _ => t) measurable_const).comp measurable_snd
  have hT := (measurable_of_countable (fun T => O ∩ T)).comp hv
  have hU := (options_joint O t).comp hxs
  have hw := (thinWeight_meas f O d).comp ((hU.prodMk hs.snd).prodMk hp)
  have h := (worth_meas M).comp ((hs.fst.prodMk hT).prodMk hw)
  change Measurable (fun x => thinProcess M f O d u t x)
  simpa only [thinProcess,Function.comp_def,Function.uncurry] using h

theorem thinProcess_eq (u t : ℝ) {s : ℝ} (hs : s ≤ 1) (r : ℝ) (z : Seeds n) :
    thinProcess M f O d u t ((s,r),z) = thinValue M f O d u s t r z := by
  simp only [thinProcess,thinValue,thinAt,stateAt_eq M f z hs]

end
end Secretary.General.Forecast.Rings
