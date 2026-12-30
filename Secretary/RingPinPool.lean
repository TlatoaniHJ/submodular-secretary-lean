import Secretary.RingWeightedResidual

/-! Integrating the residual over the interpolation parameter consumes
at most the initial gap of each nominee. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t s : ℝ)

def pinPool (z : Seeds n) : ℝ :=
  ∑ c ∈ choices M f (shown z s) (stateAt M f z s),
    coinMean O.toList (thinProb s u 0 ∘ z)
      (pinGap f O d (options O s t z) (stateAt M f z s).2 c) ∅

def pinRate (s : ℝ) : ℝ :=
  if s ∈ Icc start u then speed s * ∫ z, pinPool M f O d u t s z ∂joint n else 0

variable {u s}

theorem interpolate_deriv (hsu : s ≤ u) (z : Seeds n) (x : ℝ) (i : Fin n) :
    HasDerivAt (fun r => (thinProb s u r ∘ z) i) (survival s u (z i).1) x := by
  simp only [Function.comp_def,thinProb,min_eq_left hsu]
  convert (((hasDerivAt_id' x).const_sub 1).mul_const (survival s u (z i).1)).const_sub 1 using 1
  ring

theorem residual_integral_le (hsu : s ≤ u) (hu : u ≤ 1) (z : Seeds n) :
    (∫ r in (0:ℝ)..1, weightedResidual M f O d u s t r z) ≤ pinPool M f O d u t s z := by
  let q := replay M f s z
  let U := options O s t z
  let P := fun r => thinProb s u r ∘ z
  let v := fun i => survival s u (z i).1
  let B := fun c i r => v i * gapCost f O d U q.2 c (P r) i
  have hi (c i) : IntervalIntegrable (B c i) volume 0 1 :=
    (gapCost_int f O d U q.2 c (P:=P)
      (fun i => continuous_iff_continuousAt.mpr fun x => (interpolate_deriv hsu z x i).continuousAt)
      i).const_mul _
  let C := fun c r => ∑ i ∈ O, B c i r
  have hj (c) : IntervalIntegrable (C c) volume 0 1 :=
    by simpa only [C,← Finset.sum_apply] using IntervalIntegrable.sum O (fun i _ => hi c i)
  simp only [pinPool,stateAt_eq M f z (hsu.trans hu),weightedResidual]
  rw [intervalIntegral.integral_finsetSum (f:=C) (fun c _ => hj c)]
  refine Finset.sum_le_sum fun c _ => ?_
  unfold C
  rw [intervalIntegral.integral_finsetSum (f:=B c) (fun i _ => hi c i)]
  simp only [B,intervalIntegral.integral_const_mul]
  rw [gapCost_integral f O d U q.2 c (P:=P) (v:=v) (interpolate_deriv hsu z)]
  apply sub_le_self
  have he : P 1 = fun _ => 1 := by
    ext i
    simp [P,thinProb]
  rw [he,coinMean_full]
  exact pinGap_nonneg ..

theorem pinPool_meas (u : ℝ) :
    Measurable (fun x : Seeds n × ℝ => pinPool M f O d u t x.2 x.1) := by
  have hc : Measurable (fun x : Seeds n × ℝ =>
      choices M f (shown x.1 x.2) (stateAt M f x.1 x.2)) :=
    (measurable_of_countable (fun x : Items n × State n => choices M f x.1 x.2)).comp
      (shown_joint.prodMk (stateAt_meas M f))
  unfold pinPool
  refine varying_sum_meas hc fun c => ?_
  have he : Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      coinMean O.toList x.2 (pinGap f O d x.1.1 x.1.2 c) ∅) := by
    apply measurable_from_prod_countable_right
    exact fun a => coinMean_meas O.toList (pinGap f O d a.1 a.2 c) ∅
  simpa only [Function.comp_def,Function.uncurry] using
    he.comp (((options_joint O t).prodMk (stateAt_meas M f).snd).prodMk (earlyProb_meas u 0))

theorem pinRate_meas (u : ℝ) : Measurable (pinRate M f O d u t) :=
  Measurable.ite measurableSet_Icc (speed_meas.mul
    (pinPool_meas M f O d t u).stronglyMeasurable.integral_prod_left'.measurable) measurable_const

variable {f O d}

theorem pinPool_range (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) (z : Seeds n) : pinPool M f O d u t s z ∈
      Icc 0 (nomineesValue M f d (replay M f s z) (shown z s)) := by
  have hp : ∀ i ∈ O.toList, (thinProb s u 0 ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i _ => thinProb_range hs.1 (hs.1.trans hs.2) ⟨le_rfl,zero_le_one⟩ (z i)
  simp only [pinPool,stateAt_eq M f z (hs.2.trans hu),nomineesValue,prize]
  constructor
  · refine Finset.sum_nonneg fun c _ => ?_
    exact (coinMean_const ..).symm.le.trans (coinMean_mono (F:=fun _ => 0)
      hp (fun J => pinGap_nonneg _ _ _ _ _ _ J) ∅)
  refine Finset.sum_le_sum fun c _ => ?_
  exact (coinMean_mono (K:=fun _ => max 0 (gain f (replay M f s z).2 c - d c))
    hp (pinGap_upper _ _ c hf hd) ∅).trans_eq (coinMean_const ..)

theorem pinPool_int (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) : Integrable (pinPool M f O d u t s) (joint n) := by
  apply (nomineesValue_int M f d s).mono'
    ((pinPool_meas M f O d t u).comp (measurable_id.prodMk
      (measurable_const (a:=s)))).aestronglyMeasurable
  filter_upwards with z
  have h := pinPool_range M t hf hd hs hu z
  exact (Real.norm_of_nonneg h.1).le.trans h.2

end
end Secretary.General.Forecast.Rings
