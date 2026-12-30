import Secretary.RingResidualRate

/-! The joint law of the interpolation parameter and the replay
admits Fubini for the survival-weighted residual. -/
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

variable (O : Items n) (d : Fin n → ℝ) {u s : ℝ} (t : ℝ)

theorem weightedResidual_meas (hs : s ∈ Icc start u) (hu : u ≤ 1) :
    Measurable (Function.uncurry (weightedResidual M f O d u s t)) := by
  let p := fun x : ℝ × Seeds n => thinProb s u x.1 ∘ x.2
  have hp : Measurable p := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun x : ℝ × Seeds n => ((s,x.1),x.2 i)) :=
      (measurable_const.prodMk measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (thinProb_joint u).comp h
  let q := fun x : ℝ × Seeds n => replay M f s x.2
  let U := fun x : ℝ × Seeds n => options O s t x.2
  have hq : Measurable q := (replay_meas M f s).comp measurable_snd
  have hU : Measurable U := (options_meas O s t).comp measurable_snd
  have hc : Measurable (fun x : ℝ × Seeds n => choices M f (shown x.2 s) (q x)) :=
    (measurable_of_countable (fun x : Items n × State n => choices M f x.1 x.2)).comp
      (((shown_meas (t:=fun _ => s) measurable_const).comp measurable_snd).prodMk hq)
  let B := fun c i (x : ℝ × Seeds n) => survival s u (x.2 i).1 *
    gapCost f O d (U x) (q x).2 c (p x) i
  have hb (c i) : Measurable (B c i) := by
    have h : Measurable (fun x : ℝ × Seeds n => gapCost f O d (U x) (q x).2 c (p x) i) :=
      by simpa only [Function.comp_def] using
        (gapCost_meas f O d c i).comp ((hU.prodMk hq.snd).prodMk hp)
    exact ((survival_mono hs.1 hs.2 hu).measurable.comp
      ((measurable_pi_apply i).comp measurable_snd).fst).mul h
  exact varying_sum_meas (b:=fun c x => ∑ i ∈ O, B c i x) hc
    (fun c => Finset.measurable_fun_sum _ fun i _ => hb c i)

variable {f O d}

theorem weightedResidual_bound (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (z : Seeds n) :
    ‖weightedResidual M f O d u s t r z‖ ≤ ∑ _ : Fin n, ∑ i ∈ O, d i := by
  have hp : ∀ i, (thinProb s u r ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i => thinProb_range hs.1 (hs.1.trans hs.2) hr (z i)
  unfold weightedResidual
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (survival_range hs.1 hs.2 _).1 (gapCost_nonneg _ _ c hf hd hp i))]
  refine le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i hi => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Finset.sum_nonneg fun i _ => hd.nonneg i))
  exact (mul_le_of_le_one_left (gapCost_nonneg _ _ c hf hd hp i)
    (survival_range hs.1 hs.2 _).2).trans ((gapCost_le _ _ c hf hd hp hi).trans (min_le_left _ _))

theorem weightedResidual_int (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) : Integrable (Function.uncurry (weightedResidual M f O d u s t))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (joint n)) := by
  apply Integrable.of_bound (weightedResidual_meas M f O d t hs hu).aestronglyMeasurable
    (∑ _ : Fin n, ∑ i ∈ O, d i)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with x hx
  exact weightedResidual_bound M t hf hd hs (Ioc_subset_Icc_self hx) x.2

end
end Secretary.General.Forecast.Rings
