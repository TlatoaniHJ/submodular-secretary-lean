import Secretary.RingEarlyMean

/-! Measurability and a uniform integrable bound for the residual
cost of all nominees prior to the switch. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t : ℝ)

def residualProcess (x : (ℝ × ℝ) × Seeds n) :=
  earlyResidual M f O d u x.1.2 x.2 (stateAt M f x.2 x.1.1) (shown x.2 t)
    (options O x.1.1 t x.2) x.1.1

theorem gapCost_meas (c i : Fin n) :
    Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      gapCost f O d x.1.1 x.1.2 c x.2 i) := by
  apply measurable_from_prod_countable_right
  intro a
  unfold gapCost
  exact (coinMean_meas O.toList (coinDiff (pinGap f O d a.1 a.2 c) i) ∅).neg

theorem residualProcess_meas : Measurable (residualProcess M f O d u t) := by
  let proj : ((ℝ × ℝ) × Seeds n) → Seeds n × ℝ := fun x => (x.2,x.1.1)
  have hx : Measurable proj := measurable_snd.prodMk measurable_fst.fst
  let q : ((ℝ × ℝ) × Seeds n) → State n := Function.uncurry (stateAt M f) ∘ proj
  let U := fun x : ((ℝ × ℝ) × Seeds n) => options O x.1.1 t x.2
  let p := fun x : ((ℝ × ℝ) × Seeds n) => thinProb x.1.1 u x.1.2 ∘ x.2
  have hq : Measurable q := (stateAt_meas M f).comp hx
  have hU : Measurable U := by
    simpa only [U,proj,Function.comp_def] using (options_joint O t).comp hx
  have hp : Measurable p := by
    apply Measurable.of_eval
    intro i
    have h : Measurable (fun x : ((ℝ × ℝ) × Seeds n) => (x.1,x.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact (thinProb_joint u).comp h
  have hc : Measurable (fun x : ((ℝ × ℝ) × Seeds n) => choices M f (shown x.2 x.1.1) (q x)) :=
    by simpa only [proj,Function.comp_def,Function.uncurry_apply_pair] using
      (measurable_of_countable (fun x : Items n × State n => choices M f x.1 x.2)).comp
        (((shown_joint (n:=n)).comp hx).prodMk hq)
  let B := fun c i (x : ((ℝ × ℝ) × Seeds n)) => gapCost f O d (U x) (q x).2 c (p x) i
  let C := fun c (x : ((ℝ × ℝ) × Seeds n)) => ∑ i ∈ (O ∩ shown x.2 t).erase c, B c i x
  have he (c : Fin n) : Measurable (C c) := by
    have hb (i) : Measurable (B c i) := by
      simpa only [B,Function.comp_def] using
        (gapCost_meas f O d c i).comp ((hU.prodMk hq.snd).prodMk hp)
    have hk : Measurable (fun x : ((ℝ × ℝ) × Seeds n) => (O ∩ shown x.2 t).erase c) :=
      by simpa only [proj,Function.comp_def] using
        (measurable_of_countable (fun S : Items n => S.erase c)).comp ((target_meas O t).comp hx)
    exact varying_sum_meas (b:=B c) hk hb
  have hv := varying_sum_meas (b:=C) hc he
  change Measurable (fun x => residualProcess M f O d u t x)
  simpa only [C,B,proj,q,p,U,Function.comp_def,Function.uncurry_apply_pair,residualProcess,
    earlyResidual] using hv

def residualRate (x : ℝ × ℝ) :=
  speed t * (speed x.1 * ∫ z, residualProcess M f O d u t (x,z) ∂joint n)

theorem residualRate_meas : Measurable (residualRate M f O d u t) :=
  measurable_const.mul ((speed_meas.comp measurable_fst).mul
    (residualProcess_meas M f O d u t).stronglyMeasurable.integral_prod_right'.measurable)

variable {u f O d} {s r : ℝ}

theorem residualProcess_bound (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (z : Seeds n) :
    ‖residualProcess M f O d u t ((s,r),z)‖ ≤ ∑ _ : Fin n, ∑ i, d i := by
  let q := stateAt M f z s
  let U := options O s t z
  have hp : ∀ i, (thinProb s u r ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i => thinProb_range hs hu hr (z i)
  have h₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hd.nonneg i)
  unfold residualProcess earlyResidual
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ =>
    gapCost_nonneg U q.2 c hf hd hp i)]
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => h₀))
  intro c _
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun i _ _ => hd.nonneg i))
  intro i hi
  exact (gapCost_le U q.2 c hf hd hp (Finset.mem_inter.mp (Finset.mem_erase.mp hi).2).1).trans
    (min_le_left _ _)

theorem residualProcess_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => residualProcess M f O d u t ((s,r),z)) (joint n) :=
  Integrable.of_bound ((residualProcess_meas M f O d u t).comp
    ((measurable_const (a:=(s,r))).prodMk measurable_id)).aestronglyMeasurable _
    (Filter.Eventually.of_forall (residualProcess_bound M t hf hd hu hs hr))

theorem residualRate_bound (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) :
    ‖residualRate M f O d u t (s,r)‖ ≤ ‖speed t‖ * (start⁻¹ * ∑ _ : Fin n, ∑ i, d i) := by
  rw [residualRate,norm_mul,norm_mul,Real.norm_of_nonneg (speed_bound hs).1]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (speed_bound hs).2 ?_ (norm_nonneg _)
    ((speed_bound hs).1.trans (speed_bound hs).2)) (norm_nonneg _)
  simpa using norm_integral_le_of_norm_le_const (μ:=joint n)
    (Filter.Eventually.of_forall (residualProcess_bound M t hf hd hu hs hr))

end
end Secretary.General.Forecast.Rings
