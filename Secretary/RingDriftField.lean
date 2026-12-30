import Secretary.RingEarlyFee

/-! A jointly measurable version of the pre-switch drift. Each mixed
difference is bounded by its owner's cap. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t r : ℝ)

theorem thinSlope_meas (i c : Fin n) :
    Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      thinSlope f O d x.1.1 x.1.2 x.2 i c) := by
  apply measurable_from_prod_countable_right
  intro a
  by_cases h : i ∈ O \ a.2 ∧ c ∈ O \ a.2
  · simp only [thinSlope,h]
    exact (coinMean_meas _ _ _).neg
  simp only [thinSlope,h]
  exact measurable_const

def driftField (z : Seeds n) (s : ℝ) :=
  let q := stateAt M f z s
  let U := options O s t z
  let p := thinProb s u r ∘ z
  let K := packing M q.1 (O ∩ shown z t) (thinWeight f O d U q.2 p)
  speed s * ∑ c ∈ O ∩ shown z s, (1 - p c) * ∑ i ∈ K, thinSlope f O d U q.2 p i c

theorem varying_sum_meas {X : Type} [MeasurableSpace X] {L : X → Items n}
    {b : Fin n → X → ℝ} (hL : Measurable L) (hb : ∀ i, Measurable (b i)) :
    Measurable (fun x => ∑ i ∈ L x, b i x) := by
  have h : Measurable (fun p : Items n × X => ∑ i ∈ p.1, b i p.2) := by
    apply measurable_from_prod_countable_right
    exact fun S => Finset.measurable_fun_sum _ fun i _ => hb i
  exact h.comp (hL.prodMk measurable_id)

theorem driftField_meas : Measurable (Function.uncurry (driftField M f O d u t r)) := by
  let q : Seeds n × ℝ → State n := Function.uncurry (stateAt M f)
  let U := fun x : Seeds n × ℝ => options O x.2 t x.1
  let p := fun x : Seeds n × ℝ => thinProb x.2 u r ∘ x.1
  let K := fun x : Seeds n × ℝ => packing M (q x).1 (O ∩ shown x.1 t) (thinWeight f O d (U x) (q x).2 (p x))
  have hq : Measurable q := stateAt_meas M f
  have hp : Measurable p := earlyProb_meas u r
  have hU : Measurable U := options_joint O t
  have hk : Measurable K := (packing_meas M).comp
    ((hq.fst.prodMk (target_meas O t)).prodMk (earlyWeight_meas f O d u r hq hU))
  have hc : Measurable (fun x : Seeds n × ℝ => O ∩ shown x.1 x.2) :=
    (measurable_of_countable (fun S : Items n => O ∩ S)).comp (shown_joint (n:=n))
  let b := fun (c : Fin n) (x : Seeds n × ℝ) => (1 - p x c) *
      ∑ i ∈ K x, thinSlope f O d (U x) (q x).2 (p x) i c
  have he (c : Fin n) : Measurable (b c) := by
    have hi (i) : Measurable fun x => thinSlope f O d (U x) (q x).2 (p x) i c :=
      by simpa only [Function.comp_def] using (thinSlope_meas f O d i c).comp ((hU.prodMk hq.snd).prodMk hp)
    have hj : Measurable (fun x => p x c) := (measurable_pi_apply (X:=fun _ : Fin n => ℝ) c).comp hp
    exact ((measurable_const (a:=(1:ℝ))).sub hj).mul (varying_sum_meas
      (b:=fun i x => thinSlope f O d (U x) (q x).2 (p x) i c) hk hi)
  exact (speed_meas.comp measurable_snd).mul (varying_sum_meas (b:=b) hc he)

variable {f O d u r} {s : ℝ}

theorem thinSlope_upper (hf : Submodular f) (hd : Caps f O d)
    (U A : Items n) {p : Fin n → ℝ} (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (i c : Fin n) :
    thinSlope f O d U A p i c ≤ d i := by
  unfold thinSlope
  split
  next h =>
    rw [neg_le]
    refine le_trans (coinMean_const _ _ _ _).symm.le (coinMean_mono (fun j _ => hp j) ?_ _)
    intro J
    have hu := Finset.mem_union_left U (Finset.mem_sdiff.mp h.1).1
    have h₁ : 0 ≤ coinDiff (Forecast.capped f d (O ∪ U) A) i (insert c J) :=
      sub_nonneg.mpr (capped_mono hd.nonneg _ _ _ ((Finset.erase_subset _ _).trans
        (Finset.subset_insert _ _)))
    have h₂ : coinDiff (Forecast.capped f d (O ∪ U) A) i (J.erase c) ≤ d i := by
      have he := capped_marginal hf hd.nonneg A hu (Finset.notMem_erase i (J.erase c))
      rw [Finset.insert_erase_eq_insert] at he
      exact he.trans (min_le_left _ _)
    rw [coinDiff]
    linarith only [h₁,h₂]
  exact hd.nonneg i

theorem driftField_eq (f : Objective n) (O : Items n) (d : Fin n → ℝ) (r : ℝ)
    (hs : s ≤ u) (hu : u ≤ 1) (z : Seeds n) :
    driftField M f O d u t r z s = alongPath M f O t z (driftPath M f O d u t r z) s := by
  simp only [driftField,alongPath,driftPath,earlyDrift,earlyPair,stateAt_eq M f z (hs.trans hu),
    Function.comp_def,thinProb,min_eq_left hs,sub_sub_cancel]

theorem driftField_bound (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start u) (z : Seeds n) :
    ‖driftField M f O d u t r z s‖ ≤ start⁻¹ * ∑ _ : Fin n, ∑ i, d i := by
  rw [driftField_eq M t f O d r hs.2 hu.2,alongPath,driftPath,
    Real.norm_of_nonneg (earlyDrift_nonneg M z _ _ hf hd hu.1 hr _ hs.1 hs.2)]
  have hv := speed_bound hs.1
  have h₀ : (0:ℝ) ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd.nonneg i)
  refine mul_le_mul hv.2 ?_ (Finset.sum_nonneg fun c _ =>
    earlyPair_nonneg M z _ _ hf hd hu.1 hr _ hs.1 hs.2 c) (hv.1.trans hv.2)
  refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => h₀))
  intro c _
  have hp : ∀ j, (thinProb s u r ∘ z) j ∈ Icc (0:ℝ) 1 :=
    fun j => thinProb_range hs.1 hu.1 hr (z j)
  have hle : (1-r) * survival s u (z c).1 ≤ 1 :=
    (mul_le_of_le_one_left (survival_range hs.1 hs.2 _).1
      (sub_le_self (1:ℝ) hr.1)).trans (survival_range hs.1 hs.2 _).2
  unfold earlyPair
  refine (mul_le_of_le_one_left (Finset.sum_nonneg (fun i _ =>
    thinSlope_nonneg _ _ hf hd hp i c)) hle).trans ?_
  exact (Finset.sum_le_sum fun i _ => thinSlope_upper hf hd _ _ hp i c).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hd.nonneg i))

end
end Secretary.General.Forecast.Rings
