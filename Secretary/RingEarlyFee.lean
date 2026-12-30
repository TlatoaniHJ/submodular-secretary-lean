import Secretary.RingEarlyPath

/-! The positive losses at marks are bounded by the sum of caps.
Both values in the comparison use the same birth times. -/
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

theorem earlyProb_meas :
    Measurable (fun x : Seeds n × ℝ => thinProb x.2 u r ∘ x.1) := by
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun x : Seeds n × ℝ => ((x.2,r),x.1 i)) :=
    (measurable_snd.prodMk measurable_const).prodMk ((measurable_pi_apply i).comp measurable_fst)
  exact (thinProb_joint u).comp h

theorem earlyWeight_meas {q : Seeds n × ℝ → State n} {U : Seeds n × ℝ → Items n}
    (hq : Measurable q) (hU : Measurable U) :
    Measurable (fun x => thinWeight f O d (U x) (q x).2 (thinProb x.2 u r ∘ x.1)) :=
  (thinWeight_meas f O d).comp ((hU.prodMk hq.snd).prodMk (earlyProb_meas u r))

theorem target_meas :
    Measurable (fun x : Seeds n × ℝ => O ∩ shown x.1 t) :=
  (measurable_of_countable (fun T => O ∩ T)).comp
    ((shown_meas (t:=fun _ => t) measurable_const).comp measurable_fst)

theorem earlyWorth_meas {q : Seeds n × ℝ → State n} {U : Seeds n × ℝ → Items n}
    (hq : Measurable q) (hU : Measurable U) :
    Measurable (fun x => earlyWorth M f O d u r x.1 (q x) (shown x.1 t) (U x) x.2) :=
  (worth_meas M).comp ((hq.fst.prodMk (target_meas O t)).prodMk
    (earlyWeight_meas f O d u r hq hU))

theorem earlyFee_meas (c : Fin n) :
    Measurable (Function.uncurry (earlyFee M f O d u t r c)) := by
  have h₁ := earlyWorth_meas M f O d u t r (stateAt_meas M f)
    ((measurable_of_countable (fun U : Items n => insert c U)).comp (options_joint O t))
  have h₂ := earlyWorth_meas M f O d u t r
    ((measurable_of_countable (fun p : Items n × State n => purchase M f p.1 c p.2)).comp
      (shown_joint.prodMk (stateAt_meas M f))) (options_joint O t)
  exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    (measurable_const.max (h₁.sub h₂)) measurable_const

variable {u r f O d}

theorem earlyWorth_range (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hr : r ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : start ≤ s) (z : Seeds n) (q : State n) (T U : Items n) :
    earlyWorth M f O d u r z q T U s ∈ Icc 0 (∑ i, d i) := by
  have he := thin_range hf hd U q.2 (p:=thinProb s u r ∘ z)
    (fun j => thinProb_range hs hu hr (z j))
  refine ⟨worth_nonneg M _ _ _ (fun i => (he i).1),?_⟩
  refine (Finset.sum_le_sum fun i _ => (he i).2.trans (min_le_left _ _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hd.nonneg i)

theorem earlyFee_bounded (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hr : r ∈ Icc (0:ℝ) 1) : BoundedFee (earlyFee M f O d u t r) := by
  refine ⟨earlyFee_meas M f O d u t r,earlyFee_nonneg M f O d u t r,
    ∑ i, d i,fun c z s => ?_⟩
  have h₀ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => hd.nonneg i)
  unfold earlyFee
  split
  next hs =>
    have h := earlyWorth_range M hf hd hu hr hs.1.le z
    exact max_le h₀ ((sub_le_self _ (h _ _ _).1).trans (h _ _ _).2)
  exact h₀

end
end Secretary.General.Forecast.Rings
