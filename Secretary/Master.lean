import Secretary.BirthLaw
import Mathlib.Probability.Distributions.Poisson.Basic

/-! The master clock on [1/e,1]. Sample a Poisson count of mean n
and uniform log-times conditional on the count. The time intensity
of the combined clock is n/t. -/
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace Secretary.Master
open Residual Arrival
noncomputable section

theorem count_mean (r : ℝ≥0) :
    Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure r) ∧
    (∫ k : ℕ, (k:ℝ) ∂poissonMeasure r) = r := by
  have h : HasSum (fun k : ℕ => Real.exp (-r) * (r:ℝ)^k / k.factorial * k) (r:ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    have h0 := (hasSum_one_poissonMeasure r).mul_right (r:ℝ)
    simp only [sum_range_one,Nat.cast_zero,mul_zero,sub_zero,one_mul] at h0 ⊢
    refine h0.congr_fun ?_
    intro k
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  have hi : Integrable (fun k : ℕ => (k:ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa using h.summable
  refine ⟨hi,?_⟩
  rw [integral_poissonMeasure' hi]
  simpa only [smul_eq_mul] using h.tsum_eq

def time (u : ℝ) := Real.exp (u - 1)

theorem log_mem {s : ℝ} (h : s ∈ Set.Icc cutoff 1) :
    Real.log s + 1 ∈ Set.Icc (0:ℝ) 1 := by
  have he : cutoff = Real.exp (-1) := by rw [cutoff,Real.exp_neg,one_div]
  rw [he] at h
  have hp := (Real.exp_pos _).trans_le h.1
  have hlo := Real.log_le_log (Real.exp_pos _) h.1
  have hhi := Real.log_le_log hp h.2
  rw [Real.log_exp] at hlo
  rw [Real.log_one] at hhi
  constructor <;> linarith

theorem time_before {s : ℝ} (h : s ∈ Set.Icc cutoff 1) (u : ℝ) :
    time u ≤ s ↔ u ≤ Real.log s + 1 := by
  have hp := Payments.cutoff_bounds.1.trans_le h.1
  rw [time,← Real.le_log_iff_exp_le hp,sub_le_iff_le_add]


variable {m : ℕ} (u : Fin m → ℝ) (s t : ℝ)

def order := (List.finRange m).mergeSort (fun i j => decide (time (u i) ≤ time (u j)))
def schedule := (order u).map (fun i => time (u i))

theorem sorted : (schedule u).Pairwise (· ≤ ·) := by
  rw [schedule,List.pairwise_map]
  simp only [order]
  have h := List.pairwise_mergeSort (le := fun i j : Fin m => decide (time (u i) ≤ time (u j)))
    (by simp; exact fun _ _ _ h k => h.trans k)
    (by simpa using (fun i j => le_total (time (u i)) (time (u j)))) (List.finRange m)
  simpa using h

def prior (s : ℝ) (a : ℝ) := if time a ≤ s then (1:ℝ) else 0
def count := ∑ i, (prior t (u i) - prior s (u i))

theorem prior_integrable (i : Fin m) :
    Integrable (fun u => prior s (u i)) (birthLaw m) := by
  have h : Measurable (fun u : Fin m → ℝ => time (u i)) :=
    ((measurable_pi_apply i).sub_const _).exp
  exact (integrable_const (1:ℝ)).indicator (measurableSet_le h measurable_const)

theorem prior_mean (hs : s ∈ Set.Icc cutoff 1) (i : Fin m) :
    (∫ u, prior s (u i) ∂birthLaw m) = Real.log s + 1 := by
  have hp : MeasurePreserving (fun u : Fin m → ℝ => u i) (birthLaw m) unitBirth :=
    measurePreserving_eval (fun _ : Fin m => unitBirth) i
  have hm : Measurable (prior s) :=
    Measurable.ite (measurableSet_le ((measurable_id.sub_const _).exp) measurable_const)
      measurable_const measurable_const
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
  simpa only [prior,time_before hs] using born_time _ (log_mem hs)

theorem count_integrable (m : ℕ) : Integrable (fun u => count u s t) (birthLaw m) :=
  integrable_finsetSum _ fun i _ => (prior_integrable t i).sub (prior_integrable s i)

theorem count_mean_given (hs : s ∈ Set.Icc cutoff 1) (ht : t ∈ Set.Icc cutoff 1) (m : ℕ) :
    (∫ u, count u s t ∂birthLaw m) = m * (Real.log t - Real.log s) := by
  unfold count
  have hi (i : Fin m) : Integrable (fun u => prior t (u i) - prior s (u i)) (birthLaw m) :=
    (prior_integrable t i).sub (prior_integrable s i)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [fun i : Fin m => integral_sub (prior_integrable t i) (prior_integrable s i),
    prior_mean s hs,prior_mean t ht,add_sub_add_right_eq_sub,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem intensity (hs : s ∈ Set.Icc cutoff 1) (ht : t ∈ Set.Icc cutoff 1) (n : ℕ) :
    (∫ m, ∫ u, count u s t ∂birthLaw m ∂poissonMeasure n) =
      (n:ℝ) * (Real.log t - Real.log s) := by
  simp only [count_mean_given s t hs ht]
  rw [integral_mul_const,(count_mean n).2]
  simp

end
end Secretary.Master
