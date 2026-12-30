import Secretary.StopCountMean

/-! Scalar guarantees for any fixed chronological stop schedule under
independent uniform births. Both rates depend only on k and the stops. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (l : List Stop) (k : ℕ)

theorem trajectory_depends (c d : ℝ → ℕ) (h : ∀ a ∈ l, c a.time = d a.time)
    (s x m : ℝ) :
    trajectory c (fun t => (c t : ℝ) / k * m) l s x =
      trajectory d (fun t => (d t : ℝ) / k * m) l s x := by
  induction l generalizing s x with
  | nil => rfl
  | cons a l ih =>
    simp only [trajectory,h a (List.mem_cons_self ..)]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) _ _

theorem scalar_depends : depends l (fun c => scalar k c l) := by
  intro c d h
  simpa [scalar] using trajectory_depends l k c d h 1 0 1

theorem refined_depends (c d : ℝ → ℕ) (h : ∀ a ∈ l, c a.time = d a.time) :
    refined k c l = refined k d l := by
  cases l with
  | nil => rfl
  | cons e l =>
    funext u a v
    simp only [refined,h e (List.mem_cons_self ..)]
    simpa only [mul_one] using trajectory_depends l k c d
      (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (startD e k a (d e.time) v) (startX e k (d e.time) u a v) 1

def scheduleScalar := countMean l k (fun c => scalar k c l)

def scheduleRate : Rate := fun u a v => countMean l k (fun c => refined k c l u a v)

variable (O : Items n)

theorem schedule_generic (hk : O.card = k) (hn : Nonnegative f) (hf : Submodular f)
    (ho : O.Nonempty) (hl : Chronological l) :
    scheduleScalar l k * f O ≤ scheduleValue f l := by
  have hd : depends l (fun c => scalar k c l * f O) :=
    fun c d h => congrArg (· * f O) (scalar_depends l k c d h)
  have h (b : Fin n → ℝ) := generic f O l (slotSet O b) (frequency l) (history l)
    hn hf ho hl (slots_mono O b) (frequency_nonneg l) (frequency_mass l)
    (fun ω => visible_mono _) (uniform_history l O)
  simp only [hk] at h
  simpa only [scheduleScalar,countMean,sum_mul,mul_assoc] using schedule_lower f O l hk _ hd h

variable (q : Fin n → ℝ) (cap : ℕ)

theorem schedule_reward (hi : Integrable (height O q) volume) :
    (∫ z, reward f O q cap (scheduleRate l k) z) = countMean l k
      (fun c => ∫ z, reward f O q cap (refined k c l) z) := by
  let R := fun ω : Pattern l k => refined k (fun t => (history l ω t).card) l
  have h (ω : Pattern l k) (_ : ω ∈ univ) :=
    (reward_integrable f O q cap hi (R ω)).const_mul (frequency l ω)
  have he : reward f O q cap (scheduleRate l k) =
      fun z => ∑ ω : Pattern l k, frequency l ω * reward f O q cap (R ω) z := by
    ext z
    simp only [reward,scheduleRate,countMean,sum_mul,mul_assoc,R]
  rw [he,integral_finsetSum _ h]
  exact sum_congr rfl fun ω _ => integral_const_mul _ _

theorem schedule_refined (hk : O.card = k) (ho : IsOptimum k f O) (hq : Shares f O q)
    (hn : Nonnegative f) (hf : Submodular f) (hne : O.Nonempty) (hc : 0 < cap)
    (hl : Chronological l) :
    (∫ z, reward f O q cap (scheduleRate l k) z) ≤ scheduleValue f l := by
  rw [schedule_reward f l k O q cap (hq.mass ho).1]
  apply schedule_lower f O l hk
  · intro c d h
    exact congrArg (fun R => ∫ z, reward f O q cap R z) (refined_depends l k c d h)
  · intro b
    have h := refined_bound f O q cap (slotSet O b) (frequency l) (history l)
      l ho hq hn hf hne hc hl (slots_mono O b) (frequency_nonneg l) (frequency_mass l)
      (fun ω => visible_mono _) (uniform_history l O)
      (fun e he => binomial_history l O e (List.mem_of_mem_head? he))
    rw [hk] at h
    exact h

end
end Secretary.RankStop
