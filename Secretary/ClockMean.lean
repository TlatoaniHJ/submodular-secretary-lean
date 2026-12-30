import Secretary.ClockObserve

/-! Expected statistics on the master clock. A bounded change per ring
gives a logarithmic modulus after integrating the count law. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master
open Arrival Residual
noncomputable section
variable {m n : ℕ} {s t : ℝ}

theorem count_nonneg (u : Fin m → ℝ) (hst : s ≤ t) : 0 ≤ count u s t := by
  apply sum_nonneg
  intro i _
  unfold prior
  by_cases h : time (u i) ≤ s
  · simp [h,h.trans hst]
  simp [h]
  split <;> simp

theorem same_rings (u : Fin m → ℝ) (hst : s ≤ t) (h : count u s t < 1) :
    rings (schedule u) s = rings (schedule u) t := by
  apply List.filter_congr
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  by_cases hi : time (u i) ≤ s
  · simp [hi,hi.trans hst]
  by_cases hj : time (u i) ≤ t
  · exfalso
    apply h.not_ge
    have he : 1 = prior t (u i) - prior s (u i) := by simp [prior,hi,hj]
    rw [he]
    apply single_le_sum _ (mem_univ i)
    intro j _
    by_cases h' : time (u j) ≤ s
    · simp [prior,h',h'.trans hst]
    simp [prior,h']
    split <;> simp
  simp [hi,hj]

structure Statistic (n : ℕ) where
  read : ℝ → List ℝ → ℝ
  bounds : ∀ s l, read s l ∈ Set.Icc (0:ℝ) (2*n)
  integrable : ∀ s m, Integrable (fun u => read s (rings (schedule u) s)) (birthLaw m)

namespace Statistic
variable (F : Statistic n)

def given (s : ℝ) (m : ℕ) :=
  ∫ u, F.read s (rings (schedule u) s) ∂birthLaw m

def mean (s : ℝ) := ∫ m, F.given s m ∂poissonMeasure n

theorem given_bounds (s : ℝ) (m : ℕ) : F.given s m ∈ Set.Icc (0:ℝ) (2*n) :=
  mean_bounds (F.integrable s m) fun _ => F.bounds _ _

theorem given_integrable (s : ℝ) : Integrable (F.given s) (poissonMeasure n) := by
  apply (integrable_const (2*(n:ℝ))).mono' (measurable_of_countable _).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun m =>
    (Real.norm_of_nonneg (F.given_bounds s m).1).le.trans (F.given_bounds s m).2

theorem mean_bounds' (s : ℝ) : F.mean s ∈ Set.Icc (0:ℝ) (2*n) :=
  mean_bounds (F.given_integrable s) (F.given_bounds s)

theorem drop (hs : s ∈ Set.Icc cutoff 1) (ht : t ∈ Set.Icc cutoff 1) (hst : s ≤ t)
    (h : ∀ l, F.read s l ≤ F.read t l) :
    F.mean s - F.mean t ≤ 2*n * ((n:ℝ) * (Real.log t - Real.log s)) := by
  have hi : Integrable (fun m => ∫ u, count u s t ∂birthLaw m) (poissonMeasure n) := by
    simp only [count_mean_given s t hs ht]
    exact (count_mean n).1.mul_const _
  unfold mean
  rw [← integral_sub (F.given_integrable s) (F.given_integrable t),
    ← intensity s t hs ht n,← integral_const_mul]
  apply integral_mono ((F.given_integrable s).sub (F.given_integrable t)) (hi.const_mul _)
  intro m
  dsimp only [Pi.sub_apply,given]
  rw [← integral_sub (F.integrable s m) (F.integrable t m),← integral_const_mul]
  apply integral_mono ((F.integrable s m).sub (F.integrable t m))
    ((count_integrable s t m).const_mul _)
  intro u
  dsimp only [Pi.sub_apply]
  rcases lt_or_ge (count u s t) 1 with hlt|hge
  · rw [same_rings u hst hlt]
    exact (sub_nonpos.mpr (h _)).trans (mul_nonneg (by positivity) (count_nonneg u hst))
  · apply (sub_le_self _ (F.bounds _ _).1).trans
    exact (F.bounds _ _).2.trans (le_mul_of_one_le_right (by positivity) hge)

end Statistic

variable (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

def combined : Statistic n where
  read := potential M f X V z
  bounds := potential_bounds M f X V z
  integrable := integrable_potential M f X V z

theorem residual (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    AntitoneOn (fun s => (combined M f X V z).mean s / s) (Set.Icc cutoff 1) := by
  let F := combined M f X V z
  intro s hs t ht hst
  dsimp only [Statistic.mean]
  rw [← integral_div,← integral_div]
  apply integral_mono ((F.given_integrable t).div_const _) ((F.given_integrable s).div_const _)
  intro m
  exact random_schedule M f X V z hn hm hf (birthLaw m) schedule
    (Filter.Eventually.of_forall sorted) Payments.cutoff_bounds.1
    (fun r _ => F.integrable r m) hs ht hst

end
end Secretary.Master
