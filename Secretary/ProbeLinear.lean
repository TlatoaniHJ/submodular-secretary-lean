import Secretary.ProbeMean

/-! Linearity and order of expectation for signed statistics. For
comparisons, only states reached on chronological schedules matter. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable {α : Type} [Recorder n α] (g h : Measurement n α) (t s : ℝ)

theorem read_add (l : List ℝ) :
    read M f (g+h) t s l = read M f g t s l + read M f h t s l := by
  unfold read
  rw [← integral_add (integrable_avg M f g t s l) (integrable_avg M f h t s l)]
  simp only [avg,evalMark,Pi.add_apply,sum_add_distrib,add_div]

theorem given_add (m : ℕ) :
    given M f (g+h) t s m = given M f g t s m + given M f h t s m := by
  unfold given
  rw [← integral_add (integrable_read M f g t s m) (integrable_read M f h t s m)]
  simp only [read_add]

theorem mean_add :
    mean M f (g+h) t s = mean M f g t s + mean M f h t s := by
  unfold mean
  rw [← integral_add (integrable_given M f g t s) (integrable_given M f h t s)]
  simp only [given_add]

theorem mean_zero : mean M f (0 : Probe n) t s = 0 := by
  simp [mean,given,read,avg,evalMark]

theorem mean_smul (c : ℝ) : mean M f (c • g) t s = c * mean M f g t s := by
  simp only [mean,given,read,avg,evalMark,Pi.smul_apply,smul_eq_mul,← mul_sum,
    mul_div_assoc,integral_const_mul]

theorem mean_read_le
    (H : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ a ∈ l, a ≤ s) →
      read M f g t s l ≤ read M f h t s l) :
    mean M f g t s ≤ mean M f h t s := by
  apply integral_mono (integrable_given M f g t s) (integrable_given M f h t s)
  intro m
  apply integral_mono (integrable_read M f g t s m) (integrable_read M f h t s m)
  intro u
  exact H _ ((sorted u).sublist List.filter_sublist) fun _ ha =>
    of_decide_eq_true (List.mem_filter.mp ha).2

theorem mean_le (g h : Probe n) (t s : ℝ)
    (H : ∀ A U S, A ⊆ U → M.indep A = true → g A U S ≤ h A U S) :
    mean M f g t s ≤ mean M f h t s := by
  apply mean_read_le
  intro l ho hl
  apply integral_mono (integrable_avg M f g t s l) (integrable_avg M f h t s l)
  intro b
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  obtain ⟨ha,hi⟩ := state M f l s b w ho hl
  exact H _ _ _ ha hi

end
end Secretary.Master.Probe
