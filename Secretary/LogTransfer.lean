import Secretary.LogExchange
import Secretary.LogCoin

/-! Average the successful part of the arrival transition over the true purchase clock. The continuationay depend on both the proposed birth and the full log. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n m : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open scoped Classical
variable (e : Fin n) (t : ℝ) {B : ℝ} {g : ℝ → Log n → ℝ}

theorem success_family (h : Family B g) : Family B (success M f b e t g) := by
  constructor
  · intro Ω inst u L hu hl
    have ht := hu.const_mul t
    have hu' : Measurable (fun w => Function.update b e (t * u w)) := by
      apply Measurable.of_eval
      intro j
      by_cases hj : j = e
      · simpa [hj] using ht
      · simp only [Function.update_of_ne hj]
        exact measurable_const
    obtain ⟨A,hA⟩ := hl.fixed
    have hm : Measurable (fun w => chance M b e t (t * u w)) := by
      unfold chance
      fun_prop
    apply hm.mul
    simp only [replayed,nominee,hA]
    apply Measurable.ite (compatible_meas M f hl hu' ∅) _ measurable_const
    split
    · exact h.1 ht hl
    · exact measurable_const
  · intro u L
    have hc := chance_bounds M b e t (t*u)
    rw [success,norm_mul,Real.norm_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans
      (by
        unfold replayed
        split
        · exact (nominee_test M f b e t (h.test _)).2 L
        · simpa using (norm_nonneg _).trans (h.2 0 L))

theorem mean_scale (r : ℝ) (φ : Log n → ℝ) :
    mean M f b (fun L => r * φ L) t = r * mean M f b φ t := by
  simp only [mean,given,avg,total,← mul_sum,mul_div_assoc,integral_const_mul]

theorem proposal_fixed (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1)
    (he : t < b e) (h : Family B g) {u : ℝ} (hu : u ≤ 1) :
    mean M f b (success M f b e t g u) t =
      mean M f (Function.update b e (t*u)) (nominee M f b e t (g (t*u))) t := by
  have hb := mul_le_of_le_one_right (cutoff_bounds.1.le.trans ht.1) hu
  rw [nominee_insertion M f b e t (t*u) hn ht hb he (h.test _)]
  exact mean_scale M f b t _ _

theorem proposal_transfer (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1)
    (he : t < b e) (h : Family B g) :
    mean M f b (fun L => ∫ u in (0:ℝ)..1, success M f b e t g u L) t =
      t⁻¹ * ∫ β in (0:ℝ)..t,
        mean M f (Function.update b e β) (nominee M f b e t (g β)) t := by
  let F := fun β => mean M f (Function.update b e β) (nominee M f b e t (g β)) t
  rw [exchange_unit M f b t (success_family M f b e t h)]
  have ht' := (cutoff_bounds.1.trans_le ht.1).ne'
  have H : (∫ u in (0:ℝ)..1, mean M f b (success M f b e t g u) t) =
      ∫ u in (0:ℝ)..1, F (t*u) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    exact proposal_fixed M f b e t hn ht he h hu.2
  rw [H,intervalIntegral.integral_comp_mul_left F ht',mul_zero,mul_one,smul_eq_mul]

end
end Secretary.Master.History
