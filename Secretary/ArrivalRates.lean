import Secretary.ArrivalAdjustment

/-! Expected changes at the arrival rate, evaluated under the master-clock history law. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B : ℝ} {X : StateTest n}

theorem adjustment_integrable (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    Integrable (fun b => adjustment M f b e t X) (birthLaw n) := by
  have ht' : t ∈ Set.Icc cutoff 1 := ⟨ht.1,ht.2.le⟩
  have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨cutoff_bounds.1.le.trans ht.1,ht.2.le⟩
  let F := fun c => mean M f c (correction M f e t X c) t / t
  let G := fun p : (Fin n → ℝ) × ℝ => if p.2 ≤ t then F (Function.update p.1 e p.2) else 0
  have hm : Measurable F := (mean_measurable M f (correction_obs M f e t h) t).div_const _
  have hi : Integrable G ((birthLaw n).prod unitBirth) := by
    have hF : Integrable (fun p : (Fin n → ℝ) × ℝ => F (Function.update p.1 e p.2))
        ((birthLaw n).prod unitBirth) := by
      apply bounded (hm.comp (update_meas measurable_fst e measurable_snd)) (B := (B+B)/‖t‖)
      intro p
      dsimp only [Function.comp_def,F]
      rw [norm_div]
      exact div_le_div_of_nonneg_right
        (mean_bound M f _ ((correction_obs M f e t h).test _) _) (norm_nonneg _)
    exact hF.indicator (measurableSet_le measurable_snd measurable_const)
  have H : Integrable (fun b => ∫ u in (0:ℝ)..t, F (Function.update b e u)) (birthLaw n) := by
    simpa only [G,early t hu] using hi.integral_prod_left
  simp only [fun b => adjustment_fixed M f b e t hn ht' h]
  exact (H.div_const (1-t)).indicator (measurableSet_lt measurable_const (measurable_pi_apply e))

def born (X : StateTest n) :=
  if t < b e then (mean M f b (move e t X b) t - mean M f b (stay t X b) t) / (1-t)
  else 0

def arrive (X : StateTest n) :=
  if t < b e then (mean M f b (incoming M f b e t X) t - mean M f b (stay t X b) t) / (1-t)
  else 0

theorem born_integrable (h : Observes B X) :
    Integrable (fun b => born M f b e t X) (birthLaw n) := by
  have hi := (mean_integrable M f (move_obs e t h) t).sub
    (mean_integrable M f (stay_obs t h) t)
  exact (hi.div_const (1-t)).indicator (measurableSet_lt measurable_const (measurable_pi_apply e))

theorem arrive_eq (X : StateTest n) :
    arrive M f b e t X = born M f b e t X + adjustment M f b e t X := by
  unfold arrive born adjustment
  split <;> ring

theorem arrival_mean (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    (∫ b, arrive M f b e t X ∂birthLaw n) =
      (∫ b, born M f b e t X ∂birthLaw n) +
      ∫ b, mean M f b (correction M f e t X b) t / t ∂birthLaw n := by
  simp only [arrive_eq]
  rw [integral_add (born_integrable M f e t h) (adjustment_integrable M f e t hn ht h),
    adjustment_mean M f e t hn ht h]

end
end Secretary.Master.History
