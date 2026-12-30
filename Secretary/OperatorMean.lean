import Secretary.MasterForward
import Secretary.VisibleIncoming
import Secretary.OnlineOperator

/-! Evaluate the state generator against the auxiliary history law, conditioning on its birth calendar. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) {t B : ℝ} {X : StateTest n}

theorem enter_mean (ht : t < 1) (h : Observes B X) :
    mean M f b (enter M f e t X (stored t b)) t / (1-t) = arrive M f b e t X := by
  have he : t < stored t b e ↔ t < b e := by
    unfold stored
    split <;> constructor <;> intro <;> linarith
  by_cases ha : t < b e
  · have hg : enter M f e t X (stored t b) = fun L =>
        incoming M f (stored t b) e t X L - stay t X b L := by
      funext L
      simp only [enter,he.mpr ha,ite_true,stay,stored_twice]
    rw [arrive,ite_eq_left ha,hg,mean_affine M f b ((incoming_obs M f e t h).test (stored t b))
      ((stay_obs t h).test b) (-1) t _ (fun L _ _ => by ring),
      mean_incoming_stored M f b e ht]
    ring
  · simp [enter,arrive,he,ha,mean,given,avg,total]

theorem reset_stored (ht : t < 1) (X : StateTest n) :
    reset M f e t X (stored t b) = reset M f e t X b := by
  funext L
  simp only [reset,change,visible_stored b ht le_rfl,move,stay,stored_twice]

theorem perLabel_mean (ht : t < 1) (h : Observes B X) :
    mean M f b (perLabel M f e t X (stored t b)) t = onlineStep M f b e t X := by
  let g := enter M f e t X (stored t b)
  let r := reset M f e t X (stored t b)
  have hg : Test (4*B / ‖1-t‖) (fun L => g L / (1-t)) := by
    have hh := (enter_obs M f e t h).test (stored t b)
    refine ⟨fun hl => (hh.1 hl).div_const _,fun L => ?_⟩
    rw [norm_div]
    exact div_le_div_of_nonneg_right (hh.2 L) (norm_nonneg _)
  have he : mean M f b (fun L => g L / (1-t)) t = arrive M f b e t X := by
    rw [← enter_mean M f b e ht h]
    simp only [div_eq_inv_mul,g,mean_scale]
  rw [mean_affine M f b hg ((reset_obs M f e t h).test (stored t b)) t⁻¹ t _
    (fun L _ _ => by simp only [perLabel,g,div_eq_inv_mul]),he,reset_stored M f b e ht]
  simp only [onlineStep,shiftRate,reset,div_eq_inv_mul]

theorem onlineRate_eq (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    onlineRate M f X t = expectation M f t (generator M f t X) := by
  apply integral_congr_ae
  filter_upwards with c
  have hh (i : Fin n) := (perLabel_obs M f i t h ⟨ht.1,le_rfl⟩ ht.2).test (stored t c)
  unfold stay generator
  rw [mean_sum M f c t hh]
  exact sum_congr rfl fun i _ => (perLabel_mean M f c i ht.2 h).symm

end
end Secretary.Master.History
