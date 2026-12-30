import Secretary.HistorySteps
import Secretary.BirthSwap

/-! Integrate one arrival over all calendars by exchanging the missing birth for the proposed birth at rate 1/t. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B : ℝ} {X : StateTest n}

def incoming (X : StateTest n) :=
  transition M f b e t (offered b e t X) (move e t X b)

def adjustment (X : StateTest n) :=
  if t < b e then (mean M f b (incoming M f b e t X) t -
    mean M f b (move e t X b) t) / (1-t) else 0

theorem adjustment_fixed (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1) (h : Observes B X) :
    adjustment M f b e t X =
      if t < b e then (∫ β in (0:ℝ)..t, mean M f (Function.update b e β)
        (correction M f e t X (Function.update b e β)) t / t) / (1-t) else 0 := by
  unfold adjustment incoming
  split
  next he =>
    rw [transition_transfer M f b e t hn ht he (offered_family b e t h)
      ((move_obs e t h).test b),add_sub_cancel_left]
    congr 1
    simp only [div_eq_inv_mul,intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (cutoff_bounds.1.le.trans ht.1)]
    intro β hβ
    dsimp only
    rw [correction_insert M f b e t X he β hβ.2]
  · rfl

theorem adjustment_mean (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    (∫ b, adjustment M f b e t X ∂birthLaw n) =
      ∫ b, mean M f b (correction M f e t X b) t / t ∂birthLaw n := by
  have ht' : t ∈ Set.Icc cutoff 1 := ⟨ht.1,ht.2.le⟩
  have hu : t ∈ Set.Ico (0:ℝ) 1 := ⟨cutoff_bounds.1.le.trans ht.1,ht.2⟩
  have hi := (mean_integrable M f (correction_obs M f e t h) t).div_const t
  simp only [fun b => adjustment_fixed M f b e t hn ht' h]
  rw [birth_exchange e t hu (fun b => mean M f b (correction M f e t X b) t / t) hi]
  apply integral_congr_ae
  filter_upwards with b
  by_cases he : b e ≤ t
  · simp [he]
  · simp [he,correction_zero M f b e t X (lt_of_not_ge he)]

end
end Secretary.Master.History
