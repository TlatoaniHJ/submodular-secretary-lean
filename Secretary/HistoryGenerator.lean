import Secretary.ArrivalRates

/-! The two generators agree after averaging under the full master-clock law. The post-refresh arrival correction and refresh cancel the change from moving the nominee's birth to the current time. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B : ℝ} {X : StateTest n}

def shiftRate (Y Z : StateTest n) :=
  mean M f b (change M f e t Y Z b) t / t

def onlineStep (X : StateTest n) :=
  arrive M f b e t X + shiftRate M f b e t (move e t X) (stay t X)

def auxiliaryStep (X : StateTest n) :=
  born M f b e t X + shiftRate M f b e t (buy e t X) (stay t X)

theorem shift_integrable {Y Z : StateTest n} (hy : Observes B Y) (hz : Observes B Z) :
    Integrable (fun b => shiftRate M f b e t Y Z) (birthLaw n) :=
  (mean_integrable M f (change_obs M f e t hy hz) t).div_const t

theorem shift_split {Y Z W : StateTest n} (hy : Observes B Y) (hz : Observes B Z)
    (hw : Observes B W) :
    shiftRate M f b e t Y W =
      shiftRate M f b e t Y Z + shiftRate M f b e t Z W := by
  unfold shiftRate
  rw [mean_affine M f b ((change_obs M f e t hy hz).test b)
    ((change_obs M f e t hz hw).test b) 1 t _ ?_,one_mul,add_div]
  intro L _ _
  unfold change
  split <;> ring

theorem online_integrable (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    Integrable (fun b => onlineStep M f b e t X) (birthLaw n) := by
  simp only [onlineStep,arrive_eq]
  exact ((born_integrable M f e t h).add (adjustment_integrable M f e t hn ht h)).add
    (shift_integrable M f e t (move_obs e t h) (stay_obs t h))

theorem auxiliary_integrable (h : Observes B X) :
    Integrable (fun b => auxiliaryStep M f b e t X) (birthLaw n) :=
  (born_integrable M f e t h).add (shift_integrable M f e t (buy_obs e t h) (stay_obs t h))

theorem step_mean (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    (∫ b, onlineStep M f b e t X ∂birthLaw n) =
      ∫ b, auxiliaryStep M f b e t X ∂birthLaw n := by
  have hb := born_integrable M f e t h
  have ha : Integrable (fun b => arrive M f b e t X) (birthLaw n) := by
    simp only [arrive_eq]
    exact hb.add (adjustment_integrable M f e t hn ht h)
  have h1 := shift_integrable M f e t (buy_obs e t h) (move_obs e t h)
  have h2 := shift_integrable M f e t (move_obs e t h) (stay_obs t h)
  have h12 : Integrable (fun b => shiftRate M f b e t (buy e t X) (move e t X) +
      shiftRate M f b e t (move e t X) (stay t X)) (birthLaw n) := h1.add h2
  unfold onlineStep auxiliaryStep
  simp only [fun b => shift_split M f b e t (buy_obs e t h) (move_obs e t h) (stay_obs t h)]
  rw [integral_add ha h2,arrival_mean M f e t hn ht h,integral_add hb h12,
    integral_add h1 h2,add_assoc]
  rfl

/-- Averaged generator identity from the forward-equation argument.
Both sides use the auxiliary law on births and full purchase histories. -/
theorem generator_identity (hn : 0 < n) (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    (∫ b, ∑ e, onlineStep M f b e t X ∂birthLaw n) =
      ∫ b, ∑ e, auxiliaryStep M f b e t X ∂birthLaw n := by
  rw [integral_finsetSum _ (fun e _ => online_integrable M f e t hn ht h),
    integral_finsetSum _ (fun e _ => auxiliary_integrable M f e t h)]
  exact sum_congr rfl fun e _ => step_mean M f e t hn ht h

end
end Secretary.Master.History
