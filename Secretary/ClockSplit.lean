import Secretary.HistoryJoint

/-! Decompose the conditional purchase drift into the rates of individual nominees. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {B : ℝ} {X : StateTest n}

theorem mean_sum (s : ℝ) {g : Fin n → Log n → ℝ} (h : ∀ e, Test B (g e)) :
    mean M f b (fun L => ∑ e, g e L) s = ∑ e, mean M f b (g e) s := by
  unfold mean
  rw [← integral_finsetSum _ (fun i _ => int_given M f b (h i) s)]
  apply integral_congr_ae
  filter_upwards with m
  unfold given
  rw [← integral_finsetSum _ (fun i _ => int_avg M f b (h i) s m)]
  apply integral_congr_ae
  filter_upwards with u
  unfold avg total
  rw [sum_comm,← sum_div]

theorem clock_split (h : Observes B X) (s : ℝ) :
    clockRate M f b X s = ∑ e, shiftRate M f b e s (buy e s X) (stay s X) := by
  let g := fun e => change M f e s (buy e s X) (stay s X) b
  have hg (e : Fin n) : Test (B+B) (g e) :=
    (change_obs M f e s (buy_obs e s h) (stay_obs s h)).test b
  have hd : drift M f b (stay s X b) s = fun L => ∑ e, g e L := by
    funext L
    simp only [g,drift,stay,change,buy,← sum_filter,filter_mem_eq_inter,univ_inter]
  unfold clockRate shiftRate
  rw [hd,mean_sum M f b s hg,← sum_div]

theorem auxiliary_split (h : Observes B X) (s : ℝ) :
    (∫ b, ∑ e, auxiliaryStep M f b e s X ∂birthLaw n) =
      (∑ e, ∫ b, born M f b e s X ∂birthLaw n) +
      ∫ b, clockRate M f b X s ∂birthLaw n := by
  have hi (e : Fin n) := shift_integrable M f e s (buy_obs e s h) (stay_obs s h)
  simp only [auxiliaryStep,sum_add_distrib,fun b => clock_split M f b h s]
  rw [integral_add (integrable_finsetSum _ (fun i _ => born_integrable M f i s h))
    (integrable_finsetSum _ (fun i _ => hi i)),integral_finsetSum _ (fun i _ => born_integrable M f i s h)]

end
end Secretary.Master.History
