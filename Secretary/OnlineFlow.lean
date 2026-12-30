import Secretary.OnlineEntry

/-! Linearity of the online expectations, including the final virtual row. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (r : Rows n) {B t : ℝ} {X : StateTest n}

def law (M : Constraint n) (f : Objective n) : Law n := fun s Y =>
  ∫ b, conditional M f b s Y ∂birthLaw n

def flow (X : StateTest n) (v : ℝ) :=
  (∑ e, ∫ b, entry M f b e X v ∂birthLaw n) + law M f v (refreshPart M f v X)

theorem split_frame (h : Observes B X) (ht : cutoff ≤ t) :
    frame M f b r t (generator M f t X) =
      (∑ e, frame M f b r t (enter M f e t X) / (1-t)) +
        frame M f b r t (refreshPart M f t X) := by
  let z := played M f b r t
  let G := fun e u => observe (enter M f e t X) (waitFor M f z t u) / (1-t)
  let H := fun u => observe (refreshPart M f t X) (waitFor M f z t u)
  have hi (e : Fin n) : Integrable (G e) (birthLaw n) :=
    (wait_int M f t (enter_obs M f e t h) z).div_const _
  have hj : Integrable H (birthLaw n) := wait_int M f t (refresh_obs M f t h ht) z
  have he : frame M f b r t (generator M f t X) =
      ∫ u, (∑ e, G e u) + H u ∂birthLaw n := by
    apply integral_congr_ae
    filter_upwards with u
    simp only [generator,perLabel,sum_add_distrib]
    rfl
  rw [he,integral_add (integrable_finsetSum _ (fun i _ => hi i)) hj,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [G,integral_div]
  rfl

theorem split_conditional (h : Observes B X) (ht : cutoff ≤ t) :
    conditional M f b t (generator M f t X) =
      (∑ e, conditional M f b t (enter M f e t X) / (1-t)) + driftMean M f b X t := by
  have hi (e : Fin n) := (frame_int M f b (enter_obs M f e t h) t).div_const (1-t)
  unfold driftMean conditional
  simp only [fun r => split_frame M f b r h ht]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i))
    (frame_int M f b (refresh_obs M f t h ht) t),integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_div]

theorem flow_eq (h : Observes B X) (ht : t ∈ Set.Ico cutoff 1) :
    flow M f X t = law M f t (generator M f t X) := by
  have hi (e : Fin n) := (conditional_int M f (enter_obs M f e t h) t).div_const (1-t)
  unfold flow law
  simp only [fun b => split_conditional M f b h ht.1,driftMean]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hi i))
    (conditional_int M f (refresh_obs M f t h ht.1) t),integral_finsetSum _ (fun i _ => hi i)]
  exact congrArg (· + _) (sum_congr rfl fun i _ => arrival_rate M f i ht h)

end
end Secretary.Master.History.Online
