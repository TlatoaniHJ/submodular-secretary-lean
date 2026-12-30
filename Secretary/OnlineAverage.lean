import Secretary.OnlineTrack

/-! Average an independent row of refresh draws, the proposed birth and the acceptance coin. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

open scoped Classical
variable {z : Snapshot n} {B t : ℝ} {X : StateTest n} (e : Fin n)

theorem toss (q g r : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) :
    (∫ v in (0:ℝ)..1, if v ≤ q then g else r) = r + q*(g-r) := by
  have hi : IntervalIntegrable (fun v => if v ≤ q then g-r else 0) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact (integrable_const _).indicator measurableSet_Iic
  have he (v : ℝ) : (if v ≤ q then g else r) = r + (if v ≤ q then g-r else 0) := by
    split <;> ring
  simp only [he]
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,coin_mass _ _ hq.1 hq.2]
  simp

theorem toss_mean (hz : stored z.last z.birth = z.birth) (X : StateTest n) (a : ℝ) :
    (∫ v in (0:ℝ)..1, observe X (commit M f z e a v)) =
      move e z.last X z.birth z.log + success M f z.birth e z.last
        (delta (offered z.birth e z.last X) (move e z.last X z.birth)) a z.log := by
  have hq := chance_bounds M z.birth e z.last (z.last*a)
  simp only [commit,apply_ite]
  by_cases ha : currentNominee M (visible z.birth z.last) (bought z.log) e f <;>
    by_cases hb : compatible M f (Function.update z.birth e (z.last*a)) ∅ z.log <;>
    simp [accepts,ha,hb,observe,success,replayed,nominee,offered,delta,move,
      hz,toss _ _ _ hq]

theorem commit_mean (hz : stored z.last z.birth = z.birth) (h : Observes B X) :
    (∫ p, observe X (commit M f z e p.1 p.2) ∂unitBirth.prod unitBirth) =
      incoming M f z.birth e z.last X z.log := by
  have hm : Measurable (fun p : ℝ × ℝ => observe X (commit M f z e p.1 p.2)) :=
    observe_meas (track_commit M f e (track_const z) measurable_fst measurable_snd) h
  have hi := bounded (μ := unitBirth.prod unitBirth) hm (B := B) fun _ => h.2 _ _
  rw [integral_prod _ hi]
  simp only [← unit_interval,toss_mean M f e hz]
  have hd := delta_family (offered_family z.birth e z.last h) ((move_obs e z.last h).test z.birth)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((success_family M f z.birth e z.last hd).integrable z.log)]
  simp [incoming,transition]

theorem advance_mean (hz : Valid M z) (ht : t ∈ Set.Icc z.last 1) (h : Observes B X) :
    (∫ d, observe X (advance M f z e t d) ∂drawLaw n) =
      refreshed M f z.last t (fun b => incoming M f b e t X) z.birth z.log := by
  have hm : Measurable (fun d => observe X (advance M f z e t d)) :=
    observe_meas (track_advance M f e (track_const z) measurable_const measurable_id) h
  have hi := bounded (μ := (birthLaw n).prod (unitBirth.prod unitBirth)) hm (B := B) fun _ => h.2 _ _
  unfold drawLaw
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [unit_draws n] with u hu
  exact commit_mean M f e (wait_valid M f hz ht hu).1.hidden h

end
end Secretary.Master.History.Online
