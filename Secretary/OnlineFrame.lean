import Secretary.OnlineMeas

/-! For observations between consecutive arrivals, apply a fresh row of virtual refreshes. This leaves the purchased-set observation unchanged. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (r : Rows n) (t : ℝ)
variable {B : ℝ} {X : StateTest n}

def frame (X : StateTest n) :=
  let z := played M f b r t
  refreshed M f z.last t X z.birth z.log

theorem frame_payoff (g : Objective n) :
    frame M f b r t (payoff g) = g (bought (played M f b r t).log) :=
  refresh_payoff M f _ _ _ _ g

theorem frame_bound (h : Observes B X) : ‖frame M f b r t X‖ ≤ B :=
  (refreshed_obs M f _ _ h).2 _ _

variable {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {q : Ω → Rows n} {s : Ω → ℝ}

theorem frame_joint (hc : Measurable c) (hq : Measurable q) (hs : Measurable s)
    (Y : ℝ → StateTest n)
    (hy : ∀ {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℝ} {d : Ω → Fin n → ℝ} {K : Ω → Log n},
      Measurable u → Measurable d → Path K → Measurable (fun w => Y (u w) (d w) (K w))) :
    Measurable (fun w => frame M f (c w) (q w) (s w) (Y (s w))) := by
  let W := fun p : Ω × (Fin n → ℝ) =>
    waitFor M f (played M f (c p.1) (q p.1) (s p.1)) (s p.1) p.2
  have hw : Tracks W :=
    track_wait M f (played_tracks M f (hc.comp measurable_fst) (hq.comp measurable_fst)
      (hs.comp measurable_fst)) (hs.comp measurable_fst) measurable_snd
  have hm : Measurable (fun p : Ω × (Fin n → ℝ) => observe (Y (s p.1)) (W p)) :=
    hw (fun p z => observe (Y (s p.1)) z) (fun hd hl _ => hy (hs.comp measurable_fst) hd hl)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := birthLaw n)).measurable

theorem frame_meas (h : Observes B X) (hc : Measurable c) (hq : Measurable q) (hs : Measurable s) :
    Measurable (fun w => frame M f (c w) (q w) (s w) X) :=
  frame_joint M f hc hq hs (fun _ => X) (fun _ hd hl => h.1 hd hl)

theorem enter_joint (e : Fin n) (h : Observes B X)
    {K : Ω → Log n} (hs : Measurable s) (hc : Measurable c) (hl : Path K) :
    Measurable (fun w => enter M f e (s w) X (c w) (K w)) :=
  Measurable.ite (measurableSet_lt hs ((measurable_pi_apply e).comp hc))
    ((incoming_joint M f e h hc hs hl).sub (h.1 (stored_meas hs hc) hl)) measurable_const

theorem refresh_joint (h : Observes B X)
    {K : Ω → Log n} (hs : Measurable s) (hc : Measurable c) (hl : Path K) :
    Measurable (fun w => refreshPart M f (s w) X (c w) (K w)) := by
  obtain ⟨A,hA⟩ := hl.fixed
  unfold refreshPart
  apply Finset.measurable_sum
  intro i _
  simp only [reset,change,hA]
  have hd := stored_meas hs hc
  exact (Measurable.ite (hit_meas M f hc hs A i)
    ((h.1 (update_meas hd i hs) hl).sub (h.1 hd hl)) measurable_const).div hs

theorem refresh_obs (h : Observes B X) (ht : cutoff ≤ t) :
    Observes (n * (2*B/cutoff)) (refreshPart M f t X) := by
  refine ⟨fun hc hl => refresh_joint M f h measurable_const hc hl,?_⟩
  intro c L
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2*B/cutoff) ?_).trans_eq ?_)
  · intro i _
    have hi := (reset_obs M f i t h).2 c L
    rw [norm_div,Real.norm_of_nonneg (cutoff_bounds.1.le.trans ht)]
    exact div_le_div₀ ((norm_nonneg _).trans hi) hi cutoff_bounds.1 ht
  · simp

end
end Secretary.Master.History.Online
