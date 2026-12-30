import Secretary.GeneralRegular
import Secretary.HistoryPayoff

/-! Joint measurability and a uniform bound for the full two-branch rule as a function of the stored history. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) {B : ℝ} {X : StateTest n}
variable {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {s u : Ω → ℝ} {L : Ω → Log n}

theorem span_joint (hc : Measurable c) (hs : Measurable s) :
    Measurable (fun w => Calendar.span M (c w) e (s w)) :=
  select_real _ (visible_meas hc hs) (fun S w => sigma M (insert e S) e (c w) (s w) S)
    (fun S => General.span_subset M (insert e S) S e
      (fun i => (measurable_pi_apply i).comp hc) hs)

theorem success_joint (h : Observes B X) (hc : Measurable c) (hs : Measurable s)
    (hu : Measurable u) (hl : Path L) :
    Measurable (fun w => success M f (c w) e (s w)
      (delta (offered (c w) e (s w) X) (move e (s w) X (c w))) (u w) (L w)) := by
  have hm := (measurable_const (a := cutoff)).max (hs.mul hu)
  apply Measurable.mul (hm.div (hm.max (span_joint M e hc hs)))
  unfold replayed nominee
  apply Measurable.ite (compatible_meas M f hl (update_meas hc e (hs.mul hu)) ∅) _ measurable_const
  obtain ⟨A,hA⟩ := hl.fixed
  apply Measurable.ite _ _ measurable_const
  · simp only [hA]
    exact measurableSet_setOfPred.mpr ((measurable_of_countable
      (fun S => currentNominee M S A e f)).comp (visible_meas hc hs))
  · have hh := stored_meas hs hc
    exact (h.1 (update_meas hh e (hs.mul hu)) (hl.append e hs)).sub
      (h.1 (update_meas hh e hs) hl)

theorem incoming_joint (h : Observes B X) (hc : Measurable c) (hs : Measurable s) (hl : Path L) :
    Measurable (fun w => incoming M f (c w) e (s w) X (L w)) := by
  simp only [incoming,transition,unit_interval]
  apply (h.1 (update_meas (stored_meas hs hc) e hs) hl).add
  have hi := success_joint M f e h (hc.comp (measurable_fst (β := ℝ)))
    (hs.comp measurable_fst) measurable_snd (hl.comp measurable_fst)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := unitBirth)).measurable

theorem incoming_obs (t : ℝ) (h : Observes B X) :
    Observes (B + (B+B)) (fun c => incoming M f c e t X) := by
  refine ⟨fun hc hl => incoming_joint M f e h hc measurable_const hl,?_⟩
  intro c L
  have hr := (move_obs e t h).test c
  have hd := delta_family (offered_family c e t h) hr
  exact (norm_add_le _ _).trans
    (add_le_add (hr.2 L) ((success_family M f c e t hd).average.2 L))

end
end Secretary.Master.History
