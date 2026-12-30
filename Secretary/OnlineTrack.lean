import Secretary.OnlineSnapshot

/-! Measurability of a history through a sequence of decisions and batched refreshes. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω]

/-- An observation on a path with branching can be tested by fixing a label
list and varying only the real coordinates on each branch. -/
def Tracks (z : Ω → Snapshot n) : Prop :=
  ∀ g : Ω → Snapshot n → ℝ, (∀ {c : Ω → Fin n → ℝ} {K : Ω → Log n} {p : Ω → ℝ},
    Measurable c → Path K → Measurable p → Measurable (fun w => g w ⟨c w,K w,p w⟩)) →
    Measurable (fun w => g w (z w))

theorem track_begin {b : Ω → Fin n → ℝ} (hb : Measurable b) :
    Tracks (fun w => initial (b w)) :=
  fun _ hg => hg (stored_meas measurable_const hb) .nil measurable_const

theorem track_wait {z : Ω → Snapshot n} {s : Ω → ℝ} {u : Ω → Fin n → ℝ}
    (hz : Tracks z) (hs : Measurable s) (hu : Measurable u) :
    Tracks (fun w => waitFor M f (z w) (s w) (u w)) := by
  intro g hg
  apply hz (fun w r => g w (waitFor M f r (s w) (u w)))
  intro c K p hc hl hp
  obtain ⟨A,hA⟩ := hl.fixed
  simp only [waitFor,hA]
  exact select_real _ (visible_meas hc hp) (fun S w =>
    g w ⟨batch (c w) (roster M f A S) (p w) (s w) (u w), K w, s w⟩)
    (fun _ => hg (batch_meas _ hc hp hs hu) hl hs)

theorem track_commit (i : Fin n) {z : Ω → Snapshot n} {a r : Ω → ℝ}
    (hz : Tracks z) (ha : Measurable a) (hr : Measurable r) :
    Tracks (fun w => commit M f (z w) i (a w) (r w)) := by
  intro g hg
  apply hz (fun w x => g w (commit M f x i (a w) (r w)))
  intro c K p hc hl hp
  simp only [commit,apply_ite]
  apply Measurable.ite _ (hg (update_meas hc i (hp.mul ha)) (hl.append i hp) hp)
    (hg (update_meas hc i hp) hl hp)
  obtain ⟨A,hA⟩ := hl.fixed
  simp only [accepts,hA,Set.ofPred_and]
  have hm := (measurable_const (a := cutoff)).max (hp.mul ha)
  exact (measurableSet_setOfPred.mpr ((measurable_of_countable
    (fun S => currentNominee M S A i f)).comp (visible_meas hc hp))).inter
    ((compatible_meas M f hl (update_meas hc i (hp.mul ha)) ∅).inter
      (measurableSet_le hr (hm.div (hm.max (span_joint M i hc hp)))))

theorem track_advance (i : Fin n) {z : Ω → Snapshot n} {s : Ω → ℝ} {d : Ω → Draw n}
    (hz : Tracks z) (hs : Measurable s) (hd : Measurable d) :
    Tracks (fun w => advance M f (z w) i (s w) (d w)) :=
  track_commit M f i (track_wait M f hz hs hd.fst) hd.snd.fst hd.snd.snd

theorem track_const (z : Snapshot n) : Tracks (fun _ : Ω => z) :=
  fun _ hg => hg measurable_const (constant_path z.log) measurable_const

theorem observe_meas {z : Ω → Snapshot n} (hz : Tracks z) {B : ℝ}
    {X : StateTest n} (h : Observes B X) :
    Measurable (fun w => observe X (z w)) :=
  hz (fun _ r => observe X r) fun hc hl _ => h.1 hc hl

def runList (b : Fin n → ℝ) (r : Rows n) (l : List (Fin n)) (z : Snapshot n) :=
  l.foldl (fun y e => advance M f y e (b e) (r e)) z

theorem track_list {z : Ω → Snapshot n} {b : Ω → Fin n → ℝ} {r : Ω → Rows n}
    (hz : Tracks z) (hb : Measurable b) (hr : Measurable r) (l : List (Fin n)) :
    Tracks (fun w => runList M f (b w) (r w) l (z w)) := by
  induction l generalizing z with
  | nil => exact hz
  | cons e l ih =>
    exact ih (track_advance M f e hz ((measurable_pi_apply e).comp hb)
      ((measurable_pi_apply e).comp hr))

end
end Secretary.Master.History.Online
