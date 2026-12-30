import Secretary.RingCalendarView

/-! Measurability of scheduled expectations with extra parameters,
including variable stopping times and continuation tests. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

open Master.History (Observes StateTest Path update_meas)
variable {Ω : Type} [MeasurableSpace Ω] {b : Ω → RaceRow n}
    {s t : Ω → ℝ} {X : Ω → StateTest n}

def TestFamily (X : Ω → StateTest n) :=
  ∀ {W : Type} [MeasurableSpace W] {p : W → Ω} {c : W → RaceRow n} {l : W → Calendar.Log n},
    Measurable p → Measurable c → Path l → Measurable (fun w => X (p w) (c w) (l w))

theorem fixedFamily {Y : StateTest n} {B : ℝ} (h : Observes B Y) :
    TestFamily (fun _ : Ω => Y) :=
  fun _ hc hl => h.1 hc hl

theorem TestFamily.waiting (S : Items n) (e : Fin n)
    (hs : Measurable s) (ht : Measurable t) (h : TestFamily X) :
    TestFamily (fun w => waitTest M f S e (s w) (t w) (X w)) := by
  intro W _ p c l hp hc hl
  exact waitTest_meas M f S e hc (hs.comp hp) (ht.comp hp) hl (X:=X ∘ p)
    (h (hp.comp measurable_fst) measurable_snd (hl.comp measurable_fst))

theorem TestFamily.entering (S : Items n) (e : Fin n)
    (ht : Measurable t) (h : TestFamily X) :
    TestFamily (fun w => enter M f S e (t w) (X w)) := by
  intro W _ p c l hp hc hl
  have hu := ht.comp hp
  have hr := h hp ((project_meas (insert e S)).comp (update_meas hc e hu)) hl
  apply hr.add
  apply Measurable.ite (measurableSet_lt measurable_const hu) _ measurable_const
  apply (rankIntegral_meas M S hc hu).exp.mul
  have hv : Measurable (fun w => horizon (t (p w))) := hu.min measurable_const
  apply hv.inv.mul
  apply timedIntegral_meas measurable_const hv
  have hm : Measurable (fun a : W × ℝ => Function.update (c a.1) e a.2) :=
    update_meas (hc.comp measurable_fst) e measurable_snd
  have ha := (hl.append e hu).comp measurable_fst (X:=W × ℝ)
  exact (birthWeight_meas M f (insert e S) hm (hu.comp measurable_fst) ha).mul
    ((h (hp.comp measurable_fst) ((project_meas _).comp hm) ha).sub (hr.comp measurable_fst))

theorem lastSeen_meas (xs : List (Fin n)) (hb : Measurable b) :
    Measurable (fun w => lastSeen (b w) xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp only [lastSeen,List.reverseRecOn_nil]; exact measurable_const
  | append_singleton ys i _ =>
    simp only [lastSeen,List.reverseRecOn_concat]
    exact measurable_const.max ((measurable_pi_apply i).comp hb)

theorem TestFamily.arrival (xs : List (Fin n)) (e : Fin n)
    (hb : Measurable b) (h : TestFamily X) :
    TestFamily (fun w => onArrival M f (b w) xs e (X w)) := by
  have ht := (measurable_pi_apply e).comp hb
  have hl : TestFamily (fun w => waitTest M f xs.toFinset e (lastSeen (b w) xs) (b w e)
      (enter M f xs.toFinset e (b w e) (X w))) :=
    TestFamily.waiting (X:=fun w => enter M f xs.toFinset e (b w e) (X w)) M f xs.toFinset e (lastSeen_meas xs hb) ht
      (h.entering M f xs.toFinset e ht)
  intro W _ p c l hp hc hlog
  simp only [onArrival,ite_apply]
  exact Measurable.ite (measurableSet_le (ht.comp hp) measurable_const)
    (h hp ((project_meas _).comp (update_meas hc e (ht.comp hp))) hlog)
    (hl hp hc hlog)

theorem scheduleMean_meas (xs : List (Fin n)) (hb : Measurable b) (h : TestFamily X) :
    Measurable (fun w => scheduleMean M f (b w) xs (X w)) := by
  induction xs using List.reverseRecOn generalizing X with
  | nil =>
    simp only [scheduleMean,List.reverseRecOn_nil]
    exact h measurable_id measurable_const .nil
  | append_singleton ys i ih =>
    simp only [schedule_snoc]
    exact ih (h.arrival M f ys i hb)

theorem TestFamily.finishing (S : Items n) (hs : Measurable s) (ht : Measurable t)
    (h : TestFamily X) : TestFamily (fun w => finish M f S (s w) (t w) (X w)) := by
  intro W _ p c l hp hc hl
  by_cases hn : 0 < n
  · simp only [finish,dite_eq_left hn,ite_apply]
    exact Measurable.ite (measurableSet_lt (hs.comp hp) (ht.comp hp))
      (TestFamily.waiting M f S ⟨0,hn⟩ hs ht h hp hc hl) (h hp hc hl)
  · simp only [finish,dite_eq_right hn]
    exact h hp hc hl

theorem calendarView_meas {Y : Ω → FullTest n}
    (hb : Measurable b) (ht : Measurable t) (h : ∀ S, TestFamily (fun w => Y w S)) :
    Measurable (fun w => calendarView M f (b w) (t w) (Y w)) := by
  let F := fun (S : Items n) (xs : List (Fin n)) (w : Ω) =>
    scheduleMean M f (b w) xs (finish M f S (lastSeen (b w) xs) (t w) (Y w S))
  have hm (S xs) : Measurable (F S xs) :=
    scheduleMean_meas M f xs hb (X:=fun w =>
      finish M f S (lastSeen (b w) xs) (t w) (Y w S))
      (TestFamily.finishing M f S (X:=fun w => Y w S) (lastSeen_meas xs hb) ht (h S))
  have he (w : Ω) :
      agendaTo (b w) (t w) =
        (agenda (b w)).filter (fun i => decide (i ∈ arrived (b w) (t w))) := by
    simp only [agendaTo,arrived_iff]
  simp only [calendarView,he]
  exact Arrival.select_real _ (arrived_meas hb ht)
    (fun S w => F S ((agenda (b w)).filter (fun i => decide (i ∈ S))) w)
    (fun S => agenda_select hb (fun l => F S (l.filter (fun i => decide (i ∈ S))))
      (fun _ => hm _ _))

end
end Secretary.General.Forecast.Rings
