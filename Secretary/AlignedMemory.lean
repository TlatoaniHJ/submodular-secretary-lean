import Secretary.OracleOutput

/-! Relate the finite oracle cache and its past rows to the dated replay. Unseen entries of program memory need no specified birth value. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (p : Inputs n)

structure Linked (s : RunState n) (z : Snapshot n) (l : List ℝ) : Prop where
  tape : (mem s).tape = pack p
  clocks : (mem s).clocks = l
  time : (mem s).lastTime = z.last
  seen : visible z.birth z.last = s.seen
  accepted : bought z.log = s.accepted
  births : ∀ i ∈ s.seen, (mem s).birth i = z.birth i
  cache : Accurate f s.seen s.accepted (mem s)
  rows : Describes (mem s).rows ∅ z.log

variable {p : Inputs n} {s : RunState n} {z : Snapshot n} {l : List ℝ} {t : ℝ} {e : Fin n}

def refreshedBirths (s : RunState n) (e : Fin n) (t : ℝ) :=
  refresh (mem s) e t (roster M f s.accepted s.seen)

theorem refresh_matches (h : Linked f p s z (t :: l)) (i : Fin n) (hi : i ∈ s.seen) :
    refreshedBirths M f s e t i = (waitFor M f z t (p.2 e).1).birth i := by
  simp only [refreshedBirths,refresh,h.tape,h.time,h.births i hi,waitFor,batch_apply,
    h.seen,h.accepted]
  rfl

theorem linked_subset (hz : Valid M z) (h : Linked f p s z l) : s.accepted ⊆ s.seen := by
  rw [← h.accepted,← h.seen]
  exact hz.subset

theorem decision_matches (hz : Valid M z) (h : Linked f p s z (t :: l))
    (ht : t ∈ Set.Icc z.last 1) (he : e ∉ s.seen) (hd : Good (p.2 e)) :
    decision M (mem s) s.seen s.accepted e t (refreshedBirths M f s e t) f = true ↔
      accepts M f (waitFor M f z t (p.2 e).1) e (p.2 e).2.1 (p.2 e).2.2 := by
  let y := waitFor M f z t (p.2 e).1
  obtain ⟨hy,hv⟩ := wait_valid M f hz ht hd.1
  have hh : visible y.birth t = s.seen := hv.trans h.seen
  have hd' := decision_iff M (t := t) (e := e) (linked_subset M f hz h) h.cache
    h.accepted h.rows (fun i hi => (hz.past i hi).trans ht.1) hh he (refresh_matches M f h)
  dsimp only at hd'
  rw [hd']
  unfold accepts chance
  change _ ↔ currentNominee M (visible y.birth t) (bought z.log) e f ∧
    compatible M f (Function.update y.birth e (t * (p.2 e).2.1)) ∅ z.log ∧
      (p.2 e).2.2 ≤ _
  rw [hh,h.accepted]
  simp only [proposedTime,h.tape]
  rfl

theorem next_record (hz : Valid M z) (h : Linked f p s z (t :: l))
    (ht : cutoff < t) (he : e ∉ s.seen) :
    let d := refreshedBirths M f s e t
    let yes := decision M (mem s) s.seen s.accepted e t d f
    out M f (mem s) s.seen s.accepted e =
      record (mem s) s.accepted e t (answers f (mem s) (insert e s.seen) s.accepted e)
        (Function.update d e (if yes then t*(p.2 e).2.1 else t)) yes := by
  have hc : (mem s).clocks.headD 1 = t := by rw [h.clocks]; rfl
  have hu : proposedTime (mem s) e t = t * (p.2 e).2.1 := by rw [proposedTime,h.tape]; rfl
  simpa only [hu,refreshedBirths] using!
    out_late M f (mem s) s.seen s.accepted e t hc ht (linked_subset M f hz h) he

end
end Secretary.Master.History.Online
