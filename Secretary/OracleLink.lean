import Secretary.AlignedMemory

/-! One counted post-sample step preserves the relation, including its final independence guard and any new historical row. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable {p : Inputs n} {s : RunState n} {z : Snapshot n} {l : List ℝ} {t : ℝ} {e : Fin n}

theorem old_rows (h : Linked f p s z (t :: l)) (he : e ∉ s.seen) (hs : s.accepted ⊆ s.seen)
    (ans b : Fin n → ℝ) (yes : Bool) :
    Describes (record (mem s) s.accepted e t ans b yes).1.rows ∅ z.log := by
  apply h.rows.ext
  intro i hi
  have hne : i ≠ e := by
    rw [h.accepted] at hi
    exact fun hi' => he (hi' ▸ hs hi)
  cases yes <;> simp [record,Arrival.extend,hne]

theorem linked_step (hz : Valid M z) (h : Linked f p s z (t :: l))
    (ht : t ∈ Set.Icc z.last 1) (hp : cutoff < t) (he : e ∉ s.seen) (hd : Good (p.2 e)) :
    Linked f p (counted M f s e) (advance M f z e t (p.2 e)) l := by
  have hs := linked_subset M f hz h
  have hne : e ∉ visible z.birth z.last := by rwa [h.seen]
  obtain ⟨hv,hl,hvis⟩ := advance_valid M f hz ht hne hd
  let d := refreshedBirths M f s e t
  let y := waitFor M f z t (p.2 e).1
  let yes := decision M (mem s) s.seen s.accepted e t d f
  let ans := answers f (mem s) (insert e s.seen) s.accepted e
  let w := if yes then t*(p.2 e).2.1 else t
  have hout : out M f (mem s) s.seen s.accepted e =
      record (mem s) s.accepted e t ans (Function.update d e w) yes :=
    next_record M f hz h hp he
  have hm := counted_mem M f e s
  rw [hout] at hm
  have ha := counted_accept M f e s hs
  rw [hout] at ha
  change (counted M f s e).accepted = (if yes && M.indep (insert e s.accepted)
    then insert e s.accepted else s.accepted) at ha
  have hdec : yes = true ↔ accepts M f y e (p.2 e).2.1 (p.2 e).2.2 :=
    decision_matches M f hz h ht he hd
  have hlog : (advance M f z e t (p.2 e)).log =
      if yes then z.log ++ [(t,e)] else z.log := by
    unfold advance commit
    split
    next hy => rw [ite_eq_left (hdec.mpr hy)]; rfl
    next hy => rw [ite_eq_right (mt hdec.mp hy)]; rfl
  have hb : (advance M f z e t (p.2 e)).birth = Function.update y.birth e w := by
    unfold advance commit w
    split
    next hy => rw [ite_eq_left (hdec.mpr hy)]; rfl
    next hy => rw [ite_eq_right (mt hdec.mp hy)]; rfl
  constructor
  · rw [hm]; exact h.tape
  · rw [hm]; change (mem s).clocks.tail = l; rw [h.clocks]; rfl
  · rw [hm,hl]; exact max_eq_right hp.le
  · rw [hl,hvis,h.seen,counted_seen]
  · rw [hlog,ha]
    by_cases hy : yes = true
    · have hi := hv.indep
      simp [hlog,hy,bought] at hi
      simp [hy,hi,← h.accepted,bought]
    · simp [hy,h.accepted]
  · rw [hm,hb,counted_seen]
    intro i hi
    change Function.update d e w i = _
    by_cases hj : i = e
    · simp [hj]
    rw [Function.update_of_ne hj,Function.update_of_ne hj]
    exact refresh_matches M f h i ((mem_insert.mp hi).resolve_left hj)
  · rw [counted_seen,ha,hm]
    exact accurate_record f hs h.cache he _ _ _ _
  · rw [hm,hlog]
    have hh := old_rows f h he hs ans (Function.update d e w) yes
    split
    next hy => exact hh.snoc (by simp [record,hy]) (by simp [record,hy,h.accepted])
    · exact hh

end
end Secretary.Master.History.Online
