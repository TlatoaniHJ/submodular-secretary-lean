import Secretary.TapePack

/-! Retain the complete memory and decision returned by the counted step, including the proposed birth on acceptance. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (m : Memory n) (S A : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)

def out :=
  (((step m (insert e S) A e).next (answers f m (insert e S) A e)).run M (insert e S)).1

theorem after_record :
    ((afterRefresh m (insert e S) A e t (answers f m (insert e S) A e) b).run M (insert e S)).1 =
      record m A e t (answers f m (insert e S) A e)
        (Function.update b e (if decision M m S A e t b f then proposedTime m e t else t))
        (decision M m S A e t b f) := by
  simp only [decision,afterRefresh,Test.run_bind]
  split
  · rw [Test.run_bind]
    dsimp only
    split
    · rw [Test.run_bind]
      dsimp only
      split <;> rfl
    · rfl
  · rfl

theorem out_sample (hc : m.clocks.headD 1 = t) (ht : t ≤ cutoff) :
    out M f m S A e =
      record m A e t (answers f m (insert e S) A e) (Function.update m.birth e t) false := by
  unfold out
  simp only [step,hc,ht,ite_true]
  rfl

theorem out_late (hc : m.clocks.headD 1 = t) (ht : cutoff < t)
    (ha : A ⊆ S) (he : e ∉ S) :
    let d := refresh m e t (roster M f A S)
    out M f m S A e = record m A e t (answers f m (insert e S) A e)
      (Function.update d e (if decision M m S A e t d f then proposedTime m e t else t))
      (decision M m S A e t d f) := by
  have hn := nominees_ext M (ha.trans (subset_insert e S)) (subset_insert e S)
    (u := answers f m (insert e S) A e) (v := fun i => f (insert i A))
    (fun i hi => current f (ha.trans (subset_insert _ _)) i
      (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩))
  unfold out
  simp only [step,hc,ht.not_ge,ite_false,Test.run_bind,erase_insert he,hn]
  exact after_record M f m S A e t _

abbrev RunState (n : ℕ) := State (algorithm n)

def mem (s : RunState n) : Memory n := s.memory

def counted (s : RunState n) (i : Fin n) := (algorithm n).advance M f s i

theorem counted_seen (s : RunState n) : (counted M f s e).seen = insert e s.seen := rfl

theorem counted_mem (s : RunState n) :
    mem (counted M f s e) = (out M f (mem s) s.seen s.accepted e).1 := rfl

theorem counted_accept (s : RunState n) (ha : s.accepted ⊆ s.seen) :
    (counted M f s e).accepted =
      if (out M f (mem s) s.seen s.accepted e).2 && M.indep (insert e s.accepted)
      then insert e s.accepted else s.accepted := by
  unfold counted Rule.advance
  simp only [inter_eq_left.mpr (insert_subset_insert e ha)]
  rfl

end
end Secretary.Master.History.Online
