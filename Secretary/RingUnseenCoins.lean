import Secretary.RingExecutionVisible

/-! The proposal and acceptance coordinates of an unseen label
are unused throughout the entire prefix, including all refreshes. -/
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


variable (e : Fin n) (u v : ℝ)

def redraw (d : Draws n) : Draws n :=
  (Function.update (Function.update d.1 (e,.inr 1) u) (e,.inr 2) v,d.2)

theorem redraw_initial (d : Draws n) (a : ℝ) :
    General.initial (redraw e u v d) a = trialData (General.initial d a) e u v := by
  have h : (fun x => (redraw e u v d).1 (x,.inr 0)) =
      (fun x => d.1 (x,.inr 0)) := by
    ext x
    simp [redraw]
  simp only [General.initial,Arrival.init,h,trialData]
  rfl

theorem redraw_refresh (m : Data n) (S : Items n) (i : Fin n) (t : ℝ) (ans : Fin n → ℝ) :
    beforeTests M (trialData m e u v) S i t ans = beforeTests M m S i t ans := by
  have hp : (trialData m e u v).purchases = m.purchases := rfl
  have he (G) : early (trialData m e u v) i t G = early m i t G := by
    ext j
    simp [early,trialData]
  have hl (l w b) : General.late (trialData m e u v) S i t ans l w b =
      General.late m S i t ans l w b := by
    have hc : (trialData m e u v).coins.2 = m.coins.2 := rfl
    induction l generalizing w b with
    | nil => rfl
    | cons j js ih => simp only [General.late,hp,hc,ih]
  simp only [beforeTests,refreshed,he,hp,hl]
  rfl

def stamp (p : Data n × Bool) := (trialData p.1 e u v,p.2)

theorem redraw_tests (m : Data n) (T out : Items n) {i : Fin n} (hi : i ≠ e)
    (t : ℝ) (ans b : Fin n → ℝ) :
    ((General.tests (trialData m e u v) T out i t ans b).run M T).1 =
      stamp e u v ((General.tests m T out i t ans b).run M T).1 := by
  have hp : (trialData m e u v).purchases = m.purchases := rfl
  have hr : updated (trialData m e u v) i ans = updated m i ans := rfl
  have hc (k : Fin 3) : (trialData m e u v).coins.1 (i,.inr k) = m.coins.1 (i,.inr k) := by
    simp [trialData,hi]
  simp only [General.tests,Test.run_bind,hc,hp,hr]
  split
  · rw [Test.run_bind,Test.run_bind]
    dsimp only
    split
    · rw [Test.run_bind,Test.run_bind]
      dsimp only
      split <;> rfl
    · rfl
  · rfl

def decisionPair (m : Data n) (S out : Items n) (i : Fin n) :=
  (((General.step m (insert i S) out i).next (reply f m S out i)).run M (insert i S)).1

theorem redraw_step (m : Data n) (S out : Items n) {i : Fin n} (hi : i ≠ e) (hs : i ∉ S) :
    decisionPair M f (trialData m e u v) S out i = stamp e u v (decisionPair M f m S out i) := by
  have hc : (trialData m e u v).clocks = m.clocks := rfl
  have ha : reply f (trialData m e u v) S out i = reply f m S out i := rfl
  simp only [decisionPair,ha,General.step,hc,Finset.erase_insert hs]
  split
  · rfl
  · rw [Test.run_bind,Test.run_bind]
    dsimp only
    rw [redraw_tests M e u v m _ _ hi]
    rw [show ((refreshed (trialData m e u v) S i (m.clocks.headD 1)
      (reply f m S out i)).run M (insert i S)).1 = _ from
      redraw_refresh M e u v m S i (m.clocks.headD 1) (reply f m S out i)]
    rfl

def outAfter (d : Draws n) (xs : List (Fin n)) :=
  ((General.algorithm n).run M f d xs).accepted

theorem prefix_step (d : Draws n) (xs : List (Fin n)) (i : Fin n) :
    let s := (General.algorithm n).run M f d xs
    let r := decisionPair M f s.memory s.seen s.accepted i
    cacheAfter M f d (xs ++ [i]) = r.1 ∧
      outAfter M f d (xs ++ [i]) =
        if r.2 && M.indep (insert i s.accepted ∩ insert i s.seen)
          then insert i s.accepted else s.accepted := by
  unfold cacheAfter outAfter
  rw [Rule.snoc (General.algorithm n) M f d xs i]
  exact ⟨rfl,rfl⟩

variable {M f}

theorem prefix_decision (hn : Nonnegative f) (hf : Submodular f)
    (d : Draws n) {xs : List (Fin n)} (hx : xs.Nodup) (i : Fin n) :
    let o := outAfter M f d xs
    let r := decisionPair M f (cacheAfter M f d xs) xs.toFinset o i
    cacheAfter M f d (xs ++ [i]) = r.1 ∧
      outAfter M f d (xs ++ [i]) =
        if r.2 && M.indep (insert i o ∩ insert i xs.toFinset)
          then insert i o else o := by
  have h := prefix_step M f d xs i
  dsimp only at h
  rw [(execution_sound M f hn hf d xs hx).1] at h
  exact h

theorem redraw_prefix (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    {xs : List (Fin n)} (hx : xs.Nodup) (he : e ∉ xs) :
    cacheAfter M f (redraw e u v d) xs = trialData (cacheAfter M f d xs) e u v ∧
    outAfter M f (redraw e u v d) xs = outAfter M f d xs ∧
    programLog M f (redraw e u v d) xs = programLog M f d xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨redraw_initial e u v d (f ∅),rfl,?_⟩
    simp only [programLog,List.reverseRecOn_nil]
  | append_singleton xs i ih =>
    obtain ⟨hx,_,hd⟩ := List.nodup_append.mp hx
    simp only [List.mem_append,List.mem_singleton,not_or] at he
    obtain ⟨hm,ho,hl⟩ := ih hx he.1
    have hi : i ∉ xs.toFinset := fun h => hd i (List.mem_toFinset.mp h) i (by simp) rfl
    have hp := prefix_decision (M:=M) hn hf (redraw e u v d) hx i
    dsimp only at hp
    rw [hm,ho,redraw_step M f e u v _ _ _ (Ne.symm he.2) hi] at hp
    obtain ⟨h₁,h₂⟩ := prefix_decision (M:=M) hn hf d hx i
    have hm' : cacheAfter M f (redraw e u v d) (xs ++ [i]) =
        trialData (cacheAfter M f d (xs ++ [i])) e u v := by
      rw [hp.1,h₁]; rfl
    refine ⟨hm',hp.2.trans h₂.symm,?_⟩
    rw [programLog_snoc,programLog_snoc,hl]
    unfold cacheAfter at hm hm'
    rw [hm,hm']
    rfl

end
end Secretary.General.Forecast.Rings
