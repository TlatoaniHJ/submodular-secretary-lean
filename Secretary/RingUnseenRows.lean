import Secretary.RingPrefixRefresh

/-! Redrawing all three refresh rows of an unseen label leaves
the previous purchases, acceptances and query answers unchanged. -/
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

variable (e : Fin n) (x u v : RaceRow n)

def replaceRows (d : Draws n) : Draws n :=
  (useRow e d.1 x,useRow e d.2.1 u,useRow e d.2.2 v)

theorem rows_initial (d : Draws n) (a : ℝ) :
    General.initial (replaceRows e x u v d) a = freshRows (General.initial d a) e x u v := by
  have h : (fun i => (replaceRows e x u v d).1 (i,.inr 0)) =
      (fun i => d.1 (i,.inr 0)) := by
    ext i
    simp [replaceRows,useRow]
  simp only [General.initial,Arrival.init,h,freshRows]
  rfl

theorem rows_refresh (m : Data n) (S : Items n) {i : Fin n} (hi : i ≠ e)
    (t : ℝ) (ans : Fin n → ℝ) :
    beforeTests M (freshRows m e x u v) S i t ans = beforeTests M m S i t ans := by
  have hp : (freshRows m e x u v).purchases = m.purchases := rfl
  have he (G) : early (freshRows m e x u v) i t G = early m i t G := by
    ext j
    simp [early,freshRows,useRow,hi]
  have hl (l w b) : General.late (freshRows m e x u v) S i t ans l w b =
      General.late m S i t ans l w b := by
    have hc (j) : (freshRows m e x u v).coins.2.1 (i,.inl j) = m.coins.2.1 (i,.inl j) := by
      simp [freshRows,useRow,hi]
    have hd (j) : (freshRows m e x u v).coins.2.2 (i,.inl j) = m.coins.2.2 (i,.inl j) := by
      simp [freshRows,useRow,hi]
    induction l generalizing w b with
    | nil => rfl
    | cons j js ih => simp only [General.late,hp,hc,hd,ih]
  simp only [beforeTests,refreshed,he,hp,hl]
  rfl

def rowStamp (p : Data n × Bool) := (freshRows p.1 e x u v,p.2)

theorem rows_tests (m : Data n) (T out : Items n) {i : Fin n} (hi : i ≠ e)
    (t : ℝ) (ans b : Fin n → ℝ) :
    ((General.tests (freshRows m e x u v) T out i t ans b).run M T).1 =
      rowStamp e x u v ((General.tests m T out i t ans b).run M T).1 := by
  have hp : (freshRows m e x u v).purchases = m.purchases := rfl
  have hr : updated (freshRows m e x u v) i ans = updated m i ans := rfl
  have hc (k : Fin 3) : (freshRows m e x u v).coins.1 (i,.inr k) = m.coins.1 (i,.inr k) := by
    simp [freshRows,useRow,hi]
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

theorem rows_step (m : Data n) (S out : Items n) {i : Fin n} (hi : i ≠ e) (hs : i ∉ S) :
    decisionPair M f (freshRows m e x u v) S out i = rowStamp e x u v (decisionPair M f m S out i) := by
  have hc : (freshRows m e x u v).clocks = m.clocks := rfl
  have ha : reply f (freshRows m e x u v) S out i = reply f m S out i := rfl
  simp only [decisionPair,ha,General.step,hc,Finset.erase_insert hs]
  split
  · rfl
  · rw [Test.run_bind,Test.run_bind]
    dsimp only
    rw [rows_tests M e x u v m _ _ hi]
    rw [show ((refreshed (freshRows m e x u v) S i (m.clocks.headD 1)
      (reply f m S out i)).run M (insert i S)).1 = _ from
      rows_refresh M e x u v m S hi (m.clocks.headD 1) (reply f m S out i)]
    rfl

variable {M f}

theorem rows_prefix (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    {xs : List (Fin n)} (hx : xs.Nodup) (he : e ∉ xs) :
    cacheAfter M f (replaceRows e x u v d) xs = freshRows (cacheAfter M f d xs) e x u v ∧
    outAfter M f (replaceRows e x u v d) xs = outAfter M f d xs ∧
    programLog M f (replaceRows e x u v d) xs = programLog M f d xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    refine ⟨rows_initial e x u v d (f ∅),rfl,?_⟩
    simp only [programLog,List.reverseRecOn_nil]
  | append_singleton xs i ih =>
    obtain ⟨hx,_,hd⟩ := List.nodup_append.mp hx
    simp only [List.mem_append,List.mem_singleton,not_or] at he
    obtain ⟨hm,ho,hl⟩ := ih hx he.1
    have hi : i ∉ xs.toFinset := fun h => hd i (List.mem_toFinset.mp h) i (by simp) rfl
    have hp := prefix_decision (M:=M) hn hf (replaceRows e x u v d) hx i
    dsimp only at hp
    rw [hm,ho,rows_step M f e x u v _ _ _ (Ne.symm he.2) hi] at hp
    obtain ⟨h₁,h₂⟩ := prefix_decision (M:=M) hn hf d hx i
    have hm' : cacheAfter M f (replaceRows e x u v d) (xs ++ [i]) =
        freshRows (cacheAfter M f d (xs ++ [i])) e x u v := by
      rw [hp.1,h₁]; rfl
    refine ⟨hm',hp.2.trans h₂.symm,?_⟩
    rw [programLog_snoc,programLog_snoc,hl]
    unfold cacheAfter at hm hm'
    rw [hm,hm']
    rfl

end
end Secretary.General.Forecast.Rings
