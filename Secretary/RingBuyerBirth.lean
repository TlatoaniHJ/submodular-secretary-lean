import Secretary.RingProgramClock

/-! Neither stage of refresh can move an earlier buyer. This holds
for arbitrary coordinates of the private tape. -/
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

variable {m : Data n} {S : Items n} {e i : Fin n}

def racePick (G : Items n) (e : Fin n) (v : ℝ) :=
  G.toList.getD (min ⌊v * G.card⌋₊ (G.card - 1)) e

theorem racePick_mem {G : Items n} (h : G.Nonempty) (e : Fin n) (v : ℝ) :
    racePick G e v ∈ G := by
  have hp := Finset.card_pos.mpr h
  have hi : min ⌊v * G.card⌋₊ (G.card - 1) < G.toList.length := by
    rw [Finset.length_toList]
    omega
  rw [racePick,List.getD_eq_getElem _ _ hi]
  exact Finset.mem_toList.mp (List.getElem_mem hi)

theorem nominees_unbought {A V T : Items n} (ha : A ⊆ T) (hv : V ⊆ T) (ans : Fin n → ℝ) :
    ((Arrival.nominees A V ans).run M T).1 ⊆ V \ A := by
  have hm := Arrival.scan_maximal M T A (Arrival.ordered (V \ A) ans) ∅
    (by simpa using ha) (fun x hx =>
      hv (Finset.mem_sdiff.mp ((Arrival.ordered_mem _ _ _).mp hx)).1)
  intro x hx
  simpa [Arrival.ordered_mem] using hm.2.1 hx

theorem late_unmoved (ha : m.purchases ⊆ S) (hi : i ∈ m.purchases)
    (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) (l : List (Fin n)) (w : ℝ) (b : Fin n → ℝ) :
    ((General.late m S e t ans l w b).run M (insert e S)).1 i = b i := by
  induction l generalizing w b with
  | nil => rfl
  | cons j l ih =>
    rw [General.late,Test.run_bind]
    dsimp only
    split
    next hg =>
      rw [ih]
      have hm := nominees_unbought M (ha.trans (Finset.subset_insert e _))
        ((show General.visible S b freeze ⊆ S from Finset.filter_subset _ _).trans
          (Finset.subset_insert e _)) ans
      have hn := (Finset.mem_sdiff.mp (hm (racePick_mem hg.1 e (m.coins.2.2 (e,.inl j))))).2
      apply Function.update_of_ne
      intro heq
      rw [heq] at hi
      exact hn hi
    next => rfl

def beforeTests (m : Data n) (S : Items n) (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) :=
  ((General.refreshed m S e t ans).run M (insert e S)).1

theorem refreshed_unmoved (ha : m.purchases ⊆ S) (hi : i ∈ m.purchases)
    (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) :
    beforeTests M m S e t ans i = m.birth i := by
  have h₀ := nominees_unbought M (ha.trans (Finset.subset_insert e _))
    (Finset.subset_insert e S) ans
  have hn : i ∉ ((Arrival.nominees m.purchases S ans).run M (insert e S)).1 :=
    fun h => (Finset.mem_sdiff.mp (h₀ h)).2 hi
  rw [beforeTests,refreshed,Test.run_bind]
  dsimp only
  split
  · rw [late_unmoved M ha hi]
    simp [early,hn]
  · simp [Test.run,early,hn]

theorem refreshed_visible {t : ℝ} (hv : m.purchases ⊆ General.visible S m.birth t)
    (e : Fin n) (ans : Fin n → ℝ) :
    m.purchases ⊆ General.visible S (beforeTests M m S e t ans) t := by
  intro i hi
  obtain ⟨hs,hb⟩ := Finset.mem_filter.mp (hv hi)
  exact Finset.mem_filter.mpr ⟨hs,by
    rw [refreshed_unmoved M (hv.trans (Finset.filter_subset _ _)) hi]; exact hb⟩

theorem trialData_id (m : Data n) (e : Fin n) :
    trialData m e (m.coins.1 (e,.inr 1)) (m.coins.1 (e,.inr 2)) = m := by
  simp [trialData]

theorem trial_id (m : Data n) (S out : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ) :
    trial M f m S out e t b (m.coins.1 (e,.inr 1)) (m.coins.1 (e,.inr 2)) =
      ((General.tests m (insert e S) out e t (reply f m S out e) b).run M (insert e S)).1.1 := by
  rw [trial,trialData_id]

def nextCache (m : Data n) (S out : Items n) (e : Fin n) : Data n :=
  (((General.step m (insert e S) out e).next (reply f m S out e)).run M (insert e S)).1.1

variable {M f} {out : Items n}

theorem nextCache_late (M : Constraint n) (f : Objective n) (out : Items n) (he : e ∉ S)
    (ht : start < m.clocks.headD 1) :
    let t := m.clocks.headD 1
    let b := beforeTests M m S e t (reply f m S out e)
    nextCache M f m S out e =
      trial M f m S out e t b (m.coins.1 (e,.inr 1)) (m.coins.1 (e,.inr 2)) := by
  dsimp only
  rw [trial_id]
  simp only [nextCache,General.step,ite_eq_right ht.not_ge,Finset.erase_insert he,
    Test.run_bind,beforeTests]

theorem nextCache_old (h : Sound M f m S out) (he : e ∉ S) (hi : i ∈ m.purchases) :
    (nextCache M f m S out e).birth i = m.birth i := by
  have hne : i ≠ e := fun hy => he (hy ▸ h.subset hi)
  by_cases ht : m.clocks.headD 1 ≤ start
  · simp only [nextCache,General.step,ite_eq_left ht,Test.run,General.save, Bool.false_eq_true,ite_false,Function.update_of_ne hne]
  rw [nextCache_late M f out he (lt_of_not_ge ht),trial_birth _ h he,
    Function.update_of_ne hne,refreshed_unmoved M h.subset hi]

theorem nextCache_new (h : Sound M f m S out) (he : e ∉ S)
    (hu : m.coins.1 (e,.inr 1) ≤ 1) (hy : e ∈ (nextCache M f m S out e).purchases) :
    start < m.clocks.headD 1 ∧
      (nextCache M f m S out e).birth e ≤ horizon (m.clocks.headD 1) := by
  have ht : start < m.clocks.headD 1 := by
    by_contra! ht
    simp only [nextCache,General.step,ite_eq_left ht,Test.run,General.save, Bool.false_eq_true,ite_false] at hy
    exact he (h.subset hy)
  rw [nextCache_late M f out he ht] at hy ⊢
  rw [trial_birth _ h he,Function.update_self,ite_eq_left hy]
  exact ⟨ht,mul_le_of_le_one_right (hor_mem ht.le).1 hu⟩

end
end Secretary.General.Forecast.Rings
