import Secretary.GeneralRegular
/-! Measurable continuations through the proposed-birth and output tests. -/

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.General
open Arrival
noncomputable section
variable {n : ℕ} {m : Draws n → Data n} {t : Draws n → ℝ} {b : Draws n → Fin n → ℝ}

def Good (r : Draws n → Data n × Bool) : Prop :=
  Stable (fun u => (r u).1) ∧ ∃ c, ∀ u, (r u).2 = c

theorem save_pass (h : Stable m) (ht : Measurable t)
    (hb : ∀ i, Measurable (fun u => b u i)) (A : Items n) (e : Fin n)
    (ans : Fin n → ℝ) (y : Bool) :
    Pass Good (fun u => save (m u) A e (t u) ans (b u) y) := by
  intro k hk
  apply hk
  constructor
  · refine ⟨?_,h.race,h.index,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨h.core.tape,?_,measurable_const.max ht,hb,?_,?_,?_⟩
      · intro j
        simpa only [save,Data.core,List.getD_eq_getElem?_getD,List.getElem?_tail]
          using h.core.clock (j+1)
      · intro i
        by_cases hi : i = e
        · subst i
          cases y
          · exact h.core.time e
          · simpa [save,Data.core,horizon] using ht.min (measurable_const (a := freeze))
        · cases y <;> simpa [save,Data.core,hi,updated] using h.core.time i
      · intro i u v
        have hbase (i : Fin n) : ((m u).rows i).base = ((m v).rows i).base := h.core.base i u v
        cases y <;> by_cases hi : i = e <;>
          simp [Data.core,save,updated,hi,hbase,h.buyers u,h.buyers v]
      · intro i u v
        have hs (i : Fin n) : ((m u).rows i).scores = ((m v).rows i).scores := h.core.scores i u v
        cases y <;> by_cases hi : i = e <;> simp [Data.core,save,updated,hi,hs]
    all_goals
      intro u
      simp only [save,h.buyers u,h.pos u,h.value u,h.empty u,h.first u,h.score u]
  · refine ⟨(save (m 0) A e (t 0) ans (b 0) y).2,?_⟩
    intro u
    simp only [save,h.value u,h.empty u,h.first u]

variable (M : Constraint n) (S A : Items n) (e : Fin n)

theorem tests_pass (h : Stable m) (ht : Measurable t)
    (hb : ∀ i, Measurable (fun u => b u i)) (ans : Fin n → ℝ) :
    Pass Good (fun u => ((tests (m u) S A e (t u) ans (b u)).run M S).1) := by
  let β := fun u => horizon (t u) * (m u).coins.1 (e,.inr 1)
  let prop := fun u => Function.update (b u) e (β u)
  let accept := fun u => save (m u) A e (t u) ans (prop u) true
  let reject := fun u => save (m u) A e (t u) ans (Function.update (b u) e (t u)) false
  let valid := fun u => ((checkRows (updated (m u) e ans) S (prop u)
    (m 0).purchases.toList).run M S).1
  let V := fun u => visible (S.erase e) (b u) (t u)
  let test := fun D => e ∈ ((nominees (m 0).purchases (insert e D) ans).run M S).1
  let σ := fun u => ((spanTime e (b u) (t u) (ordered (V u) (-b u)) ∅).run M S).1
  let rate := fun u => factor (max start (β u)) / factor (max (max start (β u)) (σ u))
  have eq (u : Draws n) : ((tests (m u) S A e (t u) ans (b u)).run M S).1 =
      if test (V u) then
        if valid u then if (m u).coins.1 (e,.inr 2) ≤ rate u then accept u else reject u
        else reject u
      else reject u := by
    simp only [tests, Test.run_bind,h.buyers u,test,V,valid,prop,β,rate,σ,accept,reject]
    split
    · rw [Test.run_bind]
      dsimp only
      split
      · rw [Test.run_bind]
        dsimp only
        split <;> rfl
      · rfl
    · rfl
  simp only [eq]
  have hr : Pass Good reject := save_pass h ht (update_measurable hb ht e) A e ans false
  have hβ : Measurable β := (ht.min measurable_const).mul (h.core.tape _)
  have hprop : ∀ i, Measurable (fun u => prop u i) := update_measurable hb hβ e
  have hv : Measurable valid := check_measurable M S e h.core hprop ans (m 0).purchases.toList
  have hσ : Measurable σ :=
    select_visible (S.erase e) hb ht (fun D u => ((spanTime e (b u) (t u)
      (ordered D (-b u)) ∅).run M S).1) (fun D => span_subset M S D e hb ht)
  have hmax : Measurable (fun u => max start (β u)) := measurable_const.max hβ
  have hrate : Measurable rate :=
    (measurable_factor hmax).div (measurable_factor (hmax.max hσ))
  have htest : MeasurableSet {u | test (V u)} := by
    let d := fun u i => decide (b u i ≤ horizon (t u))
    have hd : Measurable d := Measurable.of_eval fun i =>
      measurable_decision (measurableSet_le (hb i) (ht.min measurable_const))
    simpa only [d,decide_eq_true_eq,V,visible,Set.preimage,Set.mem_ofPred_eq] using
      hd (Set.to_countable {z | test ((S.erase e).filter fun i => z i)}).measurableSet
  exact branch htest
    (branch (show MeasurableSet {u | valid u = true} from hv (measurableSet_singleton true))
      (branch (measurableSet_le (h.core.tape _) hrate) (save_pass h ht hprop A e ans true) hr) hr) hr

theorem step_pass (h : Stable m) (ans : Fin n → ℝ) :
    Pass Good (fun u => (((step (m u) S A e).next ans).run M S).1) := by
  let time := fun u => (m u).clocks.headD 1
  let refreshedBirth := fun u => ((refreshed (m u) (S.erase e) e (time u) ans).run M S).1
  have ht : Measurable time := h.core.head
  have eq (u : Draws n) : (((step (m u) S A e).next ans).run M S).1 =
      if time u ≤ start then save (m u) A e (time u) ans
        (Function.update (m u).birth e (time u)) false
      else ((tests (m u) S A e (time u) ans (refreshedBirth u)).run M S).1 := by
    simp only [step,time,refreshedBirth]
    split
    · rfl
    · rw [Test.run_bind]
  simp only [eq]
  exact branch (measurableSet_le ht measurable_const)
    (save_pass h ht (update_measurable h.core.birth ht e) A e ans false)
    (tests_pass M S A e h ht (refresh_measurable M S (S.erase e) e h ht ans) ans)

end
end Secretary.General
