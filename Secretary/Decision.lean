import Secretary.Timing

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
variable {m : Ω → Memory n} {t : Ω → ℝ} {b : Ω → Fin n → ℝ}

def Outcome (r : Ω → Memory n × Bool) : Prop :=
  Regular (fun u => (r u).1) ∧ ∃ c, ∀ u, (r u).2 = c

theorem record_pass (hm : Regular m) (ht : Measurable t)
    (hb : ∀ i, Measurable (fun u => b u i)) (A : Items n) (e : Fin n)
    (ans : Fin n → ℝ) (yes : Bool) :
    Pass Outcome (fun u => record (m u) A e (t u) ans (b u) yes) :=
  fun _ hk => hk _ ⟨hm.record_regular ht hb A e ans yes,yes,fun _ => rfl⟩

variable [Nonempty Ω] (M : Constraint n) (S A : Items n) (e : Fin n)

theorem after_pass (hm : Regular m) (ht : Measurable t)
    (hb : ∀ i, Measurable (fun u => b u i)) (ans : Fin n → ℝ) :
    Pass Outcome (fun u => ((afterRefresh (m u) S A e (t u) ans (b u)).run M S).1) := by
  let β := fun u => t u * (m u).tape (e, .inr 1)
  let prop := fun u => Function.update (b u) e (β u)
  let accept := fun u => record (m u) A e (t u) ans (prop u) true
  let reject := fun u => record (m u) A e (t u) ans (Function.update (b u) e (t u)) false
  let valid := fun u => ((checkRows (extend (m u) e ans) S (prop u) A.toList).run M S).1
  let σ := fun u => ((spanTime e (b u) (t u) (ordered (S.erase e) (-b u)) ∅).run M S).1
  let rate := fun u => max cutoff (β u) / max (max cutoff (β u)) (σ u)
  have eq (u : Ω) : ((afterRefresh (m u) S A e (t u) ans (b u)).run M S).1 =
      if e ∈ ((nominees A S ans).run M S).1 then
        if valid u then if (m u).tape (e,.inr 2) ≤ rate u then accept u else reject u
        else reject u
      else reject u := by
    simp only [afterRefresh, Test.run_bind,valid,prop,β,rate,σ,accept,reject]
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
  have hr : Pass Outcome reject := record_pass hm ht (update_measurable hb ht e) A e ans false
  split
  · have hβ : Measurable β := ht.mul (hm.tape _)
    have hprop : ∀ i, Measurable (fun u => prop u i) := update_measurable hb hβ e
    have hv : Measurable valid := check_measurable M S e hm hprop ans A.toList
    have hσ : Measurable σ := span_measurable M S e hb ht
    have hmax : Measurable (fun u => max cutoff (β u)) := measurable_const.max hβ
    have hrate : Measurable rate := hmax.div (hmax.max hσ)
    exact branch (show MeasurableSet {u | valid u = true} from hv (measurableSet_singleton true))
      (branch (measurableSet_le (hm.tape _) hrate) (record_pass hm ht hprop A e ans true) hr) hr
  · exact hr

theorem step_pass (hm : Regular m) (ans : Fin n → ℝ) :
    Pass Outcome (fun u => (((step (m u) S A e).next ans).run M S).1) := by
  let t := fun u => (m u).clocks.headD 1
  let G := ((nominees A (S.erase e) ans).run M S).1
  have eq (u : Ω) : (((step (m u) S A e).next ans).run M S).1 =
      if t u ≤ cutoff then record (m u) A e (t u) ans (Function.update (m u).birth e (t u)) false
      else ((afterRefresh (m u) S A e (t u) ans (refresh (m u) e (t u) G)).run M S).1 := by
    simp only [step,t,G]
    split
    · rfl
    · rw [Test.run_bind]
  simp only [eq]
  exact branch (measurableSet_le hm.head measurable_const)
    (record_pass hm hm.head (update_measurable hm.birth hm.head e) A e ans false)
    (after_pass M S A e hm hm.head (hm.refresh_measurable hm.head e G) ans)

end
end Secretary.Arrival
