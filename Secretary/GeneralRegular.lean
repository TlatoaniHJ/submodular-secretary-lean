import Secretary.General
import Secretary.Timing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Measurability of the random calendar in the frozen rule. We fix a
discrete purchase history and allow the birth and purchase times to vary. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.General
open Arrival
noncomputable section
variable {n : ℕ}

def Data.core (m : Data n) : Memory n :=
  ⟨m.coins.1,m.clocks,m.previous,m.birth,m.rows⟩

structure Stable (m : Draws n → Data n) : Prop where
  core : Regular (fun u => (m u).core)
  race : ∀ i, Measurable fun u => (m u).coins.2.1 i
  index : ∀ i, Measurable fun u => (m u).coins.2.2 i
  buyers : ∀ u, (m u).purchases = (m 0).purchases
  pos : ∀ u, (m u).positive = (m 0).positive
  first : ∀ u, (m u).first = (m 0).first
  empty : ∀ u, (m u).emptyValue = (m 0).emptyValue
  value : ∀ u, (m u).positiveValue = (m 0).positiveValue
  score : ∀ u, (m u).scoreBase = (m 0).scoreBase

theorem stable_init (a : ℝ) : Stable (fun u : Draws n => initial u a) := by
  refine ⟨?_, fun i => (measurable_pi_apply i).comp measurable_snd.fst,
    fun i => (measurable_pi_apply i).comp measurable_snd.snd,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨fun i => (measurable_pi_apply i).comp measurable_fst,
    fun j => (measurable_clocks j).comp measurable_fst, measurable_const,
    fun _ => measurable_const, fun _ => measurable_const,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

variable {m : Draws n → Data n} {t w : Draws n → ℝ} {b : Draws n → Fin n → ℝ}
variable (M : Constraint n) (seen S : Items n) (e : Fin n)

theorem Stable.early_measurable (h : Stable m) (ht : Measurable t) (G : Items n)
    (i : Fin n) : Measurable (fun u => early (m u) e (t u) G i) := by
  by_cases hi : i ∈ G
  · simp only [early,hi,true_and]
    have hw := (ht.min (measurable_const (a := freeze))).mul (h.core.tape (e,.inl i))
    exact Measurable.ite ((measurableSet_lt h.core.last measurable_const).inter
      (measurableSet_lt h.core.last hw)) hw (h.core.birth i)
  · simpa only [Data.core,early,hi,false_and,and_false,ite_false] using h.core.birth i

/-- A visible subset is determined by a measurable vector of bits. -/
theorem select_visible {v : Draws n → ℝ}
    (hb : ∀ i, Measurable (fun u => b u i)) (hv : Measurable v)
    (a : Items n → Draws n → ℝ) (ha : ∀ V, Measurable (a V)) :
    Measurable (fun u => a (visible S (b u) (v u)) u) := by
  let d := fun u i => decide (b u i ≤ horizon (v u))
  have hd : Measurable d := Measurable.of_eval fun i =>
    measurable_decision (measurableSet_le (hb i) (hv.min measurable_const))
  simpa only [visible,d,decide_eq_true_eq] using
    select_real d hd (fun bits => a (S.filter (fun x => bits x))) (fun _ => ha _)

/-- A late race either stops or removes one selected nominee. Conditioning
on the visible set and winning index leaves a measurable stopping test. -/
theorem late_measurable (h : Stable m) (ht : Measurable t) (ans : Fin n → ℝ)
    (js : List (Fin n)) (hw : Measurable w) (hb : ∀ i, Measurable (fun u => b u i))
    (i : Fin n) :
    Measurable (fun u => ((late (m u) S e (t u) ans js (w u) (b u)).run M seen).1 i) := by
  induction js generalizing w b with
  | nil => exact hb i
  | cons j js ih =>
    let G (V : Items n) := ((nominees (m 0).purchases V ans).run M seen).1
    let r (V : Items n) (u : Draws n) :=
      w u - Real.log (1 - (m u).coins.2.1 (e,.inl j)) * freeze / (G V).card
    let x (V : Items n) (u : Draws n) :=
      (G V).toList.getD (min ⌊(m u).coins.2.2 (e,.inl j) * (G V).card⌋₊ ((G V).card-1)) e
    let F (V : Items n) (u : Draws n) :=
      if (G V).Nonempty ∧ w u < r V u ∧ r V u < t u then
        ((late (m u) S e (t u) ans js (r V u)
          (Function.update (b u) (x V u) (r V u))).run M seen).1 i
      else b u i
    have eq (u : Draws n) :
        ((late (m u) S e (t u) ans (j::js) (w u) (b u)).run M seen).1 i =
        F (visible S (b u) freeze) u := by
      rw [late,Test.run_bind]
      dsimp only [F,x,r,G]
      rw [h.buyers u]
      split <;> rfl
    simp only [eq]
    apply select_visible S hb measurable_const F
    intro V
    by_cases hV : (G V).Nonempty
    · have hr : Measurable (r V) :=
        hw.sub ((((measurable_const.sub (h.race (e,.inl j))).log).mul_const _).div_const _)
      have hx : Measurable (x V) :=
        (measurable_of_countable (fun l : ℕ => (G V).toList.getD (min l ((G V).card-1)) e)).comp
          (((h.index (e,.inl j)).mul_const ((G V).card : ℝ)).nat_floor)
      let : Nonempty (Fin n) := ⟨e⟩
      unfold F
      simp only [hV,true_and]
      apply Measurable.ite ((measurableSet_lt hw hr).inter (measurableSet_lt hr ht)) _ (hb i)
      exact select_real (x V) hx (fun y u => ((late (m u) S e (t u) ans js (r V u)
        (Function.update (b u) y (r V u))).run M seen).1 i)
        (fun y => ih hr (update_measurable hb hr y))
    · simpa [F,hV] using hb i

theorem refresh_measurable (h : Stable m) (ht : Measurable t) (ans : Fin n → ℝ)
    (i : Fin n) :
    Measurable (fun u => ((refreshed (m u) S e (t u) ans).run M seen).1 i) := by
  let G := ((nominees (m 0).purchases S ans).run M seen).1
  let b' := fun u => early (m u) e (t u) G
  have hb : ∀ x, Measurable (fun u => b' u x) := h.early_measurable e ht G
  have eq (u : Draws n) : ((refreshed (m u) S e (t u) ans).run M seen).1 i =
      if freeze < t u then
        ((late (m u) S e (t u) ans (List.finRange n) (max (m u).previous freeze)
          (b' u)).run M seen).1 i else b' u i := by
    rw [refreshed,Test.run_bind]
    dsimp only
    rw [h.buyers u]
    split <;> rfl
  simp only [eq]
  exact Measurable.ite (measurableSet_lt measurable_const ht)
    (late_measurable M seen S e h ht ans _ (h.core.last.max measurable_const) hb i) (hb i)

theorem measurable_factor (ht : Measurable t) : Measurable (fun u => factor (t u)) :=
  Measurable.ite (measurableSet_le ht measurable_const) (ht.div_const _)
    (measurable_const.mul (((ht.sub_const _).div_const _).exp))

/-- Here the prefix whose spanning time is needed can itself depend on
the race outcomes. Fix a candidate prefix first. -/
theorem span_subset {Ω : Type} [MeasurableSpace Ω] {b : Ω → Fin n → ℝ} {t : Ω → ℝ}
    (hb : ∀ i, Measurable (fun u => b u i)) (ht : Measurable t) :
    Measurable (fun u => ((spanTime e (b u) (t u)
      (ordered S (-b u)) ∅).run M seen).1) := by
  let cmp := fun (u : Ω) (ij : Fin n × Fin n) => decide
    (-b u ij.2 < -b u ij.1 ∨ (-b u ij.1 = -b u ij.2 ∧ ij.1 ≤ ij.2))
  have hc : Measurable cmp := by
    apply Measurable.of_eval
    intro ij
    apply measurable_decision
    have h1 := measurableSet_lt (hb ij.2).neg (hb ij.1).neg
    have h2 := measurableSet_eq_fun (hb ij.1).neg (hb ij.2).neg
    by_cases h : ij.1 ≤ ij.2
    · simpa only [h,and_true,Set.ofPred_or,Pi.neg_apply] using h1.union h2
    · simpa only [h,and_false,or_false,Pi.neg_apply] using h1
  exact select_real cmp hc (fun d u => ((spanTime e (b u) (t u)
    (S.toList.mergeSort (fun i j => d (i,j))) ∅).run M seen).1)
    (fun _ => span_fixed M seen e hb ht _ ∅)

end
end Secretary.General
