import Secretary.Cache
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! On any fixed discrete branch of the algorithm the stored times are
measurable and the oracle answers are constant. We reason about real-valued
continuations to avoid choosing a sigma algebra on the internal memory. -/

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
noncomputable section
variable {Ω α ι : Type} [MeasurableSpace Ω] {n : ℕ}

def Pass (P : (Ω → α) → Prop) (a : Ω → α) : Prop :=
  ∀ k : α → ℝ, (∀ b, P b → Measurable (fun u => k (b u))) →
    Measurable (fun u => k (a u))

theorem branch {P : (Ω → α) → Prop} {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {u | p u}) {a b : Ω → α} (ha : Pass P a) (hb : Pass P b) :
    Pass P (fun u => if p u then a u else b u) := by
  intro k h
  simpa only [apply_ite k] using Measurable.ite hp (ha k h) (hb k h)

theorem select_real [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (i : Ω → ι) (hi : Measurable i) (a : ι → Ω → ℝ) (h : ∀ j, Measurable (a j)) :
    Measurable (fun u => a (i u) u) := by
  classical
  let j₀ := Classical.arbitrary ι
  have aux (s : Finset ι) : Measurable (fun u => if i u ∈ s then a (i u) u else a j₀ u) := by
    induction s using Finset.induction_on with
    | empty => simpa using h j₀
    | @insert j s _ ih =>
      have hs : MeasurableSet {u | i u = j} := hi (measurableSet_singleton j)
      have auxj : Measurable (fun u => if i u = j then a j u else if i u ∈ s then a (i u) u else a j₀ u) :=
        Measurable.ite hs (h j) ih
      convert auxj using 1
      funext u
      by_cases e : i u = j <;> simp [e]
  simpa using aux univ

theorem measurable_decision {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet {u | p u}) : Measurable (fun u => decide (p u)) := by
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using hp

theorem measurable_clocks (j : ℕ) :
    Measurable (fun u : Tape n => (init u 0).clocks.getD j 1) := by
  let cmp := fun (u : Tape n) (ij : Fin n × Fin n) =>
    decide (u (ij.1, .inr 0) ≤ u (ij.2, .inr 0))
  have hc : Measurable cmp := Measurable.of_eval fun _ =>
    measurable_decision (measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _))
  let f := fun (d : Fin n × Fin n → Bool) (u : Tape n) =>
    (((List.finRange n).mergeSort (fun i j => d (i,j))).map (fun x => u (x, .inr 0))).getD j 1
  have hf : ∀ d, Measurable (f d) := by
    intro d
    simp only [f, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (((List.finRange n).mergeSort (fun i j => d (i,j)))[j]?) with
    | none => exact measurable_const
    | some x => exact measurable_pi_apply (x, (Sum.inr 0 : Fin n ⊕ Fin 3))
  convert select_real cmp hc f hf using 1
  funext u
  simp only [init, f]
  rw [List.map_mergeSort (s := fun a b : ℝ => decide (a ≤ b)) (by intros; rfl)]

structure Regular (m : Ω → Memory n) : Prop where
  tape : ∀ i, Measurable fun u => (m u).tape i
  clock : ∀ j, Measurable fun u => (m u).clocks.getD j 1
  last : Measurable fun u => (m u).lastTime
  birth : ∀ i, Measurable fun u => (m u).birth i
  time : ∀ i, Measurable fun u => ((m u).rows i).time
  base : ∀ i u v, ((m u).rows i).base = ((m v).rows i).base
  scores : ∀ i u v, ((m u).rows i).scores = ((m v).rows i).scores

variable {m : Ω → Memory n} {t : Ω → ℝ} {b : Ω → Fin n → ℝ}

theorem Regular.head (h : Regular m) : Measurable (fun u => (m u).clocks.headD 1) := by
  convert h.clock 0 using 1
  funext u
  cases (m u).clocks <;> rfl

theorem init_regular (n : ℕ) (a : ℝ) : Regular (fun u : Tape n => init u a) :=
  ⟨fun i => measurable_pi_apply i, fun j => measurable_clocks j, measurable_const,
    fun _ => measurable_const, fun _ => measurable_const, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem update_measurable (hb : ∀ i, Measurable (fun u => b u i)) (ht : Measurable t)
    (e i : Fin n) : Measurable (fun u => Function.update (b u) e (t u) i) := by
  by_cases h : i = e
  · subst i; simpa using ht
  · simpa [h] using hb i

theorem Regular.refresh_measurable (h : Regular m) (ht : Measurable t)
    (e : Fin n) (G : Items n) (i : Fin n) :
    Measurable (fun u => refresh (m u) e (t u) G i) := by
  by_cases hi : i ∈ G
  · simp only [refresh,hi,true_and]
    have hw := ht.mul (h.tape (e, .inl i))
    exact Measurable.ite (measurableSet_lt h.last hw) hw (h.birth i)
  · simpa [refresh,hi] using h.birth i

theorem Regular.record_regular (h : Regular m) (ht : Measurable t)
    (hb : ∀ i, Measurable (fun u => b u i)) (A : Items n) (e : Fin n)
    (ans : Fin n → ℝ) (yes : Bool) :
    Regular (fun u => (record (m u) A e (t u) ans (b u) yes).1) := by
  refine ⟨h.tape, ?_, measurable_const.max ht, hb, ?_, ?_, ?_⟩
  · intro j
    simpa only [record, List.getD_eq_getElem?_getD, List.getElem?_tail] using h.clock (j+1)
  · intro i
    by_cases hi : i = e
    · subst i
      cases yes
      · exact h.time e
      · simpa [record] using ht
    · cases yes <;> simpa [record,hi,extend] using h.time i
  · intro i u v
    cases yes <;> by_cases hi : i = e <;> simp [record,hi,extend,h.base i u v,h.base e u v]
  · intro i u v
    cases yes <;> by_cases hi : i = e <;> simp [record,hi,extend,h.scores i u v,h.scores e u v]

end
end Secretary.Arrival
