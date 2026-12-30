import Model
import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.FanModel
import SubmodularSecretary.Model
import SubmodularSecretary.Pricing
import SubmodularSecretary.Shared

/-! ## BeyondMain.ExactQueries -/
section
/-! Exact attenuation uses a finite table of observed-set values. No Poisson
probes or numerical approximation of the attenuation integral occur here. -/
namespace SubmodularSecretary.BeyondMain
open Finset

namespace QueryProgram

def map {n b : ℕ} {seen : Finset (Fin n)} {α β : Type}
    (f : α → β) : QueryProgram seen α b → QueryProgram seen β b
  | .done a => .done (f a)
  | .ask S next => .ask S (fun v => map f (next v))

theorem eval_map {n b : ℕ} {seen : Finset (Fin n)} {α β : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (f : α → β) (p : QueryProgram seen α b) :
    (p.map f).eval oracle = f (p.eval oracle) := by
  induction p with
  | done => rfl
  | ask S next ih => exact ih (oracle S)

/-- Query each entry of a finite list, retaining its answer in a function.
Duplicate requests are permitted, so the list length is a sure query bound. -/
noncomputable def tabulate {n : ℕ} (seen : Finset (Fin n)) :
    (l : List {S : Finset (Fin n) // S ⊆ seen}) →
    QueryProgram seen ({S : Finset (Fin n) // S ⊆ seen} → ℝ) l.length
  | [] => .done (fun _ => 0)
  | S :: rest => .ask S (fun v => (tabulate seen rest).map
      (fun answer T => if T = S then v else answer T))

theorem eval_tabulate {n : ℕ} {seen : Finset (Fin n)}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (l : List {S : Finset (Fin n) // S ⊆ seen})
    (S : {S : Finset (Fin n) // S ⊆ seen}) (hS : S ∈ l) :
    (tabulate seen l).eval oracle S = oracle S := by
  classical
  induction l with
  | nil => simp at hS
  | cons T rest ih =>
    simp only [tabulate, eval, eval_map]
    by_cases hST : S = T
    · simp [hST]
    · simp only [hST, ↓reduceIte]
      exact ih ((List.mem_cons.mp hS).resolve_left hST)

end QueryProgram

/-- Every retrospective snapshot comes from the stored history or the current
fallback snapshot. This assertion uses no regularity of the timestamp list. -/
theorem snapshotAt_mem {n : ℕ} (q : PricingMemory n) (t : ℝ) :
    snapshotAt q t = q.current ∨ ∃ event ∈ q.history, snapshotAt q t = event.2 := by
  classical
  unfold snapshotAt
  cases h : q.history.find? (fun event => event.1 ≤ t) with
  | none => simp
  | some event =>
    right
    refine ⟨event, ?_, by simp⟩
    exact List.mem_of_find?_eq_some h

/-- The full finite support needed by `pricingStepAt`; requests are clipped to
`seen`, exactly as in the audited `Observation.value` definition. -/
def exactStepRequests {n : ℕ} (seen : Finset (Fin n)) (e : Fin n)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) :
    List {S : Finset (Fin n) // S ⊆ seen} :=
  ⟨{e} ∩ seen, inter_subset_right⟩ ::
  ⟨insert e current.accepted ∩ seen, inter_subset_right⟩ ::
  history.map (fun event => ⟨insert e event.2.accepted ∩ seen, inter_subset_right⟩)

theorem exactStepRequests_length {n : ℕ} (seen : Finset (Fin n)) (e : Fin n)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) :
    (exactStepRequests seen e current history).length = history.length + 2 := by
  simp [exactStepRequests]

/-- Agreement on the singleton and one marginal value implies identical
eligibility at every time, including the exact exceptional-element test. -/
theorem eligible_finite_congr {n : ℕ} (k : ℕ) (o o' : Observation n)
    (hc : o.current = o'.current) (q : PriceSnapshot n)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : o.value (insert o.current q.accepted) =
      o'.value (insert o'.current q.accepted)) (t : ℝ) :
    eligible k o q t = eligible k o' q t := by
  simp only [eligible, hs, hv]

/-- Historical attenuation depends only on the finite retrospective marginal
values, although it is defined using an exact real integral. -/
theorem exposure_finite_congr {n : ℕ} (k : ℕ) (o o' : Observation n)
    (hc : o.current = o'.current) (q : PricingMemory n)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : ∀ r, r = q.current ∨ (∃ event ∈ q.history, r = event.2) →
      o.value (insert o.current r.accepted) = o'.value (insert o'.current r.accepted))
    (t : ℝ) : exposure k o q t = exposure k o' q t := by
  unfold exposure
  congr 1
  funext u
  rw [eligible_finite_congr k o o' hc _ hs (hv _ (snapshotAt_mem q u))]

/-- Finite oracle support for the actual round-1 transition. The conclusion is
an exact equality of state and decision, not only equality in distribution. -/
theorem pricingStepAt_finite_congr {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o o' : Observation n) (hc : o.current = o'.current)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : ∀ r, r = current ∨ (∃ event ∈ history, r = event.2) →
      o.value (insert o.current r.accepted) = o'.value (insert o'.current r.accepted)) :
    pricingStepAt n k rawTime coin current history resets o =
      pricingStepAt n k rawTime coin current history resets o' := by
  have hcur := hv current (Or.inl rfl)
  have he := eligible_finite_congr k o o' hc current hs hcur
  have hex := exposure_finite_congr k o o' hc
    (⟨[], fun _ => 0, current, history, resets⟩ : PricingMemory n) hs hv
  classical
  let t := (rawTime - sampleCutoff k) / (1-sampleCutoff k)
  have hacc : decide (eligible k o current t ∧
      coin ≤ Real.exp (-exposure k o ⟨[], fun _ => 0, current, history, resets⟩ t)) =
      decide (eligible k o' current t ∧
      coin ≤ Real.exp (-exposure k o' ⟨[], fun _ => 0, current, history, resets⟩ t)) :=
    Bool.decide_congr (Iff.of_eq
      (congrArg₂ And (he t) (congrArg (fun x : ℝ => coin ≤ Real.exp (-x)) (hex t))))
  unfold pricingStepAt
  simp only [hs, hcur]
  dsimp only [t] at hacc
  repeat rw [hacc]
  all_goals simp only [hc]

/-- An executable finite query tree for the exact transition. The integral is
computed from cached values; the query tree cannot ask the oracle any further
questions while performing that exact real arithmetic. -/
noncomputable def exactStepProgram {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (seen accepted : Finset (Fin n)) (e : Fin n) :
    QueryProgram seen ((PriceSnapshot n × List (ℝ × PriceSnapshot n) × ℕ) × Bool)
      (exactStepRequests seen e current history).length :=
  (QueryProgram.tabulate seen (exactStepRequests seen e current history)).map
    (fun oracle => pricingStepAt n k rawTime coin current history resets
      ⟨seen, accepted, e, oracle⟩)

/-- Refinement of the exact finite-query transition into the audited algorithm. -/
theorem exactStepProgram_eval {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (exactStepProgram k rawTime coin current history resets o.seen o.accepted o.current).eval
      o.oracle = pricingStepAt n k rawTime coin current history resets o := by
  rw [exactStepProgram, QueryProgram.eval_map]
  apply pricingStepAt_finite_congr
  · rfl
  · exact QueryProgram.eval_tabulate o.oracle _ _ (by simp [exactStepRequests])
  · intro r hr
    apply QueryProgram.eval_tabulate o.oracle
    rcases hr with rfl | ⟨event, he, rfl⟩
    · simp [exactStepRequests]
    · simp only [exactStepRequests, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨event, he, rfl⟩)

/-- The exact transition uses at most two plus the number of stored snapshots
queries; each request is a subset of the observed prefix by its type. -/
theorem exactStepProgram_count {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (exactStepProgram k rawTime coin current history resets o.seen o.accepted o.current).count
      o.oracle ≤ history.length + 2 := by
  exact (QueryProgram.count_le _ _).trans_eq (exactStepRequests_length _ _ _ _)

/-- Every arrival extends the history by at most one snapshot. A sampling
arrival replaces the history by a singleton. -/
theorem pricingStepAt_history_length {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (pricingStepAt n k rawTime coin current history resets o).1.2.1.length ≤
      history.length + 1 := by
  classical
  simp only [pricingStepAt]
  split_ifs <;> simp_all

theorem pricingStep_history_length {n : ℕ} (k : ℕ)
    (q : PricingMemory n) (o : Observation n) :
    (pricingStep n k q o).1.history.length ≤ q.history.length + 1 := by
  exact pricingStepAt_history_length k _ _ _ _ _ _

theorem advance_history_length {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (attenuatedPricing n k)) (e : Fin n) :
    (advance (attenuatedPricing n k) k f s e).memory.history.length ≤
      s.memory.history.length + 1 := by
  exact pricingStep_history_length k _ _

/-- The stored history is at most linear in the number of arrivals, even if
internal memory continues to advance after the output cap has been reached. -/
theorem runList_history_length {n : ℕ} (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (l : List (Fin n)) :
    (runList (attenuatedPricing n k) k f seed l).memory.history.length ≤ l.length + 1 := by
  have aux : ∀ (l : List (Fin n)) (s : ExecutionState (attenuatedPricing n k)),
      (l.foldl (advance (attenuatedPricing n k) k f) s).memory.history.length ≤
        s.memory.history.length + l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons e l ih =>
      intro s
      have hi := ih (advance (attenuatedPricing n k) k f s e)
      have hs := advance_history_length k f s e
      simp only [List.foldl_cons, List.length_cons]
      omega
  have h := aux l ⟨pricingInitial seed (f ∅), ∅, ∅⟩
  simpa [runList, attenuatedPricing, pricingInitial, Nat.add_comm] using h

/-- The query count of the exact finite programs along the actual audited
execution; initialization needs one empty-set query. -/
noncomputable def exactContinuationCount {n : ℕ} (k : ℕ) (f : Objective n) :
    ExecutionState (attenuatedPricing n k) → List (Fin n) → ℕ
  | _, [] => 0
  | s, e :: rest =>
      let q := s.memory
      let o : Observation n := ⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩
      (exactStepProgram k (q.clocks.headD 0) (q.coins e) q.current q.history q.resets
        o.seen o.accepted e).count o.oracle +
      exactContinuationCount k f (advance (attenuatedPricing n k) k f s e) rest

theorem exactContinuationCount_le {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (attenuatedPricing n k)) (l : List (Fin n)) :
    exactContinuationCount k f s l ≤ l.length * (s.memory.history.length + l.length + 2) := by
  induction l generalizing s with
  | nil => simp [exactContinuationCount]
  | cons e l ih =>
    have hi := ih (advance (attenuatedPricing n k) k f s e)
    have hs := advance_history_length k f s e
    have hq := exactStepProgram_count k (s.memory.clocks.headD 0) (s.memory.coins e)
      s.memory.current s.memory.history s.memory.resets
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
    simp only [exactContinuationCount, List.length_cons]
    dsimp only at hq
    have hm := Nat.mul_le_mul_left l.length hs
    nlinarith

/-- A sure explicit polynomial query bound for implementing the original
AttenuatedPricing with exact attenuation; valid on every arrival order and
seed, with all requests restricted to arrived elements. This is a quadratic
bound; it does not claim the paper's sharper O(nk) count. -/
theorem exactRun_query_bound {n : ℕ} (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    1 + exactContinuationCount k f ⟨pricingInitial seed (f ∅), ∅, ∅⟩
      ((List.finRange n).map π) ≤ 1 + n * (n + 3) := by
  have h := exactContinuationCount_le k f ⟨pricingInitial seed (f ∅), ∅, ∅⟩
    ((List.finRange n).map π)
  simp only [List.length_map, List.length_finRange] at h
  simp only [pricingInitial, List.length_singleton] at h
  dsimp only [pricingInitial] at ⊢
  nlinarith [h]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TwoComparators -/
section
/-! The actual switched-clock pricing policy from `lem:two-comparators`.
Its performance theorem is deliberately not asserted in this module. -/
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Integral of chi=1+1[t<zeta] from zero, for nonnegative time. -/
noncomputable def switchClock (ζ t : ℝ) : ℝ := t + min t ζ

noncomputable def switchedHorizon (k : ℕ) (ζ : ℝ) : ℝ := pricingStop k - ζ

noncomputable def switchedWeight (k : ℕ) (ζ t : ℝ) : ℝ :=
  Real.exp (switchClock ζ t - pricingStop k)

noncomputable def switchedPrice {n : ℕ} (q : PriceSnapshot n) (k : ℕ) (ζ t : ℝ) : ℝ :=
  q.scale * Real.exp (priceLambda k * ((q.normalCount : ℝ) - epochWidth k) -
    priceKappa k * (switchClock ζ t - switchClock ζ q.epochStart)) /
      switchedWeight k ζ t

noncomputable def switchedEligible {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PriceSnapshot n) (u : ℝ) : Prop :=
  let w := o.value (insert o.current q.accepted) - q.value
  if q.scale < o.value {o.current} then 0 < w else switchedPrice q k ζ u < w

/-- Exact attenuation in physical rescaled time, not in the switched clock. -/
noncomputable def switchedExposure {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) : ℝ := by
  classical
  exact ∫ u in 0..t, if switchedEligible k ζ o (snapshotAt q u) u then (1 : ℝ) else 0

noncomputable def switchedStepAt (n k : ℕ) (ζ rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) : (PriceSnapshot n × List (ℝ × PriceSnapshot n) × ℕ) × Bool := by
  classical
  exact
    let singleton := o.value {o.current}
    if rawTime < sampleCutoff k then
      let snap := { current with scale := max current.scale singleton }
      ((snap, [(0,snap)], resets), false)
    else
      let t := (rawTime - sampleCutoff k) / (1-sampleCutoff k)
      if switchedHorizon k ζ < t then ((current,history,resets), false)
      else
        let nextValue := o.value (insert o.current current.accepted)
        let w := nextValue-current.value
        let exceptional := current.scale < singleton
        let past : PricingMemory n := ⟨[], fun _ => 0, current, history, resets⟩
        let accept := decide (switchedEligible k ζ o current t ∧
          coin ≤ Real.exp (-switchedExposure k ζ o past t))
        let reset := exceptional ∧ (accept = true ∨ w ≤ 0)
        let snap := if accept then
            { current with accepted := insert o.current current.accepted
                           value := nextValue
                           normalCount := current.normalCount + 1 }
          else current
        let snap := if reset then
            { snap with scale := singleton, epochStart := t, normalCount := 0 }
          else snap
        if accept = true ∨ reset then
          ((snap, (t,snap)::history, resets + if reset then 1 else 0), accept)
        else ((current,history,resets), false)

noncomputable def switchedStep (n k : ℕ) (ζ : ℝ)
    (q : PricingMemory n) (o : Observation n) : PricingMemory n × Bool :=
  let out := switchedStepAt n k ζ (q.clocks.headD 0) (q.coins o.current)
    q.current q.history q.resets o
  (⟨q.clocks.tail, q.coins, out.1.1, out.1.2.1, out.1.2.2⟩, out.2)

/-- AP_zeta uses only n,k,zeta and its independent private seed. The hard cap
and restricted observed-set oracle are inherited from the audited runner. -/
noncomputable def twoComparatorPolicy (n k : ℕ) (ζ : ℝ) : Policy (PricingSeed n) n where
  State := PricingMemory n
  initial := pricingInitial
  step := switchedStep n k ζ

theorem twoComparatorPolicy_cap (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    (output (twoComparatorPolicy n k ζ) k f seed π).card ≤ k :=
  output_cap _ _ _ _ _

theorem switchClock_mono (ζ : ℝ) : Monotone (switchClock ζ) := by
  intro s t hst
  exact add_le_add hst (min_le_min_right ζ hst)

theorem switchClock_horizon (k : ℕ) (ζ : ℝ) (h : ζ ≤ switchedHorizon k ζ) :
    switchClock ζ (switchedHorizon k ζ) = pricingStop k := by
  unfold switchClock
  rw [min_eq_right h]
  unfold switchedHorizon
  ring

/-- Before the switch, h(t)e^{-t}=exp(t-zeta-T_zeta). -/
theorem switchedWeight_before (k : ℕ) (ζ t : ℝ) (ht : t ≤ ζ) :
    switchedWeight k ζ t * Real.exp (-t) =
      Real.exp (t - ζ - switchedHorizon k ζ) := by
  rw [switchedWeight, ← Real.exp_add]
  congr 1
  simp only [switchClock, min_eq_left ht, switchedHorizon]
  ring

/-- After the switch, h(t)e^{-t}=exp(-T_zeta). -/
theorem switchedWeight_after (k : ℕ) (ζ t : ℝ) (ht : ζ ≤ t) :
    switchedWeight k ζ t * Real.exp (-t) = Real.exp (-switchedHorizon k ζ) := by
  rw [switchedWeight, ← Real.exp_add]
  congr 1
  simp only [switchClock, min_eq_right ht, switchedHorizon]
  ring

/-- The two disjoint comparator residual inequality used before the switch.
It is valid for arbitrary real thresholds and does not assume monotonicity. -/
theorem two_comparator_residual {n : ℕ} {f : Objective n} (hf : Submodular f)
    (A X Y : Finset (Fin n)) (hXY : Disjoint X Y) (θ : ℝ) (hθ : 0 ≤ θ)
    (k : ℕ) (hX : X.card ≤ k) (hY : Y.card ≤ k) :
    f (A ∪ X) + f (A ∪ Y) - 2 * f A - 2 * k * θ ≤
      ∑ i ∈ X ∪ Y, max (f (insert i A) - f A - θ) 0 := by
  have bound (Z : Finset (Fin n)) (hZ : Z.card ≤ k) :
      f (A ∪ Z) - f A - k * θ ≤
        ∑ i ∈ Z, max (f (insert i A) - f A - θ) 0 := by
    have h := union_gain_le_positive_marginals hf A Z
    have hs : (∑ i ∈ Z, max (f (insert i A) - f A) 0) ≤
        ∑ i ∈ Z, (max (f (insert i A) - f A - θ) 0 + θ) := by
      apply sum_le_sum
      intro i hi
      have hh := le_max_left (f (insert i A) - f A - θ) 0
      have hz := le_max_right (f (insert i A) - f A - θ) 0
      apply max_le <;> linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
    have hc : (Z.card : ℝ) * θ ≤ k * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hZ) hθ
    linarith
  rw [sum_union hXY]
  linarith [bound X hX, bound Y hY]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedExactQueries -/
section
/-! Finite observed-oracle implementation and polynomial query accounting for
AP_zeta, using exact attenuation and no Poisson probes. -/
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Agreement on the singleton and one marginal value implies identical
eligibility at every time, including the exact exceptional-element test. -/
theorem switchedEligible_finite_congr {n : ℕ} (k : ℕ) (ζ : ℝ) (o o' : Observation n)
    (hc : o.current = o'.current) (q : PriceSnapshot n)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : o.value (insert o.current q.accepted) =
      o'.value (insert o'.current q.accepted)) (t : ℝ) :
    switchedEligible k ζ o q t = switchedEligible k ζ o' q t := by
  simp only [switchedEligible, hs, hv]

/-- Historical attenuation depends only on the finite retrospective marginal
values, although it is defined using an exact real integral. -/
theorem switchedExposure_finite_congr {n : ℕ} (k : ℕ) (ζ : ℝ) (o o' : Observation n)
    (hc : o.current = o'.current) (q : PricingMemory n)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : ∀ r, r = q.current ∨ (∃ event ∈ q.history, r = event.2) →
      o.value (insert o.current r.accepted) = o'.value (insert o'.current r.accepted))
    (t : ℝ) : switchedExposure k ζ o q t = switchedExposure k ζ o' q t := by
  unfold switchedExposure
  congr 1
  funext u
  rw [switchedEligible_finite_congr k ζ o o' hc _ hs (hv _ (snapshotAt_mem q u))]

/-- Finite oracle support for the actual two-comparator transition. The conclusion is
an exact equality of state and decision, not only equality in distribution. -/
theorem switchedStepAt_finite_congr {n : ℕ} (k : ℕ) (ζ : ℝ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o o' : Observation n) (hc : o.current = o'.current)
    (hs : o.value {o.current} = o'.value {o'.current})
    (hv : ∀ r, r = current ∨ (∃ event ∈ history, r = event.2) →
      o.value (insert o.current r.accepted) = o'.value (insert o'.current r.accepted)) :
    switchedStepAt n k ζ rawTime coin current history resets o =
      switchedStepAt n k ζ rawTime coin current history resets o' := by
  have hcur := hv current (Or.inl rfl)
  have he := switchedEligible_finite_congr k ζ o o' hc current hs hcur
  have hex := switchedExposure_finite_congr k ζ o o' hc
    (⟨[], fun _ => 0, current, history, resets⟩ : PricingMemory n) hs hv
  classical
  let t := (rawTime - sampleCutoff k) / (1-sampleCutoff k)
  have hacc : decide (switchedEligible k ζ o current t ∧
      coin ≤ Real.exp (-switchedExposure k ζ o ⟨[], fun _ => 0, current, history, resets⟩ t)) =
      decide (switchedEligible k ζ o' current t ∧
      coin ≤ Real.exp (-switchedExposure k ζ o' ⟨[], fun _ => 0, current, history, resets⟩ t)) :=
    Bool.decide_congr (Iff.of_eq
      (congrArg₂ And (he t) (congrArg (fun x : ℝ => coin ≤ Real.exp (-x)) (hex t))))
  unfold switchedStepAt
  simp only [hs, hcur]
  dsimp only [t] at hacc
  repeat rw [hacc]
  all_goals simp only [hc]

/-- An executable finite query tree for the exact transition. The integral is
computed from cached values; the query tree cannot ask the oracle any further
questions while performing that exact real arithmetic. -/
noncomputable def switchedExactStepProgram {n : ℕ} (k : ℕ) (ζ : ℝ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (seen accepted : Finset (Fin n)) (e : Fin n) :
    QueryProgram seen ((PriceSnapshot n × List (ℝ × PriceSnapshot n) × ℕ) × Bool)
      (exactStepRequests seen e current history).length :=
  (QueryProgram.tabulate seen (exactStepRequests seen e current history)).map
    (fun oracle => switchedStepAt n k ζ rawTime coin current history resets
      ⟨seen, accepted, e, oracle⟩)

/-- Refinement of the exact finite-query transition into the audited algorithm. -/
theorem switchedExactStepProgram_eval {n : ℕ} (k : ℕ) (ζ : ℝ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (switchedExactStepProgram k ζ rawTime coin current history resets o.seen o.accepted o.current).eval
      o.oracle = switchedStepAt n k ζ rawTime coin current history resets o := by
  rw [switchedExactStepProgram, QueryProgram.eval_map]
  apply switchedStepAt_finite_congr
  · rfl
  · exact QueryProgram.eval_tabulate o.oracle _ _ (by simp [exactStepRequests])
  · intro r hr
    apply QueryProgram.eval_tabulate o.oracle
    rcases hr with rfl | ⟨event, he, rfl⟩
    · simp [exactStepRequests]
    · simp only [exactStepRequests, List.mem_cons, List.mem_map]
      exact Or.inr (Or.inr ⟨event, he, rfl⟩)

/-- The exact transition uses at most two plus the number of stored snapshots
queries; each request is a subset of the observed prefix by its type. -/
theorem switchedExactStepProgram_count {n : ℕ} (k : ℕ) (ζ : ℝ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (switchedExactStepProgram k ζ rawTime coin current history resets o.seen o.accepted o.current).count
      o.oracle ≤ history.length + 2 := by
  exact (QueryProgram.count_le _ _).trans_eq (exactStepRequests_length _ _ _ _)

/-- Every arrival extends the history by at most one snapshot. A sampling
arrival replaces the history by a singleton. -/
theorem switchedStepAt_history_length {n : ℕ} (k : ℕ) (ζ : ℝ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    (switchedStepAt n k ζ rawTime coin current history resets o).1.2.1.length ≤
      history.length + 1 := by
  classical
  simp only [switchedStepAt]
  split_ifs <;> simp_all

theorem switchedStep_history_length {n : ℕ} (k : ℕ) (ζ : ℝ)
    (q : PricingMemory n) (o : Observation n) :
    (switchedStep n k ζ q o).1.history.length ≤ q.history.length + 1 := by
  exact switchedStepAt_history_length k ζ _ _ _ _ _ _

theorem switchedAdvance_history_length {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) (e : Fin n) :
    (advance (twoComparatorPolicy n k ζ) k f s e).memory.history.length ≤
      s.memory.history.length + 1 := by
  exact switchedStep_history_length k ζ _ _

/-- The stored history is at most linear in the number of arrivals, even if
internal memory continues to advance after the output cap has been reached. -/
theorem switchedRunList_history_length {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (l : List (Fin n)) :
    (runList (twoComparatorPolicy n k ζ) k f seed l).memory.history.length ≤ l.length + 1 := by
  have aux : ∀ (l : List (Fin n)) (s : ExecutionState (twoComparatorPolicy n k ζ)),
      (l.foldl (advance (twoComparatorPolicy n k ζ) k f) s).memory.history.length ≤
        s.memory.history.length + l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons e l ih =>
      intro s
      have hi := ih (advance (twoComparatorPolicy n k ζ) k f s e)
      have hs := switchedAdvance_history_length k ζ f s e
      simp only [List.foldl_cons, List.length_cons]
      omega
  have h := aux l ⟨pricingInitial seed (f ∅), ∅, ∅⟩
  simpa [runList, twoComparatorPolicy, pricingInitial, Nat.add_comm] using h

/-- The query count of the exact finite programs along the actual audited
execution; initialization needs one empty-set query. -/
noncomputable def switchedExactContinuationCount {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) :
    ExecutionState (twoComparatorPolicy n k ζ) → List (Fin n) → ℕ
  | _, [] => 0
  | s, e :: rest =>
      let q := s.memory
      let o : Observation n := ⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩
      (switchedExactStepProgram k ζ (q.clocks.headD 0) (q.coins e) q.current q.history q.resets
        o.seen o.accepted e).count o.oracle +
      switchedExactContinuationCount k ζ f (advance (twoComparatorPolicy n k ζ) k f s e) rest

theorem switchedExactContinuationCount_le {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) (l : List (Fin n)) :
    switchedExactContinuationCount k ζ f s l ≤ l.length * (s.memory.history.length + l.length + 2) := by
  induction l generalizing s with
  | nil => simp [switchedExactContinuationCount]
  | cons e l ih =>
    have hi := ih (advance (twoComparatorPolicy n k ζ) k f s e)
    have hs := switchedAdvance_history_length k ζ f s e
    have hq := switchedExactStepProgram_count k ζ (s.memory.clocks.headD 0) (s.memory.coins e)
      s.memory.current s.memory.history s.memory.resets
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
    simp only [switchedExactContinuationCount, List.length_cons]
    dsimp only at hq
    have hm := Nat.mul_le_mul_left l.length hs
    nlinarith

/-- A sure explicit polynomial query bound for implementing the switched
AttenuatedPricing with exact attenuation; valid on every arrival order and
seed, with all requests restricted to arrived elements. This is a quadratic
bound; it does not claim the paper's sharper O(nk) count. -/
theorem switchedExactRun_query_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    1 + switchedExactContinuationCount k ζ f ⟨pricingInitial seed (f ∅), ∅, ∅⟩
      ((List.finRange n).map π) ≤ 1 + n * (n + 3) := by
  have h := switchedExactContinuationCount_le k ζ f ⟨pricingInitial seed (f ∅), ∅, ∅⟩
    ((List.finRange n).map π)
  simp only [List.length_map, List.length_finRange] at h
  simp only [pricingInitial, List.length_singleton] at h
  dsimp only [pricingInitial] at ⊢
  nlinarith [h]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedQueryPolicy -/
section
/-! A fixed polynomial-query policy implementing AP_zeta. The history guard
only controls malformed states: every valid n-arrival execution passes it. -/
namespace SubmodularSecretary.BeyondMain
open Finset

namespace QueryProgram

def pad {n b B : ℕ} {seen : Finset (Fin n)} {α : Type}
    (p : QueryProgram seen α b) (h : b ≤ B) : QueryProgram seen α B :=
  match p, B with
  | .done a, _ => .done a
  | .ask S next, 0 => False.elim (by omega)
  | .ask S next, B+1 => .ask S (fun v => (next v).pad (by omega))

theorem eval_pad {n b B : ℕ} {seen : Finset (Fin n)} {α : Type}
    (p : QueryProgram seen α b) (h : b ≤ B)
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    (p.pad h).eval oracle = p.eval oracle := by
  induction p generalizing B with
  | done => cases B <;> rfl
  | ask S next ih =>
    cases B with
    | zero => omega
    | succ B => exact ih (oracle S) (by omega)

end QueryProgram

noncomputable def switchedQueryPolicy (n k : ℕ) (ζ : ℝ) : QueryPolicy (PricingSeed n) n where
  State := PricingMemory n
  initialBound := 1
  stepBound := n + 3
  initial seed := .ask ⟨∅, Subset.refl _⟩ (fun v => .done (pricingInitial seed v))
  step q seen accepted e :=
    if h : q.history.length ≤ n+1 then
      ((switchedExactStepProgram k ζ (q.clocks.headD 0) (q.coins e)
        q.current q.history q.resets seen accepted e).map
        (fun out => (⟨q.clocks.tail, q.coins, out.1.1, out.1.2.1, out.1.2.2⟩, out.2))).pad
        (by rw [exactStepRequests_length]; omega)
    else .done (q, false)

/-- The guard is only a totalization of the policy on arbitrary internal states. -/
theorem switchedQueryPolicy_step {n k : ℕ} (ζ : ℝ) (q : PricingMemory n)
    (o : Observation n) (hq : q.history.length ≤ n+1) :
    (switchedQueryPolicy n k ζ).toPolicy.step q o = switchedStep n k ζ q o := by
  simp only [QueryPolicy.toPolicy, switchedQueryPolicy, dif_pos hq,
    QueryProgram.eval_pad, QueryProgram.eval_map, switchedExactStepProgram_eval, switchedStep]

def switchedStateCopy {n k : ℕ} (ζ : ℝ)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) :
    ExecutionState (switchedQueryPolicy n k ζ).toPolicy :=
  ⟨s.memory, s.seen, s.accepted⟩

theorem switchedStateCopy_advance {n k : ℕ} (ζ : ℝ) (f : Objective n)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) (e : Fin n)
    (hq : s.memory.history.length ≤ n+1) :
    advance (switchedQueryPolicy n k ζ).toPolicy k f (switchedStateCopy ζ s) e =
      switchedStateCopy ζ (advance (twoComparatorPolicy n k ζ) k f s e) := by
  let finish : PricingMemory n × Bool → ExecutionState (switchedQueryPolicy n k ζ).toPolicy :=
    fun out => ⟨out.1, insert e s.seen,
      if out.2 = true ∧ s.accepted.card < k then insert e s.accepted else s.accepted⟩
  exact congrArg finish (switchedQueryPolicy_step ζ s.memory
    ⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ hq)

/-- Refinement on any prefix short enough for the n-arrival instance. -/
theorem switchedQueryPolicy_run {n k : ℕ} (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (l : List (Fin n)) (hl : l.length ≤ n) :
    runList (switchedQueryPolicy n k ζ).toPolicy k f seed l =
      switchedStateCopy ζ (runList (twoComparatorPolicy n k ζ) k f seed l) := by
  have aux : ∀ (l : List (Fin n)) (s : ExecutionState (twoComparatorPolicy n k ζ)),
      s.memory.history.length + l.length ≤ n+1 →
      l.foldl (advance (switchedQueryPolicy n k ζ).toPolicy k f) (switchedStateCopy ζ s) =
        switchedStateCopy ζ (l.foldl (advance (twoComparatorPolicy n k ζ) k f) s) := by
    intro l
    induction l with
    | nil => intro s hs; rfl
    | cons e l ih =>
      intro s hs
      have hq : s.memory.history.length ≤ n+1 := by
        simp only [List.length_cons] at hs
        omega
      simp only [List.foldl_cons]
      rw [switchedStateCopy_advance ζ f s e hq]
      apply ih
      have hh := switchedAdvance_history_length k ζ f s e
      simp only [List.length_cons] at hs
      omega
  apply aux l ⟨pricingInitial seed (f ∅), ∅, ∅⟩
  simp only [pricingInitial, List.length_singleton]
  omega

/-- Exact equality of outputs for every seed and permutation, including zero
budget and arbitrary objectives, with no probability or submodularity premise. -/
theorem switchedQueryPolicy_output {n k : ℕ} (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    output (switchedQueryPolicy n k ζ).toPolicy k f seed π =
      output (twoComparatorPolicy n k ζ) k f seed π := by
  have h := switchedQueryPolicy_run (k := k) ζ f seed ((List.finRange n).map π) (by simp)
  exact congrArg ExecutionState.accepted h

theorem switchedQueryPolicy_bound (n k : ℕ) (ζ : ℝ) :
    (switchedQueryPolicy n k ζ).queryBound = 1+n*(n+3) := rfl

/-- Admissibility transfers with no change of seed law. -/
theorem switchedQueryPolicy_admissible_iff {n k : ℕ} (ζ : ℝ)
    (law : MeasureTheory.Measure (PricingSeed n)) :
    Admissible law (switchedQueryPolicy n k ζ).toPolicy k ↔
      Admissible law (twoComparatorPolicy n k ζ) k := by
  simp only [Admissible, switchedQueryPolicy_output]

/-- Exact expected-value preservation for every objective and private law. -/
theorem switchedQueryPolicy_expectedValue {n k : ℕ} (ζ : ℝ)
    (law : MeasureTheory.Measure (PricingSeed n)) (f : Objective n) :
    expectedValue law (switchedQueryPolicy n k ζ).toPolicy k f =
      expectedValue law (twoComparatorPolicy n k ζ) k f := by
  simp only [expectedValue, switchedQueryPolicy_output]

/-- The uniform step allowance used by the workstream's statement layer. -/
theorem switchedQueryPolicy_stepBound (n k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) :
    (switchedQueryPolicy n k ζ).stepBound ≤ n*k+k+10 := by
  change n+3 ≤ n*k+k+10
  nlinarith [Nat.mul_le_mul_left n hk]

/-- A no-query rejection policy for zero budget, with the same seed space. -/
def zeroQueryPolicy (n : ℕ) : QueryPolicy (PricingSeed n) n where
  State := Unit
  initialBound := 0
  stepBound := 0
  initial _ := .done ()
  step _ _ _ _ := .done ((), false)

/-- The zero-budget specialization makes the per-step allowance valid for all
natural k. For positive budgets this is the exact AP_zeta implementation. -/
noncomputable def polynomialSwitchedPolicy (n k : ℕ) (ζ : ℝ) :
    QueryPolicy (PricingSeed n) n :=
  if k = 0 then zeroQueryPolicy n else switchedQueryPolicy n k ζ

theorem polynomialSwitchedPolicy_bounds (n k : ℕ) (ζ : ℝ) :
    (polynomialSwitchedPolicy n k ζ).initialBound ≤ 1 ∧
    (polynomialSwitchedPolicy n k ζ).stepBound ≤ n*k+k+10 := by
  by_cases hk : k = 0
  · simp [polynomialSwitchedPolicy, hk, zeroQueryPolicy]
  · rw [polynomialSwitchedPolicy, if_neg hk]
    exact ⟨by simp [switchedQueryPolicy], switchedQueryPolicy_stepBound n k ζ (by omega)⟩

theorem polynomialSwitchedPolicy_output {n k : ℕ} (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    output (polynomialSwitchedPolicy n k ζ).toPolicy k f seed π =
      output (twoComparatorPolicy n k ζ) k f seed π := by
  by_cases hk : k = 0
  · subst k
    have h₁ := output_cap (polynomialSwitchedPolicy n 0 ζ).toPolicy 0 f seed π
    have h₂ := output_cap (twoComparatorPolicy n 0 ζ) 0 f seed π
    have e₁ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h₁)
    have e₂ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h₂)
    rw [e₁, e₂]
  · simpa only [polynomialSwitchedPolicy, if_neg hk] using
      switchedQueryPolicy_output ζ f seed π

theorem polynomialSwitchedPolicy_admissible_iff {n k : ℕ} (ζ : ℝ)
    (law : MeasureTheory.Measure (PricingSeed n)) :
    Admissible law (polynomialSwitchedPolicy n k ζ).toPolicy k ↔
      Admissible law (twoComparatorPolicy n k ζ) k := by
  simp only [Admissible, polynomialSwitchedPolicy_output]

theorem polynomialSwitchedPolicy_expectedValue {n k : ℕ} (ζ : ℝ)
    (law : MeasureTheory.Measure (PricingSeed n)) (f : Objective n) :
    expectedValue law (polynomialSwitchedPolicy n k ζ).toPolicy k f =
      expectedValue law (twoComparatorPolicy n k ζ) k f := by
  simp only [expectedValue, polynomialSwitchedPolicy_output]

/-- Explicit sure polynomial query count for the exact, observed-only AP_zeta
implementation. The bound includes initialization and holds at k=0 as well. -/
theorem polynomialSwitchedPolicy_queryCount (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    (polynomialSwitchedPolicy n k ζ).queryCount k f seed π ≤
      1+n*(n*k+k+10) := by
  have hb := polynomialSwitchedPolicy_bounds n k ζ
  exact (QueryPolicy.queryCount_le _ _ _ _ _).trans
    (Nat.add_le_add hb.1 (Nat.mul_le_mul_left n hb.2))

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Constants -/
section
/-! Kernel-checked rational enclosures for the constants in the proof of
`thm:beyond`. The rounded Decimal computation in the supplied Python script is
replaced by an exponential Taylor lower bound and rational square bounds. -/
namespace SubmodularSecretary.BeyondMain.Constants

noncomputable section

def eta : ℝ := 0.019
def rho : ℝ := 8.75
def t1 : ℝ := 0.04
def t2 : ℝ := 0.684
def sigma : ℝ := 1.002
def zeta : ℝ := 0.0031
def xi : ℝ := 0.0002367169
def c : ℝ := 1 - Real.sqrt (1 - t2 ^ 2)
def g : ℝ := t2 - c
def K : ℝ := max 1 ((1 - eta)^2 / (rho * eta))
def C : ℝ := g * (1 + K) + max 1 (rho * (c - t1))
def h : ℝ := ((2 - 2*zeta) * Real.exp zeta - 1) / Real.exp 1
def u : ℝ := (Real.exp zeta - 1) / Real.exp 1

/-- Square-root enclosure; both comparisons reduce to integer arithmetic. -/
theorem sqrt_bounds :
    0.729482008002 ≤ Real.sqrt (1 - t2^2) ∧
    Real.sqrt (1 - t2^2) ≤ 0.729482008003 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    norm_num [t2]
  · apply Real.sqrt_le_iff.mpr
    norm_num [t2]

theorem c_bounds : 0.270517991997 ≤ c ∧ c ≤ 0.270517991998 := by
  dsimp [c]
  constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]

theorem g_bounds : 0.413482008002 ≤ g ∧ g ≤ 0.413482008003 := by
  dsimp [g, t2]
  constructor <;> linarith [c_bounds.1, c_bounds.2]

/-- A six-term Taylor lower bound is enough for the unusually small positive
slope of the final mixture. No floating-point evaluation is used. -/
theorem exp_zeta_lower : 1.003104809969016 ≤ Real.exp zeta := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num [zeta] : 0 ≤ zeta) 6
  norm_num [zeta, Finset.sum_range_succ] at he ⊢
  linarith

theorem u_lower : 0.0011421957562 ≤ u := by
  unfold u
  apply (le_div_iff₀ (Real.exp_pos 1)).mpr
  have he := Real.exp_one_lt_d9
  have hz := exp_zeta_lower
  nlinarith

theorem h_lower : 0.36787589851 ≤ h := by
  unfold h
  apply (le_div_iff₀ (Real.exp_pos 1)).mpr
  have he := Real.exp_one_lt_d9
  have hz := exp_zeta_lower
  norm_num [zeta] at *
  nlinarith

theorem exp_neg_one_upper : Real.exp (-1) ≤ 0.3678794412 := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

theorem C_upper : C ≤ 4.8240119341 := by
  have hg := g_bounds.2
  have hc := c_bounds.2
  have hmax : max 1 (rho * (c - t1)) ≤ 2.017032429983 := by
    apply max_le
    · norm_num
    · norm_num [rho, t1]
      linarith
  have hm : 1 ≤ rho * (c - t1) := by
    norm_num [rho, t1]
    linarith [c_bounds.1]
  unfold C
  rw [max_eq_right hm]
  norm_num [K, eta, rho] at *
  linarith

/-- Every parameter constraint stated before `PrunedGreedy` and the required
switch-time and mixing-probability constraints hold for the paper's values. -/
theorem parameters_valid :
    0 < eta ∧ eta < 1/2 ∧ 1-eta < rho ∧ 0 < t2 ∧ t2 < 1 ∧
    0 < t1 ∧ t1 < c ∧ 1 < sigma ∧ rho*t1 + sigma*(t2-t1) < 1 ∧
    0 ≤ zeta ∧ zeta < 1/2 ∧ 0 ≤ xi ∧ xi ≤ 1 := by
  have hc := c_bounds.1
  norm_num [eta, rho, t1, t2, sigma, zeta, xi] at *
  linarith

/-- The coefficient of the instance excess in the final mixture is strictly
positive (approximately 2.2874e-10 in the Python guide computation). -/
theorem mixture_slope_pos : 0 < (1-xi)*u - xi*C := by
  have hu := u_lower
  have hC := C_upper
  norm_num [xi] at *
  linarith

/-- The mixture intercept is strictly greater than 1/e + 3.5e-6. -/
theorem mixture_intercept_gt :
    Real.exp (-1) + 0.0000035 < (1-xi)*h + xi*g*(1-2*eta) := by
  have hh := h_lower
  have hg := g_bounds.1
  have he := exp_neg_one_upper
  norm_num [xi, eta] at *
  linarith

/-- Rigorous numeric check in the proof of `thm:beyond`, with the exact decimal
parameters of the paper and no extra computational axiom. -/
theorem mixture_constants :
    0 ≤ (1-xi)*u - xi*C ∧
    Real.exp (-1) + 0.0000035 ≤ (1-xi)*h + xi*g*(1-2*eta) :=
  ⟨mixture_slope_pos.le, mixture_intercept_gt.le⟩

/-- The dependence on nonnegative instance excess cancels in the paper's
mixture, retaining the stated uniform improvement. -/
theorem mixture_gain (d : ℝ) (hd : 0 ≤ d) :
    Real.exp (-1) + 0.0000035 ≤
      (1-xi)*(h+u*d) + xi*(g*(1-2*eta)-C*d) := by
  have hs := mul_nonneg mixture_constants.1 hd
  have hi := mixture_constants.2
  nlinarith

/-- Scalar assembly of the final mixture in `thm:beyond`. This is conditional
on the two branch value inequalities; it does not assert their algorithmic
proofs or identify a policy's expectation with the mixture. -/
theorem mixture_value_bound (W d eA eB vA vB : ℝ) (hW : 0 ≤ W) (hd : 0 ≤ d)
    (hvA : (h+u*d-eA)*W ≤ vA)
    (hvB : (g*(1-2*eta)-C*d-eB)*W ≤ vB) :
    (Real.exp (-1)+0.0000035-((1-xi)*eA+xi*eB))*W ≤
      (1-xi)*vA+xi*vB := by
  calc
    _ ≤ ((1-xi)*(h+u*d)+xi*(g*(1-2*eta)-C*d)-
        ((1-xi)*eA+xi*eB))*W :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right (mixture_gain d hd) _) hW
    _ = (1-xi)*((h+u*d-eA)*W)+xi*((g*(1-2*eta)-C*d-eB)*W) := by ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left hvA (by norm_num [xi]))
      (mul_le_mul_of_nonneg_left hvB (by norm_num [xi]))

end
end SubmodularSecretary.BeyondMain.Constants
end

/-! ## BeyondMain.PrunedPolicy -/
section
/-! A concrete finite-query implementation of the paper's PrunedGreedy branch,
with its fixed certified parameters. Performance and admissibility are separate
proof obligations; this file only constructs the online query program. -/
namespace SubmodularSecretary.BeyondMain
open Finset

namespace QueryProgram

def bind {n b c : ℕ} {seen : Finset (Fin n)} {α β : Type}
    (p : QueryProgram seen α b) (f : α → QueryProgram seen β c) :
    QueryProgram seen β (b+c) :=
  match p with
  | .done a => (f a).pad (by omega)
  | .ask S next => (QueryProgram.ask S (fun v => (next v).bind f)).pad (by omega)

theorem eval_bind {n b c : ℕ} {seen : Finset (Fin n)} {α β : Type}
    (p : QueryProgram seen α b) (f : α → QueryProgram seen β c)
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    (p.bind f).eval oracle = (f (p.eval oracle)).eval oracle := by
  induction p with
  | done => simp [bind, eval_pad, eval]
  | ask S next ih => simp [bind, eval_pad, eval, ih]

end QueryProgram

abbrev PrunedKey (n : ℕ) := ℝ × Fin n

/-- Strict lexicographic key order, with a fixed label order for ties. -/
def keyLess {n : ℕ} (a b : PrunedKey n) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

noncomputable def validationFraction (k : ℕ) : ℝ := (k : ℝ) ^ (-(1/4 : ℝ))
noncomputable def validationEnd (k : ℕ) : ℝ :=
  Constants.eta + validationFraction k * (1-Constants.eta)
noncomputable def validationRank (k : ℕ) : ℕ :=
  ⌊validationFraction k * Constants.rho * k⌋₊
noncomputable def prunedLambda (k : ℕ) : ℝ := Real.log (k+1) / ⌈Real.sqrt k⌉₊
noncomputable def prunedPrice (k : ℕ) (M Q : ℝ) : ℝ :=
  M / k * (Real.exp (prunedLambda k * Q)-1)

structure PrunedMemory (n : ℕ) where
  clocks : List ℝ
  emptyValue : ℝ
  sample : Finset (Fin n)
  scale : ℝ
  trained : Bool
  base : Finset (Fin n)
  baseValue : ℝ
  validation : List (PrunedKey n)
  acceptedValue : ℝ
  queue : ℝ
  lastTime : ℝ

noncomputable def prunedInitial {n : ℕ} (seed : PricingSeed n) (v : ℝ) : PrunedMemory n :=
  ⟨((List.finRange n).map seed.1).mergeSort (· ≤ ·), v, ∅, 0, false, ∅, v, [], v,
    0, Constants.t1⟩

/-- The m-th largest positive validation key, or no threshold if fewer than
m keys were observed. The zero rank is totalized by no threshold; k=0 is stopped
before any step, so that totalization cannot affect a valid execution. -/
noncomputable def validationThreshold {n : ℕ} (k : ℕ) (keys : List (PrunedKey n)) :
    Option (PrunedKey n) := by
  classical
  exact if validationRank k = 0 ∨ keys.length < validationRank k then none
    else (keys.mergeSort (fun a b => !decide (keyLess a b)))[validationRank k-1]?

/-- Requests for one greedy round. Unavailable labels are clipped out and their
answers ignored. Thus the fixed bound n requires no future-element queries. -/
def trainingRequests {n : ℕ} (seen B : Finset (Fin n)) :
    List {S : Finset (Fin n) // S ⊆ seen} :=
  (List.finRange n).map (fun i => ⟨insert i B ∩ seen, inter_subset_right⟩)

noncomputable def bestTraining {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) : Option (Fin n) := by
  classical
  exact (List.finRange n).foldl (fun best i =>
    if i ∈ S ∧ i ∉ B ∧ v < answer i then
      match best with
      | none => some i
      | some j => if keyLess (answer j,j) (answer i,i) then some i else best
    else best) none

noncomputable def trainingRound {n : ℕ} (seen S B : Finset (Fin n)) (v : ℝ) :
    QueryProgram seen (Option (Finset (Fin n) × ℝ)) n :=
  ((QueryProgram.tabulate seen (trainingRequests seen B)).map (fun table =>
    let answer := fun i => table ⟨insert i B ∩ seen, inter_subset_right⟩
    (bestTraining S B v answer).map (fun i => (insert i B, answer i)))).pad
    (by simp [trainingRequests])

/-- Training rejects sampled items; its computed base is auxiliary state only.
Every selected element comes from the stored sample, with a strict positive
marginal and deterministic largest-key tie breaking. -/
noncomputable def trainingProgram {n : ℕ} (seen S B : Finset (Fin n)) (v : ℝ) :
    (fuel : ℕ) → QueryProgram seen (Finset (Fin n) × ℝ) (n*fuel)
  | 0 => .done (B,v)
  | fuel+1 => ((trainingRound seen S B v).bind (fun result =>
      match result with
      | none => .done (B,v)
      | some pair => trainingProgram seen S pair.1 pair.2 fuel)).pad (by nlinarith)

/-- Validation and live processing after the auxiliary greedy base is fixed.
The queue is advanced by exact reflected linear service between arrivals. -/
noncomputable def prunedObserveProgram {n : ℕ} (k : ℕ) (rawTime : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    QueryProgram seen (PrunedMemory n × Bool) 4 := by
  classical
  exact .ask ⟨{e} ∩ seen, inter_subset_right⟩ (fun singleton =>
    .ask ⟨insert e q.base ∩ seen, inter_subset_right⟩ (fun baseNext =>
      .ask ⟨insert e accepted ∩ seen, inter_subset_right⟩ (fun nextValue =>
        let score := baseNext - q.baseValue
        let key := (score,e)
        if rawTime < validationEnd k then
          .done ({q with validation := if 0 < score then key :: q.validation else q.validation}, false)
        else
          let x := (rawTime-validationEnd k)/(1-validationEnd k)
          let pool := 0 < score ∧ match validationThreshold k q.validation with
            | none => True
            | some threshold => keyLess threshold key
          let queue := if x ≤ Constants.t1 then 0 else
            max 0 (q.queue - Constants.sigma * k * (x-max Constants.t1 q.lastTime))
          let gain := nextValue-q.acceptedValue
          let normal := singleton ≤ q.scale
          let accept := decide (pool ∧ x ≤ Constants.t2 ∧
            if x ≤ Constants.t1 ∨ ¬normal then 0 < gain else prunedPrice k q.scale queue < gain)
          let queue := if accept = true ∧ Constants.t1 < x ∧ normal then queue+1 else queue
          .done ({q with queue := queue, lastTime := x, acceptedValue := if accept then nextValue else q.acceptedValue}, accept))))

noncomputable def prunedStepProgram {n : ℕ} (k : ℕ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    QueryProgram seen (PrunedMemory n × Bool) (n*k+4) := by
  classical
  let rawTime := q.clocks.headD 0
  let next := {q with clocks := q.clocks.tail}
  exact if k ≤ accepted.card then .done (next,false)
    else if rawTime < Constants.eta then
      (QueryProgram.ask ⟨{e} ∩ seen, inter_subset_right⟩ (fun singleton =>
        (.done ({next with sample := insert e q.sample, scale := max q.scale singleton},false) :
          QueryProgram seen (PrunedMemory n × Bool) 0))).pad (by omega)
    else
      (if q.trained then (.done (q.base,q.baseValue) : QueryProgram seen _ (n*k))
        else trainingProgram seen q.sample ∅ q.emptyValue k).bind (fun pair =>
          prunedObserveProgram k rawTime
            {next with trained := true, base := pair.1, baseValue := pair.2} seen accepted e)

/-- The paper's concrete PrunedGreedy branch at its certified parameters,
implemented as a finite observed-oracle query policy. This is a definition,
not its expected-value guarantee or an admissibility theorem. -/
noncomputable def prunedQueryPolicy (n k : ℕ) : QueryPolicy (PricingSeed n) n where
  State := PrunedMemory n
  initialBound := 1
  stepBound := n*k+4
  initial seed := .ask ⟨∅, Subset.refl _⟩ (fun v => .done (prunedInitial seed v))
  step := prunedStepProgram k

theorem prunedQueryPolicy_bounds (n k : ℕ) :
    (prunedQueryPolicy n k).initialBound ≤ 1 ∧
    (prunedQueryPolicy n k).stepBound ≤ n*k+k+10 := by
  change 1 ≤ 1 ∧ n*k+4 ≤ n*k+k+10
  omega

theorem prunedQueryPolicy_queryCount (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    (prunedQueryPolicy n k).queryCount k f seed π ≤ 1+n*(n*k+k+10) := by
  have hb := prunedQueryPolicy_bounds n k
  exact (QueryPolicy.queryCount_le _ _ _ _ _).trans
    (Nat.add_le_add hb.1 (Nat.mul_le_mul_left n hb.2))

theorem prunedQueryPolicy_cap (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    (output (prunedQueryPolicy n k).toPolicy k f seed π).card ≤ k :=
  QueryPolicy.output_cap _ _ _ _ _

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedRegularity -/
section
/-! Measurability of the actual PrunedGreedy computation.  Its finite oracle
values, training base, and validation keys are constant on a finite measurable
partition. Only the reflected queue and the last timestamp vary continuously
on each piece. This avoids imposing any measurability assumption on the oracle. -/
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
attribute [local instance] Classical.propDecidable

/-- A finite measurable partition of states, with measurable queue and last
time on each piece. Clocks are handled separately by the chronological fold. -/
inductive PrunedRegular {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} :
    (Ω → ExecutionState (prunedQueryPolicy n k).toPolicy) → Prop
  | basic (q : PrunedMemory n) (seen accepted : Finset (Fin n))
      (clocks : Ω → List ℝ) (queue lastTime : Ω → ℝ)
      (hqueue : Measurable queue) (hlast : Measurable lastTime) :
      PrunedRegular (fun ω => ⟨{q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω}, seen, accepted⟩)
  | ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
      {s t : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy}
      (hs : PrunedRegular s) (ht : PrunedRegular t) :
      PrunedRegular (fun ω => if p ω then s ω else t ω)

theorem PrunedRegular.accepted {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy}
    (hs : PrunedRegular s) : Measurable (fun ω => (s ω).accepted) := by
  induction hs with
  | basic => exact measurable_const
  | ite hp hs ht ihs iht =>
    simpa only [apply_ite] using Measurable.ite hp ihs iht

/-- One step with an explicitly supplied next clock and remaining clock list.
This is exactly `advance` after replacing its clock-list field. -/
noncomputable def prunedAdvanceAt {n : ℕ} (k : ℕ) (f : Objective n)
    (raw : ℝ) (rest : List ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  advance (prunedQueryPolicy n k).toPolicy k f
    {s with memory := {s.memory with clocks := raw :: rest}} e

theorem prunedObserveProgram_eval {n : ℕ} (k : ℕ) (rawTime : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (f : Objective n) :
    (prunedObserveProgram k rawTime q seen accepted e).eval (fun S => f S.val) =
      let singleton := f ({e} ∩ seen)
      let baseNext := f (insert e q.base ∩ seen)
      let nextValue := f (insert e accepted ∩ seen)
      let score := baseNext - q.baseValue
      let key := (score,e)
      if rawTime < validationEnd k then
        ({q with validation := if 0 < score then key :: q.validation else q.validation}, false)
      else
        let x := (rawTime-validationEnd k)/(1-validationEnd k)
        let pool := 0 < score ∧ match validationThreshold k q.validation with
          | none => True
          | some threshold => keyLess threshold key
        let queue := if x ≤ Constants.t1 then 0 else
          max 0 (q.queue - Constants.sigma * k * (x-max Constants.t1 q.lastTime))
        let gain := nextValue-q.acceptedValue
        let normal := singleton ≤ q.scale
        let accept := decide (pool ∧ x ≤ Constants.t2 ∧
          if x ≤ Constants.t1 ∨ ¬normal then 0 < gain else prunedPrice k q.scale queue < gain)
        let queue := if accept = true ∧ Constants.t1 < x ∧ normal then queue+1 else queue
        ({q with queue := queue, lastTime := x, acceptedValue := if accept then nextValue else q.acceptedValue}, accept) := by
  classical
  simp only [prunedObserveProgram, QueryProgram.eval]
  split <;> rfl

/-- The observation subprogram together with the runner's hard-cap update. -/
noncomputable def prunedObserveState {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  let out := (prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)
  ⟨out.1, seen, if out.2 = true ∧ accepted.card < k then insert e accepted else accepted⟩

theorem prunedObserveState_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (q : PrunedMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n)
    (clocks : Ω → List ℝ) (queue lastTime raw : Ω → ℝ)
    (hqueue : Measurable queue) (hlast : Measurable lastTime) (hraw : Measurable raw) :
    PrunedRegular (fun ω => prunedObserveState k f (raw ω)
      {q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω} seen accepted e) := by
  classical
  let score := f (insert e q.base ∩ seen) - q.baseValue
  let nextValue := f (insert e accepted ∩ seen)
  let gain := nextValue - q.acceptedValue
  let normal := f ({e} ∩ seen) ≤ q.scale
  let pool := 0 < score ∧ match validationThreshold k q.validation with
    | none => True
    | some threshold => keyLess threshold (score,e)
  let x : Ω → ℝ := fun ω => (raw ω-validationEnd k)/(1-validationEnd k)
  have hx : Measurable x := (hraw.sub measurable_const).div_const _
  let drained : Ω → ℝ := fun ω => if x ω ≤ Constants.t1 then 0 else
    max 0 (queue ω - Constants.sigma * k * (x ω-max Constants.t1 (lastTime ω)))
  have hdrained : Measurable drained := by
    apply Measurable.ite (measurableSet_le hx measurable_const) measurable_const
    exact measurable_const.max (hqueue.sub (measurable_const.mul
      (hx.sub (measurable_const.max hlast))))
  let price : Ω → ℝ := fun ω => prunedPrice k q.scale (drained ω)
  have hprice : Measurable price := by
    unfold price prunedPrice
    fun_prop
  let good : Ω → Prop := fun ω =>
    if x ω ≤ Constants.t1 ∨ ¬normal then 0 < gain else price ω < gain
  have hgood : MeasurableSet {ω | good ω} := by
    convert ((measurableSet_le hx (measurable_const (a := Constants.t1))).union
      (MeasurableSet.const (¬normal))).ite (MeasurableSet.const (0 < gain))
      (measurableSet_lt hprice (measurable_const (a := gain))) using 1
    ext ω
    simp only [good, Set.mem_setOf_eq, Set.ite, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    split_ifs <;> tauto
  let p : Ω → Prop := fun ω => pool ∧ x ω ≤ Constants.t2 ∧ good ω
  have hp : MeasurableSet {ω | p ω} :=
    (MeasurableSet.const pool).inter ((measurableSet_le hx measurable_const).inter hgood)
  let finalQueue : Ω → ℝ := fun ω =>
    if p ω ∧ Constants.t1 < x ω ∧ normal then drained ω+1 else drained ω
  have hfinalQueue : Measurable finalQueue :=
    Measurable.ite (hp.inter ((measurableSet_lt measurable_const hx).inter
      (MeasurableSet.const normal))) (hdrained.add measurable_const) hdrained
  have hlive : PrunedRegular (fun ω => if p ω then
      (⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω, acceptedValue := nextValue}, seen,
        if accepted.card < k then insert e accepted else accepted⟩ :
          ExecutionState (prunedQueryPolicy n k).toPolicy)
      else ⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω},
        seen, accepted⟩) :=
    .ite hp (.basic {q with acceptedValue := nextValue} seen _ clocks finalQueue x hfinalQueue hx)
      (.basic q seen accepted clocks finalQueue x hfinalQueue hx)
  have hsamp : PrunedRegular (fun ω =>
      (⟨{q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω, validation := if 0 < score then (score,e) :: q.validation else q.validation},
        seen, accepted⟩ : ExecutionState (prunedQueryPolicy n k).toPolicy)) :=
    .basic {q with validation := if 0 < score then (score,e)::q.validation else q.validation}
      seen accepted clocks queue lastTime hqueue hlast
  have h := PrunedRegular.ite (measurableSet_lt hraw (measurable_const (a := validationEnd k)))
    hsamp hlive
  convert h using 1
  funext ω
  simp only [prunedObserveState, prunedObserveProgram_eval]
  by_cases hv : raw ω < validationEnd k
  · simp only [hv, ↓reduceIte, Bool.false_eq_true, false_and]
    rfl
  · simp only [hv, ↓reduceIte, decide_eq_true_eq]
    change (⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω, acceptedValue := if p ω then nextValue else q.acceptedValue},
      seen, if p ω ∧ accepted.card < k then insert e accepted else accepted⟩ :
        ExecutionState (prunedQueryPolicy n k).toPolicy) = _
    by_cases hpp : p ω <;> simp only [hpp, ↓reduceIte, true_and, false_and]

theorem prunedAdvanceAt_regular_basic {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (q : PrunedMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n)
    (clocks rest : Ω → List ℝ) (queue lastTime raw : Ω → ℝ)
    (hqueue : Measurable queue) (hlast : Measurable lastTime) (hraw : Measurable raw) :
    PrunedRegular (fun ω => prunedAdvanceAt k f (raw ω) (rest ω)
      ⟨{q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω}, seen, accepted⟩ e) := by
  classical
  by_cases hcap : k ≤ accepted.card
  · convert PrunedRegular.basic q (insert e seen) accepted rest queue lastTime hqueue hlast using 1
    funext ω
    simp [prunedAdvanceAt, advance, QueryPolicy.toPolicy, prunedQueryPolicy,
      prunedStepProgram, hcap, QueryProgram.eval]
  · let seen' := insert e seen
    let trained : Finset (Fin n) × ℝ := if q.trained then (q.base,q.baseValue) else
      (trainingProgram seen' q.sample ∅ q.emptyValue k).eval (fun S => f S.val)
    let trainedMemory : PrunedMemory n :=
      {q with trained := true, base := trained.1, baseValue := trained.2}
    have hobs := prunedObserveState_regular k f trainedMemory seen' accepted e rest
      queue lastTime raw hqueue hlast hraw
    let sampledMemory : PrunedMemory n := {q with sample := insert e q.sample, scale := max q.scale (f ({e} ∩ seen'))}
    have hsample : PrunedRegular (fun ω =>
        (⟨{sampledMemory with clocks := rest ω, queue := queue ω, lastTime := lastTime ω},
          seen', accepted⟩ : ExecutionState (prunedQueryPolicy n k).toPolicy)) :=
      .basic sampledMemory seen' accepted rest queue lastTime hqueue hlast
    have h := PrunedRegular.ite (measurableSet_lt hraw (measurable_const (a := Constants.eta)))
      hsample hobs
    convert h using 1
    funext ω
    simp only [prunedAdvanceAt, advance, QueryPolicy.toPolicy, prunedQueryPolicy,
      prunedStepProgram, List.headD_cons, List.tail_cons, hcap, ↓reduceIte]
    by_cases hr : raw ω < Constants.eta
    · simp [hr, QueryProgram.eval_pad, QueryProgram.eval, sampledMemory, seen']
    · simp only [hr, ↓reduceIte, QueryProgram.eval_bind]
      simp only [prunedObserveState, trainedMemory, trained, seen']
      cases q.trained <;> rfl

theorem prunedAdvanceAt_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (e : Fin n)
    (rest : Ω → List ℝ) (raw : Ω → ℝ) (hraw : Measurable raw)
    {s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy} (hs : PrunedRegular s) :
    PrunedRegular (fun ω => prunedAdvanceAt k f (raw ω) (rest ω) (s ω) e) := by
  classical
  induction hs with
  | basic q seen accepted clocks queue lastTime hqueue hlast =>
    exact prunedAdvanceAt_regular_basic k f q seen accepted e clocks rest queue lastTime raw
      hqueue hlast hraw
  | @ite p inst hp s t hs ht ihs iht =>
    convert PrunedRegular.ite hp ihs iht using 1
    funext ω
    by_cases h : p ω <;> simp only [h, ↓reduceIte]

theorem prunedStepProgram_eval_clocks {n : ℕ} (k : ℕ) (f : Objective n)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    ((prunedStepProgram k q seen accepted e).eval (fun S => f S.val)).1.clocks =
      q.clocks.tail := by
  classical
  by_cases hcap : k ≤ accepted.card
  · simp [prunedStepProgram, hcap, QueryProgram.eval]
  · by_cases hs : q.clocks.headD 0 < Constants.eta
    · simp only [prunedStepProgram, hcap, hs, ↓reduceIte,
        QueryProgram.eval_pad, QueryProgram.eval]
    · simp only [prunedStepProgram, hcap, hs, ↓reduceIte, QueryProgram.eval_bind,
        prunedObserveProgram_eval]
      split_ifs <;> rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPotential -/
section
namespace SubmodularSecretary.BeyondMain

/-- Queue potential Phi in `lem:pruned`. The scale factor is M/k. -/
noncomputable def queuePotential (scale lam z : ℝ) : ℝ :=
  scale * ((Real.exp (lam*z)-1)/lam-z)

noncomputable def queuePrice (scale lam z : ℝ) : ℝ :=
  scale * (Real.exp (lam*z)-1)

noncomputable def queueJumpError (lam : ℝ) : ℝ :=
  (Real.exp lam-1)/lam-1

theorem queuePotential_zero (scale lam : ℝ) : queuePotential scale lam 0 = 0 := by
  simp [queuePotential]

theorem queuePrice_zero (scale lam : ℝ) : queuePrice scale lam 0 = 0 := by
  simp [queuePrice]

theorem queuePotential_nonnegative (scale lam z : ℝ)
    (hs : 0 ≤ scale) (hlam : 0 < lam) : 0 ≤ queuePotential scale lam z := by
  unfold queuePotential
  apply mul_nonneg hs
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hlam).mpr
  linarith [Real.add_one_le_exp (lam*z)]

theorem queuePrice_nonnegative (scale lam z : ℝ)
    (hs : 0 ≤ scale) (hlam : 0 ≤ lam) (hz : 0 ≤ z) : 0 ≤ queuePrice scale lam z := by
  unfold queuePrice
  exact mul_nonneg hs (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hlam hz)))

theorem queuePotential_hasDerivAt (scale lam z : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (queuePotential scale lam) (queuePrice scale lam z) z := by
  have h := ((((hasDerivAt_id z).const_mul lam).exp.sub_const 1).div_const lam).sub (hasDerivAt_id z)
  convert h.const_mul scale using 1 <;> simp [queuePotential, queuePrice, hlam] <;> rfl

/-- Exact extra charge of a normal acceptance in `lem:pruned`. -/
theorem queuePotential_jump (scale lam z : ℝ) :
    queuePotential scale lam (z+1)-queuePotential scale lam z =
      queuePrice scale lam z + queueJumpError lam * (queuePrice scale lam z+scale) := by
  unfold queuePotential queuePrice queueJumpError
  simp only [mul_add, mul_one, Real.exp_add]
  ring

theorem queueJumpError_nonnegative (lam : ℝ) (hlam : 0 < lam) : 0 ≤ queueJumpError lam := by
  unfold queueJumpError
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hlam).mpr
  linarith [Real.add_one_le_exp lam]

/-- The Taylor jump loss is bounded explicitly once lambda≤1. -/
theorem queueJumpError_le (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    queueJumpError lam ≤ 3*lam := by
  have h := priceNu_upper lam hlam0 hlam1
  unfold queueJumpError
  linarith

theorem queuePrice_mono (scale lam : ℝ) (hs : 0 ≤ scale) (hlam : 0 ≤ lam) :
    Monotone (queuePrice scale lam) := by
  intro x y hxy
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hlam)) _) hs

/-- A normal element, whose marginal is at most M, cannot be accepted at or
above a queue level where the price is at least M. -/
theorem normal_acceptance_below_barrier (scale lam q b M gain : ℝ)
    (hs : 0 ≤ scale) (hlam : 0 ≤ lam) (hbar : M ≤ queuePrice scale lam b)
    (hgain : gain ≤ M) (haccept : queuePrice scale lam q < gain) : q < b := by
  by_contra h
  have hm := queuePrice_mono scale lam hs hlam (le_of_not_gt h)
  linarith

/-- Telescoped potential ledger, independently of any probabilistic argument.
The premise is the exact finite jump/drain identity; the only discarded term
is the nonnegative final queue potential. -/
theorem queue_revenue_ledger (scale lam q revenue normalCount drain : ℝ)
    (hs : 0 ≤ scale) (hlam : 0 < lam)
    (hledger : queuePotential scale lam q =
      revenue + queueJumpError lam * (revenue + normalCount*scale) - drain) :
    drain - queueJumpError lam * (revenue+normalCount*scale) ≤ revenue := by
  have h := queuePotential_nonnegative scale lam q hs hlam
  linarith

/-- The chosen logarithmic slope makes Phi'(b)=M exactly. -/
theorem queue_barrier_exact (M k b : ℝ) (hk : 0 < k) (hb : b ≠ 0) :
    queuePrice (M/k) (Real.log (k+1)/b) b = M := by
  unfold queuePrice
  rw [div_mul_cancel₀ _ hb, Real.exp_log (by linarith : 0 < k+1)]
  field_simp
  <;> ring

structure QueueEvent where
  elapsed : ℝ
  accepted : Bool

noncomputable def queueUpdate (rate q : ℝ) (e : QueueEvent) : ℝ :=
  max 0 (q-rate*e.elapsed) + if e.accepted then 1 else 0

noncomputable def queueRun (rate : ℝ) : ℝ → List QueueEvent → ℝ
  | q, [] => q
  | q, e::l => queueRun rate (queueUpdate rate q e) l

def queueCount : List QueueEvent → ℕ
  | [] => 0
  | e::l => (if e.accepted then 1 else 0) + queueCount l

noncomputable def queueDuration : List QueueEvent → ℝ
  | [] => 0
  | e::l => e.elapsed + queueDuration l

/-- Precise pathwise invariants supplied by elapsed nonnegative times and the
normal-acceptance price barrier. -/
def QueueSafe (rate b : ℝ) : ℝ → List QueueEvent → Prop
  | _, [] => True
  | q, e::l => 0 ≤ e.elapsed ∧
      (e.accepted = true → max 0 (q-rate*e.elapsed) < b) ∧
      QueueSafe rate b (queueUpdate rate q e) l

theorem queueRun_lower (rate q : ℝ) (l : List QueueEvent) :
    q + queueCount l - rate*queueDuration l ≤ queueRun rate q l := by
  induction l generalizing q with
  | nil => simp [queueCount, queueDuration, queueRun]
  | cons e l ih =>
    have h := ih (queueUpdate rate q e)
    have hm := le_max_right 0 (q-rate*e.elapsed)
    cases he : e.accepted <;>
      simp [queueRun, queueCount, queueDuration, queueUpdate, he] at h ⊢ <;> linarith

theorem queueRun_upper (rate b q : ℝ) (hr : 0 ≤ rate) (hb : 0 ≤ b)
    (hq : q ≤ b+1) (l : List QueueEvent) (hs : QueueSafe rate b q l) :
    queueRun rate q l ≤ b+1 := by
  induction l generalizing q with
  | nil => exact hq
  | cons e l ih =>
    obtain ⟨ht, ha, hs⟩ := hs
    apply ih (queueUpdate rate q e) ?_ hs
    have hd := mul_nonneg hr ht
    cases he : e.accepted
    · unfold queueUpdate
      simp only [he, Bool.false_eq_true, ↓reduceIte, add_zero]
      apply max_le <;> linarith
    · have hbar := ha he
      unfold queueUpdate
      simp only [he, ↓reduceIte]
      linarith

/-- The normal-acceptance count bound used in the hard-budget argument. -/
theorem queue_count_bound (rate b : ℝ) (hr : 0 ≤ rate) (hb : 0 ≤ b)
    (l : List QueueEvent) (hs : QueueSafe rate b 0 l) :
    (queueCount l : ℝ) ≤ rate*queueDuration l + b+1 := by
  have hl := queueRun_lower rate 0 l
  have hu := queueRun_upper rate b 0 hr hb (by linarith) l hs
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedExecution -/
section
/-! Execution invariants for the actual finite-query PrunedGreedy policy.
The results here evaluate its implemented observation subprogram and transport
its positive-gain rule through the actual hard-capped policy fold. -/
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

noncomputable def prunedLiveTime (k : ℕ) (raw : ℝ) : ℝ :=
  (raw-validationEnd k)/(1-validationEnd k)

/-- The paper's uncapped live transition, evaluated by the exact implemented
observation program. Initialization supplies the trained base and validation
keys. Its sole difference from the capped runner is the absent acceptance cap;
clock lists are not consumed because the timestamp is supplied explicitly. -/
noncomputable def prunedUncappedObserveAt {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  let seen := insert e s.seen
  let out := (prunedObserveProgram k raw s.memory seen s.accepted e).eval (fun S => f S.val)
  ⟨out.1, seen, if out.2 then insert e s.accepted else s.accepted⟩

noncomputable def prunedQueueBefore {n : ℕ} (k : ℕ) (q : PrunedMemory n) (x : ℝ) : ℝ :=
  if x ≤ Constants.t1 then 0 else
    max 0 (q.queue-Constants.sigma*k*(x-max Constants.t1 q.lastTime))

noncomputable def prunedLiveTest {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) : Prop :=
  let score := f (insert e q.base ∩ seen)-q.baseValue
  let pool := 0 < score ∧ match validationThreshold k q.validation with
    | none => True
    | some threshold => keyLess threshold (score,e)
  let x := prunedLiveTime k raw
  let normal := f ({e} ∩ seen) ≤ q.scale
  let gain := f (insert e accepted ∩ seen)-q.acceptedValue
  pool ∧ x ≤ Constants.t2 ∧
    if x ≤ Constants.t1 ∨ ¬normal then 0 < gain
    else prunedPrice k q.scale (prunedQueueBefore k q x) < gain

theorem prunedLambda_nonnegative (k : ℕ) : 0 ≤ prunedLambda k := by
  unfold prunedLambda
  apply div_nonneg
  · exact Real.log_nonneg (by have h := Nat.cast_nonneg (α := ℝ) k; linarith)
  · positivity

theorem prunedPrice_nonnegative (k : ℕ) (M Q : ℝ) (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    0 ≤ prunedPrice k M Q := by
  unfold prunedPrice
  exact mul_nonneg (div_nonneg hM (Nat.cast_nonneg _))
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg (prunedLambda_nonnegative k) hQ)))

theorem prunedQueueBefore_nonnegative {n : ℕ} (k : ℕ) (q : PrunedMemory n) (x : ℝ) :
    0 ≤ prunedQueueBefore k q x := by
  unfold prunedQueueBefore
  split
  · rfl
  · exact le_max_left _ _

theorem prunedObserveProgram_decision {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 =
      if raw < validationEnd k then false else decide (prunedLiveTest k f raw q seen accepted e) := by
  rw [prunedObserveProgram_eval]
  by_cases h : raw < validationEnd k <;> simp only [h, ↓reduceIte]
  exact Bool.decide_congr Iff.rfl

theorem prunedObserveProgram_scale {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).1.scale = q.scale := by
  rw [prunedObserveProgram_eval]
  split <;> rfl

theorem prunedObserveProgram_cached {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    let out := (prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)
    out.1.acceptedValue = if out.2 then f (insert e accepted ∩ seen) else q.acceptedValue := by
  dsimp only
  rw [prunedObserveProgram_eval]
  split <;> rfl

theorem prunedObserveProgram_queue_nonnegative {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) (hQ : 0 ≤ q.queue) :
    0 ≤ ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).1.queue := by
  rw [prunedObserveProgram_eval]
  split
  · exact hQ
  · change 0 ≤ if _ then prunedQueueBefore k q (prunedLiveTime k raw)+1
      else prunedQueueBefore k q (prunedLiveTime k raw)
    have h0 := prunedQueueBefore_nonnegative k q (prunedLiveTime k raw)
    positivity

/-- Any accepted observation has strictly positive actual queried marginal,
including normal priced arrivals. This holds for arbitrary objectives. -/
theorem prunedObserveProgram_accept_gain {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) (hM : 0 ≤ q.scale)
    (ha : ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 = true) :
    0 < f (insert e accepted ∩ seen)-q.acceptedValue := by
  rw [prunedObserveProgram_decision] at ha
  by_cases hval : raw < validationEnd k
  · simp only [hval, ↓reduceIte, Bool.false_eq_true] at ha
  · rw [if_neg hval] at ha
    have htest : prunedLiveTest k f raw q seen accepted e := of_decide_eq_true ha
    dsimp only [prunedLiveTest] at htest
    obtain ⟨_, _, hg⟩ := htest
    split_ifs at hg
    · exact hg
    · exact (prunedPrice_nonnegative k q.scale _ hM
        (prunedQueueBefore_nonnegative k q _)).trans_lt hg

/-- The implemented full step preserves its scalar invariants, and any true
decision occurs strictly below the hard cap and has positive queried gain. -/
theorem prunedStepProgram_properties {n : ℕ} (k : ℕ) (f : Objective n)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hM : 0 ≤ q.scale) (hQ : 0 ≤ q.queue) :
    let out := (prunedStepProgram k q seen accepted e).eval (fun S => f S.val)
    (out.1.acceptedValue = if out.2 then f (insert e accepted ∩ seen) else q.acceptedValue) ∧
      0 ≤ out.1.scale ∧ 0 ≤ out.1.queue ∧
      (out.2 = true → accepted.card < k ∧ 0 < f (insert e accepted ∩ seen)-q.acceptedValue) := by
  classical
  by_cases hcap : k ≤ accepted.card
  · simpa only [prunedStepProgram, hcap, ↓reduceIte, QueryProgram.eval,
      Bool.false_eq_true, false_implies, and_true, true_and] using And.intro hM hQ
  · by_cases hs : q.clocks.headD 0 < Constants.eta
    · simp only [prunedStepProgram, hcap, hs, ↓reduceIte, QueryProgram.eval_pad,
        QueryProgram.eval, Bool.false_eq_true, false_implies, and_true, true_and]
      exact ⟨hM.trans (le_max_left _ _), hQ⟩
    · let pair : Finset (Fin n) × ℝ :=
        ((if q.trained then (.done (q.base,q.baseValue) : QueryProgram seen _ (n*k))
          else trainingProgram seen q.sample ∅ q.emptyValue k).eval (fun S => f S.val))
      let q' : PrunedMemory n :=
        {q with clocks := q.clocks.tail, trained := true, base := pair.1, baseValue := pair.2}
      have heq : (prunedStepProgram k q seen accepted e).eval (fun S => f S.val) =
          (prunedObserveProgram k (q.clocks.headD 0) q' seen accepted e).eval (fun S => f S.val) := by
        simp only [prunedStepProgram, hcap, hs, ↓reduceIte, QueryProgram.eval_bind]
        rfl
      dsimp only
      rw [heq]
      refine ⟨prunedObserveProgram_cached k f _ q' seen accepted e, ?_,
        prunedObserveProgram_queue_nonnegative k f _ q' seen accepted e hQ, ?_⟩
      · rw [prunedObserveProgram_scale]
        exact hM
      · intro ha
        exact ⟨by omega, prunedObserveProgram_accept_gain k f _ q' seen accepted e hM ha⟩

/-- Invariants of the actual hard-capped policy state; no assumption on f is
required, because every acceptance improves its cached objective value. -/
structure PrunedStateInvariant {n k : ℕ} (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) : Prop where
  scale : 0 ≤ s.memory.scale
  queue : 0 ≤ s.memory.queue
  cached : s.memory.acceptedValue = f s.accepted
  observed : s.accepted ⊆ s.seen

theorem prunedAdvance_invariant {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) :
    PrunedStateInvariant f (advance (prunedQueryPolicy n k).toPolicy k f s e) ∧
      f s.accepted ≤ f (advance (prunedQueryPolicy n k).toPolicy k f s e).accepted := by
  classical
  let out := (prunedStepProgram k s.memory (insert e s.seen) s.accepted e).eval (fun S => f S.val)
  have hp := prunedStepProgram_properties k f s.memory (insert e s.seen) s.accepted e hs.scale hs.queue
  change (out.1.acceptedValue = if out.2 then f (insert e s.accepted ∩ insert e s.seen)
    else s.memory.acceptedValue) ∧ 0 ≤ out.1.scale ∧ 0 ≤ out.1.queue ∧
    (out.2 = true → s.accepted.card < k ∧
      0 < f (insert e s.accepted ∩ insert e s.seen)-s.memory.acceptedValue) at hp
  have hset : insert e s.accepted ∩ insert e s.seen = insert e s.accepted :=
    inter_eq_left.mpr (insert_subset_insert e hs.observed)
  have heq : advance (prunedQueryPolicy n k).toPolicy k f s e =
      ⟨out.1, insert e s.seen, if out.2 then insert e s.accepted else s.accepted⟩ := by
    change (⟨out.1, insert e s.seen, if out.2 = true ∧ s.accepted.card < k then
      insert e s.accepted else s.accepted⟩ : ExecutionState (prunedQueryPolicy n k).toPolicy) = _
    cases hb : out.2
    · simp only [hb, Bool.false_eq_true, false_and, ↓reduceIte]
    · have hc := (hp.2.2.2 hb).1
      simp only [hb, hc, and_self, ↓reduceIte]
  rw [heq]
  cases hb : out.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    exact ⟨⟨hp.2.1, hp.2.2.1, hp.1.trans hs.cached,
      hs.observed.trans (subset_insert _ _)⟩, le_rfl⟩
  · have hgain := (hp.2.2.2 hb).2
    rw [hset, hs.cached] at hgain
    simp only [hb, ↓reduceIte, hset] at hp ⊢
    exact ⟨⟨hp.2.1, hp.2.2.1, hp.1, insert_subset_insert e hs.observed⟩, by linarith⟩

theorem prunedFold_invariant {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) :
    PrunedStateInvariant f (l.foldl (advance (prunedQueryPolicy n k).toPolicy k f) s) ∧
      f s.accepted ≤ f (l.foldl (advance (prunedQueryPolicy n k).toPolicy k f) s).accepted := by
  induction l generalizing s with
  | nil => exact ⟨hs, le_rfl⟩
  | cons e l ih =>
    have hstep := prunedAdvance_invariant k f s e hs
    have htail := ih _ hstep.1
    exact ⟨htail.1, hstep.2.trans htail.2⟩

/-- Actual executions, with the training phase included, maintain the exact
cached value and a nonnegative queue and never decrease the objective. -/
theorem prunedRun_invariant (n k : ℕ) (f : Objective n) (seed : PricingSeed n)
    (l : List (Fin n)) :
    PrunedStateInvariant f (runList (prunedQueryPolicy n k).toPolicy k f seed l) ∧
      f ∅ ≤ f (runList (prunedQueryPolicy n k).toPolicy k f seed l).accepted := by
  apply prunedFold_invariant
  exact ⟨le_rfl, le_rfl, rfl, empty_subset _⟩

/-- The uncapped analysis executes the same observation program and inherits
its cache, observation, scale, queue, and positive-gain invariants. -/
theorem prunedUncappedObserve_invariant {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) :
    PrunedStateInvariant f (prunedUncappedObserveAt k f raw s e) ∧
      f s.accepted ≤ f (prunedUncappedObserveAt k f raw s e).accepted := by
  let out := (prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval (fun S => f S.val)
  have hc := prunedObserveProgram_cached k f raw s.memory (insert e s.seen) s.accepted e
  have hM : 0 ≤ out.1.scale := by
    calc
      0 ≤ s.memory.scale := hs.scale
      _ = out.1.scale := (prunedObserveProgram_scale k f raw s.memory
        (insert e s.seen) s.accepted e).symm
  have hQ : 0 ≤ out.1.queue :=
    prunedObserveProgram_queue_nonnegative k f raw s.memory (insert e s.seen) s.accepted e hs.queue
  have hset : insert e s.accepted ∩ insert e s.seen = insert e s.accepted :=
    inter_eq_left.mpr (insert_subset_insert e hs.observed)
  change out.1.acceptedValue = if out.2 then f (insert e s.accepted ∩ insert e s.seen)
    else s.memory.acceptedValue at hc
  change PrunedStateInvariant f ⟨out.1, insert e s.seen,
    if out.2 then insert e s.accepted else s.accepted⟩ ∧
      f s.accepted ≤ f (if out.2 then insert e s.accepted else s.accepted)
  cases hb : out.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    exact ⟨⟨hM, hQ, hc.trans hs.cached, hs.observed.trans (subset_insert _ _)⟩, le_rfl⟩
  · have hgain := prunedObserveProgram_accept_gain k f raw s.memory
      (insert e s.seen) s.accepted e hs.scale hb
    rw [hset, hs.cached] at hgain
    simp only [hb, ↓reduceIte, hset] at hc ⊢
    exact ⟨⟨hM, hQ, hc, insert_subset_insert e hs.observed⟩, by linarith⟩

/-- Once training is complete and the cap has not bound, the implemented full
policy step equals the uncapped observation step after consuming its clock. -/
theorem prunedAdvance_eq_uncappedObserveAt {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (ht : s.memory.trained = true) (hs : Constants.eta ≤ s.memory.clocks.headD 0)
    (hc : s.accepted.card < k) :
    advance (prunedQueryPolicy n k).toPolicy k f s e =
      prunedUncappedObserveAt k f (s.memory.clocks.headD 0)
        {s with memory := {s.memory with clocks := s.memory.clocks.tail}} e := by
  have hstep : (prunedStepProgram k s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val) =
      (prunedObserveProgram k (s.memory.clocks.headD 0)
        {s.memory with clocks := s.memory.clocks.tail} (insert e s.seen) s.accepted e).eval
          (fun S => f S.val) := by
    simp only [prunedStepProgram, not_le.mpr hc, not_lt.mpr hs, ht, ↓reduceIte,
      QueryProgram.eval_bind]
    rfl
  change (let out := (prunedStepProgram k s.memory (insert e s.seen) s.accepted e).eval (fun S => f S.val)
    (⟨out.1, insert e s.seen, if out.2 = true ∧ s.accepted.card < k then
      insert e s.accepted else s.accepted⟩ : ExecutionState (prunedQueryPolicy n k).toPolicy)) = _
  rw [hstep]
  simp only [prunedUncappedObserveAt, hc, and_true]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedQueueExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- The price is paid by every actual accepted normal observation after t1. -/
theorem prunedObserveProgram_normal_price {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (ha : ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 = true)
    (ht : Constants.t1 < prunedLiveTime k raw) (hn : f ({e} ∩ seen) ≤ q.scale) :
    prunedPrice k q.scale (prunedQueueBefore k q (prunedLiveTime k raw)) <
      f (insert e accepted ∩ seen)-q.acceptedValue := by
  rw [prunedObserveProgram_decision] at ha
  by_cases hval : raw < validationEnd k
  · simp only [hval, ↓reduceIte, Bool.false_eq_true] at ha
  · rw [if_neg hval] at ha
    have htest : prunedLiveTest k f raw q seen accepted e := of_decide_eq_true ha
    dsimp only [prunedLiveTest] at htest
    simpa only [not_le.mpr ht, hn, not_true_eq_false, or_self, ↓reduceIte] using htest.2.2

/-- The implemented logarithmic slope has its exact singleton-price barrier
at ceil(sqrt k), independently of the scale M. -/
theorem prunedPrice_barrier (k : ℕ) (hk : 1 ≤ k) (M : ℝ) :
    prunedPrice k M (epochWidth k) = M := by
  exact queue_barrier_exact M k (epochWidth k) (by exact_mod_cast (show 0 < k by omega))
    (by exact_mod_cast (epochWidth_pos k hk).ne')

/-- The actual normal-acceptance decision forces the pre-arrival reflected
queue below its barrier. The oracle-locality assumptions only identify the
two queried sets with the actual singleton and marginal. -/
theorem prunedObserveProgram_normal_barrier {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hfn : Nonnegative f) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hM : 0 ≤ q.scale) (hcache : q.acceptedValue = f accepted)
    (hA : accepted ⊆ seen) (he : e ∈ seen)
    (ha : ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 = true)
    (ht : Constants.t1 < prunedLiveTime k raw) (hn : f {e} ≤ q.scale) :
    prunedQueueBefore k q (prunedLiveTime k raw) < epochWidth k := by
  have hsingle : ({e} : Finset (Fin n)) ∩ seen = {e} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr he)
  have hset : insert e accepted ∩ seen = insert e accepted :=
    inter_eq_left.mpr (insert_subset he hA)
  have hprice := prunedObserveProgram_normal_price k f raw q seen accepted e ha ht
    (by simpa only [hsingle] using hn)
  rw [hset, hcache] at hprice
  have hgain : f (insert e accepted)-f accepted ≤ q.scale := by
    by_cases hi : e ∈ accepted
    · simpa only [insert_eq_of_mem hi, sub_self] using hM
    · have h := diminishing_returns hf (empty_subset accepted) hi
      simp only [insert_empty_eq] at h
      linarith [hfn ∅]
  apply normal_acceptance_below_barrier (q.scale/k) (prunedLambda k)
    (prunedQueueBefore k q (prunedLiveTime k raw)) (epochWidth k) q.scale
    (f (insert e accepted)-f accepted)
    (div_nonneg hM (Nat.cast_nonneg _)) (prunedLambda_nonnegative k)
  · exact le_of_eq (prunedPrice_barrier k hk q.scale).symm
  · exact hgain
  · exact hprice

/-- A queue event is read from the actual observation program's decision. -/
noncomputable def prunedNormalEvent {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) : QueueEvent :=
  ⟨prunedLiveTime k raw-max Constants.t1 q.lastTime,
    decide (((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 = true ∧
      f ({e} ∩ seen) ≤ q.scale)⟩

/-- Exact queue refinement: a late live observation is one reflected drain
and then one unit precisely when its actual accepted decision is normal. -/
theorem prunedObserveProgram_queue_update {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hv : validationEnd k ≤ raw) (ht : Constants.t1 < prunedLiveTime k raw) :
    ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).1.queue =
      queueUpdate (Constants.sigma*k) q.queue (prunedNormalEvent k f raw q seen accepted e) := by
  simp only [prunedNormalEvent, prunedObserveProgram_eval, not_lt.mpr hv, ↓reduceIte,
    queueUpdate, decide_eq_true_eq]
  change (if _ ∧ Constants.t1 < prunedLiveTime k raw ∧ _ then
      prunedQueueBefore k q (prunedLiveTime k raw)+1 else prunedQueueBefore k q (prunedLiveTime k raw)) = _
  simp only [ht, true_and, prunedQueueBefore, not_le.mpr ht, ↓reduceIte]
  split_ifs <;> ring

theorem prunedObserveProgram_queue_live {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hv : validationEnd k ≤ raw) :
    let out := (prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)
    out.1.queue = if out.2 = true ∧ Constants.t1 < prunedLiveTime k raw ∧ f ({e} ∩ seen) ≤ q.scale
      then prunedQueueBefore k q (prunedLiveTime k raw)+1
      else prunedQueueBefore k q (prunedLiveTime k raw) := by
  dsimp only
  rw [prunedObserveProgram_eval]
  simp only [not_lt.mpr hv, ↓reduceIte]
  rfl

theorem prunedObserveProgram_lastTime_live {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hv : validationEnd k ≤ raw) :
    ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).1.lastTime =
      prunedLiveTime k raw := by
  rw [prunedObserveProgram_eval]
  simp only [not_lt.mpr hv, ↓reduceIte]
  rfl

/-- The actual late/early observation queue remains below b+1. The only time
condition is chronological progress after t1; the early phase resets to zero. -/
theorem prunedObserveProgram_queue_le {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hfn : Nonnegative f) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n)
    (hM : 0 ≤ q.scale) (hcache : q.acceptedValue = f accepted)
    (hA : accepted ⊆ seen) (he : e ∈ seen)
    (hQ : q.queue ≤ epochWidth k+1) (hv : validationEnd k ≤ raw)
    (horder : q.lastTime ≤ max Constants.t1 (prunedLiveTime k raw)) :
    ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).1.queue ≤
      epochWidth k+1 := by
  have hb : (0 : ℝ) ≤ epochWidth k := Nat.cast_nonneg _
  have hrate : 0 ≤ Constants.sigma*(k : ℝ) := mul_nonneg (by norm_num [Constants.sigma]) (Nat.cast_nonneg _)
  have hdrain : prunedQueueBefore k q (prunedLiveTime k raw) ≤ epochWidth k+1 := by
    unfold prunedQueueBefore
    by_cases ht : prunedLiveTime k raw ≤ Constants.t1
    · simp only [ht, ↓reduceIte]
      linarith
    · simp only [ht, ↓reduceIte]
      have hlast : q.lastTime ≤ prunedLiveTime k raw := by
        simpa only [max_eq_right (le_of_not_ge ht)] using horder
      have helapsed : 0 ≤ prunedLiveTime k raw-max Constants.t1 q.lastTime :=
        sub_nonneg.mpr (max_le (le_of_not_ge ht) hlast)
      apply max_le
      · linarith
      · linarith [mul_nonneg hrate helapsed]
  rw [prunedObserveProgram_queue_live k f raw q seen accepted e hv]
  by_cases hnormal :
      ((prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)).2 = true ∧
        Constants.t1 < prunedLiveTime k raw ∧ f ({e} ∩ seen) ≤ q.scale
  · rw [if_pos hnormal]
    have hsingle : ({e} : Finset (Fin n)) ∩ seen = {e} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr he)
    have hn : f {e} ≤ q.scale := by simpa only [hsingle] using hnormal.2.2
    have hbar := prunedObserveProgram_normal_barrier k hk f hf hfn raw q seen accepted e
      hM hcache hA he hnormal.1 hnormal.2.1 hn
    linarith
  · rw [if_neg hnormal]
    exact hdrain

theorem prunedUncappedObserve_queue_le {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hfn : Nonnegative f) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) (hQ : s.memory.queue ≤ epochWidth k+1)
    (hv : validationEnd k ≤ raw)
    (horder : s.memory.lastTime ≤ max Constants.t1 (prunedLiveTime k raw)) :
    (prunedUncappedObserveAt k f raw s e).memory.queue ≤ epochWidth k+1 :=
  prunedObserveProgram_queue_le k hk f hf hfn raw s.memory (insert e s.seen) s.accepted e
    hs.scale hs.cached (hs.observed.trans (subset_insert _ _)) (mem_insert_self _ _)
    hQ hv horder

theorem prunedUncappedObserve_scale {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) :
    (prunedUncappedObserveAt k f raw s e).memory.scale = s.memory.scale :=
  prunedObserveProgram_scale k f raw s.memory (insert e s.seen) s.accepted e

theorem prunedUncappedObserve_lastTime {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hv : validationEnd k ≤ raw) :
    (prunedUncappedObserveAt k f raw s e).memory.lastTime = prunedLiveTime k raw :=
  prunedObserveProgram_lastTime_live k f raw s.memory (insert e s.seen) s.accepted e hv

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedQueueTrace -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- A chronological stream in the post-t1 live window. These are conditions
on the supplied arrival times, not assumptions about the algorithm's state. -/
def PrunedLateTimes {n : ℕ} (k : ℕ) : ℝ → List (ℝ × Fin n) → Prop
  | _, [] => True
  | previous, (raw,_)::l => validationEnd k ≤ raw ∧
      Constants.t1 < prunedLiveTime k raw ∧ previous ≤ prunedLiveTime k raw ∧
      prunedLiveTime k raw ≤ Constants.t2 ∧ PrunedLateTimes k (prunedLiveTime k raw) l

/-- The actual normal-acceptance events of the uncapped observation program.
Both the decision and the next state are evaluated, rather than supplied as
an independent trace or certificate. -/
noncomputable def prunedQueueEvents {n : ℕ} (k : ℕ) (f : Objective n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → List QueueEvent
  | _, [] => []
  | s, (raw,e)::l =>
    prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e ::
      prunedQueueEvents k f (prunedUncappedObserveAt k f raw s e) l

/-- Queue safety is proved for the events generated by the actual program.
No price-barrier or queue-update property is assumed of an abstract trace. -/
theorem prunedQueueEvents_safe {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    QueueSafe (Constants.sigma*k) (epochWidth k) s.memory.queue (prunedQueueEvents k f s l) := by
  classical
  induction l generalizing s with
  | nil => trivial
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv, hafter, horder, hupper, htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]; exact htail
    have hsafe := ih next hnext htail'
    have hqueue : next.memory.queue = queueUpdate (Constants.sigma*k) s.memory.queue
        (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e) :=
      prunedObserveProgram_queue_update k f raw s.memory (insert e s.seen) s.accepted e hv hafter
    change 0 ≤ (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).elapsed ∧
      ((prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted = true → _) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · exact sub_nonneg.mpr horder
    · intro ha
      have hh := of_decide_eq_true ha
      have hsingle : ({e} : Finset (Fin n)) ∩ insert e s.seen = {e} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
      have hnormal : f {e} ≤ s.memory.scale := by simpa only [hsingle] using hh.2
      have hb := prunedObserveProgram_normal_barrier k hk f hf hn raw s.memory
        (insert e s.seen) s.accepted e hs.scale hs.cached
        (hs.observed.trans (subset_insert _ _)) (mem_insert_self _ _) hh.1 hafter hnormal
      simpa only [prunedQueueBefore, not_le.mpr hafter, ↓reduceIte, prunedNormalEvent] using hb
    · rw [← hqueue]
      exact hsafe

/-- Elapsed drain times in the actual chronological event stream telescope
to at most the available post-t1 interval. -/
theorem prunedQueueEvents_duration {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hlastUpper : max Constants.t1 s.memory.lastTime ≤ Constants.t2)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    queueDuration (prunedQueueEvents k f s l) ≤ Constants.t2-max Constants.t1 s.memory.lastTime := by
  induction l generalizing s with
  | nil => exact sub_nonneg.mpr hlastUpper
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv, hafter, horder, hupper, htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]; exact htail
    have hupper' : max Constants.t1 next.memory.lastTime ≤ Constants.t2 := by
      rw [htime, max_eq_right hafter.le]; exact hupper
    have h := ih next hupper' htail'
    rw [htime, max_eq_right hafter.le] at h
    change prunedLiveTime k raw-max Constants.t1 s.memory.lastTime +
      queueDuration (prunedQueueEvents k f next l) ≤ _
    linarith

/-- The source's post-t1 normal-acceptance bound for the events of the actual
uncapped observation program, starting with its prescribed empty queue. -/
theorem pruned_actual_normal_count {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (hQ : s.memory.queue = 0)
    (hlast : s.memory.lastTime ≤ Constants.t1) (l : List (ℝ × Fin n))
    (ht : PrunedLateTimes k Constants.t1 l) :
    (queueCount (prunedQueueEvents k f s l) : ℝ) ≤
      Constants.sigma*k*(Constants.t2-Constants.t1) + epochWidth k+1 := by
  have htime : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l := by
    rw [max_eq_left hlast]; exact ht
  have hsafety := prunedQueueEvents_safe k hk f hf hn l s hs htime
  rw [hQ] at hsafety
  have hr : 0 ≤ Constants.sigma*(k : ℝ) := mul_nonneg (by norm_num [Constants.sigma]) (Nat.cast_nonneg _)
  have hc := queue_count_bound (Constants.sigma*k) (epochWidth k) hr (Nat.cast_nonneg _) _ hsafety
  have hd := prunedQueueEvents_duration k f l s
    (by rw [max_eq_left hlast]; norm_num [Constants.t1, Constants.t2]) htime
  rw [max_eq_left hlast] at hd
  have hmul := mul_le_mul_of_nonneg_left hd hr
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedRevenue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def queueRevenue (scale lam rate : ℝ) : ℝ → List QueueEvent → ℝ
  | _, [] => 0
  | q, e::l =>
    (if e.accepted then queuePrice scale lam (max 0 (q-rate*e.elapsed)) else 0) +
      queueRevenue scale lam rate (queueUpdate rate q e) l

noncomputable def queueDrainTotal (scale lam rate : ℝ) : ℝ → List QueueEvent → ℝ
  | _, [] => 0
  | q, e::l => queuePotential scale lam q - queuePotential scale lam (max 0 (q-rate*e.elapsed)) +
      queueDrainTotal scale lam rate (queueUpdate rate q e) l

/-- Exact finite potential identity generated from the queue transitions.
There is no assumed telescoping or revenue identity. -/
theorem queue_event_potential_identity (scale lam rate q : ℝ) (l : List QueueEvent) :
    queuePotential scale lam (queueRun rate q l) - queuePotential scale lam q =
      queueRevenue scale lam rate q l + queueJumpError lam *
        (queueRevenue scale lam rate q l + (queueCount l : ℝ)*scale) -
          queueDrainTotal scale lam rate q l := by
  induction l generalizing q with
  | nil => simp [queueRun, queueRevenue, queueCount, queueDrainTotal]
  | cons e l ih =>
    have htail := ih (queueUpdate rate q e)
    have hjump := queuePotential_jump scale lam (max 0 (q-rate*e.elapsed))
    cases hb : e.accepted <;>
      simp only [queueRun, queueRevenue, queueCount, queueDrainTotal,
        hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
        zero_add, one_mul, queueUpdate, add_zero] at htail ⊢ <;>
      nlinarith [hjump]

/-- Revenue dominates the exact executed drain minus the jump error. The
initial queue is zero and the final nonnegative potential is discarded. -/
theorem queue_event_revenue_lower (scale lam rate : ℝ) (hs : 0 ≤ scale) (hl : 0 < lam)
    (l : List QueueEvent) :
    queueDrainTotal scale lam rate 0 l - queueJumpError lam *
      (queueRevenue scale lam rate 0 l + (queueCount l : ℝ)*scale) ≤
        queueRevenue scale lam rate 0 l := by
  have h := queue_event_potential_identity scale lam rate 0 l
  have hp := queuePotential_nonnegative scale lam (queueRun rate 0 l) hs hl
  rw [queuePotential_zero] at h
  linarith

noncomputable def prunedObserveRunList {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (l : List (ℝ × Fin n)) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  l.foldl (fun q event => prunedUncappedObserveAt k f event.1 q event.2) s

/-- The queue simulated by the generated event list is exactly the queue in
the uncapped execution of the implemented observation program. -/
theorem prunedQueueRun_refinement {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    queueRun (Constants.sigma*k) s.memory.queue (prunedQueueEvents k f s l) =
      (prunedObserveRunList k f s l).memory.queue := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv, hafter, horder, hupper, htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]; exact htail
    have hqueue : next.memory.queue = queueUpdate (Constants.sigma*k) s.memory.queue
        (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e) :=
      prunedObserveProgram_queue_update k f raw s.memory (insert e s.seen) s.accepted e hv hafter
    change queueRun (Constants.sigma*k) (queueUpdate (Constants.sigma*k) s.memory.queue
      (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e))
      (prunedQueueEvents k f next l) = _
    rw [← hqueue]
    exact ih next htail'

theorem prunedLambda_pos (k : ℕ) (hk : 1 ≤ k) : 0 < prunedLambda k := by
  have hb : (0 : ℝ) < epochWidth k := by exact_mod_cast epochWidth_pos k hk
  have hL : 0 < Real.log ((k : ℝ)+1) := Real.log_pos (by exact_mod_cast Nat.lt_add_of_pos_left hk)
  exact div_pos hL hb

/-- Exact potential accounting for the actual generated PrunedGreedy trace.
The terminal potential is that of the executed program, not an abstract
queue with assumed correspondence. -/
theorem pruned_actual_potential_identity {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    let scale := s.memory.scale/k
    let events := prunedQueueEvents k f s l
    queuePotential scale (prunedLambda k) (prunedObserveRunList k f s l).memory.queue -
      queuePotential scale (prunedLambda k) s.memory.queue =
      queueRevenue scale (prunedLambda k) (Constants.sigma*k) s.memory.queue events +
        queueJumpError (prunedLambda k) *
          (queueRevenue scale (prunedLambda k) (Constants.sigma*k) s.memory.queue events +
            (queueCount events : ℝ)*scale) -
              queueDrainTotal scale (prunedLambda k) (Constants.sigma*k) s.memory.queue events := by
  dsimp only
  rw [← prunedQueueRun_refinement k f l s ht]
  exact queue_event_potential_identity _ _ _ _ _

/-- The source's discrete revenue estimate for events produced by the actual
program. The continuous integral interpretation of `queueDrainTotal` is a
separate analytic lemma, not a premise hidden in this statement. -/
theorem pruned_actual_revenue_lower {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hM : 0 ≤ s.memory.scale) (hQ : s.memory.queue = 0)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    let scale := s.memory.scale/k
    let events := prunedQueueEvents k f s l
    queueDrainTotal scale (prunedLambda k) (Constants.sigma*k) 0 events -
      queueJumpError (prunedLambda k) *
        (queueRevenue scale (prunedLambda k) (Constants.sigma*k) 0 events +
          (queueCount events : ℝ)*scale) ≤
      queueRevenue scale (prunedLambda k) (Constants.sigma*k) 0 events := by
  have h := pruned_actual_potential_identity k f l s ht
  dsimp only at h ⊢
  rw [hQ, queuePotential_zero] at h
  have hp := queuePotential_nonnegative (s.memory.scale/k) (prunedLambda k)
    (prunedObserveRunList k f s l).memory.queue
    (div_nonneg hM (Nat.cast_nonneg _)) (prunedLambda_pos k hk)
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedRevenueGain -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- Actual normal payments are bounded by the actual single-step value gain.
Exceptional and rejected events charge no payment. -/
theorem prunedNormalEvent_revenue_le_gain {n : ℕ} (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) (ht : Constants.t1 < prunedLiveTime k raw) :
    (if (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted then
      queuePrice (s.memory.scale/k) (prunedLambda k)
        (max 0 (s.memory.queue-Constants.sigma*k*
          (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).elapsed))
      else 0) ≤ f (prunedUncappedObserveAt k f raw s e).accepted - f s.accepted := by
  let ev := prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e
  change (if ev.accepted then _ else 0) ≤ _
  cases hb : ev.accepted
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact sub_nonneg.mpr (prunedUncappedObserve_invariant k f raw s e hs).2
  · simp only [hb, ↓reduceIte]
    have hh := of_decide_eq_true hb
    have hp := prunedObserveProgram_normal_price k f raw s.memory
      (insert e s.seen) s.accepted e hh.1 ht hh.2
    have hset : insert e s.accepted ∩ insert e s.seen = insert e s.accepted :=
      inter_eq_left.mpr (insert_subset_insert e hs.observed)
    rw [hset, hs.cached] at hp
    have hout : (prunedUncappedObserveAt k f raw s e).accepted = insert e s.accepted := by
      change (if ((prunedObserveProgram k raw s.memory (insert e s.seen)
        s.accepted e).eval (fun S => f S.val)).2 then insert e s.accepted else s.accepted) = _
      rw [hh.1]; rfl
    rw [hout]
    exact le_of_lt (by simpa only [prunedPrice, prunedQueueBefore, not_le.mpr ht,
      ↓reduceIte, ev, prunedNormalEvent, queuePrice] using hp)

/-- The finite normal-payment revenue of the actual execution is at most its
increase in objective value. Every state and event is generated by the query program. -/
theorem pruned_actual_revenue_le_gain {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    queueRevenue (s.memory.scale/k) (prunedLambda k) (Constants.sigma*k)
      s.memory.queue (prunedQueueEvents k f s l) ≤
        f (prunedObserveRunList k f s l).accepted - f s.accepted := by
  induction l generalizing s with
  | nil => simp [queueRevenue, prunedQueueEvents, prunedObserveRunList]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv,hafter,horder,hupper,htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]; exact htail
    have hscale : next.memory.scale = s.memory.scale := prunedUncappedObserve_scale k f raw s e
    have hqueue : next.memory.queue = queueUpdate (Constants.sigma*k) s.memory.queue
        (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e) :=
      prunedObserveProgram_queue_update k f raw s.memory (insert e s.seen) s.accepted e hv hafter
    have hrest := ih next hnext htail'
    rw [hscale, hqueue] at hrest
    have hstep := prunedNormalEvent_revenue_le_gain k f raw s e hs hafter
    change (if (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted then
      queuePrice (s.memory.scale/k) (prunedLambda k)
        (max 0 (s.memory.queue-Constants.sigma*k*
          (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).elapsed))
      else 0) + queueRevenue (s.memory.scale/k) (prunedLambda k) (Constants.sigma*k)
        (queueUpdate (Constants.sigma*k) s.memory.queue
          (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e))
        (prunedQueueEvents k f next l) ≤
          f (prunedObserveRunList k f next l).accepted-f s.accepted
    linarith

theorem pruned_actual_revenue_le_value {n : ℕ} (k : ℕ) (f : Objective n)
    (hn : Nonnegative f) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    queueRevenue (s.memory.scale/k) (prunedLambda k) (Constants.sigma*k)
      s.memory.queue (prunedQueueEvents k f s l) ≤ f (prunedObserveRunList k f s l).accepted := by
  have h := pruned_actual_revenue_le_gain k f l s hs ht
  linarith [hn s.accepted]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCore -/
section
/-! Deterministic live-phase comparison underlying `lem:pruned`.
These results concern finite ordered traces. They do not assert the pool
retention, queue-revenue, concentration, or cap-loss estimates. -/
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Completing the observed prefix at time `c`: add rejected comparator
items, then all middle-window outsiders, then the early zero-marginal rejects.
This is the paper's "Value at time c" inequality, before converting the
accepted-outsider value into its gain ledger. -/
theorem pruned_prefix_completion {n : ℕ} (f : Objective n) (hf : Submodular f)
    (A P C U : Finset (Fin n)) (hAP : A ⊆ P) (hCP : C ⊆ P) (hUP : U ⊆ P)
    (hCU : Disjoint C U) (θ : Fin n → ℝ)
    (hreject : ∀ i ∈ C \ A, max (f (insert i A)-f A) 0 ≤ θ i)
    (hzero : ∀ i ∈ P, i ∉ A ∪ C ∪ U → f (insert i A)-f A ≤ 0) :
    f P - (∑ i ∈ C \ A, θ i) - f U + f (A ∩ U) ≤ f A := by
  have hC := union_gain_le_positive_marginals hf A (C \ A)
  have hCsum := sum_le_sum hreject
  have hAC : A ∪ (C \ A) = A ∪ C := by ext i; simp only [mem_union, mem_sdiff]; tauto
  rw [hAC] at hC
  have hsub := hf (A ∪ C) U
  have hinter : (A ∪ C) ∩ U = A ∩ U := by
    ext i
    simp only [mem_inter, mem_union]
    have hdis : ¬(i ∈ C ∧ i ∈ U) := fun h => disjoint_left.mp hCU h.1 h.2
    tauto
  rw [hinter] at hsub
  let B := A ∪ C ∪ U
  let R := P \ B
  have hBP : B ⊆ P := union_subset (union_subset hAP hCP) hUP
  have hBR : B ∪ R = P := by
    ext i
    simp only [R, mem_union, mem_sdiff]
    constructor
    · rintro (hi | ⟨hi, _⟩)
      · exact hBP hi
      · exact hi
    · intro hi
      by_cases hib : i ∈ B
      · exact Or.inl hib
      · exact Or.inr ⟨hi, hib⟩
  have hR := union_gain_le_positive_marginals hf B R
  have hRsum : (∑ i ∈ R, max (f (insert i B)-f B) 0) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have him := mem_sdiff.mp hi
    have hhist := positive_marginal_antitone hf
      (show A ⊆ B from (subset_union_left.trans subset_union_left)) i
    exact hhist.trans (max_le (hzero i him.1 him.2) le_rfl)
  rw [hBR] at hR
  dsimp [B] at hR hRsum
  linarith

/-- Historical rejection inequalities suffice for prefix completion. Each
historical accepted set may be any subset of the final prefix accepted set;
this explicitly records the only history invariant used by submodularity. -/
theorem pruned_prefix_historical {n : ℕ} (f : Objective n) (hf : Submodular f)
    (A P C U : Finset (Fin n)) (hAP : A ⊆ P) (hCP : C ⊆ P) (hUP : U ⊆ P)
    (hCU : Disjoint C U) (θ : Fin n → ℝ) (H : Fin n → Finset (Fin n))
    (hH : ∀ i ∈ P \ A, H i ⊆ A)
    (hθ : ∀ i ∈ C \ A, 0 ≤ θ i)
    (hreject : ∀ i ∈ C \ A, f (insert i (H i))-f (H i) ≤ θ i)
    (hzero : ∀ i ∈ P, i ∉ A ∪ C ∪ U → f (insert i (H i))-f (H i) ≤ 0) :
    f P - (∑ i ∈ C \ A, θ i) - f U + f (A ∩ U) ≤ f A := by
  apply pruned_prefix_completion f hf A P C U hAP hCP hUP hCU θ
  · intro i hi
    have hci := mem_sdiff.mp hi
    exact historical_price_bound hf (hH i (mem_sdiff.mpr ⟨hCP hci.1, hci.2⟩)) i
      (hθ i hi) (hreject i hi)
  · intro i hi hnot
    have hiA : i ∉ A := fun h => hnot (mem_union_left _ (mem_union_left _ h))
    have h := diminishing_returns hf (hH i (mem_sdiff.mpr ⟨hi, hiA⟩)) hiA
    exact h.trans (hzero i hi hnot)

/-- The accepted outsiders' actual marginal gains along the accepted prefix
are bounded by their stand-alone value, even for nonmonotone objectives. -/
theorem pruned_outsider_credit {n : ℕ} (f : Objective n) (hf : Submodular f)
    (hn : Nonnegative f) (accepted : List (Fin n)) (hacc : accepted.Nodup)
    (U : Finset (Fin n)) :
    chainCharge f ∅ accepted (accepted.toFinset ∩ U) ≤ f (accepted.toFinset ∩ U) := by
  have h := chain_lower_bound hf accepted hacc (accepted.toFinset ∩ U) inter_subset_left
  linarith [hn ∅]

/-- Accepted set after one decision in an arbitrary finite live trace. -/
def liveStep {n : ℕ} (accept : Fin n → Bool) (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if accept i then insert i A else A

/-- Final accepted set along a finite, irrevocable, no-recall decision trace. -/
def liveRun {n : ℕ} (accept : Fin n → Bool) (A : Finset (Fin n)) (l : List (Fin n)) : Finset (Fin n) :=
  l.foldl (liveStep accept) A

/-- Comparator marginal ledger against all observed elements, not just those
accepted by the policy. -/
noncomputable def comparatorCredit {n : ℕ} (f : Objective n) (D : Finset (Fin n)) :
    Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | P, i::l => (if i ∈ D then f (insert i P)-f P else 0) + comparatorCredit f D (insert i P) l

/-- Gains of accepted outsider arrivals after `c`. -/
noncomputable def outsiderCredit {n : ℕ} (f : Objective n) (D : Finset (Fin n))
    (accept : Fin n → Bool) : Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | A, i::l => (if i ∉ D ∧ accept i = true then f (insert i A)-f A else 0) +
      outsiderCredit f D accept (liveStep accept A i) l

/-- Rejection prices charged to comparator arrivals after `c`. -/
noncomputable def rejectedCharge {n : ℕ} (D : Finset (Fin n)) (accept : Fin n → Bool)
    (θ : Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | i::l => (if i ∈ D ∧ accept i = false then θ i else 0) + rejectedCharge D accept θ l

/-- The exact historical rejection condition needed for the post-`c`
comparison. It is imposed at the actual accepted state just before each
arrival. No condition is imposed on accepted elements or outsiders. -/
def LiveRejections {n : ℕ} (f : Objective n) (D : Finset (Fin n))
    (accept : Fin n → Bool) (θ : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | A, i::l => (i ∈ D → accept i = false → f (insert i A)-f A ≤ θ i) ∧
      LiveRejections f D accept θ (liveStep accept A i) l

/-- One arrival's contribution to the post-`c` comparison. -/
lemma pruned_post_step {n : ℕ} (f : Objective n) (hf : Submodular f)
    (D A P : Finset (Fin n)) (hAP : A ⊆ P) (i : Fin n) (hiP : i ∉ P)
    (accept : Fin n → Bool) (θ : Fin n → ℝ)
    (hr : i ∈ D → accept i = false → f (insert i A)-f A ≤ θ i) :
    f A + (if i ∈ D then f (insert i P)-f P else 0) +
      (if i ∉ D ∧ accept i = true then f (insert i A)-f A else 0) -
      (if i ∈ D ∧ accept i = false then θ i else 0) ≤ f (liveStep accept A i) := by
  have hdr := diminishing_returns hf hAP hiP
  cases ha : accept i <;> by_cases hiD : i ∈ D
  · have h := hr hiD ha
    simp [liveStep, ha, hiD]
    linarith
  · simp [liveStep, ha, hiD]
  · simp [liveStep, ha, hiD]
    linarith
  · simp [liveStep, ha, hiD] <;> linarith

/-- The paper's "After time c" bound for every finite ordered trace, with
historical rejection conditions and no stochastic assumptions. -/
theorem pruned_post_comparison {n : ℕ} (f : Objective n) (hf : Submodular f)
    (D : Finset (Fin n)) (accept : Fin n → Bool) (θ : Fin n → ℝ)
    (A P : Finset (Fin n)) (hAP : A ⊆ P) (l : List (Fin n)) (hl : l.Nodup)
    (hdis : Disjoint P l.toFinset) (hr : LiveRejections f D accept θ A l) :
    f A + comparatorCredit f D P l + outsiderCredit f D accept A l - rejectedCharge D accept θ l ≤
      f (liveRun accept A l) := by
  induction l generalizing A P with
  | nil => simp [comparatorCredit, outsiderCredit, rejectedCharge, liveRun]
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    have hiP : i ∉ P := fun hi => disjoint_left.mp hdis hi (by simp)
    have hdis' : Disjoint (insert i P) l.toFinset := by
      apply disjoint_left.mpr
      intro e he hel
      rcases mem_insert.mp he with rfl | he
      · exact hil (List.mem_toFinset.mp hel)
      · exact disjoint_left.mp hdis he (by simp [hel])
    have hAP' : liveStep accept A i ⊆ insert i P := by
      dsimp [liveStep]
      split
      · exact insert_subset_insert i hAP
      · exact hAP.trans (subset_insert i P)
    have hstep := pruned_post_step f hf D A P hAP i hiP accept θ hr.1
    have htail := ih _ _ hAP' hl hdis' hr.2
    simp only [comparatorCredit, outsiderCredit, rejectedCharge, liveRun, List.foldl_cons]
    change _ ≤ f (liveRun accept (liveStep accept A i) l)
    linarith

/-- The complete deterministic inequality displayed in the proof of
`lem:pruned`. The two outsider ledgers form the positive part of `Γ`, and the
two comparator rejection ledgers form its negative part. `accepted` is the
chronological accepted prefix before `c`; `l` contains later pool arrivals.
The theorem is conditional only on the listed finite-trace invariants and
rejection rules, not on any expectation or final competitive guarantee. -/
theorem pruned_live_comparison {n : ℕ} (f : Objective n) (hf : Submodular f)
    (hn : Nonnegative f) (D P U : Finset (Fin n))
    (accepted : List (Fin n)) (hacc : accepted.Nodup)
    (hAP : accepted.toFinset ⊆ P) (hUP : U ⊆ P) (hDU : Disjoint D U)
    (accept : Fin n → Bool) (θ : Fin n → ℝ)
    (hpre : ∀ i ∈ (D ∩ P) \ accepted.toFinset,
      max (f (insert i accepted.toFinset)-f accepted.toFinset) 0 ≤ θ i)
    (hzero : ∀ i ∈ P, i ∉ accepted.toFinset ∪ (D ∩ P) ∪ U →
      f (insert i accepted.toFinset)-f accepted.toFinset ≤ 0)
    (l : List (Fin n)) (hl : l.Nodup) (hdis : Disjoint P l.toFinset)
    (hr : LiveRejections f D accept θ accepted.toFinset l) :
    f P + comparatorCredit f D P l - f U +
      (chainCharge f ∅ accepted (accepted.toFinset ∩ U) + outsiderCredit f D accept accepted.toFinset l -
        (∑ i ∈ (D ∩ P) \ accepted.toFinset, θ i) - rejectedCharge D accept θ l) ≤
      f (liveRun accept accepted.toFinset l) := by
  have hprefix := pruned_prefix_completion f hf accepted.toFinset P (D ∩ P) U hAP
    inter_subset_right hUP (hDU.mono_left inter_subset_left) θ hpre hzero
  have hout := pruned_outsider_credit f hf hn accepted hacc U
  have hpost := pruned_post_comparison f hf D accept θ accepted.toFinset P hAP l hl hdis hr
  linarith

/-- Price ledger over accepted arrivals; exceptional arrivals use price zero. -/
noncomputable def acceptedCharge {n : ℕ} (accept : Fin n → Bool) (θ : Fin n → ℝ) :
    List (Fin n) → ℝ
  | [] => 0
  | i::l => (if accept i then θ i else 0) + acceptedCharge accept θ l

/-- Price ledger over all comparator arrivals, accepted or rejected. -/
noncomputable def comparatorCharge {n : ℕ} (D : Finset (Fin n)) (θ : Fin n → ℝ) :
    List (Fin n) → ℝ
  | [] => 0
  | i::l => (if i ∈ D then θ i else 0) + comparatorCharge D θ l

/-- Accepted marginals pay their assigned price at each actual state. -/
def LiveAcceptedPrices {n : ℕ} (f : Objective n) (accept : Fin n → Bool)
    (θ : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | A, i::l => (accept i = true → θ i ≤ f (insert i A)-f A) ∧
      LiveAcceptedPrices f accept θ (liveStep accept A i) l

/-- The pathwise revenue reduction in `lem:pruned`: outsiders' accepted gains
minus comparator rejection prices dominate accepted revenue minus the prices
of all comparator arrivals. This is finite ledger algebra; it does not assume
or prove the probabilistic queue-revenue estimate. -/
theorem pruned_revenue_comparison {n : ℕ} (f : Objective n) (D : Finset (Fin n))
    (accept : Fin n → Bool) (θ : Fin n → ℝ) (A : Finset (Fin n)) (l : List (Fin n))
    (hp : LiveAcceptedPrices f accept θ A l) :
    acceptedCharge accept θ l - comparatorCharge D θ l ≤
      outsiderCredit f D accept A l - rejectedCharge D accept θ l := by
  induction l generalizing A with
  | nil => simp [acceptedCharge, comparatorCharge, outsiderCredit, rejectedCharge]
  | cons i l ih =>
    have ht := ih _ hp.2
    have hs : (if accept i then θ i else 0) - (if i ∈ D then θ i else 0) ≤
        (if i ∉ D ∧ accept i = true then f (insert i A)-f A else 0) -
        (if i ∈ D ∧ accept i = false then θ i else 0) := by
      cases ha : accept i <;> by_cases hiD : i ∈ D
      · simp [ha, hiD]
      · simp [ha, hiD]
      · simp [ha, hiD]
      · simpa [ha, hiD] using hp.1 ha
    simp only [acceptedCharge, comparatorCharge, outsiderCredit, rejectedCharge]
    linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPoolExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- Frozen validation pool determined by the actual trained memory. -/
noncomputable def prunedFrozenPool {n : ℕ} (k : ℕ) (f : Objective n)
    (q : PrunedMemory n) : Finset (Fin n) :=
  univ.filter (fun e => 0 < f (insert e q.base)-q.baseValue ∧
    match validationThreshold k q.validation with
    | none => True
    | some threshold => keyLess threshold (f (insert e q.base)-q.baseValue,e))

/-- The pool data are frozen throughout the actual live observation phase. -/
theorem prunedUncappedObserve_pool_data {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hv : validationEnd k ≤ raw) :
    (prunedUncappedObserveAt k f raw s e).memory.base = s.memory.base ∧
    (prunedUncappedObserveAt k f raw s e).memory.baseValue = s.memory.baseValue ∧
    (prunedUncappedObserveAt k f raw s e).memory.validation = s.memory.validation := by
  change ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
    (fun S => f S.val)).1.base = _ ∧
    ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).1.baseValue = _ ∧
    ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).1.validation = _
  rw [prunedObserveProgram_eval k raw s.memory (insert e s.seen) s.accepted e f]
  simp only [not_lt.mpr hv, ↓reduceIte]
  trivial

theorem prunedUncappedObserve_pool {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hv : validationEnd k ≤ raw) :
    prunedFrozenPool k f (prunedUncappedObserveAt k f raw s e).memory =
      prunedFrozenPool k f s.memory := by
  obtain ⟨hb,hbv,hv⟩ := prunedUncappedObserve_pool_data k f raw s e hv
  simp only [prunedFrozenPool,hb,hbv,hv]

/-- The actual charged arrival price: zero in the free early phase and on
exceptional singletons, otherwise the implemented queue price. -/
noncomputable def prunedArrivalPrice {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (e : Fin n) : ℝ :=
  if prunedLiveTime k raw ≤ Constants.t1 ∨ q.scale < f {e} then 0
  else prunedPrice k q.scale (prunedQueueBefore k q (prunedLiveTime k raw))

theorem prunedArrivalPrice_nonnegative {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (e : Fin n) (hM : 0 ≤ q.scale) :
    0 ≤ prunedArrivalPrice k f raw q e := by
  unfold prunedArrivalPrice
  split
  · rfl
  · exact prunedPrice_nonnegative k q.scale _ hM (prunedQueueBefore_nonnegative k q _)

/-- The actual Boolean decision is exactly the frozen-pool, stop-time and
positive net-gain test, once oracle queries are identified using locality. -/
theorem prunedObserveProgram_pool_decision {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) (hbase : s.memory.base ⊆ s.seen)
    (hv : validationEnd k ≤ raw) :
    ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).2 =
    decide (e ∈ prunedFrozenPool k f s.memory ∧ prunedLiveTime k raw ≤ Constants.t2 ∧
      prunedArrivalPrice k f raw s.memory e < f (insert e s.accepted)-f s.accepted) := by
  have hsingle : ({e} : Finset (Fin n)) ∩ insert e s.seen = {e} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hb : insert e s.memory.base ∩ insert e s.seen = insert e s.memory.base :=
    inter_eq_left.mpr (insert_subset_insert e hbase)
  have hA : insert e s.accepted ∩ insert e s.seen = insert e s.accepted :=
    inter_eq_left.mpr (insert_subset_insert e hs.observed)
  rw [prunedObserveProgram_decision k f raw s.memory (insert e s.seen) s.accepted e,
    if_neg (not_lt.mpr hv)]
  apply Bool.decide_congr
  simp only [prunedLiveTest, hb, hA, hsingle, hs.cached, prunedFrozenPool, mem_filter,
    mem_univ, true_and, not_le, prunedArrivalPrice]
  by_cases h : prunedLiveTime k raw ≤ Constants.t1 ∨ s.memory.scale < f {e} <;>
    simp only [h, ↓reduceIte] <;> rfl

/-- Every rejected live pool arrival has marginal at most its actual price. -/
theorem prunedObserveProgram_rejected_price {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) (hbase : s.memory.base ⊆ s.seen)
    (hv : validationEnd k ≤ raw) (ht : prunedLiveTime k raw ≤ Constants.t2)
    (hp : e ∈ prunedFrozenPool k f s.memory)
    (ha : ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).2 = false) :
    f (insert e s.accepted)-f s.accepted ≤ prunedArrivalPrice k f raw s.memory e := by
  rw [prunedObserveProgram_pool_decision k f raw s e hs hbase hv] at ha
  have hh := of_decide_eq_false ha
  exact le_of_not_gt (fun h => hh ⟨hp,ht,h⟩)

/-- Every accepted live arrival pays its assigned price. -/
theorem prunedObserveProgram_accepted_price {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hs : PrunedStateInvariant f s) (hbase : s.memory.base ⊆ s.seen)
    (hv : validationEnd k ≤ raw)
    (ha : ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).2 = true) :
    e ∈ prunedFrozenPool k f s.memory ∧
      prunedArrivalPrice k f raw s.memory e ≤ f (insert e s.accepted)-f s.accepted := by
  rw [prunedObserveProgram_pool_decision k f raw s e hs hbase hv] at ha
  have hh := of_decide_eq_true ha
  exact ⟨hh.1, hh.2.2.le⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPostExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedObserveDecision {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) : Bool :=
  ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval (fun S => f S.val)).2

noncomputable def prunedPoolComparatorCredit {n : ℕ} (f : Objective n)
    (D Q : Finset (Fin n)) : Finset (Fin n) → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | P, (_,e)::l => (if e ∈ D then f (insert e P)-f P else 0) +
      prunedPoolComparatorCredit f D Q (if e ∈ Q then insert e P else P) l

noncomputable def prunedOutsiderGain {n : ℕ} (k : ℕ) (f : Objective n)
    (D : Finset (Fin n)) : ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | s, (raw,e)::l =>
      (if e ∉ D ∧ prunedObserveDecision k f raw s e = true then
        f (insert e s.accepted)-f s.accepted else 0) +
      prunedOutsiderGain k f D (prunedUncappedObserveAt k f raw s e) l

noncomputable def prunedRejectedCharge {n : ℕ} (k : ℕ) (f : Objective n)
    (D : Finset (Fin n)) : ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | s, (raw,e)::l =>
      (if e ∈ D ∧ prunedObserveDecision k f raw s e = false then
        prunedArrivalPrice k f raw s.memory e else 0) +
      prunedRejectedCharge k f D (prunedUncappedObserveAt k f raw s e) l

/-- The source's post-cutoff comparison for the actual observation program.
The stream may include arbitrary elements outside the frozen pool. Only pool
arrivals enter the observed comparator prefix. No rejection-rule hypothesis
is assumed: it is proved from the implemented query program. -/
theorem pruned_actual_post_comparison {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (D Q P : Finset (Fin n)) (hDQ : D ⊆ Q)
    (l : List (ℝ × Fin n)) (hl : (l.map Prod.snd).Nodup)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (hAP : s.accepted ⊆ P) (hdis : Disjoint P (l.map Prod.snd).toFinset)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2) :
    f s.accepted + prunedPoolComparatorCredit f D Q P l + prunedOutsiderGain k f D s l -
      prunedRejectedCharge k f D s l ≤ f (prunedObserveRunList k f s l).accepted := by
  induction l generalizing s P with
  | nil => simp [prunedPoolComparatorCredit, prunedOutsiderGain, prunedRejectedCharge,
      prunedObserveRunList]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := (ht (raw,e) (by simp)).1
    have hu := (ht (raw,e) (by simp)).2
    have htl : ∀ x ∈ l, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2 :=
      fun x hx => ht x (List.mem_cons_of_mem _ hx)
    obtain ⟨hen, hln⟩ := List.nodup_cons.mp hl
    let next := prunedUncappedObserveAt k f raw s e
    let P' := if e ∈ Q then insert e P else P
    let b := prunedObserveDecision k f raw s e
    let price := prunedArrivalPrice k f raw s.memory e
    have hacc : next.accepted = if b then insert e s.accepted else s.accepted := rfl
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hbase' : next.memory.base ⊆ next.seen := by
      rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
      exact hbase.trans (subset_insert _ _)
    have hQ' : prunedFrozenPool k f next.memory = Q :=
      (prunedUncappedObserve_pool k f raw s e hv).trans hQ
    have hbpool : b = true → e ∈ Q := by
      intro hb
      rw [← hQ]
      exact (prunedObserveProgram_accepted_price k f raw s e hs hbase hv hb).1
    have hAP' : next.accepted ⊆ P' := by
      rw [hacc]
      cases hb : b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [P']
        split
        · exact hAP.trans (subset_insert _ _)
        · exact hAP
      · simp only [↓reduceIte]
        dsimp only [P']
        rw [if_pos (hbpool hb)]
        exact insert_subset_insert e hAP
    have hiP : e ∉ P := fun he => disjoint_left.mp hdis he (by simp)
    have hdis' : Disjoint P' (l.map Prod.snd).toFinset := by
      apply disjoint_left.mpr
      intro i hi hil
      have hiP' : i ∈ P ∨ i = e := by
        dsimp only [P'] at hi
        split at hi
        · rcases mem_insert.mp hi with h | h
          · exact Or.inr h
          · exact Or.inl h
        · exact Or.inl hi
      rcases hiP' with hiP' | rfl
      · exact disjoint_left.mp hdis hiP' (by simp [hil])
      · exact hen (List.mem_toFinset.mp hil)
    have hstep := pruned_post_step f hf D s.accepted P hAP e hiP
      (fun _ => b) (fun _ => price) (by
        intro he hb
        apply prunedObserveProgram_rejected_price k f raw s e hs hbase hv hu
        · rw [hQ]; exact hDQ he
        · exact hb)
    change f s.accepted + (if e ∈ D then f (insert e P)-f P else 0) +
      (if e ∉ D ∧ b = true then f (insert e s.accepted)-f s.accepted else 0) -
      (if e ∈ D ∧ b = false then price else 0) ≤ f next.accepted at hstep
    have hrest := ih P' hln next hnext hbase' hQ' hAP' hdis' htl
    change f s.accepted + ((if e ∈ D then f (insert e P)-f P else 0) +
      prunedPoolComparatorCredit f D Q P' l) +
      ((if e ∉ D ∧ b = true then f (insert e s.accepted)-f s.accepted else 0) +
      prunedOutsiderGain k f D next l) -
      ((if e ∈ D ∧ b = false then price else 0) + prunedRejectedCharge k f D next l) ≤
      f (prunedObserveRunList k f next l).accepted
    linarith

/-- Removing nonpool arrivals identifies the actual comparator ledger with
its finite trace counterpart. -/
theorem prunedPoolComparatorCredit_eq_filtered {n : ℕ} (f : Objective n)
    (D Q P : Finset (Fin n)) (hDQ : D ⊆ Q) (l : List (ℝ × Fin n)) :
    prunedPoolComparatorCredit f D Q P l =
      comparatorCredit f D P ((l.map Prod.snd).filter (fun e => e ∈ Q)) := by
  induction l generalizing P with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    by_cases he : e ∈ Q
    · simp [prunedPoolComparatorCredit, he, comparatorCredit, ih]
    · have heD : e ∉ D := fun h => he (hDQ h)
      simp [prunedPoolComparatorCredit, he, heD, ih]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedChargeExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedAcceptedCharge {n : ℕ} (k : ℕ) (f : Objective n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | s, (raw,e)::l => (if prunedObserveDecision k f raw s e then
      prunedArrivalPrice k f raw s.memory e else 0) +
      prunedAcceptedCharge k f (prunedUncappedObserveAt k f raw s e) l

noncomputable def prunedComparatorCharge {n : ℕ} (k : ℕ) (f : Objective n)
    (D : Finset (Fin n)) :
    ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | s, (raw,e)::l => (if e ∈ D then prunedArrivalPrice k f raw s.memory e else 0) +
      prunedComparatorCharge k f D (prunedUncappedObserveAt k f raw s e) l

/-- Actual accepted revenue minus all comparator arrival charges is bounded
by the actual outsider-gain and rejected-comparator ledgers. -/
theorem pruned_actual_charge_comparison {n : ℕ} (k : ℕ) (f : Objective n)
    (D : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (ht : ∀ x ∈ l, validationEnd k ≤ x.1) :
    prunedAcceptedCharge k f s l - prunedComparatorCharge k f D s l ≤
      prunedOutsiderGain k f D s l - prunedRejectedCharge k f D s l := by
  induction l generalizing s with
  | nil => simp [prunedAcceptedCharge, prunedComparatorCharge, prunedOutsiderGain,
      prunedRejectedCharge]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := ht (raw,e) (by simp)
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hbase' : next.memory.base ⊆ next.seen := by
      rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
      exact hbase.trans (subset_insert _ _)
    have htail := ih next hnext hbase' (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    have hstep :
        (if prunedObserveDecision k f raw s e then prunedArrivalPrice k f raw s.memory e else 0) -
        (if e ∈ D then prunedArrivalPrice k f raw s.memory e else 0) ≤
        (if e ∉ D ∧ prunedObserveDecision k f raw s e = true then
          f (insert e s.accepted)-f s.accepted else 0) -
        (if e ∈ D ∧ prunedObserveDecision k f raw s e = false then
          prunedArrivalPrice k f raw s.memory e else 0) := by
      cases hb : prunedObserveDecision k f raw s e <;> by_cases he : e ∈ D
      · simp [hb,he]
      · simp [hb,he]
      · simp [hb,he]
      · simpa only [hb,he,↓reduceIte,not_false_eq_true,true_and,false_and,sub_zero] using
          (prunedObserveProgram_accepted_price k f raw s e hs hbase hv hb).2
    simp only [prunedAcceptedCharge, prunedComparatorCharge, prunedOutsiderGain,
      prunedRejectedCharge]
    linarith

/-- The charged normal-price ledger is exactly the reflected queue revenue
of the actual generated events. -/
theorem prunedAcceptedCharge_eq_queueRevenue {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l) :
    prunedAcceptedCharge k f s l =
      queueRevenue (s.memory.scale/k) (prunedLambda k) (Constants.sigma*k)
        s.memory.queue (prunedQueueEvents k f s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv,hafter,horder,hupper,htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]; exact htail
    have hscale : next.memory.scale = s.memory.scale := prunedUncappedObserve_scale k f raw s e
    have hqueue : next.memory.queue = queueUpdate (Constants.sigma*k) s.memory.queue
        (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e) :=
      prunedObserveProgram_queue_update k f raw s.memory (insert e s.seen) s.accepted e hv hafter
    have hrest := ih next htail'
    rw [hscale,hqueue] at hrest
    have hsingle : ({e} : Finset (Fin n)) ∩ insert e s.seen = {e} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
    simp only [prunedAcceptedCharge, prunedQueueEvents, queueRevenue]
    rw [hrest]
    congr 1
    by_cases hn : f {e} ≤ s.memory.scale
    · have hn' := not_lt.mpr hn
      cases hb : prunedObserveDecision k f raw s e <;>
        simp only [prunedObserveDecision] at hb <;>
        simp [prunedArrivalPrice, not_le.mpr hafter, prunedNormalEvent,
          prunedObserveDecision, hb, hsingle, hn, hn', prunedPrice, queuePrice, prunedQueueBefore]
    · have hn' := not_le.mp hn
      cases hb : prunedObserveDecision k f raw s e <;>
        simp only [prunedObserveDecision] at hb <;>
        simp [prunedArrivalPrice, not_le.mpr hafter, prunedNormalEvent,
          prunedObserveDecision, hb, hsingle, hn, hn', prunedPrice, queuePrice, prunedQueueBefore]

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.PrunedPrefixExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedHistoricalPrice {n : ℕ} (k : ℕ) (f : Objective n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → Fin n → ℝ
  | _, [], _ => 0
  | s, (raw,e)::l, i => if i = e then prunedArrivalPrice k f raw s.memory e
      else prunedHistoricalPrice k f (prunedUncappedObserveAt k f raw s e) l i

theorem prunedObserveRunList_accepted_mono {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    s.accepted ⊆ (prunedObserveRunList k f s l).accepted := by
  induction l generalizing s with
  | nil => exact Subset.rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    refine Subset.trans (s₂ := (prunedUncappedObserveAt k f raw s e).accepted) ?_
      (ih (prunedUncappedObserveAt k f raw s e))
    change s.accepted ⊆ if prunedObserveDecision k f raw s e then insert e s.accepted else s.accepted
    split
    · exact subset_insert _ _
    · exact Subset.rfl

theorem prunedHistoricalPrice_nonnegative {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (i : Fin n) : 0 ≤ prunedHistoricalPrice k f s l i := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    simp only [prunedHistoricalPrice]
    split
    · exact prunedArrivalPrice_nonnegative k f raw s.memory e hs.scale
    · exact ih _ (prunedUncappedObserve_invariant k f raw s e hs).1

/-- Every processed pool element missing from the final accepted set has
its final marginal bounded by the actual price at its arrival. -/
theorem pruned_actual_historical_rejection {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (Q : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2)
    (i : Fin n) (hiQ : i ∈ Q) (hil : i ∈ l.map Prod.snd)
    (hiA : i ∉ (prunedObserveRunList k f s l).accepted) :
    f (insert i (prunedObserveRunList k f s l).accepted) -
      f (prunedObserveRunList k f s l).accepted ≤ prunedHistoricalPrice k f s l i := by
  induction l generalizing s with
  | nil => simp at hil
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := (ht (raw,e) (by simp)).1
    have hu := (ht (raw,e) (by simp)).2
    let next := prunedUncappedObserveAt k f raw s e
    by_cases hie : i = e
    · subst i
      have hb : prunedObserveDecision k f raw s e = false := by
        cases hb : prunedObserveDecision k f raw s e
        · rfl
        · exfalso
          apply hiA
          apply prunedObserveRunList_accepted_mono k f l next
          change e ∈ if prunedObserveDecision k f raw s e then insert e s.accepted else s.accepted
          simp only [hb,↓reduceIte,mem_insert_self]
      have hp := prunedObserveProgram_rejected_price k f raw s e hs hbase hv hu
        (by rw [hQ]; exact hiQ) hb
      have hd := diminishing_returns hf (prunedObserveRunList_accepted_mono k f ((raw,e)::l) s) hiA
      simpa only [prunedHistoricalPrice,↓reduceIte] using hd.trans hp
    · have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
      have hbase' : next.memory.base ⊆ next.seen := by
        rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
        exact hbase.trans (subset_insert _ _)
      have hQ' : prunedFrozenPool k f next.memory = Q :=
        (prunedUncappedObserve_pool k f raw s e hv).trans hQ
      have hil' : i ∈ l.map Prod.snd := by simpa only [List.map_cons,List.mem_cons,hie,false_or] using hil
      have htail := ih next hnext hbase' hQ'
        (fun x hx => ht x (List.mem_cons_of_mem _ hx)) hil' hiA
      simpa only [prunedHistoricalPrice,hie,↓reduceIte,prunedObserveRunList,List.foldl_cons,next] using htail

/-- An element whose occurrences are all in the free early phase has zero
historical price, including when its arrival is rejected. -/
theorem prunedHistoricalPrice_early {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (i : Fin n) (hi : ∀ raw, (raw,i) ∈ l → prunedLiveTime k raw ≤ Constants.t1) :
    prunedHistoricalPrice k f s l i = 0 := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    by_cases hie : i = e
    · subst e
      simp only [prunedHistoricalPrice,↓reduceIte,prunedArrivalPrice,
        hi raw (by simp),true_or]
    · simp only [prunedHistoricalPrice,hie,↓reduceIte]
      exact ih _ (fun raw hr => hi raw (List.mem_cons_of_mem _ hr))

/-- All elements accepted by the actual live run belong to its frozen pool
and were supplied by the processed stream (apart from the initial set). -/
theorem prunedObserveRunList_accepted_pool {n : ℕ} (k : ℕ) (f : Objective n)
    (Q : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1) :
    (prunedObserveRunList k f s l).accepted ⊆ s.accepted ∪ (Q ∩ (l.map Prod.snd).toFinset) := by
  induction l generalizing s with
  | nil => simpa only [prunedObserveRunList,List.foldl_nil,List.map_nil,List.toFinset_nil,
      inter_empty,union_empty] using (Subset.rfl : s.accepted ⊆ s.accepted)
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := ht (raw,e) (by simp)
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hbase' : next.memory.base ⊆ next.seen := by
      rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
      exact hbase.trans (subset_insert _ _)
    have hQ' : prunedFrozenPool k f next.memory = Q :=
      (prunedUncappedObserve_pool k f raw s e hv).trans hQ
    have htail := ih next hnext hbase' hQ' (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    intro i hi
    rcases mem_union.mp (htail hi) with hin | hit
    · change i ∈ (if prunedObserveDecision k f raw s e then insert e s.accepted else s.accepted) at hin
      cases hb : prunedObserveDecision k f raw s e
      · simp only [hb,Bool.false_eq_true,↓reduceIte] at hin
        exact mem_union_left _ hin
      · simp only [hb,↓reduceIte] at hin
        rcases mem_insert.mp hin with hie | hin
        · subst i
          have he := (prunedObserveProgram_accepted_price k f raw s e hs hbase hv hb).1
          rw [hQ] at he
          exact mem_union_right _ (mem_inter.mpr ⟨he,by simp⟩)
        · exact mem_union_left _ hin
    · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hit).1,by
        simp only [List.map_cons,List.toFinset_cons]
        exact mem_insert_of_mem (mem_inter.mp hit).2⟩)

/-- Actual value at a cutoff, with rejected comparator prices and the
stand-alone value of middle-window outsiders. The input state has no live
acceptances; training and validation information may already be present. -/
theorem pruned_actual_prefix_comparison {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (D Q : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (hA : s.accepted = ∅)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2) :
    let P := Q ∩ (l.map Prod.snd).toFinset
    let U := (P \ D) ∩ ((l.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
    let A := (prunedObserveRunList k f s l).accepted
    f P - (∑ i ∈ (D ∩ P) \ A, prunedHistoricalPrice k f s l i) - f U + f (A ∩ U) ≤ f A := by
  dsimp only
  let P := Q ∩ (l.map Prod.snd).toFinset
  let U := (P \ D) ∩ ((l.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
  let A := (prunedObserveRunList k f s l).accepted
  have hAP : A ⊆ P := by
    have h := prunedObserveRunList_accepted_pool k f Q l s hs hbase hQ (fun x hx => (ht x hx).1)
    simpa only [hA,empty_union] using h
  have hCU : Disjoint (D ∩ P) U := by
    apply disjoint_left.mpr
    intro i hi hiU
    exact (mem_sdiff.mp (mem_inter.mp hiU).1).2 (mem_inter.mp hi).1
  apply pruned_prefix_completion f hf A P (D ∩ P) U hAP inter_subset_right
    (inter_subset_left.trans sdiff_subset) hCU (prunedHistoricalPrice k f s l)
  · intro i hi
    obtain ⟨hiDP,hiA⟩ := mem_sdiff.mp hi
    obtain ⟨hiQ,hil⟩ := mem_inter.mp (mem_inter.mp hiDP).2
    exact max_le
      (pruned_actual_historical_rejection k f hf Q l s hs hbase hQ ht i hiQ
        (List.mem_toFinset.mp hil) hiA)
      (prunedHistoricalPrice_nonnegative k f l s hs i)
  · intro i hi hnot
    have hiA : i ∉ A := fun h => hnot (mem_union_left _ (mem_union_left _ h))
    have hiD : i ∉ D := fun h => hnot (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h,hi⟩)))
    have hprice : prunedHistoricalPrice k f s l i = 0 := by
      apply prunedHistoricalPrice_early
      intro raw hr
      by_contra hlate
      apply hnot
      apply mem_union_right
      apply mem_inter.mpr
      refine ⟨mem_sdiff.mpr ⟨hi,hiD⟩,?_⟩
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨(raw,i), List.mem_filter.mpr ⟨hr,by simpa using not_le.mp hlate⟩,rfl⟩
    have hh := pruned_actual_historical_rejection k f hf Q l s hs hbase hQ ht i
      (mem_inter.mp hi).1 (List.mem_toFinset.mp (mem_inter.mp hi).2) hiA
    simpa only [hprice] using hh

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedSelectedGain -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedSelectedGain {n : ℕ} (k : ℕ) (f : Objective n)
    (U : Finset (Fin n)) : ExecutionState (prunedQueryPolicy n k).toPolicy → List (ℝ × Fin n) → ℝ
  | _, [] => 0
  | s, (raw,e)::l =>
      (if e ∈ U ∧ ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
          (fun S => f S.val)).2 = true then f (insert e s.accepted)-f s.accepted else 0) +
      prunedSelectedGain k f U (prunedUncappedObserveAt k f raw s e) l

/-- Selected actual marginal gains are bounded by the stand-alone value
increase of the selected accepted set, without a monotonicity assumption. -/
theorem prunedSelectedGain_le_subvalue {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (U : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    prunedSelectedGain k f U s l ≤
      f ((prunedObserveRunList k f s l).accepted ∩ U)-f (s.accepted ∩ U) := by
  induction l generalizing s with
  | nil => simp [prunedSelectedGain,prunedObserveRunList]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    let next := prunedUncappedObserveAt k f raw s e
    let b := ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).2
    have hrest := ih next
    have hstep : (if e ∈ U ∧ b = true then f (insert e s.accepted)-f s.accepted else 0) ≤
        f (next.accepted ∩ U)-f (s.accepted ∩ U) := by
      change (if e ∈ U ∧ b = true then _ else 0) ≤
        f ((if b then insert e s.accepted else s.accepted) ∩ U)-f (s.accepted ∩ U)
      cases hb : b <;> by_cases heU : e ∈ U
      · simp [hb,heU]
      · simp [hb,heU]
      · simp only [hb,heU,and_self,↓reduceIte]
        have heq : insert e s.accepted ∩ U = insert e (s.accepted ∩ U) := by
          ext i; by_cases hi : i = e <;> simp [hi,heU]
        rw [heq]
        by_cases heA : e ∈ s.accepted
        · have heAU : e ∈ s.accepted ∩ U := mem_inter.mpr ⟨heA,heU⟩
          simp only [insert_eq_of_mem heA,insert_eq_of_mem heAU,sub_self,le_refl]
        · exact diminishing_returns hf inter_subset_left heA
      · have heq : insert e s.accepted ∩ U = s.accepted ∩ U := by
          ext i; by_cases hi : i = e <;> simp [hi,heU]
        simp only [hb,heU,false_and,↓reduceIte,heq,sub_self,le_refl]
    change (if e ∈ U ∧ b = true then f (insert e s.accepted)-f s.accepted else 0) +
      prunedSelectedGain k f U next l ≤
      f ((prunedObserveRunList k f next l).accepted ∩ U)-f (s.accepted ∩ U)
    linarith

theorem prunedSelectedGain_le_value {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (U : Finset (Fin n))
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    prunedSelectedGain k f U s l ≤ f ((prunedObserveRunList k f s l).accepted ∩ U) := by
  have h := prunedSelectedGain_le_subvalue k f hf U l s
  linarith [hn (s.accepted ∩ U)]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedLiveExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem prunedObserveRunList_live_invariant {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (hb : s.memory.base ⊆ s.seen)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1) :
    PrunedStateInvariant f (prunedObserveRunList k f s l) ∧
      (prunedObserveRunList k f s l).memory.base ⊆ (prunedObserveRunList k f s l).seen ∧
      prunedFrozenPool k f (prunedObserveRunList k f s l).memory = prunedFrozenPool k f s.memory := by
  induction l generalizing s with
  | nil => exact ⟨hs,hb,rfl⟩
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := ht (raw,e) (by simp)
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hb' : next.memory.base ⊆ next.seen := by
      rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
      exact hb.trans (subset_insert _ _)
    have hrest := ih next hnext hb' (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    exact ⟨hrest.1,hrest.2.1,hrest.2.2.trans (prunedUncappedObserve_pool k f raw s e hv)⟩

/-- The full deterministic live-phase comparison, with every decision,
rejection charge and selected gain generated by the implemented program.
Chronological phase selection will identify the supplied before/after lists
with physical-time prefixes. -/
theorem pruned_actual_live_comparison {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (D Q : Finset (Fin n)) (hDQ : D ⊆ Q)
    (pre post : List (ℝ × Fin n)) (hpost : (post.map Prod.snd).Nodup)
    (hdis : Disjoint (pre.map Prod.snd).toFinset (post.map Prod.snd).toFinset)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (hA : s.accepted = ∅)
    (ht : ∀ x ∈ pre ++ post, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2) :
    let P := Q ∩ (pre.map Prod.snd).toFinset
    let U := (P \ D) ∩ ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
    let mid := prunedObserveRunList k f s pre
    f P + prunedPoolComparatorCredit f D Q P post - f U +
      (prunedSelectedGain k f U s pre + prunedOutsiderGain k f D mid post -
        (∑ i ∈ (D ∩ P) \ mid.accepted, prunedHistoricalPrice k f s pre i) -
          prunedRejectedCharge k f D mid post) ≤
      f (prunedObserveRunList k f s (pre ++ post)).accepted := by
  let P := Q ∩ (pre.map Prod.snd).toFinset
  let U := (P \ D) ∩ ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
  let mid := prunedObserveRunList k f s pre
  have htpre : ∀ x ∈ pre, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2 :=
    fun x hx => ht x (List.mem_append_left _ hx)
  have htpost : ∀ x ∈ post, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2 :=
    fun x hx => ht x (List.mem_append_right _ hx)
  have hmid := prunedObserveRunList_live_invariant k f pre s hs hbase (fun x hx => (htpre x hx).1)
  have hAP : mid.accepted ⊆ P := by
    have h := prunedObserveRunList_accepted_pool k f Q pre s hs hbase hQ (fun x hx => (htpre x hx).1)
    simpa only [hA,empty_union] using h
  have hpre := pruned_actual_prefix_comparison k f hf D Q pre s hs hbase hQ hA htpre
  have hgain := prunedSelectedGain_le_value k f hf hn U pre s
  have hafter := pruned_actual_post_comparison k f hf D Q P hDQ post hpost mid hmid.1 hmid.2.1
    (hmid.2.2.trans hQ) hAP (hdis.mono_left inter_subset_right) htpost
  change f P - (∑ i ∈ (D ∩ P) \ mid.accepted, prunedHistoricalPrice k f s pre i) -
    f U + f (mid.accepted ∩ U) ≤ f mid.accepted at hpre
  change f P + prunedPoolComparatorCredit f D Q P post - f U +
      (prunedSelectedGain k f U s pre + prunedOutsiderGain k f D mid post -
        (∑ i ∈ (D ∩ P) \ mid.accepted, prunedHistoricalPrice k f s pre i) -
          prunedRejectedCharge k f D mid post) ≤ _
  have hrun : prunedObserveRunList k f s (pre ++ post) = prunedObserveRunList k f mid post := by
    simp only [prunedObserveRunList,List.foldl_append,mid]
  rw [hrun]
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPrefixRevenue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem prunedHistoricalPrice_sum_cons {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (raw : ℝ) (e : Fin n)
    (l : List (ℝ × Fin n)) (J : Finset (Fin n)) :
    (∑ i ∈ J, prunedHistoricalPrice k f s ((raw,e)::l) i) =
      (if e ∈ J then prunedArrivalPrice k f raw s.memory e else 0) +
        ∑ i ∈ J.erase e, prunedHistoricalPrice k f (prunedUncappedObserveAt k f raw s e) l i := by
  have heq : (∑ i ∈ J.erase e, prunedHistoricalPrice k f s ((raw,e)::l) i) =
      ∑ i ∈ J.erase e, prunedHistoricalPrice k f (prunedUncappedObserveAt k f raw s e) l i := by
    apply sum_congr rfl
    intro i hi
    simp only [prunedHistoricalPrice,(mem_erase.mp hi).1,↓reduceIte]
  by_cases he : e ∈ J
  · rw [if_pos he, ← sum_erase_add J (prunedHistoricalPrice k f s ((raw,e)::l)) he, heq]
    simp only [prunedHistoricalPrice,↓reduceIte]
    ring
  · rw [if_neg he,zero_add,← heq,erase_eq_of_notMem he]

/-- Historical prices of any subset of unaccepted processed comparator
items are bounded by the actual rejected-comparator charge. -/
theorem pruned_historical_prices_le_rejected {n : ℕ} (k : ℕ) (f : Objective n)
    (D J : Finset (Fin n)) (hJD : J ⊆ D) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hJl : J ⊆ (l.map Prod.snd).toFinset)
    (hJA : Disjoint J (prunedObserveRunList k f s l).accepted) :
    (∑ i ∈ J, prunedHistoricalPrice k f s l i) ≤ prunedRejectedCharge k f D s l := by
  induction l generalizing s J with
  | nil =>
    have hJ : J = ∅ := subset_empty.mp hJl
    simp [hJ,prunedRejectedCharge]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hJl' : J.erase e ⊆ (l.map Prod.snd).toFinset := by
      intro i hi
      have h := hJl (mem_erase.mp hi).2
      simpa only [List.map_cons,List.toFinset_cons,mem_insert,(mem_erase.mp hi).1,false_or] using h
    have htail := ih (J.erase e) ((erase_subset e J).trans hJD) next hnext hJl'
      (hJA.mono_left (erase_subset e J))
    have hstep : (if e ∈ J then prunedArrivalPrice k f raw s.memory e else 0) ≤
        (if e ∈ D ∧ prunedObserveDecision k f raw s e = false then
          prunedArrivalPrice k f raw s.memory e else 0) := by
      by_cases he : e ∈ J
      · have heD := hJD he
        have hb : prunedObserveDecision k f raw s e = false := by
          cases hb : prunedObserveDecision k f raw s e
          · rfl
          · exfalso
            apply disjoint_left.mp hJA he
            apply prunedObserveRunList_accepted_mono k f l next
            change e ∈ if prunedObserveDecision k f raw s e then insert e s.accepted else s.accepted
            simp only [hb,↓reduceIte,mem_insert_self]
        simp only [he,heD,hb,and_self,↓reduceIte,le_refl]
      · simp only [he,↓reduceIte]
        split
        · exact prunedArrivalPrice_nonnegative k f raw s.memory e hs.scale
        · rfl
    rw [prunedHistoricalPrice_sum_cons]
    change _ ≤ (if e ∈ D ∧ prunedObserveDecision k f raw s e = false then
      prunedArrivalPrice k f raw s.memory e else 0) + prunedRejectedCharge k f D next l
    linarith

/-- Selected outsider gains suffice in the charge comparison whenever every
nonselected outsider arrival has zero assigned price. -/
theorem pruned_selected_charge_comparison {n : ℕ} (k : ℕ) (f : Objective n)
    (D U : Finset (Fin n)) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (ht : ∀ x ∈ l, validationEnd k ≤ x.1)
    (hzero : ∀ raw e, (raw,e) ∈ l → e ∈ prunedFrozenPool k f s.memory →
      e ∉ D → e ∉ U → prunedLiveTime k raw ≤ Constants.t1) :
    prunedAcceptedCharge k f s l - prunedComparatorCharge k f D s l ≤
      prunedSelectedGain k f U s l - prunedRejectedCharge k f D s l := by
  induction l generalizing s with
  | nil => simp [prunedAcceptedCharge,prunedComparatorCharge,prunedSelectedGain,prunedRejectedCharge]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := ht (raw,e) (by simp)
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have hbase' : next.memory.base ⊆ next.seen := by
      rw [(prunedUncappedObserve_pool_data k f raw s e hv).1]
      exact hbase.trans (subset_insert _ _)
    have htail := ih next hnext hbase' (fun x hx => ht x (List.mem_cons_of_mem _ hx))
      (fun raw' e' he hp => hzero raw' e' (List.mem_cons_of_mem _ he)
        (by rw [← prunedUncappedObserve_pool k f raw s e hv]; exact hp))
    have hstep :
        (if prunedObserveDecision k f raw s e then prunedArrivalPrice k f raw s.memory e else 0) -
        (if e ∈ D then prunedArrivalPrice k f raw s.memory e else 0) ≤
        (if e ∈ U ∧ prunedObserveDecision k f raw s e = true then
          f (insert e s.accepted)-f s.accepted else 0) -
        (if e ∈ D ∧ prunedObserveDecision k f raw s e = false then
          prunedArrivalPrice k f raw s.memory e else 0) := by
      cases hb : prunedObserveDecision k f raw s e
      · simp [hb]
      · have happ := prunedObserveProgram_accepted_price k f raw s e hs hbase hv hb
        have hp := happ.2
        have hg : 0 ≤ f (insert e s.accepted)-f s.accepted :=
          (prunedArrivalPrice_nonnegative k f raw s.memory e hs.scale).trans hp
        by_cases heD : e ∈ D <;> by_cases heU : e ∈ U
        · simpa [hb,heD,heU] using hg
        · simp [hb,heD,heU]
        · simpa [hb,heD,heU] using hp
        · have hearly := hzero raw e (by simp) happ.1 heD heU
          simp [hb,heD,heU,prunedArrivalPrice,hearly]
    simp only [prunedAcceptedCharge,prunedComparatorCharge,prunedSelectedGain,prunedRejectedCharge]
    change _ ≤ (if e ∈ U ∧ prunedObserveDecision k f raw s e = true then
      f (insert e s.accepted)-f s.accepted else 0) + prunedSelectedGain k f U next l - _
    linarith

theorem prunedCharges_append {n : ℕ} (k : ℕ) (f : Objective n) (D : Finset (Fin n))
    (pre post : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    prunedAcceptedCharge k f s (pre ++ post) = prunedAcceptedCharge k f s pre +
      prunedAcceptedCharge k f (prunedObserveRunList k f s pre) post ∧
    prunedComparatorCharge k f D s (pre ++ post) = prunedComparatorCharge k f D s pre +
      prunedComparatorCharge k f D (prunedObserveRunList k f s pre) post := by
  induction pre generalizing s with
  | nil => simp [prunedAcceptedCharge,prunedComparatorCharge,prunedObserveRunList]
  | cons item pre ih =>
    obtain ⟨raw,e⟩ := item
    have h := ih (prunedUncappedObserveAt k f raw s e)
    simp only [prunedObserveRunList] at h
    simp only [List.cons_append,prunedAcceptedCharge,prunedComparatorCharge,
      prunedObserveRunList,List.foldl_cons]
    constructor <;> linarith [h.1,h.2]

/-- The actual deterministic live-phase inequality in its revenue form.
No abstract rejection, gain or accounting certificate is a premise. -/
theorem pruned_actual_live_charge_comparison {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (D Q : Finset (Fin n)) (hDQ : D ⊆ Q)
    (pre post : List (ℝ × Fin n)) (hpost : (post.map Prod.snd).Nodup)
    (hdis : Disjoint (pre.map Prod.snd).toFinset (post.map Prod.snd).toFinset)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hQ : prunedFrozenPool k f s.memory = Q)
    (hA : s.accepted = ∅)
    (ht : ∀ x ∈ pre ++ post, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2) :
    let P := Q ∩ (pre.map Prod.snd).toFinset
    let U := (P \ D) ∩ ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
    f P + prunedPoolComparatorCredit f D Q P post - f U +
      prunedAcceptedCharge k f s (pre ++ post) - prunedComparatorCharge k f D s (pre ++ post) ≤
      f (prunedObserveRunList k f s (pre ++ post)).accepted := by
  let P := Q ∩ (pre.map Prod.snd).toFinset
  let U := (P \ D) ∩ ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
  let mid := prunedObserveRunList k f s pre
  let J := (D ∩ P) \ mid.accepted
  have htpre : ∀ x ∈ pre, validationEnd k ≤ x.1 :=
    fun x hx => (ht x (List.mem_append_left _ hx)).1
  have htpost : ∀ x ∈ post, validationEnd k ≤ x.1 :=
    fun x hx => (ht x (List.mem_append_right _ hx)).1
  have hm := prunedObserveRunList_live_invariant k f pre s hs hbase htpre
  have hbefore := pruned_selected_charge_comparison k f D U pre s hs hbase htpre (by
    intro raw e he hp heD heU
    by_contra hlate
    apply heU
    apply mem_inter.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨?_,?_⟩,heD⟩,?_⟩
    · simpa only [hQ] using hp
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(raw,e),he,rfl⟩)
    · exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨(raw,e), List.mem_filter.mpr ⟨he,by simpa using not_le.mp hlate⟩,rfl⟩))
  have hreject := pruned_historical_prices_le_rejected k f D J
    (sdiff_subset.trans inter_subset_left) pre s hs
    (sdiff_subset.trans (inter_subset_right.trans inter_subset_right))
    (disjoint_left.mpr (fun i hi hiA => (mem_sdiff.mp hi).2 hiA))
  have hafter := pruned_actual_charge_comparison k f D post mid hm.1 hm.2.1 htpost
  have hmain := pruned_actual_live_comparison k f hf hn D Q hDQ pre post hpost hdis s hs hbase hQ hA ht
  have happ := prunedCharges_append k f D pre post s
  dsimp only at hmain ⊢
  change (∑ i ∈ (D ∩ P) \ mid.accepted, prunedHistoricalPrice k f s pre i) ≤ _ at hreject
  linarith [happ.1,happ.2]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedEarlyExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- No arrival in the free early phase incurs an accepted or comparator charge. -/
theorem prunedCharges_early_zero {n : ℕ} (k : ℕ) (f : Objective n) (D : Finset (Fin n))
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : ∀ x ∈ l, prunedLiveTime k x.1 ≤ Constants.t1) :
    prunedAcceptedCharge k f s l = 0 ∧ prunedComparatorCharge k f D s l = 0 := by
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hearly := ht (raw,e) (by simp)
    have htail := ih (prunedUncappedObserveAt k f raw s e) (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    simp only [prunedAcceptedCharge,prunedComparatorCharge,prunedArrivalPrice,
      hearly,true_or,↓reduceIte,ite_self,htail.1,htail.2,add_zero,and_self]

theorem prunedObserveRunList_scale {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    (prunedObserveRunList k f s l).memory.scale = s.memory.scale := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    exact (ih (prunedUncappedObserveAt k f raw s e)).trans (prunedUncappedObserve_scale k f raw s e)

/-- The implemented queue is empty at the end of the early live phase,
including the case of no early arrivals. -/
theorem prunedObserveRunList_early_queue {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (ht : ∀ x ∈ l, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1) :
    (prunedObserveRunList k f s l).memory.queue = 0 ∧
      (prunedObserveRunList k f s l).memory.lastTime ≤ Constants.t1 := by
  induction l generalizing s with
  | nil => exact ⟨hQ,hT⟩
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hv := (ht (raw,e) (by simp)).1
    have hearly := (ht (raw,e) (by simp)).2
    let next := prunedUncappedObserveAt k f raw s e
    have hQ' : next.memory.queue = 0 := by
      have h := prunedObserveProgram_queue_live k f raw s.memory (insert e s.seen) s.accepted e hv
      change ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
        (fun S => f S.val)).1.queue = 0
      simpa only [not_lt.mpr hearly,false_and,and_false,↓reduceIte,prunedQueueBefore,hearly] using h
    have hT' : next.memory.lastTime ≤ Constants.t1 := by
      rw [prunedUncappedObserve_lastTime k f raw s e hv]
      exact hearly
    exact ih next hQ' hT' (fun x hx => ht x (List.mem_cons_of_mem _ hx))

/-- The accepted-price ledger for the entire live execution is exactly the
queue revenue after t1, initialized by the actual early execution. -/
theorem prunedAcceptedCharge_full_queueRevenue {n : ℕ} (k : ℕ) (f : Objective n)
    (early late : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hearly : ∀ x ∈ early, prunedLiveTime k x.1 ≤ Constants.t1)
    (hlate : PrunedLateTimes k
      (max Constants.t1 (prunedObserveRunList k f s early).memory.lastTime) late) :
    let mid := prunedObserveRunList k f s early
    prunedAcceptedCharge k f s (early ++ late) =
      queueRevenue (s.memory.scale/k) (prunedLambda k) (Constants.sigma*k)
        mid.memory.queue (prunedQueueEvents k f mid late) := by
  have happ := (prunedCharges_append k f ∅ early late s).1
  rw [(prunedCharges_early_zero k f ∅ early s hearly).1,zero_add] at happ
  rw [happ,prunedAcceptedCharge_eq_queueRevenue k f late _ hlate,
    prunedObserveRunList_scale k f early s]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.QueueDrain -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Set

/-- Exact potential loss along an unreflected affine drain. -/
theorem queuePotential_affine_drain (scale lam rate q elapsed : ℝ) (hlam : lam ≠ 0) :
    rate*(∫ t in 0..elapsed, queuePrice scale lam (q-rate*t)) =
      queuePotential scale lam q-queuePotential scale lam (q-rate*elapsed) := by
  have hd (t : ℝ) : HasDerivAt (fun t => queuePotential scale lam (q-rate*t))
      (-rate*queuePrice scale lam (q-rate*t)) t := by
    have h := (queuePotential_hasDerivAt scale lam (q-rate*t) hlam).comp t
      ((hasDerivAt_const t q).sub ((hasDerivAt_id t).const_mul rate))
    convert h using 1 <;> first | rfl | ring
  have hc : Continuous (fun t => -rate*queuePrice scale lam (q-rate*t)) := by
    unfold queuePrice
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 elapsed)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mul_zero, sub_zero] at h
  linarith

theorem queuePrice_reflected_continuous (scale lam rate q : ℝ) :
    Continuous (fun t => queuePrice scale lam (max 0 (q-rate*t))) := by
  unfold queuePrice
  fun_prop

/-- The reflected queue loses potential at exactly rate times price, including
when the queue has drained to zero. The endpoint need not precede reflection. -/
theorem queuePotential_reflected_drain (scale lam rate q elapsed : ℝ)
    (hlam : lam ≠ 0) (hrate : 0 ≤ rate) (hq : 0 ≤ q) (helapsed : 0 ≤ elapsed) :
    rate*(∫ t in 0..elapsed, queuePrice scale lam (max 0 (q-rate*t))) =
      queuePotential scale lam q-queuePotential scale lam (max 0 (q-rate*elapsed)) := by
  by_cases hr : rate = 0
  · simp [hr, max_eq_right hq]
  have hrpos : 0 < rate := lt_of_le_of_ne hrate (Ne.symm hr)
  have hb : 0 ≤ q/rate := div_nonneg hq hrate
  have hcancel : q-rate*(q/rate) = 0 := by field_simp [hr]; ring
  have before (d : ℝ) (hd : 0 ≤ d) (hdb : d ≤ q/rate) :
      rate*(∫ t in 0..d, queuePrice scale lam (max 0 (q-rate*t))) =
        queuePotential scale lam q-queuePotential scale lam (q-rate*d) := by
    have heq : (∫ t in 0..d, queuePrice scale lam (max 0 (q-rate*t))) =
        ∫ t in 0..d, queuePrice scale lam (q-rate*t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hd] at ht
      have hmul : rate*t ≤ q := by
        have h := (le_div_iff₀ hrpos).mp (ht.2.trans hdb)
        nlinarith
      dsimp only
      rw [max_eq_right (sub_nonneg.mpr hmul)]
    rw [heq]
    exact queuePotential_affine_drain scale lam rate q d hlam
  by_cases hd : elapsed ≤ q/rate
  · have hmul : rate*elapsed ≤ q := by
      have h := (le_div_iff₀ hrpos).mp hd
      nlinarith
    rw [max_eq_right (sub_nonneg.mpr hmul)]
    exact before elapsed helapsed hd
  · have hbe : q/rate ≤ elapsed := le_of_not_ge hd
    have hmul : q ≤ rate*elapsed := by
      have h := (div_le_iff₀ hrpos).mp hbe
      nlinarith
    have hzero : (∫ t in q/rate..elapsed, queuePrice scale lam (max 0 (q-rate*t))) = 0 := by
      calc
        _ = ∫ _t in q/rate..elapsed, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hbe] at ht
          have hmul : q ≤ rate*t := by
            have h := (div_le_iff₀ hrpos).mp ht.1
            nlinarith
          dsimp only
          rw [max_eq_left (sub_nonpos.mpr hmul), queuePrice_zero]
        _ = 0 := by simp
    have hc := queuePrice_reflected_continuous scale lam rate q
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 (q/rate)) (hc.intervalIntegrable (q/rate) elapsed)
    rw [hzero, add_zero] at hadd
    rw [← hadd, max_eq_left (sub_nonpos.mpr hmul)]
    have h := before (q/rate) hb le_rfl
    simpa only [hcancel, queuePotential_zero] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.QueueDrainInterval -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- Reflected-drain accounting on an arbitrary physical time interval. -/
theorem queuePotential_reflected_interval (scale lam rate q a b : ℝ)
    (hlam : lam ≠ 0) (hrate : 0 ≤ rate) (hq : 0 ≤ q) (hab : a ≤ b) :
    rate*(∫ t in a..b, queuePrice scale lam (max 0 (q-rate*(t-a)))) =
      queuePotential scale lam q-queuePotential scale lam (max 0 (q-rate*(b-a))) := by
  have he := intervalIntegral.integral_comp_sub_right
    (f := fun t => queuePrice scale lam (max 0 (q-rate*t))) (a := a) (b := b) a
  simp only [sub_self] at he
  rw [he]
  exact queuePotential_reflected_drain scale lam rate q (b-a) hlam hrate hq (sub_nonneg.mpr hab)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.IntegrablePath -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- A finite path is interval integrable, and its integral is the sum of the
state integrals between arrivals. Endpoints and timestamp ties are
handled by open-interval congruence. The state integrands may be discontinuous
(e.g. chi has a jump at zeta), provided they are interval integrable. -/
theorem pathIntegral_eq_integral_of_integrable {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H : State → ℝ → ℝ) (hH : ∀ q s t, IntervalIntegrable (H q) volume s t) (T : ℝ)
    (q : State) (s : ℝ) (l : List E) (hsT : s ≤ T)
    (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (ht : ∀ i ∈ l, s ≤ times i ∧ times i ≤ T) :
    IntervalIntegrable (fun u => H (pathAt step times q l u) u) volume s T ∧
    pathIntegral step times H T q s l = ∫ u in s..T, H (pathAt step times q l u) u := by
  induction l generalizing q s with
  | nil => exact ⟨hH q s T,rfl⟩
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hi := ht i (by simp)
    have htail := ih (step q i) (times i) hi.2 hs.2
      (fun j hj => ⟨hs.1 j hj, (ht j (by simp [hj])).2⟩)
    have hleft : (Set.Ioo s (times i)).EqOn (H q)
        (fun u => H (pathAt step times q (i::l) u) u) := by
      intro u hu
      simp [pathAt, not_le.mpr hu.2]
    have hright : (Set.Ioo (times i) T).EqOn
        (fun u => H (pathAt step times (step q i) l u) u)
        (fun u => H (pathAt step times q (i::l) u) u) := by
      intro u hu
      simp [pathAt, hu.1.le]
    have hli : IntervalIntegrable (fun u => H (pathAt step times q (i::l) u) u) volume s (times i) :=
      (hH q s (times i)).congr_uIoo (by simpa only [Set.uIoo_of_le hi.1] using hleft)
    have hri : IntervalIntegrable (fun u => H (pathAt step times q (i::l) u) u) volume (times i) T :=
      htail.1.congr_uIoo (by simpa only [Set.uIoo_of_le hi.2] using hright)
    refine ⟨hli.trans hri, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hli hri]
    simp only [pathIntegral]
    rw [htail.2, intervalIntegral.integral_congr_Ioo_of_le hi.1 hleft,
      intervalIntegral.integral_congr_Ioo_of_le hi.2 hright]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedDrainIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

noncomputable def prunedDrainIntegrand {n : ℕ} (k : ℕ) (scale : ℝ)
    (q : ExecutionState (prunedQueryPolicy n k).toPolicy) (t : ℝ) : ℝ :=
  queuePrice scale (prunedLambda k)
    (max 0 (q.memory.queue-Constants.sigma*k*(t-max Constants.t1 q.memory.lastTime)))

noncomputable def prunedTerminalDrain {n : ℕ} (k : ℕ) (scale : ℝ)
    (q : ExecutionState (prunedQueryPolicy n k).toPolicy) (T : ℝ) : ℝ :=
  queuePotential scale (prunedLambda k) q.memory.queue -
    queuePotential scale (prunedLambda k)
      (max 0 (q.memory.queue-Constants.sigma*k*(T-max Constants.t1 q.memory.lastTime)))

/-- The generated queue drain, including the final idle interval, is exactly
the path integral of the implemented reflected queue's price. -/
theorem pruned_actual_drain_pathIntegral {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (scale : ℝ) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l)
    (hT : max Constants.t1 s.memory.lastTime ≤ Constants.t2) :
    queueDrainTotal scale (prunedLambda k) (Constants.sigma*k) s.memory.queue (prunedQueueEvents k f s l) +
      prunedTerminalDrain k scale (prunedObserveRunList k f s l) Constants.t2 =
    (Constants.sigma*k)*pathIntegral
      (fun q (item : ℝ × Fin n) => prunedUncappedObserveAt k f item.1 q item.2)
      (fun item => prunedLiveTime k item.1) (prunedDrainIntegrand k scale)
      Constants.t2 s (max Constants.t1 s.memory.lastTime) l := by
  have hrate : 0 ≤ Constants.sigma*(k : ℝ) :=
    mul_nonneg (by norm_num [Constants.sigma]) (Nat.cast_nonneg _)
  have hlam := (prunedLambda_pos k hk).ne'
  induction l generalizing s with
  | nil =>
    simpa only [queueDrainTotal, prunedQueueEvents, prunedObserveRunList, List.foldl_nil,
      zero_add, pathIntegral, prunedTerminalDrain, prunedDrainIntegrand] using
      (queuePotential_reflected_interval scale (prunedLambda k) (Constants.sigma*k)
        s.memory.queue (max Constants.t1 s.memory.lastTime) Constants.t2 hlam hrate hs.queue hT).symm
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv,hafter,horder,hupper,htail⟩ := ht
    let next := prunedUncappedObserveAt k f raw s e
    have hnext := (prunedUncappedObserve_invariant k f raw s e hs).1
    have htime : next.memory.lastTime = prunedLiveTime k raw :=
      prunedUncappedObserve_lastTime k f raw s e hv
    have htail' : PrunedLateTimes k (max Constants.t1 next.memory.lastTime) l := by
      rw [htime, max_eq_right hafter.le]
      exact htail
    have hT' : max Constants.t1 next.memory.lastTime ≤ Constants.t2 := by
      rw [htime, max_eq_right hafter.le]
      exact hupper
    have htail := ih next hnext htail' hT'
    have hqueue : next.memory.queue = queueUpdate (Constants.sigma*k) s.memory.queue
        (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e) :=
      prunedObserveProgram_queue_update k f raw s.memory (insert e s.seen) s.accepted e hv hafter
    have hfirst := queuePotential_reflected_interval scale (prunedLambda k) (Constants.sigma*k)
      s.memory.queue (max Constants.t1 s.memory.lastTime) (prunedLiveTime k raw)
      hlam hrate hs.queue horder
    change (Constants.sigma*k)*(∫ u in max Constants.t1 s.memory.lastTime..prunedLiveTime k raw,
      prunedDrainIntegrand k scale s u) = _ at hfirst
    simp only [prunedQueueEvents, queueDrainTotal, prunedObserveRunList, List.foldl_cons, pathIntegral]
    change _ + _ + prunedTerminalDrain k scale (prunedObserveRunList k f next l) Constants.t2 = _
    rw [← hqueue]
    rw [htime, max_eq_right hafter.le] at htail
    change queueDrainTotal scale (prunedLambda k) (Constants.sigma*k) next.memory.queue
      (prunedQueueEvents k f next l) + prunedTerminalDrain k scale (prunedObserveRunList k f next l) Constants.t2 = _ at htail
    dsimp only [prunedNormalEvent] at *
    linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedDrainPath -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

theorem PrunedLateTimes.order_bounds {n : ℕ} (k : ℕ) (previous : ℝ)
    (l : List (ℝ × Fin n)) (ht : PrunedLateTimes k previous l) :
    l.Pairwise (fun i j => prunedLiveTime k i.1 ≤ prunedLiveTime k j.1) ∧
      ∀ item ∈ l, previous ≤ prunedLiveTime k item.1 ∧ prunedLiveTime k item.1 ≤ Constants.t2 := by
  induction l generalizing previous with
  | nil => exact ⟨.nil, by simp⟩
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hv,ha,ho,hu,ht⟩ := ht
    have htail := ih (prunedLiveTime k raw) ht
    refine ⟨List.pairwise_cons.mpr ⟨fun j hj => (htail.2 j hj).1, htail.1⟩, ?_⟩
    intro item hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨ho,hu⟩
    · exact ⟨ho.trans (htail.2 item hi).1, (htail.2 item hi).2⟩

/-- Exact continuous drain integral along the actual observation-program
state path, including the final idle interval through t2. -/
theorem pruned_actual_drain_integral {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (scale : ℝ) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l)
    (hT : max Constants.t1 s.memory.lastTime ≤ Constants.t2) :
    queueDrainTotal scale (prunedLambda k) (Constants.sigma*k) s.memory.queue (prunedQueueEvents k f s l) +
      prunedTerminalDrain k scale (prunedObserveRunList k f s l) Constants.t2 =
    (Constants.sigma*k)*(∫ t in max Constants.t1 s.memory.lastTime..Constants.t2,
      prunedDrainIntegrand k scale
        (pathAt (fun q (item : ℝ × Fin n) => prunedUncappedObserveAt k f item.1 q item.2)
          (fun item => prunedLiveTime k item.1) s l t) t) := by
  have hsort := PrunedLateTimes.order_bounds k _ l ht
  have hH (q : ExecutionState (prunedQueryPolicy n k).toPolicy) (a b : ℝ) :
      IntervalIntegrable (prunedDrainIntegrand k scale q) volume a b := by
    apply Continuous.intervalIntegrable
    unfold prunedDrainIntegrand queuePrice
    fun_prop
  have hint := pathIntegral_eq_integral_of_integrable
    (fun q (item : ℝ × Fin n) => prunedUncappedObserveAt k f item.1 q item.2)
    (fun item => prunedLiveTime k item.1) (prunedDrainIntegrand k scale) hH Constants.t2 s
    (max Constants.t1 s.memory.lastTime) l hT hsort.1 hsort.2
  rw [← hint.2]
  exact pruned_actual_drain_pathIntegral k hk f scale l s hs ht hT

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedRevenueIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Continuous queue-revenue inequality for the actual uncapped observation
program, including all idle time through t2. The generated-event potential
identity and its drain integral interpretation are both proved, not assumed. -/
theorem pruned_actual_revenue_integral {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (l : List (ℝ × Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (hQ : s.memory.queue = 0)
    (ht : PrunedLateTimes k (max Constants.t1 s.memory.lastTime) l)
    (hT : max Constants.t1 s.memory.lastTime ≤ Constants.t2) :
    let scale := s.memory.scale/k
    let events := prunedQueueEvents k f s l
    let revenue := queueRevenue scale (prunedLambda k) (Constants.sigma*k) s.memory.queue events
    (Constants.sigma*k)*(∫ t in max Constants.t1 s.memory.lastTime..Constants.t2,
      prunedDrainIntegrand k scale
        (pathAt (fun q (item : ℝ × Fin n) => prunedUncappedObserveAt k f item.1 q item.2)
          (fun item => prunedLiveTime k item.1) s l t) t) -
      queueJumpError (prunedLambda k)*(revenue+(queueCount events : ℝ)*scale) ≤ revenue := by
  dsimp only
  have h := pruned_actual_potential_identity k f l s ht
  have hd := pruned_actual_drain_integral k hk f (s.memory.scale/k) l s hs ht hT
  have hp := queuePotential_nonnegative (s.memory.scale/k) (prunedLambda k)
    (max 0 ((prunedObserveRunList k f s l).memory.queue-Constants.sigma*k*
      (Constants.t2-max Constants.t1 (prunedObserveRunList k f s l).memory.lastTime)))
    (div_nonneg hs.scale (Nat.cast_nonneg _)) (prunedLambda_pos k hk)
  dsimp only at h
  rw [hQ, queuePotential_zero] at h
  unfold prunedTerminalDrain at hd
  rw [hQ] at hd ⊢
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedFullRevenue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Every early event has already executed at a later observation time. -/
theorem pathAt_append_of_all_le {E α : Type*} (step : α → E → α) (times : E → ℝ)
    (early late : List E) (q : α) (u : ℝ) (ht : ∀ e ∈ early, times e ≤ u) :
    pathAt step times q (early++late) u = pathAt step times (early.foldl step q) late u := by
  induction early generalizing q with
  | nil => rfl
  | cons e early ih =>
    simp only [List.cons_append, pathAt, if_pos (ht e (by simp)), List.foldl_cons]
    exact ih _ (fun j hj => ht j (by simp [hj]))

noncomputable def prunedFullPricePath {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (l : List (ℝ × Fin n)) (t : ℝ) : ℝ :=
  let q := pathAt (fun q (item : ℝ × Fin n) => prunedUncappedObserveAt k f item.1 q item.2)
    (fun item => prunedLiveTime k item.1) s l t
  prunedPrice k s.memory.scale (prunedQueueBefore k q.memory t)

/-- Continuous revenue accounting for the entire live stream. The early
state is computed by the actual observations and is allowed to depend on
all early timestamps; it is not treated as independent random input. -/
theorem pruned_full_live_revenue {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (early late : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hearly : ∀ x ∈ early, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1)
    (hlate : PrunedLateTimes k (max Constants.t1 (prunedObserveRunList k f s early).memory.lastTime) late) :
    IntervalIntegrable (prunedFullPricePath k f s (early++late)) volume Constants.t1 Constants.t2 ∧
    (Constants.sigma*k)*(∫ t in Constants.t1..Constants.t2, prunedFullPricePath k f s (early++late) t) -
      queueJumpError (prunedLambda k)*(prunedAcceptedCharge k f s (early++late)+
        (queueCount (prunedQueueEvents k f (prunedObserveRunList k f s early) late) : ℝ)*(s.memory.scale/k)) ≤
        prunedAcceptedCharge k f s (early++late) := by
  let mid := prunedObserveRunList k f s early
  have hmid : PrunedStateInvariant f mid := by
    have aux : ∀ (l : List (ℝ × Fin n)) (q : ExecutionState (prunedQueryPolicy n k).toPolicy),
        PrunedStateInvariant f q → PrunedStateInvariant f (prunedObserveRunList k f q l) := by
      intro l
      induction l with
      | nil => intro q hq; exact hq
      | cons item l ih =>
        intro q hq
        exact ih _ (prunedUncappedObserve_invariant k f item.1 q item.2 hq).1
    exact aux early s hs
  have hmQ := prunedObserveRunList_early_queue k f early s hQ hT hearly
  have hmTime : max Constants.t1 mid.memory.lastTime = Constants.t1 := max_eq_left hmQ.2
  have hmScale : mid.memory.scale = s.memory.scale := prunedObserveRunList_scale k f early s
  have h12 : Constants.t1 ≤ Constants.t2 := by norm_num [Constants.t1,Constants.t2]
  have hrev := pruned_actual_revenue_integral k hk f late mid hmid hmQ.1 hlate
    (by rw [hmTime]; exact h12)
  dsimp only at hrev
  rw [hmTime,hmScale] at hrev
  have hcharge := prunedAcceptedCharge_full_queueRevenue k f early late s
    (fun x hx => (hearly x hx).2) hlate
  dsimp only at hcharge
  rw [← hcharge] at hrev
  let step := fun (q : ExecutionState (prunedQueryPolicy n k).toPolicy) (item : ℝ × Fin n) =>
    prunedUncappedObserveAt k f item.1 q item.2
  let times := fun item : ℝ × Fin n => prunedLiveTime k item.1
  let H := fun t => prunedDrainIntegrand k (s.memory.scale/k) (pathAt step times mid late t) t
  have hsort := PrunedLateTimes.order_bounds k _ late hlate
  have hpath := pathIntegral_eq_integral_of_integrable step times (prunedDrainIntegrand k (s.memory.scale/k))
    (fun q a b => (show Continuous (prunedDrainIntegrand k (s.memory.scale/k) q) from by
      unfold prunedDrainIntegrand queuePrice; fun_prop).intervalIntegrable a b)
    Constants.t2 mid (max Constants.t1 mid.memory.lastTime) late (by rw [hmTime]; exact h12) hsort.1 hsort.2
  rw [hmTime] at hpath
  have hH : IntervalIntegrable H volume Constants.t1 Constants.t2 := hpath.1
  have heq : (Set.Ioo Constants.t1 Constants.t2).EqOn H (prunedFullPricePath k f s (early++late)) := by
    intro t ht
    dsimp only [prunedFullPricePath]
    rw [pathAt_append_of_all_le _ _ early late s t (fun x hx => (hearly x hx).2.trans ht.1.le)]
    unfold prunedQueueBefore
    simp only [not_le.mpr ht.1, ↓reduceIte]
    rfl
  have hi := hH.congr_uIoo (by simpa only [Set.uIoo_of_le h12] using heq)
  refine ⟨hi, ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le h12 heq]
  exact hrev

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Hazard -/
section
/-! Exact arrival-hazard integration for the revenue step in `lem:pruned`.
Predictability is expressed by invariance when a currently unarrived element's
clock is changed to any other unarrived time. The deleted-coordinate price
may otherwise depend arbitrarily on the remaining independent randomness. -/
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Set

/-- Integrating a constant price over the uniform survival event cancels the
uniform arrival hazard. The horizon stays strictly below one. -/
theorem uniform_hazard_tail (t z : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ u, if t ≤ u then z/(1-t) else 0 ∂unitLaw) = z := by
  change (∫ u, (Ici t).indicator (fun _ => z/(1-t)) u ∂unitLaw) = z
  rw [unit_integral_suffix _ t ht0 ht1.le, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [ne_of_gt (show 0 < 1-t by linarith)]

/-- Single-coordinate arrival/hazard equality for a deleted-run price `G`.
All regularity obligations are explicit. No nonnegativity or independence
between the remaining coordinates is assumed; only the singled-out clock
is uniform and independent of their joint law. -/
theorem deleted_coordinate_hazard {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (G : Ω × ℝ → ℝ) (T : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hG : Integrable (timeWindow T G) (ν.prod unitLaw))
    (hH : ∀ t ∈ Icc 0 T, Integrable
      (fun x : Ω × ℝ => if t ≤ x.2 then G (x.1,t)/(1-t) else 0) (ν.prod unitLaw)) :
    (∫ x, timeWindow T G x ∂ν.prod unitLaw) =
      ∫ t in 0..T, ∫ x : Ω × ℝ,
        (if t ≤ x.2 then G (x.1,t)/(1-t) else 0) ∂ν.prod unitLaw := by
  calc
    _ = ∫ ω, (∫ t in 0..T, G (ω,t)) ∂ν := by
      rw [integral_prod _ hG]
      apply integral_congr_ae
      filter_upwards with ω
      exact timeWindow_integral T hT0 hT1.le G ω
    _ = ∫ t in 0..T, ∫ ω, G (ω,t) ∂ν := timeWindow_fubini ν T hT0 hT1.le G hG
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT0] at ht
      dsimp only
      rw [integral_prod _ (hH t ht)]
      apply integral_congr_ae
      filter_upwards with ω
      exact (uniform_hazard_tail t (G (ω,t)) ht.1 (ht.2.trans_lt hT1)).symm

/-- The price at time `t` cannot inspect the current element's clock while
that clock lies at or after `t`. This is the coordinate-deletion form of the
predictability assumption used in the paper's arrival-rate calculation. -/
def CoordinatePredictable {Ω : Type*} (price : Ω × ℝ → ℝ → ℝ)
    (deleted : Ω × ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ (ω : Ω) (u t : ℝ), t ∈ Icc 0 T → t ≤ u → price (ω,u) t = deleted (ω,t)

/-- `lem:pruned`, exact one-coordinate hazard identity:
`E[price at arrival; arrival≤T] = ∫₀ᵀ E[price(t)·1_{not yet arrived}/(1-t)]dt`.
The equality is proved under explicit coordinate predictability and product
integrability hypotheses. It does not assert that a particular policy has
already been shown to satisfy these hypotheses. -/
theorem predictable_coordinate_hazard {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (price : Ω × ℝ → ℝ → ℝ) (deleted : Ω × ℝ → ℝ)
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hpred : CoordinatePredictable price deleted T)
    (hG : Integrable (timeWindow T deleted) (ν.prod unitLaw))
    (hH : ∀ t ∈ Icc 0 T, Integrable
      (fun x : Ω × ℝ => if t ≤ x.2 then price x t/(1-t) else 0) (ν.prod unitLaw)) :
    (∫ x, timeWindow T (fun x => price x x.2) x ∂ν.prod unitLaw) =
      ∫ t in 0..T, ∫ x : Ω × ℝ,
        (if t ≤ x.2 then price x t/(1-t) else 0) ∂ν.prod unitLaw := by
  have hArr : timeWindow T (fun x : Ω × ℝ => price x x.2) = timeWindow T deleted := by
    funext x
    by_cases hx : 0 ≤ x.2 ∧ x.2 ≤ T
    · simp only [timeWindow, hx, ↓reduceIte]
      exact hpred x.1 x.2 x.2 hx le_rfl
    · simp [timeWindow, hx]
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x : Ω × ℝ => if t ≤ x.2 then price x t/(1-t) else 0) =
      (fun x : Ω × ℝ => if t ≤ x.2 then deleted (x.1,t)/(1-t) else 0) := by
    funext x
    by_cases hx : t ≤ x.2
    · simp only [hx, ↓reduceIte, hpred x.1 x.2 t ht hx]
    · simp [hx]
  have hH' : ∀ t ∈ Icc 0 T, Integrable
      (fun x : Ω × ℝ => if t ≤ x.2 then deleted (x.1,t)/(1-t) else 0) (ν.prod unitLaw) := by
    intro t ht
    rw [← hEq t ht]
    exact hH t ht
  rw [hArr]
  calc
    _ = ∫ t in 0..T, ∫ x : Ω × ℝ,
        (if t ≤ x.2 then deleted (x.1,t)/(1-t) else 0) ∂ν.prod unitLaw :=
      deleted_coordinate_hazard ν deleted T hT0 hT1 hG hH'
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT0] at ht
      dsimp only
      rw [hEq t ht]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PredictablePrefix -/
section
/-! Exact strict-prefix predictability of finite chronological state folds.
The selected clock never occurs in the prefix while it is still unarrived.
The argument is pointwise, including timestamp ties. -/
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def chronologicalPrefix {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) : α :=
  (timedArrivals (S.filter (fun i => times i < t)) times).foldl
    (fun q i => step (times i) q i) initial

theorem chronologicalFold_congr {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (times times' : Fin n → ℝ) (l : List (Fin n))
    (h : ∀ i ∈ l, times i = times' i) :
    l.foldl (fun q i => step (times i) q i) initial =
      l.foldl (fun q i => step (times' i) q i) initial := by
  induction l generalizing initial with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [h i (by simp)]
    exact ih _ (fun j hj => h j (by simp [hj]))

/-- Any functional of the state before t is unchanged by deleting an element
whose clock is at least t. Neither injectivity nor monotonicity is needed. -/
theorem chronologicalPrefix_unarrived {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (i : Fin n) (u t : ℝ)
    (htu : t ≤ u) :
    chronologicalPrefix step initial S (Function.update times i u) t =
      chronologicalPrefix step initial (S.erase i) times t := by
  classical
  have hset : S.filter (fun j => Function.update times i u j < t) =
      (S.erase i).filter (fun j => times j < t) := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [not_lt.mpr htu]
    · simp [hji, Function.update_of_ne hji]
  have htime : ∀ j ∈ (S.erase i).filter (fun j => times j < t),
      Function.update times i u j = times j := by
    intro j hj
    exact Function.update_of_ne (mem_erase.mp (mem_filter.mp hj).1).1 _ _
  unfold chronologicalPrefix
  rw [hset, timedArrivals_eq_of_eqOn _ _ _ htime]
  apply chronologicalFold_congr
  intro j hj
  exact htime j ((mem_timedArrivals _ _ _).mp hj)

/-- The exact coordinate-predictability premise of the uniform hazard
identity for any state-based price on a chronological prefix. -/
theorem chronologicalPrefix_predictable {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (S : Finset (Fin n)) (i : Fin n) (price : α → ℝ → ℝ) (T : ℝ) :
    CoordinatePredictable
      (fun x : (Fin n → ℝ) × ℝ => fun t =>
        price (chronologicalPrefix step initial S (Function.update x.1 i x.2) t) t)
      (fun x : (Fin n → ℝ) × ℝ =>
        price (chronologicalPrefix step initial (S.erase i) x.1 x.2) x.2) T := by
  intro times u t _ htu
  dsimp only
  rw [chronologicalPrefix_unarrived step initial S times i u t htu]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrefixPathIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- With distinct timestamps, sorting the observed set is exactly filtering
the full chronological execution. This connects canonical strict prefixes
to the actual run; the uniform timestamp law satisfies distinctness a.e. -/
theorem chronologicalPrefix_eq_fold_filter {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) (hinj : Function.Injective times) :
    chronologicalPrefix step initial S times t =
      ((timedArrivals S times).filter (fun i => times i < t)).foldl
        (fun q i => step (times i) q i) initial := by
  unfold chronologicalPrefix
  rw [timedArrivals_filter S times hinj]

/-- Finite integration of the actual chronological strict prefix. Arrival
endpoints have zero measure, so the price may use the state strictly before
an arrival while the finite path uses right-closed transitions. -/
theorem chronologicalPrefix_pathIntegral {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (H : α → ℝ → ℝ) (hH : ∀ q a b, IntervalIntegrable (H q) volume a b)
    (a T : ℝ) (haT : a ≤ T) (ht : ∀ i ∈ S, a ≤ times i ∧ times i ≤ T) :
    IntervalIntegrable (fun t => H (chronologicalPrefix step initial S times t) t) volume a T ∧
      pathIntegral (fun q i => step (times i) q i) times H T initial a (timedArrivals S times) =
        ∫ t in a..T, H (chronologicalPrefix step initial S times t) t := by
  have h := pathIntegral_eq_integral_of_integrable (fun q i => step (times i) q i) times H hH T initial a
    (timedArrivals S times) haT (timedArrivals_sorted S times)
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
  have hne : ∀ᵐ t : ℝ ∂volume, ∀ i : Fin n, t ≠ times i :=
    Filter.eventually_all.mpr (fun i => volume.ae_ne (times i))
  have heq : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc a T →
      H (pathAt (fun q i => step (times i) q i) times initial (timedArrivals S times) t) t =
        H (chronologicalPrefix step initial S times t) t := by
    filter_upwards [hne] with t hne _
    rw [pathAt_eq_fold_filter _ _ _ _ (timedArrivals_sorted S times),
      chronologicalPrefix_eq_fold_filter step initial S times t hinj]
    have hfilter : (timedArrivals S times).filter (fun i => times i ≤ t) =
        (timedArrivals S times).filter (fun i => times i < t) := by
      apply List.filter_congr
      intro i _
      have hiff : times i ≤ t ↔ times i < t :=
        ⟨fun h => lt_of_le_of_ne h (hne i).symm, le_of_lt⟩
      simp only [hiff]
    rw [hfilter]
  exact ⟨h.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr heq),
    h.2.trans (intervalIntegral.integral_congr_ae heq)⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.ChronologicalLedger -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

noncomputable def chronologicalLedger {E α : Type*} (step : α → E → α)
    (gain : α → E → ℝ) : α → List E → ℝ
  | _, [] => 0
  | q, e::l => gain q e+chronologicalLedger step gain (step q e) l

/-- Every finite state-dependent charge is exactly the sum of its charge at
the actual strict-prefix state. Strict chronological order fixes the history
at each arrival without imposing any property on the transition or charge. -/
theorem chronologicalLedger_eq_prefix_sum {E α : Type*} (step : α → E → α)
    (gain : α → E → ℝ) (times : E → ℝ) (initial : α) (l : List E)
    (hsort : l.Pairwise (fun i j => times i < times j)) :
    chronologicalLedger step gain initial l =
      (l.map (fun e => gain ((l.filter (fun j => times j < times e)).foldl step initial) e)).sum := by
  induction l generalizing initial with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hsort
    have hnil : (e::l).filter (fun j => times j < times e) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp
      · simpa only [decide_eq_true_eq] using not_lt.mpr (hhead j hj).le
    have heq : l.map (fun j => gain (((e::l).filter (fun x => times x < times j)).foldl step initial) j) =
        l.map (fun j => gain ((l.filter (fun x => times x < times j)).foldl step (step initial e)) j) := by
      apply List.map_congr_left
      intro j hj
      simp only [List.filter_cons, hhead j hj, decide_true, ↓reduceIte, List.foldl_cons]
    simp only [chronologicalLedger, List.map_cons, List.sum_cons, hnil, List.foldl_nil]
    rw [heq, ih (step initial e) htail]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedProcessRegularity -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

noncomputable def prunedUncappedObserveState {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (q : PrunedMemory n) (seen accepted : Finset (Fin n)) (e : Fin n) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  let out := (prunedObserveProgram k raw q seen accepted e).eval (fun S => f S.val)
  ⟨out.1, seen, if out.2 then insert e accepted else accepted⟩

theorem prunedUncappedObserve_regular_basic {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (q : PrunedMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n)
    (clocks : Ω → List ℝ) (queue lastTime raw : Ω → ℝ)
    (hqueue : Measurable queue) (hlast : Measurable lastTime) (hraw : Measurable raw) :
    PrunedRegular (fun ω => prunedUncappedObserveState k f (raw ω)
      {q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω} seen accepted e) := by
  classical
  let score := f (insert e q.base ∩ seen) - q.baseValue
  let nextValue := f (insert e accepted ∩ seen)
  let gain := nextValue - q.acceptedValue
  let normal := f ({e} ∩ seen) ≤ q.scale
  let pool := 0 < score ∧ match validationThreshold k q.validation with
    | none => True
    | some threshold => keyLess threshold (score,e)
  let x : Ω → ℝ := fun ω => (raw ω-validationEnd k)/(1-validationEnd k)
  have hx : Measurable x := (hraw.sub measurable_const).div_const _
  let drained : Ω → ℝ := fun ω => if x ω ≤ Constants.t1 then 0 else
    max 0 (queue ω - Constants.sigma * k * (x ω-max Constants.t1 (lastTime ω)))
  have hdrained : Measurable drained := by
    apply Measurable.ite (measurableSet_le hx measurable_const) measurable_const
    exact measurable_const.max (hqueue.sub (measurable_const.mul
      (hx.sub (measurable_const.max hlast))))
  let price : Ω → ℝ := fun ω => prunedPrice k q.scale (drained ω)
  have hprice : Measurable price := by
    unfold price prunedPrice
    fun_prop
  let good : Ω → Prop := fun ω =>
    if x ω ≤ Constants.t1 ∨ ¬normal then 0 < gain else price ω < gain
  have hgood : MeasurableSet {ω | good ω} := by
    convert ((measurableSet_le hx (measurable_const (a := Constants.t1))).union
      (MeasurableSet.const (¬normal))).ite (MeasurableSet.const (0 < gain))
      (measurableSet_lt hprice (measurable_const (a := gain))) using 1
    ext ω
    simp only [good, Set.mem_setOf_eq, Set.ite, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    split_ifs <;> tauto
  let p : Ω → Prop := fun ω => pool ∧ x ω ≤ Constants.t2 ∧ good ω
  have hp : MeasurableSet {ω | p ω} :=
    (MeasurableSet.const pool).inter ((measurableSet_le hx measurable_const).inter hgood)
  let finalQueue : Ω → ℝ := fun ω =>
    if p ω ∧ Constants.t1 < x ω ∧ normal then drained ω+1 else drained ω
  have hfinalQueue : Measurable finalQueue :=
    Measurable.ite (hp.inter ((measurableSet_lt measurable_const hx).inter
      (MeasurableSet.const normal))) (hdrained.add measurable_const) hdrained
  have hlive : PrunedRegular (fun ω => if p ω then
      (⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω, acceptedValue := nextValue}, seen,
        insert e accepted⟩ :
          ExecutionState (prunedQueryPolicy n k).toPolicy)
      else ⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω},
        seen, accepted⟩) :=
    .ite hp (.basic {q with acceptedValue := nextValue} seen _ clocks finalQueue x hfinalQueue hx)
      (.basic q seen accepted clocks finalQueue x hfinalQueue hx)
  have hsamp : PrunedRegular (fun ω =>
      (⟨{q with clocks := clocks ω, queue := queue ω, lastTime := lastTime ω, validation := if 0 < score then (score,e) :: q.validation else q.validation},
        seen, accepted⟩ : ExecutionState (prunedQueryPolicy n k).toPolicy)) :=
    .basic {q with validation := if 0 < score then (score,e)::q.validation else q.validation}
      seen accepted clocks queue lastTime hqueue hlast
  have h := PrunedRegular.ite (measurableSet_lt hraw (measurable_const (a := validationEnd k)))
    hsamp hlive
  convert h using 1
  funext ω
  simp only [prunedUncappedObserveState, prunedObserveProgram_eval]
  by_cases hv : raw ω < validationEnd k
  · simp only [hv, ↓reduceIte, Bool.false_eq_true, false_and]
    rfl
  · simp only [hv, ↓reduceIte, decide_eq_true_eq]
    change (⟨{q with clocks := clocks ω, queue := finalQueue ω, lastTime := x ω, acceptedValue := if p ω then nextValue else q.acceptedValue},
      seen, if p ω then insert e accepted else accepted⟩ :
        ExecutionState (prunedQueryPolicy n k).toPolicy) = _
    by_cases hpp : p ω <;> simp only [hpp, ↓reduceIte, true_and, false_and]


theorem prunedUncappedObserveAt_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (e : Fin n)
    (raw : Ω → ℝ) (hraw : Measurable raw)
    {s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy} (hs : PrunedRegular s) :
    PrunedRegular (fun ω => prunedUncappedObserveAt k f (raw ω) (s ω) e) := by
  induction hs with
  | basic q seen accepted clocks queue lastTime hqueue hlast =>
    exact prunedUncappedObserve_regular_basic k f q (insert e seen) accepted e clocks
      queue lastTime raw hqueue hlast hraw
  | @ite p inst hp s t hs ht ihs iht =>
    convert PrunedRegular.ite hp ihs iht using 1
    funext ω
    by_cases h : p ω <;> simp only [h, ↓reduceIte]

theorem PrunedRegular.select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n k : ℕ}
    (q : ι → Ω → ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hq : ∀ i, PrunedRegular (q i)) (fallback : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hfb : PrunedRegular fallback) (σ : Ω → ι) (hσ : Measurable σ) :
    PrunedRegular (fun ω => q (σ ω) ω) := by
  classical
  have aux (s : Finset ι) : PrunedRegular (fun ω => if σ ω ∈ s then q (σ ω) ω else fallback ω) := by
    induction s using Finset.induction_on with
    | empty => simpa using hfb
    | @insert i s hi ih =>
      have h := PrunedRegular.ite (hσ (measurableSet_singleton i)) (hq i) ih
      convert h using 1
      funext ω
      by_cases he : σ ω = i <;> simp [he]
  simpa using aux univ

theorem PrunedRegular.queuePrice {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    {s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy} (hs : PrunedRegular s)
    (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun ω => prunedPrice k (s ω).memory.scale
      (prunedQueueBefore k (s ω).memory (t ω))) := by
  induction hs with
  | basic q seen accepted clocks queue lastTime hqueue hlast =>
    change Measurable (fun ω => prunedPrice k q.scale
      (if t ω ≤ Constants.t1 then 0 else
        max 0 (queue ω-Constants.sigma*k*(t ω-max Constants.t1 (lastTime ω)))))
    have hQ : Measurable (fun ω => if t ω ≤ Constants.t1 then 0 else
        max 0 (queue ω-Constants.sigma*k*(t ω-max Constants.t1 (lastTime ω)))) := by
      apply Measurable.ite (measurableSet_le ht measurable_const) measurable_const
      exact measurable_const.max (hqueue.sub (measurable_const.mul
        (ht.sub (measurable_const.max hlast))))
    unfold prunedPrice
    exact measurable_const.mul ((Real.measurable_exp.comp (measurable_const.mul hQ)).sub measurable_const)
  | @ite p inst hp s z hs hz ihs ihz =>
    letI : DecidablePred p := inst
    convert Measurable.ite hp ihs ihz using 1
    funext ω
    by_cases h : p ω <;> simp only [h, ↓reduceIte]
    all_goals exact inst

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazard -/
section
/-! Actual uncapped PrunedGreedy prefix and the predictable queue price used
in the arrival-hazard calculation. Training and validation state are held
fixed, as in the conditional live-phase analysis. -/
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

noncomputable def prunedLiveRawTime (k : ℕ) (t : ℝ) : ℝ :=
  validationEnd k+(1-validationEnd k)*t

theorem validationEnd_lt_one (k : ℕ) (hk : 2 ≤ k) : validationEnd k < 1 := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hv : validationFraction k < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hk1 (by norm_num)
  unfold validationEnd
  norm_num [Constants.eta] at *
  linarith

theorem prunedLiveTime_rawTime (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    prunedLiveTime k (prunedLiveRawTime k t) = t := by
  unfold prunedLiveTime prunedLiveRawTime
  have hne : 1-validationEnd k ≠ 0 := ne_of_gt (sub_pos.mpr (validationEnd_lt_one k hk))
  field_simp [hne]
  <;> ring

theorem prunedLiveRawTime_ge_validation (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    validationEnd k ≤ prunedLiveRawTime k t := by
  unfold prunedLiveRawTime
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (validationEnd_lt_one k hk).le) ht)

noncomputable def prunedLivePrefix {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  chronologicalPrefix (fun u => prunedUncappedObserveAt k f (prunedLiveRawTime k u))
    initial S times t

noncomputable def prunedPrefixPrice {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) : ℝ :=
  let q := (prunedLivePrefix k f initial S times t).memory
  prunedPrice k q.scale (prunedQueueBefore k q t)

/-- Deleting an unarrived element leaves the canonical uncapped prefix unchanged.
This identity holds even for tied clocks. -/
theorem prunedLivePrefix_unarrived {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (i : Fin n) (u t : ℝ) (htu : t ≤ u) :
    prunedLivePrefix k f initial S (Function.update times i u) t =
      prunedLivePrefix k f initial (S.erase i) times t :=
  chronologicalPrefix_unarrived _ _ _ _ _ _ _ htu

theorem prunedPrefixPrice_predictable {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (i : Fin n) (T : ℝ) :
    CoordinatePredictable
      (fun x : (Fin n → ℝ) × ℝ => prunedPrefixPrice k f initial S (Function.update x.1 i x.2))
      (fun x : (Fin n → ℝ) × ℝ => prunedPrefixPrice k f initial (S.erase i) x.1 x.2) T := by
  intro times u t _ htu
  dsimp only [prunedPrefixPrice]
  rw [prunedLivePrefix_unarrived k f initial S times i u t htu]

theorem prunedLivePrefix_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (t : Ω → ℝ) (htime : Measurable t) :
    PrunedRegular (fun ω => prunedLivePrefix k f initial S (times ω) (t ω)) := by
  have hinit : PrunedRegular (fun _ : Ω => initial) := by
    exact .basic initial.memory initial.seen initial.accepted (fun _ => initial.memory.clocks)
      (fun _ => initial.memory.queue) (fun _ => initial.memory.lastTime) measurable_const measurable_const
  have hfold (l : List (Fin n)) : PrunedRegular (fun ω =>
      l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) initial) := by
    have aux : ∀ (l : List (Fin n)) (s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy),
        PrunedRegular s → PrunedRegular (fun ω =>
          l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) (s ω)) := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons i l ih =>
        intro s hs
        exact ih _ (prunedUncappedObserveAt_regular k f i _
          (measurable_const.add (measurable_const.mul (ht i))) hs)
    exact aux l _ hinit
  have hbefore : Measurable (fun ω i => decide (times ω i < t ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (ht i) htime
  convert PrunedRegular.select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) ω =>
      ((S.filter (fun i => choice.2 i)).toList.mergeSort (fun a b => choice.1 (a,b))).foldl
        (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) initial)
    (fun _ => hfold _) (fun _ => initial) hinit
    (fun ω => ((fun ij => decide (times ω ij.1 ≤ times ω ij.2)),
      (fun i => decide (times ω i < t ω))))
    ((measurable_time_comparisons times ht).prodMk hbefore) using 1
  funext ω
  simp only [prunedLivePrefix, chronologicalPrefix, timedArrivals, decide_eq_true_eq]

/-- Joint measurability of the actual predictable price in every live clock
and the variable observation time. -/
theorem measurable_prunedPrefixPrice {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (t : Ω → ℝ) (htime : Measurable t) :
    Measurable (fun ω => prunedPrefixPrice k f initial S (times ω) (t ω)) :=
  (prunedLivePrefix_regular k f initial S times ht t htime).queuePrice t htime

/-- Exact actual-state arrival/hazard identity. Predictability is discharged
by execution; only the explicit integration bounds remain to be supplied by
the queue bound. -/
theorem prunedPrefixPrice_hazard {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (i : Fin n) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hG : Integrable (timeWindow T (fun x : (Fin n → ℝ) × ℝ =>
      prunedPrefixPrice k f initial (S.erase i) x.1 x.2)) ((uniformClocks n).prod unitLaw))
    (hH : ∀ t ∈ Set.Icc 0 T, Integrable
      (fun x : (Fin n → ℝ) × ℝ => if t ≤ x.2 then
        prunedPrefixPrice k f initial S (Function.update x.1 i x.2) t/(1-t) else 0)
        ((uniformClocks n).prod unitLaw)) :
    (∫ x, timeWindow T (fun x : (Fin n → ℝ) × ℝ =>
      prunedPrefixPrice k f initial S (Function.update x.1 i x.2) x.2) x
      ∂(uniformClocks n).prod unitLaw) =
    ∫ t in 0..T, ∫ x : (Fin n → ℝ) × ℝ,
      (if t ≤ x.2 then prunedPrefixPrice k f initial S (Function.update x.1 i x.2) t/(1-t) else 0)
      ∂(uniformClocks n).prod unitLaw :=
  predictable_coordinate_hazard _ _ _ _ hT0 hT1
    (prunedPrefixPrice_predictable k f initial S i T) hG hH

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedChargeCoordinates -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

/-- Every canonical prefix inherits the implemented observation program's
state invariant, independently of time ordering, submodularity, or the cap. -/
theorem prunedLivePrefix_invariant {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy) (hi : PrunedStateInvariant f initial)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) :
    PrunedStateInvariant f (prunedLivePrefix k f initial S times t) := by
  have aux : ∀ (l : List (Fin n)) (q : ExecutionState (prunedQueryPolicy n k).toPolicy),
      PrunedStateInvariant f q → PrunedStateInvariant f
        (l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) q i) q) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih =>
      intro q hq
      exact ih _ (prunedUncappedObserve_invariant k f _ q i hq).1
  exact aux _ initial hi

theorem prunedComparatorCharge_map {n : ℕ} (k : ℕ) (f : Objective n) (D : Finset (Fin n))
    (times : Fin n → ℝ) (l : List (Fin n))
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    prunedComparatorCharge k f D initial (l.map (fun i => (prunedLiveRawTime k (times i),i))) =
    chronologicalLedger (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) q i)
      (fun q i => if i ∈ D then prunedArrivalPrice k f (prunedLiveRawTime k (times i)) q.memory i else 0)
      initial l := by
  induction l generalizing initial with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, prunedComparatorCharge, chronologicalLedger, ih]

/-- The actual finite comparator ledger is exactly the coordinate sum of
its implemented normal-item prices at the strict-prefix state. -/
theorem prunedComparatorCharge_coordinate_sum {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S D : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times) :
    prunedComparatorCharge k f D initial
      ((timedArrivals S times).map (fun i => (prunedLiveRawTime k (times i),i))) =
    ∑ i ∈ S, if i ∈ D then prunedArrivalPrice k f (prunedLiveRawTime k (times i))
      (prunedLivePrefix k f initial S times (times i)).memory i else 0 := by
  rw [prunedComparatorCharge_map]
  have hstrict := list_strict_sorted_of_injective times hinj (timedArrivals S times)
    (timedArrivals_sorted S times) (timedArrivals_nodup S times)
  rw [chronologicalLedger_eq_prefix_sum _ _ times _ _ hstrict,
    nodup_map_sum _ (timedArrivals_nodup S times)]
  have hset : (timedArrivals S times).toFinset = S := by
    ext i
    simp only [List.mem_toFinset, mem_timedArrivals]
  rw [hset]
  apply sum_congr rfl
  intro i _
  rw [← chronologicalPrefix_eq_fold_filter
    (fun t => prunedUncappedObserveAt k f (prunedLiveRawTime k t)) initial S times (times i) hinj]
  rfl

theorem chronologicalPrefix_filter_cutoff {n : ℕ} {α : Type*}
    (step : ℝ → α → Fin n → α) (initial : α) (S : Finset (Fin n))
    (times : Fin n → ℝ) (t T : ℝ) (ht : t ≤ T) :
    chronologicalPrefix step initial (S.filter (fun i => times i ≤ T)) times t =
      chronologicalPrefix step initial S times t := by
  have hset : (S.filter (fun i => times i ≤ T)).filter (fun i => times i < t) =
      S.filter (fun i => times i < t) := by
    ext i
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.le.trans ht⟩,h.2⟩
  unfold chronologicalPrefix
  rw [hset]

/-- The actual comparator ledger through T is bounded by the all-price
arrival sum used in the proved hazard identity. Exceptional prices are zero;
no probabilistic assumption is hidden in this pointwise comparison. -/
theorem prunedComparatorCharge_le_hazard_sum {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (S D : Finset (Fin n))
    (times : Fin n → ℝ) (hinj : Function.Injective times) (T : ℝ) :
    prunedComparatorCharge k f D initial
      ((timedArrivals (S.filter (fun i => times i ≤ T)) times).map
        (fun i => (prunedLiveRawTime k (times i),i))) ≤
    ∑ i ∈ S.filter (fun i => times i ≤ T), if i ∈ D then
      prunedPrefixPrice k f initial S times (times i) else 0 := by
  rw [prunedComparatorCharge_coordinate_sum k f initial _ D times hinj]
  apply sum_le_sum
  intro i hiS
  have hit : times i ≤ T := (mem_filter.mp hiS).2
  have hpref : prunedLivePrefix k f initial (S.filter (fun j => times j ≤ T)) times (times i) =
      prunedLivePrefix k f initial S times (times i) :=
    chronologicalPrefix_filter_cutoff _ _ _ _ _ _ hit
  rw [hpref]
  split_ifs with hiD
  · unfold prunedArrivalPrice
    rw [prunedLiveTime_rawTime k hk]
    split_ifs
    · exact prunedPrice_nonnegative k _ _
        (prunedLivePrefix_invariant k f initial hi S times (times i)).scale
        (prunedQueueBefore_nonnegative k _ _)
    · rfl
  · rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPrefixPricePath -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

theorem pathAt_map_eq {E E' α : Type*} (step : α → E' → α) (times : E' → ℝ)
    (φ : E → E') (l : List E) (q : α) (t : ℝ) :
    pathAt step times q (l.map φ) t =
      pathAt (fun q e => step q (φ e)) (fun e => times (φ e)) q l t := by
  induction l generalizing q with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,pathAt]
    split_ifs
    · exact ih _
    · rfl

theorem prunedLivePrefix_scale {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) :
    (prunedLivePrefix k f initial S times t).memory.scale = initial.memory.scale := by
  have aux : ∀ (l : List (Fin n)) (q : ExecutionState (prunedQueryPolicy n k).toPolicy),
      (l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) q i) q).memory.scale = q.memory.scale := by
    intro l
    induction l with
    | nil => intro q; rfl
    | cons i l ih =>
      intro q
      exact (ih _).trans (prunedUncappedObserve_scale k f _ q i)
  exact aux _ initial

/-- At every non-arrival time before T, the full actual state-path price is
exactly the canonical strict-prefix price used in the hazard calculation. -/
theorem prunedFullPricePath_eq_prefix {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (t T : ℝ) (ht : t ≤ T) (hne : ∀ i, times i ≠ t) :
    prunedFullPricePath k f initial
      ((timedArrivals (S.filter (fun i => times i ≤ T)) times).map
        (fun i => (prunedLiveRawTime k (times i),i))) t =
      prunedPrefixPrice k f initial S times t := by
  let R := S.filter (fun i => times i ≤ T)
  have hfilter : (timedArrivals R times).filter (fun i => times i ≤ t) =
      (timedArrivals R times).filter (fun i => times i < t) := by
    apply List.filter_congr
    intro i _
    have hiff : times i ≤ t ↔ times i < t := ⟨fun h => lt_of_le_of_ne h (hne i),le_of_lt⟩
    simp only [hiff]
  unfold prunedFullPricePath
  rw [pathAt_map_eq]
  simp only [prunedLiveTime_rawTime k hk]
  rw [pathAt_eq_fold_filter _ _ _ _ (timedArrivals_sorted R times),hfilter,
    ← chronologicalPrefix_eq_fold_filter (fun u => prunedUncappedObserveAt k f (prunedLiveRawTime k u)) initial R times t hinj,
    chronologicalPrefix_filter_cutoff _ _ S times t T ht]
  change prunedPrice k initial.memory.scale (prunedQueueBefore k (prunedLivePrefix k f initial S times t).memory t) = _
  unfold prunedPrefixPrice
  dsimp only
  congr 1
  exact (prunedLivePrefix_scale k f initial S times t).symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazardBounds -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- Chronological uncapped live folds preserve the exact queue barrier, the
fixed training scale, and the latest processed live timestamp. -/
theorem prunedLiveFold_bounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (times : Fin n → ℝ) (l : List (Fin n))
    (hpair : l.Pairwise (fun i j => times i ≤ times j)) (T : ℝ)
    (hclock : ∀ i ∈ l, 0 ≤ times i ∧ times i ≤ T)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hQ : s.memory.queue ≤ epochWidth k+1)
    (hlast : s.memory.lastTime ≤ max Constants.t1 T)
    (horder : ∀ i ∈ l, s.memory.lastTime ≤ max Constants.t1 (times i)) :
    let out := l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) q i) s
    PrunedStateInvariant f out ∧ out.memory.queue ≤ epochWidth k+1 ∧
      out.memory.scale = s.memory.scale ∧ out.memory.lastTime ≤ max Constants.t1 T := by
  induction l generalizing s with
  | nil => exact ⟨hs,hQ,rfl,hlast⟩
  | cons i l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
    have hi := hclock i (by simp)
    have hv := prunedLiveRawTime_ge_validation k hk (times i) hi.1
    let next := prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) s i
    have hinv : PrunedStateInvariant f next := (prunedUncappedObserve_invariant k f _ s i hs).1
    have hqueue : next.memory.queue ≤ epochWidth k+1 :=
      prunedUncappedObserve_queue_le k (by omega) f hf hn _ s i hs hQ hv
        (by simpa only [prunedLiveTime_rawTime k hk] using horder i (by simp))
    have hnexttime : next.memory.lastTime = times i := by
      change (prunedUncappedObserveAt k f (prunedLiveRawTime k (times i)) s i).memory.lastTime = times i
      rw [prunedUncappedObserve_lastTime k f _ s i hv, prunedLiveTime_rawTime k hk]
    have hnext := ih htail (fun j hj => hclock j (by simp [hj])) next hinv hqueue
      (by rw [hnexttime]; exact hi.2.trans (le_max_right _ _))
      (fun j hj => by rw [hnexttime]; exact (hhead j hj).trans (le_max_right _ _))
    dsimp only at hnext ⊢
    simp only [List.foldl_cons]
    refine ⟨hnext.1,hnext.2.1,?_,hnext.2.2.2⟩
    exact hnext.2.2.1.trans (prunedUncappedObserve_scale k f _ s i)

/-- Actual strict prefixes have a bounded queue price on every valid clock
assignment. This deterministic bound supplies all hazard integrability. -/
theorem prunedPrefixPrice_bounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial)
    (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hclock : ∀ i ∈ S, 0 ≤ times i)
    (t : ℝ) :
    0 ≤ prunedPrefixPrice k f initial S times t ∧
      prunedPrefixPrice k f initial S times t ≤ prunedPrice k initial.memory.scale (epochWidth k+1) := by
  let R := S.filter (fun i => times i < t)
  let l := timedArrivals R times
  have hcl : ∀ i ∈ l, 0 ≤ times i ∧ times i ≤ t := by
    intro i hi
    have hm := mem_filter.mp ((mem_timedArrivals R times i).mp hi)
    exact ⟨hclock i hm.1, hm.2.le⟩
  have hb := prunedLiveFold_bounds k hk f hf hn times l (timedArrivals_sorted R times) t hcl
    initial hi hQ (hlast.trans (le_max_left _ _)) (fun _ _ => hlast.trans (le_max_left _ _))
  change PrunedStateInvariant f (prunedLivePrefix k f initial S times t) ∧
    (prunedLivePrefix k f initial S times t).memory.queue ≤ epochWidth k+1 ∧
    (prunedLivePrefix k f initial S times t).memory.scale = initial.memory.scale ∧
    (prunedLivePrefix k f initial S times t).memory.lastTime ≤ max Constants.t1 t at hb
  let q := (prunedLivePrefix k f initial S times t).memory
  have hpre : prunedQueueBefore k q t ≤ epochWidth k+1 := by
    unfold prunedQueueBefore
    split_ifs with ht
    · positivity
    · have hlast : q.lastTime ≤ t := by simpa only [max_eq_right (le_of_not_ge ht)] using hb.2.2.2
      have hel : 0 ≤ t-max Constants.t1 q.lastTime := sub_nonneg.mpr (max_le (le_of_not_ge ht) hlast)
      have hrate : 0 ≤ Constants.sigma*(k : ℝ) :=
        mul_nonneg (by norm_num [Constants.sigma]) (Nat.cast_nonneg _)
      exact max_le (by positivity) (by linarith [mul_nonneg hrate hel, hb.2.1])
  constructor
  · exact prunedPrice_nonnegative k q.scale _ hb.1.scale (prunedQueueBefore_nonnegative k q t)
  · change prunedPrice k q.scale _ ≤ _
    have hm := queuePrice_mono (q.scale/k) (prunedLambda k)
      (div_nonneg hb.1.scale (Nat.cast_nonneg _)) (prunedLambda_nonnegative k) hpre
    change prunedPrice k q.scale _ ≤ prunedPrice k q.scale _ at hm
    have hscale : q.scale = initial.memory.scale := hb.2.2.1
    simpa only [hscale] using hm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazardIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

theorem integrable_prunedPrefixPrice {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial)
    (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (t : Ω → ℝ) (htime : Measurable t)
    (hclock : ∀ᵐ ω ∂ν, ∀ i ∈ S, 0 ≤ times ω i) :
    Integrable (fun ω => prunedPrefixPrice k f initial S (times ω) (t ω)) ν := by
  apply Integrable.of_bound (measurable_prunedPrefixPrice k f initial S times ht t htime).aestronglyMeasurable
    (prunedPrice k initial.memory.scale (epochWidth k+1))
  filter_upwards [hclock] with ω hω
  have hb := prunedPrefixPrice_bounds k hk f hf hn initial hi hQ hlast S (times ω) hω (t ω)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

/-- The exact arrival-hazard identity for the actual uncapped PrunedGreedy
queue. All predictability, measurability and integrability obligations have
been discharged from the execution rules and the normal-item price barrier. -/
theorem pruned_actual_hazard {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial)
    (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (i : Fin n) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ x, timeWindow T (fun x : (Fin n → ℝ) × ℝ =>
      prunedPrefixPrice k f initial S (Function.update x.1 i x.2) x.2) x
      ∂(uniformClocks n).prod unitLaw) =
    ∫ t in 0..T, ∫ x : (Fin n → ℝ) × ℝ,
      (if t ≤ x.2 then prunedPrefixPrice k f initial S (Function.update x.1 i x.2) t/(1-t) else 0)
      ∂(uniformClocks n).prod unitLaw := by
  have hclock : ∀ᵐ x : (Fin n → ℝ) × ℝ ∂(uniformClocks n).prod unitLaw,
      ∀ j ∈ S.erase i, 0 ≤ x.1 j := by
    have h := (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae
      (uniform_timestamps_interior n)
    filter_upwards [h] with x hx
    exact fun j _ => (hx j).1
  have htimes (j : Fin n) : Measurable (fun x : (Fin n → ℝ) × ℝ => x.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hG := integrable_prunedPrefixPrice ((uniformClocks n).prod unitLaw) k hk f hf hn
    initial hi hQ hlast (S.erase i) Prod.fst htimes Prod.snd measurable_snd hclock
  apply prunedPrefixPrice_hazard k f initial S i T hT0 hT1
  · convert hG.indicator ((measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const (a := T)))) using 1
    funext x
    by_cases hx : 0 ≤ x.2 ∧ x.2 ≤ T <;> simp [timeWindow, hx]
  · intro t ht
    have hfixed := integrable_prunedPrefixPrice ((uniformClocks n).prod unitLaw) k hk f hf hn
      initial hi hQ hlast (S.erase i) Prod.fst htimes (fun _ => t) measurable_const hclock
    have hI := (hfixed.div_const (1-t)).indicator (measurableSet_le (measurable_const (a := t)) measurable_snd)
    convert hI using 1
    funext x
    by_cases hxt : t ≤ x.2
    · simp only [Set.indicator, Set.mem_setOf_eq, hxt, ↓reduceIte]
      have he := (prunedPrefixPrice_predictable k f initial S i T) x.1 x.2 t ht hxt
      dsimp only at he
      rw [he]
    · simp only [Set.indicator, Set.mem_setOf_eq, hxt, ↓reduceIte]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.ClockRefresh -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

noncomputable def splitUniformClock {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).trans MeasurableEquiv.prodComm

theorem splitUniformClock_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (splitUniformClock i) (uniformClocks (n+1))
      ((uniformClocks n).prod unitLaw) := by
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) i).trans
    Measure.measurePreserving_swap

theorem splitUniformClock_update {n : ℕ} (i : Fin (n+1)) (times : Fin (n+1) → ℝ) (u : ℝ) :
    splitUniformClock i (Function.update times i u) = ((splitUniformClock i times).1,u) := by
  ext j <;> simp [splitUniformClock, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
    MeasurableEquiv.prodComm, Fin.removeNth, Fin.succAbove_ne]

/-- Refreshing one live clock preserves the full independent uniform law. -/
theorem uniformClock_refresh_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun x : (Fin (n+1) → ℝ) × ℝ => Function.update x.1 i x.2)
      ((uniformClocks (n+1)).prod unitLaw) (uniformClocks (n+1)) := by
  have hp1 := (splitUniformClock_preserving i).prod (MeasurePreserving.id unitLaw)
  have hp2 := replace_second_preserving (uniformClocks n) unitLaw
  have hp3 := (splitUniformClock_preserving i).symm
  convert hp3.comp (hp2.comp hp1) using 1
  funext x
  apply (splitUniformClock i).injective
  simp only [MeasurableEquiv.apply_symm_apply, Function.comp_apply, splitUniformClock_update]
  rfl

theorem uniformClock_integral_refresh {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℝ)
    (hF : AEStronglyMeasurable F (uniformClocks (n+1))) :
    (∫ x : (Fin (n+1) → ℝ) × ℝ, F (Function.update x.1 i x.2)
      ∂(uniformClocks (n+1)).prod unitLaw) = ∫ times, F times ∂uniformClocks (n+1) := by
  have hp := uniformClock_refresh_preserving i
  have hm : AEStronglyMeasurable F
      (((uniformClocks (n+1)).prod unitLaw).map (fun x => Function.update x.1 i x.2)) := by
    rw [hp.map_eq]
    exact hF
  have h := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at h
  exact h.symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedArrivalHazard -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The actual hazard identity directly under the live timestamp law, with no
auxiliary refreshed coordinate left in the statement. -/
theorem pruned_arrival_hazard {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial)
    (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (i : Fin n) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ times, (if 0 ≤ times i ∧ times i ≤ T then
      prunedPrefixPrice k f initial S times (times i) else 0) ∂uniformClocks n) =
    ∫ t in 0..T, ∫ times, (if t ≤ times i then
      prunedPrefixPrice k f initial S times t/(1-t) else 0) ∂uniformClocks n := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have ha := pruned_actual_hazard k hk f hf hn initial hi hQ hlast S i T hT0 hT1
    have ht (j : Fin (n+1)) : Measurable (fun times : Fin (n+1) → ℝ => times j) := measurable_pi_apply j
    have hm := measurable_prunedPrefixPrice k f initial S id ht (fun times => times i) (ht i)
    have hF : Measurable (fun times : Fin (n+1) → ℝ => if 0 ≤ times i ∧ times i ≤ T then
        prunedPrefixPrice k f initial S times (times i) else 0) := Measurable.ite ((measurableSet_le (measurable_const (a := (0 : ℝ))) (ht i)).inter
      (measurableSet_le (ht i) (measurable_const (a := T)))) hm (measurable_const (a := (0 : ℝ)))
    have hleft := uniformClock_integral_refresh i _ hF.aestronglyMeasurable
    simp only [Function.update_self] at hleft
    change (∫ x : (Fin (n+1) → ℝ) × ℝ,
      (if 0 ≤ x.2 ∧ x.2 ≤ T then prunedPrefixPrice k f initial S (Function.update x.1 i x.2) x.2 else 0)
      ∂(uniformClocks (n+1)).prod unitLaw) = _ at hleft
    rw [← hleft]
    exact ha.trans (intervalIntegral.integral_congr (fun t _ => by
      have hm := measurable_prunedPrefixPrice k f initial S id ht (fun _ => t) measurable_const
      have hG : Measurable (fun times : Fin (n+1) → ℝ => if t ≤ times i then
          prunedPrefixPrice k f initial S times t/(1-t) else 0) := Measurable.ite (measurableSet_le (measurable_const (a := t)) (ht i))
        (hm.div_const (1-t)) (measurable_const (a := (0 : ℝ)))
      simpa only [Function.update_self] using uniformClock_integral_refresh i _ hG.aestronglyMeasurable))


end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazardStrict -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The actual queue price is zero throughout the early unpriced phase. -/
theorem prunedPrefixPrice_early {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) (ht : t ≤ Constants.t1) :
    prunedPrefixPrice k f initial S times t = 0 := by
  simp only [prunedPrefixPrice, prunedQueueBefore, ht, ↓reduceIte,
    prunedPrice, mul_zero, Real.exp_zero, sub_self]

/-- The actual timestamp-law hazard identity with the strict unarrived event
used by the proved binomial overload bound. Timestamp equalities have measure
zero, and no distinctness assumption is imposed on executions. -/
theorem pruned_arrival_hazard_strict {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial)
    (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (i : Fin n) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ times, (if 0 ≤ times i ∧ times i ≤ T then
      prunedPrefixPrice k f initial S times (times i) else 0) ∂uniformClocks n) =
    ∫ t in 0..T, ∫ times, (if t < times i then
      prunedPrefixPrice k f initial S times t/(1-t) else 0) ∂uniformClocks n := by
  refine (pruned_arrival_hazard k hk f hf hn initial hi hQ hlast S i T hT0 hT1).trans ?_
  apply intervalIntegral.integral_congr
  intro t _
  apply integral_congr_ae
  have hne := (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
    (unitLaw.ae_ne t)
  filter_upwards [hne] with times hne
  have hiff : t ≤ times i ↔ t < times i :=
    ⟨fun h => lt_of_le_of_ne h hne.symm, le_of_lt⟩
  simp only [hiff]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPrefixRevenueIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- Full-live revenue in precisely the canonical prefix-price coordinates
used by the actual hazard identity. The early/late lists are a chronological
partition of the actual timestamp run, not independent random inputs. -/
theorem pruned_full_prefix_revenue {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue = 0)
    (hlast : initial.memory.lastTime ≤ Constants.t1)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (early late : List (ℝ × Fin n))
    (hdecomp : early++late = ((timedArrivals (S.filter (fun i => times i ≤ Constants.t2)) times).map
      (fun i => (prunedLiveRawTime k (times i),i))))
    (hearly : ∀ x ∈ early, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1)
    (hlate : PrunedLateTimes k
      (max Constants.t1 (prunedObserveRunList k f initial early).memory.lastTime) late) :
    IntervalIntegrable (prunedPrefixPrice k f initial S times) volume 0 Constants.t2 ∧
    (Constants.sigma*k)*(∫ t in 0..Constants.t2, prunedPrefixPrice k f initial S times t) -
      queueJumpError (prunedLambda k)*(prunedAcceptedCharge k f initial (early++late)+
        (queueCount (prunedQueueEvents k f (prunedObserveRunList k f initial early) late) : ℝ)*
          (initial.memory.scale/k)) ≤ prunedAcceptedCharge k f initial (early++late) := by
  have hfull := pruned_full_live_revenue k (by omega) f early late initial hi hQ hlast hearly hlate
  have h01 : (0 : ℝ) ≤ Constants.t1 := by norm_num [Constants.t1]
  have h12 : Constants.t1 ≤ Constants.t2 := by norm_num [Constants.t1,Constants.t2]
  have hne : ∀ᵐ t : ℝ ∂volume, ∀ i : Fin n, t ≠ times i :=
    Filter.eventually_all.mpr (fun i => volume.ae_ne (times i))
  have heq : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc Constants.t1 Constants.t2 →
      prunedFullPricePath k f initial (early++late) t = prunedPrefixPrice k f initial S times t := by
    filter_upwards [hne] with t hn ht
    rw [Set.uIoc_of_le h12] at ht
    rw [hdecomp]
    exact prunedFullPricePath_eq_prefix k hk f initial S times hinj t Constants.t2 ht.2 (fun i => (hn i).symm)
  have hpost : IntervalIntegrable (prunedPrefixPrice k f initial S times) volume Constants.t1 Constants.t2 :=
    hfull.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr heq)
  have hearlyEq : (Set.Ioo 0 Constants.t1).EqOn (fun _ => (0 : ℝ)) (prunedPrefixPrice k f initial S times) := by
    intro t ht
    exact (prunedPrefixPrice_early k f initial S times t ht.2.le).symm
  have hpre : IntervalIntegrable (prunedPrefixPrice k f initial S times) volume 0 Constants.t1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo
      (by simpa only [Set.uIoo_of_le h01] using hearlyEq)
  have hpreZero : (∫ t in 0..Constants.t1, prunedPrefixPrice k f initial S times t) = 0 := by
    rw [← intervalIntegral.integral_congr_Ioo_of_le h01 hearlyEq]
    simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals hpre hpost
  rw [hpreZero, zero_add] at hadd
  have hrev := hfull.2
  rw [intervalIntegral.integral_congr_ae heq, hadd] at hrev
  exact ⟨hpre.trans hpost,hrev⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Dense -/
section
/-! Analytic part of `lem:dense`. The theorem `dense_of_partial_bounds` supplies
exactly the differential inequality argument in the paper. The separate
finite-multilinear-extension bridge is an additional obligation, not an implicit
assumption of this theorem. -/
namespace SubmodularSecretary.BeyondMain
open Set MeasureTheory

noncomputable def denseCut (b : ℝ) : ℝ := 1 - Real.sqrt (1 - b ^ 2)
noncomputable def denseWeight (b t : ℝ) : ℝ := (b ^ 2 - t ^ 2) / (2 * t * (1 - t))

lemma denseCut_properties {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    0 < denseCut b ∧ denseCut b < b ∧
      b ^ 2 = 2 * denseCut b - denseCut b ^ 2 := by
  have hb : 0 < 1 - b ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hb.le
  have hs0 := Real.sqrt_nonneg (1 - b ^ 2)
  have hs1 : Real.sqrt (1 - b ^ 2) < 1 := by nlinarith [sq_pos_of_pos hb0]
  have hsb : 1 - b < Real.sqrt (1 - b ^ 2) := by nlinarith
  dsimp [denseCut]
  constructor
  · linarith
  constructor <;> nlinarith

lemma denseWeight_bounds {b t : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (ht : t ∈ Icc (denseCut b) b) :
    0 ≤ denseWeight b t ∧ denseWeight b t ≤ 1 := by
  obtain ⟨hc0, hcb, hceq⟩ := denseCut_properties hb0 hb1
  have ht0 : 0 < t := hc0.trans_le ht.1
  have ht1 : t < 1 := ht.2.trans_lt hb1
  have hd : 0 < 2 * t * (1-t) := by positivity
  dsimp [denseWeight]
  constructor
  · apply div_nonneg _ hd.le
    nlinarith [ht.2]
  · apply (div_le_one hd).mpr
    have hc1 : denseCut b < 1 := hcb.trans hb1
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (show 0 ≤ 2-t-denseCut b by linarith)]

lemma denseWeight_left {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    denseWeight b (denseCut b) = 1 := by
  obtain ⟨hc0, hcb, hceq⟩ := denseCut_properties hb0 hb1
  have hd : 2 * denseCut b * (1 - denseCut b) ≠ 0 := by
    have : denseCut b < 1 := hcb.trans hb1
    positivity
  dsimp [denseWeight]
  apply (div_eq_one_iff_eq hd).mpr
  nlinarith

lemma denseWeight_right (b : ℝ) : denseWeight b b = 0 := by
  simp [denseWeight]

lemma denseWeight_hasDerivAt {b t : ℝ} (ht0 : t ≠ 0) (ht1 : 1-t ≠ 0) :
    HasDerivAt (denseWeight b)
      (-((1-denseWeight b t)/(1-t)+denseWeight b t/t)) t := by
  have h := ((hasDerivAt_const t (b^2)).sub ((hasDerivAt_id t).pow 2)).div
    (((hasDerivAt_id t).const_mul 2).mul
      ((hasDerivAt_const t 1).sub (hasDerivAt_id t))) (by exact mul_ne_zero (mul_ne_zero (by norm_num) ht0) ht1)
  convert h using 1
  · rfl
  · dsimp [denseWeight]
    field_simp [ht0, ht1]
    <;> ring

/-- Differential inequality at the heart of `lem:dense`, after writing
`q = ∂₂F(t,t)`, `p = ∂₁F(t,t)`, and `y = F(t,t)`. -/
lemma dense_differential_inequality {a ap y p q W t : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : W-y/(1-t) ≤ p) (hq : q ≤ y/t-W)
    (hap : ap = -((1-a)/(1-t)+a/t)) :
    W + (ap*y + a*(p+q)) ≤ p := by
  have h1 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ha1)
  have h2 := mul_le_mul_of_nonneg_left hq ha0
  rw [hap]
  have hmul1 : (1-a)*(y/(1-t)) = ((1-a)/(1-t))*y := by ring
  have hmul2 : a*(y/t) = (a/t)*y := by ring
  nlinarith

/-- `lem:dense`, analytic form: the diagonal chain rule and the two partial
bounds imply the claimed integral inequality. For a multilinear extension the
partial bounds follow from separate concavity and boundary lower bounds.
This theorem does not assume, or claim to prove, that finite-extension bridge. -/
theorem dense_of_partial_bounds (y p q : ℝ → ℝ) (W b : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hy : ∀ t ∈ Icc (denseCut b) b, HasDerivAt y (p t + q t) t)
    (hpcont : ContinuousOn p (Icc (denseCut b) b))
    (hqcont : ContinuousOn q (Icc (denseCut b) b))
    (hp : ∀ t ∈ Icc (denseCut b) b, W-y t/(1-t) ≤ p t)
    (hq : ∀ t ∈ Icc (denseCut b) b, q t ≤ y t/t-W) :
    (b-denseCut b)*W ≤ y (denseCut b) + ∫ t in denseCut b..b, p t := by
  let a := denseWeight b
  let ap := fun t => -((1-a t)/(1-t)+a t/t)
  let r := fun t => ap t * y t + a t * (p t + q t)
  obtain ⟨hc0, hcb, hceq⟩ := denseCut_properties hb0 hb1
  have ht0 : ∀ t ∈ Icc (denseCut b) b, t ≠ 0 := fun t ht => ne_of_gt (hc0.trans_le ht.1)
  have ht1 : ∀ t ∈ Icc (denseCut b) b, 1-t ≠ 0 := fun t ht => ne_of_gt (by linarith [ht.2])
  have ha : ∀ t ∈ Icc (denseCut b) b, HasDerivAt a (ap t) t :=
    fun t ht => denseWeight_hasDerivAt (ht0 t ht) (ht1 t ht)
  have hac : ContinuousOn a (Icc (denseCut b) b) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Icc (denseCut b) b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hapc : ContinuousOn ap (Icc (denseCut b) b) :=
    ((continuousOn_const.sub hac).div (continuousOn_const.sub continuousOn_id) ht1 |>.add
      (hac.div continuousOn_id ht0)).neg
  have hrc : ContinuousOn r (Icc (denseCut b) b) :=
    (hapc.mul hyc).add (hac.mul (hpcont.add hqcont))
  have hpi : IntervalIntegrable p volume (denseCut b) b :=
    hpcont.intervalIntegrable_of_Icc hcb.le
  have hri : IntervalIntegrable r volume (denseCut b) b :=
    hrc.intervalIntegrable_of_Icc hcb.le
  have hderiv : ∀ t ∈ uIcc (denseCut b) b, HasDerivAt (fun t => a t * y t) (r t) t := by
    intro t ht
    rw [uIcc_of_le hcb.le] at ht
    exact (ha t ht).mul (hy t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hri
  have hm := intervalIntegral.integral_mono_on hcb.le
    (intervalIntegrable_const.add hri) hpi (fun t ht =>
      dense_differential_inequality (denseWeight_bounds hb0 hb1 ht).1
        (denseWeight_bounds hb0 hb1 ht).2 (hp t ht) (hq t ht) rfl)
  rw [intervalIntegral.integral_add intervalIntegrable_const hri,
    intervalIntegral.integral_const, smul_eq_mul, hftc] at hm
  dsimp [a] at hm
  rw [denseWeight_left hb0 hb1, denseWeight_right, zero_mul, one_mul] at hm
  linarith

/-- `lem:dense` for any separately concave differentiable extension satisfying
the two boundary lower bounds used in the paper. Every analytic hypothesis is
explicit; no finite-multilinear-extension facts are postulated as axioms. -/
theorem dense_of_separate_concavity (F : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) (W b : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hconc1 : ∀ t ∈ Icc (denseCut b) b, ConcaveOn ℝ (Icc 0 1) (fun u => F u t))
    (hconc2 : ∀ t ∈ Icc (denseCut b) b, ConcaveOn ℝ (Icc 0 1) (F t))
    (hd1 : ∀ t ∈ Icc (denseCut b) b, HasDerivAt (fun u => F u t) (p t) t)
    (hd2 : ∀ t ∈ Icc (denseCut b) b, HasDerivAt (F t) (q t) t)
    (hdiag : ∀ t ∈ Icc (denseCut b) b, HasDerivAt (fun u => F u u) (p t + q t) t)
    (hpcont : ContinuousOn p (Icc (denseCut b) b))
    (hqcont : ContinuousOn q (Icc (denseCut b) b))
    (hleft : ∀ t ∈ Icc (denseCut b) b, t*W ≤ F t 0)
    (hright : ∀ t ∈ Icc (denseCut b) b, (1-t)*W ≤ F 1 t) :
    (b-denseCut b)*W ≤ F (denseCut b) (denseCut b) + ∫ t in denseCut b..b, p t := by
  obtain ⟨hc0, hcb, hceq⟩ := denseCut_properties hb0 hb1
  apply dense_of_partial_bounds (fun t => F t t) p q W b hb0 hb1 hdiag hpcont hqcont
  · intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have ht1 : t < 1 := ht.2.trans_lt hb1
    have hs := (hconc1 t ht).slope_le_of_hasDerivAt
      (show t ∈ Icc 0 1 from ⟨ht0.le, ht1.le⟩) (by constructor <;> norm_num)
      ht1 (hd1 t ht)
    rw [slope_def_field] at hs
    have hh := (div_le_iff₀ (show 0 < 1-t by linarith)).mp hs
    have hr := hright t ht
    have heq : W-F t t/(1-t) = (W*(1-t)-F t t)/(1-t) := by
      field_simp [ne_of_gt (show 0 < 1-t by linarith)]
      <;> ring
    rw [heq]
    apply (div_le_iff₀ (show 0 < 1-t by linarith)).mpr
    nlinarith
  · intro t ht
    have ht0 : 0 < t := hc0.trans_le ht.1
    have ht1 : t < 1 := ht.2.trans_lt hb1
    have hs := (hconc2 t ht).le_slope_of_hasDerivAt
      (show (0:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
      (show t ∈ Icc 0 1 from ⟨ht0.le, ht1.le⟩) ht0 (hd2 t ht)
    rw [slope_def_field, sub_zero] at hs
    have hh := (le_div_iff₀ ht0).mp hs
    have hl := hleft t ht
    have heq : F t t/t-W = (F t t-W*t)/t := by
      field_simp [ne_of_gt ht0]
    rw [heq]
    apply (le_div_iff₀ ht0).mpr
    nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Multilinear -/
section
/-! Finite Bernoulli interpolation for the dense lemma. -/
namespace SubmodularSecretary.BeyondMain
open Finset Set MeasureTheory

/-- Expectation obtained by independently adding each element of a list with
probability `p`. With no repeated elements this is Bernoulli subset sampling. -/
noncomputable def sample {n : ℕ} (f : Objective n) : List (Fin n) → ℝ → Objective n
  | [], _, A => f A
  | i::l, p, A => (1-p)*sample f l p A + p*sample f l p (insert i A)

noncomputable def sampleDeriv {n : ℕ} (f : Objective n) : List (Fin n) → ℝ → Objective n
  | [], _, _ => 0
  | i::l, p, A => sample f l p (insert i A) - sample f l p A +
      (1-p)*sampleDeriv f l p A + p*sampleDeriv f l p (insert i A)

noncomputable def sampleSecond {n : ℕ} (f : Objective n) : List (Fin n) → ℝ → Objective n
  | [], _, _ => 0
  | i::l, p, A => 2*(sampleDeriv f l p (insert i A) - sampleDeriv f l p A) +
      (1-p)*sampleSecond f l p A + p*sampleSecond f l p (insert i A)

lemma sample_nonneg {n : ℕ} {f : Objective n} (hf : Nonnegative f)
    (l : List (Fin n)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) : Nonnegative (sample f l p) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    intro A
    dsimp [sample]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (ih A)) (mul_nonneg hp.1 (ih _))

lemma submodular_insert {n : ℕ} {f : Objective n} (hf : Submodular f) (i : Fin n) :
    Submodular (fun A => f (insert i A)) := by
  intro A B
  have hu : insert i A ∪ insert i B = insert i (A ∪ B) := by ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]; tauto
  have hi : insert i A ∩ insert i B = insert i (A ∩ B) := by ext e; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]; tauto
  simpa only [hu, hi] using hf (insert i A) (insert i B)

lemma sample_submodular {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) {p : ℝ} (hp : p ∈ Set.Icc 0 1) : Submodular (sample f l p) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    intro A B
    have h1 := mul_le_mul_of_nonneg_left (ih A B) (sub_nonneg.mpr hp.2)
    have h2 := mul_le_mul_of_nonneg_left (submodular_insert ih i A B) hp.1
    dsimp [sample]
    nlinarith

lemma sample_hasDerivAt {n : ℕ} (f : Objective n) (l : List (Fin n)) (A : Finset (Fin n))
    (p : ℝ) : HasDerivAt (fun p => sample f l p A) (sampleDeriv f l p A) p := by
  induction l generalizing A with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    convert (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).mul (ih A)).add
      ((hasDerivAt_id p).mul (ih (insert i A))) using 1
    · rfl
    · dsimp [sample, sampleDeriv]
      ring

lemma sampleDeriv_hasDerivAt {n : ℕ} (f : Objective n) (l : List (Fin n))
    (A : Finset (Fin n)) (p : ℝ) :
    HasDerivAt (fun p => sampleDeriv f l p A) (sampleSecond f l p A) p := by
  induction l generalizing A with
  | nil => exact hasDerivAt_const _ _
  | cons i l ih =>
    convert (((sample_hasDerivAt f l (insert i A) p).sub (sample_hasDerivAt f l A p)).add
      (((hasDerivAt_const p 1).sub (hasDerivAt_id p)).mul (ih A))).add
      ((hasDerivAt_id p).mul (ih (insert i A))) using 1
    · rfl
    · dsimp [sampleDeriv, sampleSecond]
      ring

lemma sampleDeriv_antitone {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (hdis : Disjoint B l.toFinset) :
    sampleDeriv f l p B ≤ sampleDeriv f l p A := by
  induction l generalizing A B with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    have hiB : i ∉ B := fun hi => Finset.disjoint_left.mp hdis hi (by simp)
    have hdis' : Disjoint B l.toFinset := hdis.mono_right (by intro e he; simpa using (mem_insert_of_mem he : e ∈ insert i l.toFinset))
    have hdisi : Disjoint (insert i B) l.toFinset := by
      apply Finset.disjoint_left.mpr
      intro e he hel
      rcases mem_insert.mp he with rfl | he
      · exact hil (List.mem_toFinset.mp hel)
      · exact Finset.disjoint_left.mp hdis' he hel
    have h0 := diminishing_returns (sample_submodular hf l hp) hAB hiB
    have h1 := mul_le_mul_of_nonneg_left (ih hl hAB hdis') (sub_nonneg.mpr hp.2)
    have h2 := mul_le_mul_of_nonneg_left (ih hl (insert_subset_insert i hAB) hdisi) hp.1
    dsimp [sampleDeriv]
    linarith

lemma sampleSecond_nonpos {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) {p : ℝ} (hp : p ∈ Set.Icc 0 1)
    (A : Finset (Fin n)) (hdis : Disjoint A l.toFinset) :
    sampleSecond f l p A ≤ 0 := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hil, hl⟩ := List.nodup_cons.mp hl
    have hdis' : Disjoint A l.toFinset := hdis.mono_right (by intro e he; simpa using (mem_insert_of_mem he : e ∈ insert i l.toFinset))
    have hdisi : Disjoint (insert i A) l.toFinset := by
      apply Finset.disjoint_left.mpr
      intro e he hel
      rcases mem_insert.mp he with rfl | he
      · exact hil (List.mem_toFinset.mp hel)
      · exact Finset.disjoint_left.mp hdis' he hel
    have h0 := sampleDeriv_antitone hf l hl hp (subset_insert i A) hdisi
    have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.2) (ih hl A hdis')
    have h2 := mul_nonpos_of_nonneg_of_nonpos hp.1 (ih hl (insert i A) hdisi)
    dsimp [sampleSecond]
    linarith

lemma sample_concave {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) (A : Finset (Fin n)) (hdis : Disjoint A l.toFinset) :
    ConcaveOn ℝ (Set.Icc 0 1) (fun p => sample f l p A) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    (fun p _ => (sample_hasDerivAt f l A p).continuousAt.continuousWithinAt)
    (fun p _ => (sample_hasDerivAt f l A p).differentiableAt.differentiableWithinAt)
  · have heq : deriv (fun p => sample f l p A) = fun p => sampleDeriv f l p A := by
      funext p
      exact (sample_hasDerivAt f l A p).deriv
    rw [heq]
    exact fun p _ => (sampleDeriv_hasDerivAt f l A p).differentiableAt.differentiableWithinAt
  · intro p hp
    have heq : deriv (fun p => sample f l p A) = fun p => sampleDeriv f l p A := by
      funext p
      exact (sample_hasDerivAt f l A p).deriv
    rw [show (deriv^[2]) (fun p => sample f l p A) = deriv (deriv (fun p => sample f l p A)) by rfl,
      heq, (sampleDeriv_hasDerivAt f l A p).deriv]
    apply sampleSecond_nonpos hf l hl _ A hdis
    exact interior_subset hp

lemma sample_add {n : ℕ} (f g : Objective n) (l : List (Fin n)) (p : ℝ) (A : Finset (Fin n)) :
    sample (fun S => f S + g S) l p A = sample f l p A + sample g l p A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [sample, ih]; ring

lemma sample_smul {n : ℕ} (f : Objective n) (l : List (Fin n)) (p r : ℝ) (A : Finset (Fin n)) :
    sample (fun S => r*f S) l p A = r*sample f l p A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [sample, ih]; ring

lemma sample_insert {n : ℕ} (f : Objective n) (l : List (Fin n)) (p : ℝ)
    (i : Fin n) (A : Finset (Fin n)) :
    sample (fun S => f (insert i S)) l p A = sample f l p (insert i A) := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih => simp only [sample, ih, Finset.insert_comm]

lemma sample_commute {n : ℕ} (f : Objective n) (l m : List (Fin n)) (p q : ℝ)
    (A : Finset (Fin n)) :
    sample (sample f m q) l p A = sample (sample f l p) m q A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    simp only [sample, ih]
    rw [sample_add, sample_smul, sample_smul, sample_insert]

lemma sample_zero {n : ℕ} (f : Objective n) (l : List (Fin n)) (A : Finset (Fin n)) :
    sample f l 0 A = f A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp [sample, ih]

lemma sample_one {n : ℕ} (f : Objective n) (l : List (Fin n)) (A : Finset (Fin n)) :
    sample f l 1 A = f (A ∪ l.toFinset) := by
  induction l generalizing A with
  | nil => simp [sample]
  | cons i l ih =>
    simp only [sample, sub_self, zero_mul, one_mul, zero_add, ih, List.toFinset_cons]
    rw [Finset.insert_union, Finset.union_insert]

lemma sample_lower {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) (A : Finset (Fin n)) (hdis : Disjoint A l.toFinset)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1-p)*f A + p*f (A ∪ l.toFinset) ≤ sample f l p A := by
  have h := (sample_concave hf l hl A hdis).2
    (show (0:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (sub_nonneg.mpr hp.2) hp.1 (show 1-p+p=1 by ring)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, sample_zero, sample_one] using h

lemma sample_variable_hasDerivAt {n : ℕ} (f : ℝ → Objective n) (df : Objective n)
    (r : ℝ → ℝ) (rp t : ℝ) (hf : ∀ A, HasDerivAt (fun t => f t A) (df A) t)
    (hr : HasDerivAt r rp t) (l : List (Fin n)) (A : Finset (Fin n)) :
    HasDerivAt (fun t => sample (f t) l (r t) A)
      (rp*sampleDeriv (f t) l (r t) A + sample df l (r t) A) t := by
  induction l generalizing A with
  | nil => simpa [sample, sampleDeriv] using hf A
  | cons i l ih =>
    convert (((hasDerivAt_const t 1).sub hr).mul (ih A)).add
      (hr.mul (ih (insert i A))) using 1
    · rfl
    · dsimp [sample, sampleDeriv]
      ring

lemma sample_continuous_variable {n : ℕ} (f : ℝ → Objective n) (r : ℝ → ℝ)
    (hf : ∀ A, Continuous (fun t => f t A)) (hr : Continuous r)
    (l : List (Fin n)) (A : Finset (Fin n)) :
    Continuous (fun t => sample (f t) l (r t) A) := by
  induction l generalizing A with
  | nil => exact hf A
  | cons i l ih => exact ((continuous_const.sub hr).mul (ih A)).add (hr.mul (ih _))

lemma sampleDeriv_continuous_variable {n : ℕ} (f : ℝ → Objective n) (r : ℝ → ℝ)
    (hf : ∀ A, Continuous (fun t => f t A)) (hr : Continuous r)
    (l : List (Fin n)) (A : Finset (Fin n)) :
    Continuous (fun t => sampleDeriv (f t) l (r t) A) := by
  induction l generalizing A with
  | nil => exact continuous_const
  | cons i l ih =>
    exact (((sample_continuous_variable f r hf hr l _).sub
      (sample_continuous_variable f r hf hr l _)).add
      ((continuous_const.sub hr).mul (ih A))).add (hr.mul (ih _))

/-- Finite two-block multilinear extension. Lists enumerate disjoint blocks
without repetition. This recursive formula is precisely independent Bernoulli
inclusion in each block. -/
noncomputable def blockExtension {n : ℕ} (f : Objective n) (D U : List (Fin n))
    (u t : ℝ) : ℝ := sample (sample f U t) D u ∅

/-- First partial derivative of the finite two-block extension. -/
noncomputable def blockPartial {n : ℕ} (f : Objective n) (D U : List (Fin n))
    (u t : ℝ) : ℝ := sampleDeriv (sample f U t) D u ∅

lemma blockPartial_eq_deriv {n : ℕ} (f : Objective n) (D U : List (Fin n)) (u t : ℝ) :
    blockPartial f D U u t = deriv (fun v => blockExtension f D U v t) u := by
  exact (sample_hasDerivAt (sample f U t) D ∅ u).deriv.symm

/-- `lem:dense`: the finite independent-inclusion multilinear extension obeys
`F(c,c) + ∫₍c,t₂₎ ∂₁F(t,t) dt ≥ (t₂-c) f(D)`, where
`c=1-sqrt(1-t₂²)`. This is the paper's claim, with disjoint lists enumerating
`D` and `P\D`. Nonnegativity does not require normalization. -/
theorem dense_multilinear {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (D U : List (Fin n)) (hD : D.Nodup) (hU : U.Nodup)
    (hDU : Disjoint D.toFinset U.toFinset) (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (b-denseCut b)*f D.toFinset ≤ blockExtension f D U (denseCut b) (denseCut b) +
      ∫ t in denseCut b..b, blockPartial f D U t t := by
  let F := blockExtension f D U
  let p := fun t => blockPartial f D U t t
  let q := fun t => sample (sampleDeriv f U t) D t ∅
  obtain ⟨hc0, hcb, hceq⟩ := denseCut_properties hb0 hb1
  have htmem : ∀ t ∈ Set.Icc (denseCut b) b, t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht
    exact ⟨(hc0.trans_le ht.1).le, (ht.2.trans_lt hb1).le⟩
  apply dense_of_separate_concavity F p q (f D.toFinset) b hb0 hb1
  · intro t ht
    exact sample_concave (sample_submodular hf U (htmem t ht)) D hD ∅ (by simp)
  · intro u hu
    have heq : F u = fun t => sample (sample f D u) U t ∅ := by
      funext t
      exact sample_commute f D U u t ∅
    rw [heq]
    exact sample_concave (sample_submodular hf D (htmem u hu)) U hU ∅ (by simp)
  · intro t ht
    exact sample_hasDerivAt _ D ∅ t
  · intro t ht
    have h := sample_variable_hasDerivAt (fun t => sample f U t)
      (sampleDeriv f U t) (fun _ => t) 0 t (fun A => sample_hasDerivAt f U A t)
      (hasDerivAt_const t t) D ∅
    change HasDerivAt (fun u => sample (sample f U u) D t ∅) (q t) t
    simpa only [zero_mul, zero_add] using h
  · intro t ht
    have h := sample_variable_hasDerivAt (fun t => sample f U t)
      (sampleDeriv f U t) id 1 t (fun A => sample_hasDerivAt f U A t)
      (hasDerivAt_id t) D ∅
    simpa [F, p, q, blockExtension, blockPartial] using h
  · exact (sampleDeriv_continuous_variable (fun t => sample f U t) id
      (fun A => continuous_iff_continuousAt.mpr (fun t => (sample_hasDerivAt f U A t).continuousAt))
      continuous_id D ∅).continuousOn
  · exact (sample_continuous_variable (fun t => sampleDeriv f U t) id
      (fun A => continuous_iff_continuousAt.mpr (fun t => (sampleDeriv_hasDerivAt f U A t).continuousAt))
      continuous_id D ∅).continuousOn
  · intro t ht
    have hl := sample_lower hf D hD ∅ (by simp) (htmem t ht)
    have hn0 := mul_nonneg (sub_nonneg.mpr (htmem t ht).2) (hn ∅)
    have heq : F t 0 = sample f D t ∅ := by
      have hz : sample f U 0 = f := funext (sample_zero f U)
      change sample (sample f U 0) D t ∅ = sample f D t ∅
      rw [hz]
    rw [heq]
    simpa only [Finset.empty_union] using (show t*f (∅ ∪ D.toFinset) ≤ sample f D t ∅ by linarith)
  · intro t ht
    have hl := sample_lower hf U hU D.toFinset hDU (htmem t ht)
    have hn0 := mul_nonneg (htmem t ht).1 (hn (D.toFinset ∪ U.toFinset))
    have heq : F 1 t = sample f U t D.toFinset := by simp [F, blockExtension, sample_one]
    rw [heq]
    linarith

/-- Finset presentation of `lem:dense`, with pool `P` and comparator `D ⊆ P`.
The finite Bernoulli expectation is evaluated by independently including the
members of the two blocks `D` and `P \ D`. -/
theorem dense_finset {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (P D : Finset (Fin n)) (_hDP : D ⊆ P) (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (b-denseCut b)*f D ≤ blockExtension f D.toList (P \ D).toList (denseCut b) (denseCut b) +
      ∫ t in denseCut b..b, blockPartial f D.toList (P \ D).toList t t := by
  have hd : Disjoint D.toList.toFinset (P \ D).toList.toFinset := by
    simp only [Finset.toList_toFinset]
    apply Finset.disjoint_left.mpr
    intro e he hed
    exact (mem_sdiff.mp hed).2 he
  simpa only [Finset.toList_toFinset] using dense_multilinear f hf hn D.toList (P \ D).toList
    D.nodup_toList (P \ D).nodup_toList hd b hb0 hb1

/-- `lem:dense` with the partial derivative expressed using Lean's `deriv`. -/
theorem dense_finset_deriv {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (P D : Finset (Fin n)) (hDP : D ⊆ P) (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) :
    (b-denseCut b)*f D ≤ blockExtension f D.toList (P \ D).toList (denseCut b) (denseCut b) +
      ∫ t in denseCut b..b, deriv (fun u => blockExtension f D.toList (P \ D).toList u t) t := by
  simp_rw [← blockPartial_eq_deriv]
  exact dense_finset f hf hn P D hDP b hb0 hb1

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.BernoulliConcentration -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem markAverage_add (q : ℝ) (n : ℕ) (F G : (Fin n → Bool) → ℝ) :
    markAverage q n (fun b => F b + G b) = markAverage q n F + markAverage q n G := by
  simp only [markAverage, mul_add, sum_add_distrib]

theorem markAverage_sum {ι : Type*} (q : ℝ) (n : ℕ) (I : Finset ι)
    (F : ι → (Fin n → Bool) → ℝ) :
    markAverage q n (fun b => ∑ i ∈ I, F i b) = ∑ i ∈ I, markAverage q n (F i) := by
  simp only [markAverage, mul_sum]
  rw [sum_comm]

theorem markAverage_mul_left (q : ℝ) (n : ℕ) (F : (Fin n → Bool) → ℝ) (c : ℝ) :
    markAverage q n (fun b => c * F b) = c * markAverage q n F := by
  simpa only [mul_comm] using markAverage_mul_const q n F c

/-- Exact factorization of all coordinate test functions for the Bernoulli
product law. This establishes independence; it is not an independence premise. -/
theorem markAverage_product (q : ℝ) (n : ℕ) (F : Fin n → Bool → ℝ) :
    markAverage q n (fun b => ∏ i, F i (b i)) =
      ∏ i, (q * F i true + (1 - q) * F i false) := by
  induction n with
  | zero => simp [markAverage_zero]
  | succ n ih =>
    rw [markAverage_succ]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [markAverage_mul_left, markAverage_mul_left, ih]
    ring

theorem markAverage_coordinate (q : ℝ) (n : ℕ) (i : Fin n) (F : Bool → ℝ) :
    markAverage q n (fun b => F (b i)) = q * F true + (1 - q) * F false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [markAverage_succ]
      simp only [Fin.cons_zero, markAverage_const]
    · rw [markAverage_succ]
      simp only [Fin.cons_succ]
      rw [ih]
      ring

/-- Exact two-coordinate factorization, derived from the product weights. -/
theorem markAverage_two (q : ℝ) (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (F G : Bool → ℝ) :
    markAverage q n (fun b => F (b i) * G (b j)) =
      (q * F true + (1 - q) * F false) * (q * G true + (1 - q) * G false) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        rw [markAverage_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [markAverage_mul_left, markAverage_mul_left, markAverage_coordinate]
        ring
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [markAverage_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [markAverage_mul_const, markAverage_mul_const, markAverage_coordinate]
        ring
      | succ j =>
        have hne : i ≠ j := by intro h; exact hij (congrArg Fin.succ h)
        rw [markAverage_succ]
        simp only [Fin.cons_succ]
        rw [ih i j hne]
        ring

def coinValue (b : Bool) : ℝ := if b then 1 else 0

def bernoulliCount {n : ℕ} (b : Fin n → Bool) (I : Finset (Fin n)) : ℕ :=
  (I.filter (fun i => b i = true)).card

theorem bernoulliCount_sum {n : ℕ} (b : Fin n → Bool) (I : Finset (Fin n)) :
    (bernoulliCount b I : ℝ) = ∑ i ∈ I, coinValue (b i) := by
  simp [bernoulliCount, coinValue, sum_boole]

theorem bernoulliCount_mean (q : ℝ) (n : ℕ) (I : Finset (Fin n)) :
    markAverage q n (fun b => (bernoulliCount b I : ℝ)) = q * I.card := by
  simp only [bernoulliCount_sum]
  rw [markAverage_sum]
  have hc (i : Fin n) : markAverage q n (fun b => coinValue (b i)) = q := by
    rw [markAverage_coordinate q n i coinValue]
    simp [coinValue]
  simp only [hc, sum_const, nsmul_eq_mul]
  ring

/-- Exact binomial variance for any fixed subset of coordinates, proved
from the independently sampled product weights. -/
theorem bernoulliCount_variance (q : ℝ) (n : ℕ) (I : Finset (Fin n)) :
    markAverage q n (fun b => ((bernoulliCount b I : ℝ) - q * I.card)^2) =
      I.card * q * (1 - q) := by
  have hcenter (b : Fin n → Bool) :
      (bernoulliCount b I : ℝ) - q * I.card = ∑ i ∈ I, (coinValue (b i) - q) := by
    rw [bernoulliCount_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  have hprod (b : Fin n → Bool) :
      (∑ i ∈ I, (coinValue (b i) - q))^2 =
        ∑ i ∈ I, ∑ j ∈ I, (coinValue (b i) - q) * (coinValue (b j) - q) := by
    rw [pow_two, sum_mul_sum]
  simp only [hcenter, hprod]
  rw [markAverage_sum]
  simp only [markAverage_sum]
  have hmoment (i j : Fin n) :
      markAverage q n (fun b => (coinValue (b i) - q) * (coinValue (b j) - q)) =
        if i = j then q * (1 - q) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      rw [markAverage_coordinate q n i (fun b => (coinValue b - q) * (coinValue b - q))]
      norm_num [coinValue]
      <;> ring
    · rw [if_neg hij, markAverage_two q n i j hij (fun b => coinValue b - q) (fun b => coinValue b - q)]
      norm_num [coinValue]
      <;> ring
  simp only [hmoment]
  have hinner (i : Fin n) (hi : i ∈ I) :
      (∑ j ∈ I, if i = j then q * (1 - q) else 0) = q * (1 - q) := by
    simp [hi]
  rw [sum_congr rfl hinner]
  simp
  <;> ring

noncomputable def markProbability (q : ℝ) (n : ℕ) (E : (Fin n → Bool) → Prop) : ℝ := by
  classical
  exact ∑ b, if E b then markWeight q n b else 0

theorem markProbability_nonneg (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (E : (Fin n → Bool) → Prop) : 0 ≤ markProbability q n E := by
  classical
  apply sum_nonneg
  intro b _
  split_ifs
  · exact markWeight_nonnegative q hq hq1 n b
  · rfl

theorem markProbability_mono (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (E F : (Fin n → Bool) → Prop) (hEF : ∀ b, E b → F b) :
    markProbability q n E ≤ markProbability q n F := by
  classical
  apply sum_le_sum
  intro b _
  by_cases he : E b
  · simp only [he, hEF b he, ite_true]
    exact le_rfl
  · simp only [he, ite_false]
    split_ifs
    · exact markWeight_nonnegative q hq hq1 n b
    · rfl

/-- Chebyshev's inequality specialized to a fixed subset of independent
Bernoulli coordinates. The event is any explicitly bounded deviation event. -/
theorem bernoulliCount_chebyshev (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (I : Finset (Fin n)) (a : ℝ) (ha : 0 < a)
    (E : (Fin n → Bool) → Prop)
    (hdev : ∀ b, E b → a^2 ≤ ((bernoulliCount b I : ℝ) - q * I.card)^2) :
    markProbability q n E ≤ I.card * q * (1 - q) / a^2 := by
  classical
  have hsum : (∑ b, (if E b then markWeight q n b else 0) * a^2) ≤
      markAverage q n (fun b => ((bernoulliCount b I : ℝ) - q * I.card)^2) := by
    apply sum_le_sum
    intro b _
    by_cases he : E b
    · simp only [he, ite_true]
      exact mul_le_mul_of_nonneg_left (hdev b he) (markWeight_nonnegative q hq hq1 n b)
    · simp only [he, ite_false, zero_mul]
      exact mul_nonneg (markWeight_nonnegative q hq hq1 n b) (sq_nonneg _)
  rw [← sum_mul, bernoulliCount_variance] at hsum
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr hsum

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingLaw -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- The finite multilinear interpolation is independent of the enumeration. -/
theorem sample_perm {n : ℕ} (f : Objective n) (p : ℝ) {l m : List (Fin n)}
    (h : l.Perm m) (A : Finset (Fin n)) : sample f l p A = sample f m p A := by
  induction h generalizing A with
  | nil => rfl
  | cons i h ih => simp only [sample, ih]
  | swap i j l => simp only [sample, insert_comm i j]; ring
  | trans h1 h2 ih1 ih2 => exact (ih1 A).trans (ih2 A)

/-- Coordinates outside a chosen pool are ignored exactly. -/
theorem sample_restrict {n : ℕ} (f : Objective n) (P : Finset (Fin n))
    (l : List (Fin n)) (p : ℝ) (A : Finset (Fin n)) :
    sample (fun S => f (S ∩ P)) l p A =
      sample f (l.filter (fun i => i ∈ P)) p (A ∩ P) := by
  classical
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ P
    · simp only [sample, ih, List.filter_cons, decide_eq_true hi, ite_true]
      rw [insert_inter_of_mem hi]
    · simp only [sample, ih, List.filter_cons, decide_eq_false hi, Bool.false_eq_true, ite_false]
      rw [insert_inter_of_notMem hi]
      ring

/-- Independent tape coordinates, with arbitrary labels (no injectivity needed). -/
noncomputable def selectedLabels {m : ℕ} :
    (n : ℕ) → (Fin n → Fin m) → (Fin n → Bool) → Finset (Fin m)
  | 0, _, _ => ∅
  | n+1, labels, coins => if coins 0 then
      insert (labels 0) (selectedLabels n (Fin.tail labels) (Fin.tail coins))
    else selectedLabels n (Fin.tail labels) (Fin.tail coins)

theorem mem_selectedLabels {m n : ℕ} (labels : Fin n → Fin m) (coins : Fin n → Bool)
    (i : Fin m) : i ∈ selectedLabels n labels coins ↔ ∃ j, labels j = i ∧ coins j = true := by
  induction n with
  | zero => simp [selectedLabels]
  | succ n ih =>
    rw [Fin.exists_fin_succ]
    simp only [selectedLabels]
    cases hc : coins 0 <;>
      simp only [hc, Bool.false_eq_true, ite_false, ite_true, mem_insert, ih, Fin.tail,
        true_and, and_true, false_and, and_false, false_or, or_false, eq_comm]

theorem selectedLabels_id {n : ℕ} (coins : Fin n → Bool) :
    selectedLabels n id coins = univ.filter (fun i => coins i = true) := by
  ext i
  simp [mem_selectedLabels]

/-- Exact interpolation/product-law equality, proved by a finite recursion. -/
theorem sample_ofFn_average {m : ℕ} (f : Objective m) (q : ℝ)
    (n : ℕ) (labels : Fin n → Fin m) (A : Finset (Fin m)) :
    sample f (List.ofFn labels) q A =
      markAverage q n (fun coins => f (A ∪ selectedLabels n labels coins)) := by
  induction n generalizing A with
  | zero => simp [sample, selectedLabels, markAverage_zero]
  | succ n ih =>
    rw [List.ofFn_succ, markAverage_succ]
    simp only [sample, selectedLabels, Fin.cons_zero, Fin.tail_cons,
      Bool.false_eq_true, ite_false, ite_true]
    rw [ih, ih]
    simp only [show Fin.tail labels = (fun i => labels i.succ) by rfl, insert_union, union_insert]
    ring

/-- Sampling all ambient coordinates and restricting to P equals the finite
multilinear interpolation on P itself. -/
theorem sample_finset_average {n : ℕ} (f : Objective n) (P : Finset (Fin n)) (q : ℝ) :
    sample f P.toList q ∅ =
      markAverage q n (fun coins => f (P ∩ univ.filter (fun i => coins i = true))) := by
  classical
  have hp : ((List.finRange n).filter (fun i => i ∈ P)).Perm P.toList := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _)
      P.nodup_toList).mpr
    intro i
    simp
  have h := sample_ofFn_average (fun S => f (S ∩ P)) q n id ∅
  rw [List.ofFn_id, sample_restrict, sample_perm f q hp] at h
  simpa only [selectedLabels_id, empty_inter, inter_empty, empty_union, inter_comm] using h

/-- The actual uniform timestamp prefix has precisely the finite multilinear
law, for every objective (no submodularity or nonnegativity needed). -/
theorem uniform_prefix_value {n : ℕ} (f : Objective n) (P : Finset (Fin n))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∫ times, f (P ∩ sampleSet q times) ∂uniformClocks n) = sample f P.toList q ∅ := by
  rw [sample_finset_average]
  convert uniform_marks_average q hq0 hq1 n
    (fun coins => f (P ∩ univ.filter (fun i => coins i = true))) using 1
  simp only [sampleSet, privateMarks, decide_eq_true_eq]

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.SamplingBlocks -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

theorem sample_append {n : ℕ} (f : Objective n) (l m : List (Fin n))
    (p : ℝ) (A : Finset (Fin n)) :
    sample (sample f m p) l p A = sample f (l++m) p A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [sample, List.cons_append, ih]

theorem sample_toFinset {n : ℕ} (f : Objective n) (l : List (Fin n))
    (hl : l.Nodup) (p : ℝ) (A : Finset (Fin n)) :
    sample f l p A = sample f l.toFinset.toList p A := by
  apply sample_perm
  apply (List.perm_ext_iff_of_nodup hl l.toFinset.nodup_toList).mpr
  simp

/-- The two-block interpolation on its diagonal is precisely the pool's
ordinary independent subset expectation. -/
theorem blockExtension_diagonal {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (hDP : D ⊆ P) (p : ℝ) :
    blockExtension f D.toList (P\D).toList p p = sample f P.toList p ∅ := by
  have hdis : Disjoint D (P\D) := disjoint_left.mpr (by
    intro i hi h; exact (mem_sdiff.mp h).2 hi)
  have hl : (D.toList ++ (P\D).toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨D.nodup_toList, (P\D).nodup_toList, ?_⟩
    intro a ha b hb hab
    subst b
    exact disjoint_left.mp hdis (by simpa using ha) (by simpa using hb)
  unfold blockExtension
  rw [sample_append, sample_toFinset _ _ hl]
  have heq : (D.toList ++ (P\D).toList).toFinset = P := by
    simp only [List.toFinset_append, toList_toFinset]
    exact union_sdiff_of_subset hDP
  rw [heq]

/-- Exact execution-law identification of the first term in the dense
comparison used by `lem:pruned`. -/
theorem uniform_prefix_blockExtension {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (hDP : D ⊆ P)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ times, f (P ∩ sampleSet p times) ∂uniformClocks n) =
      blockExtension f D.toList (P\D).toList p p := by
  rw [uniform_prefix_value f P p hp0 hp1, blockExtension_diagonal f P D hDP p]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingDerivative -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

theorem sample_sub {n : ℕ} (f g : Objective n) (l : List (Fin n)) (p : ℝ)
    (A : Finset (Fin n)) :
    sample (fun S => f S-g S) l p A = sample f l p A-sample g l p A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [sample, ih]; ring

/-- Coordinate expansion of the derivative. Each label is removed before
its marginal is evaluated, matching conditioning on its arrival time. -/
theorem sampleDeriv_eq_sum {n : ℕ} (f : Objective n) (l : List (Fin n))
    (hl : l.Nodup) (p : ℝ) (A : Finset (Fin n)) :
    sampleDeriv f l p A = ∑ i ∈ l.toFinset,
      sample (fun S => f (insert i S)-f S) (l.erase i) p A := by
  induction l generalizing A with
  | nil => simp [sampleDeriv]
  | cons i l ih =>
    obtain ⟨hil,hl⟩ := List.nodup_cons.mp hl
    have hi : i ∉ l.toFinset := by simpa using hil
    rw [sampleDeriv, ih hl A, ih hl (insert i A), List.toFinset_cons, sum_insert hi]
    simp only [List.erase_cons_head]
    have hfirst : sample f l p (insert i A)-sample f l p A =
        sample (fun S => f (insert i S)-f S) l p A := by
      rw [sample_sub, sample_insert]
    rw [hfirst, mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hji : j ≠ i := by intro h; subst j; exact hi hj
    rw [List.erase_cons_tail (by simpa using hji.symm), sample]

/-- Partial derivatives of the two-block extension are sums of the actual
one-label deleted-pool expected marginals. -/
theorem blockPartial_coordinate_sum {n : ℕ} (f : Objective n)
    (D U : List (Fin n)) (hD : D.Nodup) (p : ℝ) :
    blockPartial f D U p p = ∑ i ∈ D.toFinset,
      sample (fun S => f (insert i S)-f S) ((D.erase i)++U) p ∅ := by
  unfold blockPartial
  rw [sampleDeriv_eq_sum _ _ hD]
  apply sum_congr rfl
  intro i _
  have hf : (fun S => sample f U p (insert i S)-sample f U p S) =
      sample (fun S => f (insert i S)-f S) U p := by
    funext S
    rw [sample_sub, sample_insert]
  rw [hf, sample_append]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingMarginals -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- A label's marginal against the other pool labels already arrived. -/
noncomputable def deletedPoolMarginal {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (t : ℝ) (times : Fin n → ℝ) : ℝ :=
  let A := P.erase i ∩ sampleSet t times
  f (insert i A)-f A

/-- Exact expected coordinate marginal for independent pool timestamps. -/
theorem deletedPoolMarginal_average {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n) =
      sample (fun S => f (insert i S)-f S) (P.erase i).toList t ∅ :=
  uniform_prefix_value (fun S => f (insert i S)-f S) (P.erase i) t ht0 ht1

/-- The actual deleted-coordinate expected marginals sum to the first partial
of the finite two-block extension. This discharges the dense comparison's
one-label conditioning identity independently of the online policy. -/
theorem blockPartial_expected_marginals {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (hDP : D ⊆ P) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    blockPartial f D.toList (P\D).toList t t =
      ∑ i ∈ D, ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n := by
  rw [blockPartial_coordinate_sum _ _ _ D.nodup_toList]
  simp only [toList_toFinset]
  apply sum_congr rfl
  intro i hi
  have hl : ((D.toList.erase i)++(P\D).toList).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨D.nodup_toList.erase i, (P\D).nodup_toList, ?_⟩
    intro a ha b hb hab
    subst b
    have haD : a ∈ D := by simpa using List.mem_of_mem_erase ha
    have hbD : a ∉ D := (mem_sdiff.mp (by simpa using hb : a ∈ P\D)).2
    exact hbD haD
  have heq : ((D.toList.erase i)++(P\D).toList).toFinset = P.erase i := by
    ext j
    simp only [List.mem_toFinset, List.mem_append, D.nodup_toList.mem_erase_iff,
      mem_toList, mem_sdiff, mem_erase]
    constructor
    · rintro (⟨hji,hj⟩ | ⟨hj,hnD⟩)
      · exact ⟨hji,hDP hj⟩
      · exact ⟨fun h => hnD (by subst j; exact hi),hj⟩
    · rintro ⟨hji,hj⟩
      by_cases hjD : j ∈ D
      · exact Or.inl ⟨hji,hjD⟩
      · exact Or.inr ⟨hj,hjD⟩
  rw [sample_toFinset _ _ hl, heq, deletedPoolMarginal_average f P i t ht0 ht1]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingArrival -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Joint measurability when both the timestamp vector and cutoff vary. -/
theorem measurable_variable_sampleSet (n : ℕ) :
    Measurable (fun x : (Fin n → ℝ) × ℝ => sampleSet x.2 x.1) := by
  classical
  have hb : Measurable (fun x : (Fin n → ℝ) × ℝ =>
      fun i => decide (x.1 i ≤ x.2)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    have he : MeasurableSet {x : (Fin n → ℝ) × ℝ | x.1 i ≤ x.2} :=
      measurableSet_le ((measurable_pi_apply i).comp measurable_fst) measurable_snd
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using he
  have hf : Measurable (fun b : Fin n → Bool => univ.filter (fun i => b i = true)) :=
    Measurable.of_discrete
  simpa [sampleSet, Function.comp_def] using hf.comp hb

theorem measurable_deletedPoolMarginal {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) :
    Measurable (fun x : (Fin n → ℝ) × ℝ => deletedPoolMarginal f P i x.2 x.1) := by
  have hs : Measurable (fun x : (Fin n → ℝ) × ℝ => P.erase i ∩ sampleSet x.2 x.1) :=
    (Measurable.of_discrete : Measurable (fun S : Finset (Fin n) => P.erase i ∩ S)).comp
      (measurable_variable_sampleSet n)
  exact (Measurable.of_discrete : Measurable (fun A : Finset (Fin n) =>
    f (insert i A)-f A)).comp hs

theorem deletedPoolMarginal_update {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (t u : ℝ) (times : Fin n → ℝ) :
    deletedPoolMarginal f P i t (Function.update times i u) =
      deletedPoolMarginal f P i t times := by
  classical
  have he : P.erase i ∩ sampleSet t (Function.update times i u) =
      P.erase i ∩ sampleSet t times := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [sampleSet, Function.update_of_ne hj, hj]
  simp only [deletedPoolMarginal, he]

theorem deletedPoolWindow_integrable {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (T : ℝ) :
    Integrable (timeWindow T (fun x : (Fin n → ℝ) × ℝ =>
      deletedPoolMarginal f P i x.2 x.1)) ((uniformClocks n).prod unitLaw) := by
  classical
  let select := fun x : (Fin n → ℝ) × ℝ =>
    (P.erase i ∩ sampleSet x.2 x.1, decide (0 ≤ x.2 ∧ x.2 ≤ T))
  have hs : Measurable select := by
    apply Measurable.prodMk
    · exact (Measurable.of_discrete : Measurable (fun S : Finset (Fin n) => P.erase i ∩ S)).comp
        (measurable_variable_sampleSet n)
    · apply measurable_to_bool
      have he : MeasurableSet {x : (Fin n → ℝ) × ℝ | 0 ≤ x.2 ∧ x.2 ≤ T} :=
        (measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using he
  convert finite_value_integrable ((uniformClocks n).prod unitLaw) select hs
    (fun a : Finset (Fin n) × Bool => if a.2 then f (insert i a.1)-f a.1 else 0) using 1
  funext x
  simp [select, timeWindow, deletedPoolMarginal]

/-- Exact conditioning on an arrival time for the concrete deleted-pool
marginal. Both measurability and integrability are discharged. -/
theorem deletedPool_arrival_integral {n : ℕ} (f : Objective (n+1))
    (P : Finset (Fin (n+1))) (i : Fin (n+1)) (T : ℝ)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ times, if 0 ≤ times i ∧ times i ≤ T then
      deletedPoolMarginal f P i (times i) times else 0 ∂uniformClocks (n+1)) =
      ∫ t in 0..T, ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks (n+1) := by
  classical
  let G := fun x : (Fin (n+1) → ℝ) × ℝ => deletedPoolMarginal f P i x.2 x.1
  let F := fun times : Fin (n+1) → ℝ => timeWindow T G (times,times i)
  have hm : Measurable (timeWindow T G) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
      (measurable_deletedPoolMarginal f P i) measurable_const
  have hF : Measurable F := hm.comp (measurable_id.prodMk (measurable_pi_apply i))
  have hG := deletedPoolWindow_integrable f P i T
  have he (x : (Fin (n+1) → ℝ) × ℝ) : F (Function.update x.1 i x.2) = timeWindow T G x := by
    simp only [F, G, timeWindow, Function.update_self, deletedPoolMarginal_update]
  change (∫ times, F times ∂uniformClocks (n+1)) = _
  rw [← uniformClock_integral_refresh i F hF.aestronglyMeasurable]
  simp only [he]
  rw [integral_prod _ hG]
  change (∫ ω, ∫ u, timeWindow T G (ω,u) ∂unitLaw ∂uniformClocks (n+1)) = _
  simp_rw [timeWindow_integral T hT0 hT1 G]
  exact timeWindow_fubini (uniformClocks (n+1)) T hT0 hT1 G hG

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingCredit -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Full coordinate marginal ledger for comparator arrivals in the live window.
It uses the observed pool prefix with the arriving coordinate deleted. -/
noncomputable def comparatorArrivalCredit {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (c T : ℝ) (times : Fin n → ℝ) : ℝ :=
  ∑ i ∈ D, if c < times i ∧ times i ≤ T then
    deletedPoolMarginal f P i (times i) times else 0

noncomputable def poolArrivalWindow {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (T : ℝ) (times : Fin n → ℝ) : ℝ :=
  if 0 ≤ times i ∧ times i ≤ T then deletedPoolMarginal f P i (times i) times else 0

theorem poolArrivalWindow_integrable {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (T : ℝ) :
    Integrable (poolArrivalWindow f P i T) (uniformClocks n) := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let G := fun x : (Fin (n+1) → ℝ) × ℝ => deletedPoolMarginal f P i x.2 x.1
    have hm : Measurable (timeWindow T G) :=
      Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
        (measurable_deletedPoolMarginal f P i) measurable_const
    have hF : Measurable (poolArrivalWindow f P i T) :=
      hm.comp (measurable_id.prodMk (measurable_pi_apply i))
    have hi : Integrable (fun x : (Fin (n+1) → ℝ) × ℝ =>
        poolArrivalWindow f P i T (Function.update x.1 i x.2))
        ((uniformClocks (n+1)).prod unitLaw) := by
      convert deletedPoolWindow_integrable f P i T using 1
      funext x
      simp [poolArrivalWindow, timeWindow, deletedPoolMarginal_update]
    exact ((uniformClock_refresh_preserving i).integrable_comp hF.aestronglyMeasurable).mp hi

theorem poolArrivalWindow_average {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ times, poolArrivalWindow f P i T times ∂uniformClocks n) =
      ∫ t in 0..T, ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact deletedPool_arrival_integral f P i T hT0 hT1

/-- Removing the early arrival window is a pointwise finite-ledger identity,
including times equal to either endpoint. -/
theorem comparatorArrivalCredit_sub_windows {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (c T : ℝ) (hc : 0 ≤ c) (hcT : c ≤ T)
    (times : Fin n → ℝ) :
    comparatorArrivalCredit f P D c T times =
      (∑ i ∈ D, poolArrivalWindow f P i T times) -
      ∑ i ∈ D, poolArrivalWindow f P i c times := by
  classical
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold poolArrivalWindow
  by_cases hct : c < times i
  · have h0 : 0 ≤ times i := hc.trans hct.le
    have hnc : ¬ times i ≤ c := not_le.mpr hct
    simp [hct, h0, hnc]
  · have hle : times i ≤ c := le_of_not_gt hct
    have hT : times i ≤ T := hle.trans hcT
    simp [hct, hle, hT]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedComparatorTrace -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- A comparator trace sums exactly the deleted-pool coordinate marginals
when its ordered prefixes agree with the chronological pool prefixes. -/
theorem comparatorCredit_eq_deleted_sum {n : ℕ} (f : Objective n)
    (D Q P : Finset (Fin n)) (times : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (hs : l.Pairwise (fun i j => times i < times j))
    (hp : ∀ i ∈ l, Q.erase i ∩ sampleSet (times i) times =
      P ∪ (l.toFinset.filter (fun j => times j < times i))) :
    comparatorCredit f D P l =
      ∑ i ∈ l.toFinset, if i ∈ D then deletedPoolMarginal f Q i (times i) times else 0 := by
  induction l generalizing P with
  | nil => simp [comparatorCredit]
  | cons e l ih =>
    obtain ⟨hen,hln⟩ := List.nodup_cons.mp hl
    obtain ⟨hfirst,hsl⟩ := List.pairwise_cons.mp hs
    have hempty : ((e::l).toFinset.filter (fun j => times j < times e)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj,hjt⟩ := mem_filter.mp hj
      rcases List.mem_cons.mp (List.mem_toFinset.mp hj) with rfl | hj
      · exact (lt_irrefl _ hjt)
      · exact (not_lt.mpr (hfirst j hj).le) hjt
    have hhead := hp e (by simp)
    rw [hempty, union_empty] at hhead
    have htail : ∀ i ∈ l, Q.erase i ∩ sampleSet (times i) times =
        insert e P ∪ (l.toFinset.filter (fun j => times j < times i)) := by
      intro i hi
      rw [hp i (List.mem_cons_of_mem _ hi)]
      have he : times e < times i := hfirst i hi
      ext j
      by_cases hje : j = e
      · subst j; simp [he]
      · simp [hje]
    have hrest := ih (insert e P) hln hsl htail
    have hene : e ∉ l.toFinset := by simpa using hen
    simp only [comparatorCredit, List.toFinset_cons, sum_insert hene]
    rw [hrest]
    congr 1
    simp only [deletedPoolMarginal,hhead]

/-- Exact chronological comparator-credit identity on distinct timestamps.
The initial observed pool is the cutoff prefix; the continuation contains
precisely the pool arrivals in the stated window. -/
theorem comparatorCredit_timedArrivals {n : ℕ} (f : Objective n)
    (D Q : Finset (Fin n)) (hDQ : D ⊆ Q) (times : Fin n → ℝ)
    (hinj : Function.Injective times) (c T : ℝ) (hcT : c ≤ T) :
    comparatorCredit f D (Q ∩ sampleSet c times)
      (timedArrivals (Q.filter (fun i => c < times i ∧ times i ≤ T)) times) =
      comparatorArrivalCredit f Q D c T times := by
  let S := Q.filter (fun i => c < times i ∧ times i ≤ T)
  let l := timedArrivals S times
  have hl : l.Nodup := timedArrivals_nodup S times
  have hs : l.Pairwise (fun i j => times i < times j) := by
    apply ((timedArrivals_sorted S times).and hl).imp
    intro i j hij
    exact lt_of_le_of_ne hij.1 (fun ht => hij.2 (hinj ht))
  have he : l.toFinset = S := by ext i; simp [l]
  have hp : ∀ i ∈ l, Q.erase i ∩ sampleSet (times i) times =
      Q ∩ sampleSet c times ∪ l.toFinset.filter (fun j => times j < times i) := by
    intro i hi
    have hiS : i ∈ S := (mem_timedArrivals S times i).mp hi
    obtain ⟨hiQ,hci,hiT⟩ := mem_filter.mp hiS
    rw [he]
    ext j
    simp only [mem_inter, mem_erase, sampleSet, mem_filter, mem_univ, true_and,
      mem_union, S]
    constructor
    · rintro ⟨⟨hji,hjQ⟩,hjt⟩
      have hjt' : times j < times i := lt_of_le_of_ne hjt (fun h => hji (hinj h))
      by_cases hjc : times j ≤ c
      · exact Or.inl ⟨hjQ,hjc⟩
      · exact Or.inr ⟨⟨hjQ,not_le.mp hjc,hjt.trans hiT⟩,hjt'⟩
    · rintro (⟨hjQ,hjc⟩ | ⟨⟨hjQ,hcj,hjT⟩,hji⟩)
      · exact ⟨⟨fun h => by subst j; linarith, hjQ⟩,hjc.trans hci.le⟩
      · exact ⟨⟨fun h => by subst j; exact (lt_irrefl _ hji),hjQ⟩,hji.le⟩
  rw [comparatorCredit_eq_deleted_sum f D Q (Q ∩ sampleSet c times) times l hl hs hp, he]
  unfold comparatorArrivalCredit
  rw [sum_filter]
  calc
    (∑ i ∈ Q, if c < times i ∧ times i ≤ T then
      if i ∈ D then deletedPoolMarginal f Q i (times i) times else 0 else 0) =
      ∑ i ∈ Q, if i ∈ D then
        (if c < times i ∧ times i ≤ T then deletedPoolMarginal f Q i (times i) times else 0) else 0 := by
          apply sum_congr rfl
          intro i hi
          split_ifs <;> rfl
    _ = _ := by
      rw [← sum_filter]
      congr 1
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hDQ h,h⟩⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPoolRestriction -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem prunedPoolComparatorCredit_congr_pool {n : ℕ} (f : Objective n)
    (D Q R P : Finset (Fin n)) (l : List (ℝ × Fin n))
    (h : ∀ x ∈ l, x.2 ∈ Q ↔ x.2 ∈ R) :
    prunedPoolComparatorCredit f D Q P l = prunedPoolComparatorCredit f D R P l := by
  induction l generalizing P with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    simp only [prunedPoolComparatorCredit]
    rw [show (if e ∈ Q then insert e P else P) = (if e ∈ R then insert e P else P) from
      if_congr (h (raw,e) (by simp)) rfl rfl]
    congr 1
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The frozen key predicate may include elements already observed during
training. Restricting it to the supplied live ground set leaves the actual
comparator ledger unchanged. -/
theorem prunedPoolComparatorCredit_restrict {n : ℕ} (f : Objective n)
    (D Q P S : Finset (Fin n)) (l : List (ℝ × Fin n))
    (h : ∀ x ∈ l, x.2 ∈ S) :
    prunedPoolComparatorCredit f D Q P l = prunedPoolComparatorCredit f D (Q ∩ S) P l := by
  apply prunedPoolComparatorCredit_congr_pool
  intro x hx
  simp only [mem_inter,h x hx,and_true]

/-- The actual comparator ledger along all live arrivals (including nonpool
items) is the coordinate arrival credit used by the uniform sampling law. -/
theorem prunedPoolComparatorCredit_timedArrivals {n : ℕ} (f : Objective n)
    (D Q S : Finset (Fin n)) (hDQ : D ⊆ Q) (hQS : Q ⊆ S)
    (times raw : Fin n → ℝ) (hinj : Function.Injective times)
    (c T : ℝ) (hcT : c ≤ T) :
    prunedPoolComparatorCredit f D Q (Q ∩ sampleSet c times)
      ((timedArrivals (S.filter (fun i => c < times i ∧ times i ≤ T)) times).map
        (fun i => (raw i,i))) = comparatorArrivalCredit f Q D c T times := by
  rw [prunedPoolComparatorCredit_eq_filtered f D Q _ hDQ]
  simp only [List.map_map,Function.comp_def,List.map_id']
  change comparatorCredit f D (Q ∩ sampleSet c times)
    ((timedArrivals (S.filter (fun i => c < times i ∧ times i ≤ T)) times).filter (fun e => e ∈ Q)) = _
  rw [← timedArrivals_filter _ _ hinj]
  have hset : (S.filter (fun i => c < times i ∧ times i ≤ T)).filter (fun e => e ∈ Q) =
      Q.filter (fun i => c < times i ∧ times i ≤ T) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hQS h.1,h.2⟩,h.1⟩⟩
  rw [hset]
  exact comparatorCredit_timedArrivals f D Q hDQ times hinj c T hcT

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedEffectivePool -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- Restricting the frozen pool to unobserved live elements yields exactly
the deterministic comparison used after conditioning on training/validation.
No assertion that the global key predicate excludes old elements is needed. -/
theorem pruned_effective_pool_comparison {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (D S : Finset (Fin n))
    (pre post : List (ℝ × Fin n)) (hpost : (post.map Prod.snd).Nodup)
    (hdis : Disjoint (pre.map Prod.snd).toFinset (post.map Prod.snd).toFinset)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hS : ∀ x ∈ pre ++ post, x.2 ∈ S)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S)
    (ht : ∀ x ∈ pre ++ post, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    let P := Q ∩ (pre.map Prod.snd).toFinset
    let U := (P \ D) ∩ ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset
    f P + prunedPoolComparatorCredit f D Q P post - f U +
      prunedAcceptedCharge k f s (pre ++ post) - prunedComparatorCharge k f D s (pre ++ post) ≤
      f (prunedObserveRunList k f s (pre ++ post)).accepted := by
  have hprefix : prunedFrozenPool k f s.memory ∩ (pre.map Prod.snd).toFinset =
      (prunedFrozenPool k f s.memory ∩ S) ∩ (pre.map Prod.snd).toFinset := by
    ext i
    simp only [mem_inter]
    constructor
    · rintro ⟨hiQ,hi⟩
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact ⟨⟨hiQ,hS x (List.mem_append_left _ hx)⟩,hi⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have h := pruned_actual_live_charge_comparison k f hf hn D (prunedFrozenPool k f s.memory)
    (hD.trans inter_subset_left) pre post hpost hdis s hs hbase rfl hA ht
  dsimp only at h ⊢
  rw [hprefix] at h
  rw [prunedPoolComparatorCredit_restrict f D (prunedFrozenPool k f s.memory) _ S post
    (fun x hx => hS x (List.mem_append_right _ hx))] at h
  exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCanonicalComparison -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedCanonicalList {n : ℕ} (k : ℕ) (S : Finset (Fin n))
    (times : Fin n → ℝ) (T : ℝ) : List (ℝ × Fin n) :=
  (timedArrivals (S.filter (fun i => times i ≤ T)) times).map
    (fun i => (prunedLiveRawTime k (times i),i))

theorem prunedCanonicalList_partition {n : ℕ} (k : ℕ) (S : Finset (Fin n))
    (times : Fin n → ℝ) (hinj : Function.Injective times) (c T : ℝ) (hcT : c ≤ T) :
    prunedCanonicalList k S times c ++
      (timedArrivals (S.filter (fun i => c < times i ∧ times i ≤ T)) times).map
        (fun i => (prunedLiveRawTime k (times i),i)) = prunedCanonicalList k S times T := by
  have hp := sorted_filter_partition times (timedArrivals (S.filter (fun i => times i ≤ T)) times)
    (timedArrivals_sorted _ _) c
  rw [← timedArrivals_filter _ _ hinj, ← timedArrivals_filter _ _ hinj] at hp
  have hpre : (S.filter (fun i => times i ≤ T)).filter (fun i => times i ≤ c) =
      S.filter (fun i => times i ≤ c) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hcT⟩,h.2⟩⟩
  have hpost : (S.filter (fun i => times i ≤ T)).filter (fun i => c < times i) =
      S.filter (fun i => c < times i ∧ times i ≤ T) := by
    ext i
    simp only [mem_filter]
    tauto
  rw [hpre,hpost] at hp
  exact (List.map_append ..).symm.trans (congrArg (List.map (fun i => (prunedLiveRawTime k (times i),i))) hp)

/-- The actual fixed-pool live inequality in the coordinate form used by
sampling and dense-set expectations. Distinct clocks are the sole ordering
condition; all decisions and charges are generated by the actual program. -/
theorem pruned_canonical_live_comparison {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S D : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i) (c : ℝ) (hc : c ≤ Constants.t2)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    let all := prunedCanonicalList k S times Constants.t2
    f (Q ∩ sampleSet c times) + comparatorArrivalCredit f Q D c Constants.t2 times -
      f ((Q \ D) ∩ (sampleSet c times \ sampleSet Constants.t1 times)) +
      prunedAcceptedCharge k f s all - prunedComparatorCharge k f D s all ≤
      f (prunedObserveRunList k f s all).accepted := by
  let Q := prunedFrozenPool k f s.memory ∩ S
  let pre := prunedCanonicalList k S times c
  let post := (timedArrivals (S.filter (fun i => c < times i ∧ times i ≤ Constants.t2)) times).map
    (fun i => (prunedLiveRawTime k (times i),i))
  have hpreSet : (pre.map Prod.snd).toFinset = S.filter (fun i => times i ≤ c) := by
    ext i
    simp [pre,prunedCanonicalList,List.map_map,Function.comp_def]
  have hpostSet : (post.map Prod.snd).toFinset = S.filter (fun i => c < times i ∧ times i ≤ Constants.t2) := by
    ext i
    simp [post,List.map_map,Function.comp_def]
  have hpostNodup : (post.map Prod.snd).Nodup := by
    simpa [post,List.map_map,Function.comp_def] using
      timedArrivals_nodup (S.filter (fun i => c < times i ∧ times i ≤ Constants.t2)) times
  have hdis : Disjoint (pre.map Prod.snd).toFinset (post.map Prod.snd).toFinset := by
    rw [hpreSet,hpostSet]
    apply disjoint_left.mpr
    intro i hi hj
    exact not_lt.mpr (mem_filter.mp hi).2 (mem_filter.mp hj).2.1
  have hS : ∀ x ∈ pre ++ post, x.2 ∈ S := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have h : x.2 ∈ (pre.map Prod.snd).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
      rw [hpreSet] at h
      exact (mem_filter.mp h).1
    · have h : x.2 ∈ (post.map Prod.snd).toFinset := List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
      rw [hpostSet] at h
      exact (mem_filter.mp h).1
  have hpart : pre ++ post = prunedCanonicalList k S times Constants.t2 :=
    prunedCanonicalList_partition k S times hinj c Constants.t2 hc
  have ht : ∀ x ∈ pre ++ post, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t2 := by
    intro x hx
    rw [hpart] at hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hiS,hit⟩ := mem_filter.mp ((mem_timedArrivals _ _ _).mp hi)
    exact ⟨prunedLiveRawTime_ge_validation k hk _ (ht0 i hiS),by
      rw [prunedLiveTime_rawTime k hk]; exact hit⟩
  have hP : Q ∩ (pre.map Prod.snd).toFinset = Q ∩ sampleSet c times := by
    rw [hpreSet]
    ext i
    simp only [mem_inter,mem_filter,sampleSet,mem_univ,true_and]
    have hiS : i ∈ Q → i ∈ S := fun h => (mem_inter.mp h).2
    tauto
  have hU : ((Q ∩ (pre.map Prod.snd).toFinset) \ D) ∩
      ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset =
      (Q \ D) ∩ (sampleSet c times \ sampleSet Constants.t1 times) := by
    rw [hP]
    ext i
    simp only [mem_inter,mem_sdiff,sampleSet,mem_filter,mem_univ,true_and,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨⟨⟨hiQ,hic⟩,hiD⟩,x,hx,hxi⟩
      obtain ⟨hxpre,hxlate⟩ := List.mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hxpre
      dsimp only at hxi
      subst j
      have hlate : Constants.t1 < times i := by simpa only [prunedLiveTime_rawTime k hk,decide_eq_true_eq] using hxlate
      exact ⟨⟨hiQ,hiD⟩,hic,not_le.mpr hlate⟩
    · rintro ⟨⟨hiQ,hiD⟩,hic,hilate⟩
      refine ⟨⟨⟨hiQ,hic⟩,hiD⟩,(prunedLiveRawTime k (times i),i),?_,rfl⟩
      apply List.mem_filter.mpr
      refine ⟨?_,?_⟩
      · apply List.mem_map.mpr
        exact ⟨i,(mem_timedArrivals _ _ _).mpr (mem_filter.mpr ⟨(mem_inter.mp hiQ).2,hic⟩),rfl⟩
      · simpa only [prunedLiveTime_rawTime k hk,decide_eq_true_eq] using not_le.mp hilate
  have hcredit := prunedPoolComparatorCredit_timedArrivals f D Q S hD inter_subset_right
    times (fun i => prunedLiveRawTime k (times i)) hinj c Constants.t2 hc
  have h := pruned_effective_pool_comparison k f hf hn D S pre post hpostNodup hdis s hs hbase hA hS hD ht
  change f (Q ∩ (pre.map Prod.snd).toFinset) +
    prunedPoolComparatorCredit f D Q (Q ∩ (pre.map Prod.snd).toFinset) post -
      f (((Q ∩ (pre.map Prod.snd).toFinset) \ D) ∩
        ((pre.filter (fun x => Constants.t1 < prunedLiveTime k x.1)).map Prod.snd).toFinset) +
      prunedAcceptedCharge k f s (pre ++ post) - prunedComparatorCharge k f D s (pre ++ post) ≤
      f (prunedObserveRunList k f s (pre ++ post)).accepted at h
  rw [hU,hP,hcredit,hpart] at h
  exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedTotalCount -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedExceptionalEvents {n : ℕ} (f : Objective n) (M : ℝ) : List (ℝ × Fin n) → ℕ
  | [] => 0
  | (_,e)::l => (if M < f {e} then 1 else 0) + prunedExceptionalEvents f M l

/-- Each actual acceptance either contributes a normal queue event or is an
exceptional singleton. The bound holds for arbitrary streams and objectives. -/
theorem prunedObserveRunList_card_le_events {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    (prunedObserveRunList k f s l).accepted.card ≤ s.accepted.card +
      queueCount (prunedQueueEvents k f s l) + prunedExceptionalEvents f s.memory.scale l := by
  induction l generalizing s with
  | nil => simp [prunedObserveRunList,prunedQueueEvents,queueCount,prunedExceptionalEvents]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    let next := prunedUncappedObserveAt k f raw s e
    have htail := ih next
    have hscale : next.memory.scale = s.memory.scale := prunedUncappedObserve_scale k f raw s e
    rw [hscale] at htail
    have hsingle : ({e} : Finset (Fin n)) ∩ insert e s.seen = {e} :=
      inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
    have hstep : next.accepted.card ≤ s.accepted.card +
        (if (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted then 1 else 0) +
        (if s.memory.scale < f {e} then 1 else 0) := by
      change (if prunedObserveDecision k f raw s e then insert e s.accepted else s.accepted).card ≤ _
      have hevent : (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted =
          decide (prunedObserveDecision k f raw s e = true ∧ f {e} ≤ s.memory.scale) := by
        simp only [prunedNormalEvent,hsingle,prunedObserveDecision]
        exact Bool.decide_congr Iff.rfl
      rw [hevent]
      cases hb : prunedObserveDecision k f raw s e
      · simp only [Bool.false_eq_true,false_and,decide_false,↓reduceIte,Nat.add_zero]
        omega
      · by_cases hn : f {e} ≤ s.memory.scale
        · simpa only [true_and,hn,not_lt.mpr hn,decide_true,↓reduceIte,Nat.add_zero] using
            card_insert_le e s.accepted
        · simpa only [true_and,hn,not_le.mp hn,decide_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using
            card_insert_le e s.accepted
    change (prunedObserveRunList k f next l).accepted.card ≤ s.accepted.card +
      ((if (prunedNormalEvent k f raw s.memory (insert e s.seen) s.accepted e).accepted then 1 else 0) +
        queueCount (prunedQueueEvents k f next l)) +
      ((if s.memory.scale < f {e} then 1 else 0) + prunedExceptionalEvents f s.memory.scale l)
    omega

theorem prunedExceptionalEvents_eq_card {n : ℕ} (f : Objective n) (M : ℝ)
    (l : List (ℝ × Fin n)) (hl : (l.map Prod.snd).Nodup) :
    prunedExceptionalEvents f M l = ((l.map Prod.snd).toFinset.filter (fun e => M < f {e})).card := by
  induction l with
  | nil => simp [prunedExceptionalEvents]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    obtain ⟨hen,hln⟩ := List.nodup_cons.mp hl
    have hene : e ∉ (l.map Prod.snd).toFinset := by simpa using hen
    have hne : e ∉ ((l.map Prod.snd).toFinset.filter (fun e => M < f {e})) :=
      fun h => hene (mem_filter.mp h).1
    rw [prunedExceptionalEvents,ih hln]
    simp only [List.map_cons,List.toFinset_cons]
    by_cases he : M < f {e} <;> simp [filter_insert,he,hne,Nat.add_comm]

/-- Full actual uncapped count bound: early pool arrivals, plus normal queue
acceptances, plus the exceptional singleton set. -/
theorem pruned_actual_total_count {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (early late : List (ℝ × Fin n)) (S : Finset (Fin n))
    (hl : (late.map Prod.snd).Nodup) (hS : (late.map Prod.snd).toFinset ⊆ S)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hearly : ∀ x ∈ early, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1)
    (hlate : PrunedLateTimes k Constants.t1 late) :
    ((prunedObserveRunList k f s (early ++ late)).accepted.card : ℝ) ≤
      (prunedFrozenPool k f s.memory ∩ (early.map Prod.snd).toFinset).card +
        Constants.sigma*k*(Constants.t2-Constants.t1) + epochWidth k+1 +
          (S.filter (fun e => s.memory.scale < f {e})).card := by
  let mid := prunedObserveRunList k f s early
  have hm := prunedObserveRunList_live_invariant k f early s hs hb (fun x hx => (hearly x hx).1)
  have hqueue := prunedObserveRunList_early_queue k f early s hQ hT hearly
  have hscale : mid.memory.scale = s.memory.scale := prunedObserveRunList_scale k f early s
  have hpool := prunedObserveRunList_accepted_pool k f (prunedFrozenPool k f s.memory) early s hs hb rfl
    (fun x hx => (hearly x hx).1)
  rw [hA,empty_union] at hpool
  have hcard := card_le_card hpool
  have hnormal := pruned_actual_normal_count k hk f hf hn mid hm.1 hqueue.1 hqueue.2 late hlate
  have hexc : prunedExceptionalEvents f mid.memory.scale late ≤
      (S.filter (fun e => s.memory.scale < f {e})).card := by
    rw [hscale,prunedExceptionalEvents_eq_card f s.memory.scale late hl]
    exact card_le_card (filter_subset_filter _ hS)
  have htotal := prunedObserveRunList_card_le_events k f late mid
  have hrun : prunedObserveRunList k f s (early ++ late) = prunedObserveRunList k f mid late := by
    simp only [prunedObserveRunList,List.foldl_append,mid]
  rw [hrun]
  have hcR : (mid.accepted.card : ℝ) ≤ (prunedFrozenPool k f s.memory ∩ (early.map Prod.snd).toFinset).card := by exact_mod_cast hcard
  have heR : (prunedExceptionalEvents f mid.memory.scale late : ℝ) ≤
      (S.filter (fun e => s.memory.scale < f {e})).card := by exact_mod_cast hexc
  have htR : ((prunedObserveRunList k f mid late).accepted.card : ℝ) ≤
      mid.accepted.card + queueCount (prunedQueueEvents k f mid late) + prunedExceptionalEvents f mid.memory.scale late := by
    exact_mod_cast htotal
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCanonicalCount -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem prunedLateTimes_sorted {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (times : Fin n → ℝ) (l : List (Fin n))
    (hs : l.Pairwise (fun i j => times i ≤ times j)) (previous : ℝ)
    (ht : ∀ i ∈ l, Constants.t1 < times i ∧ times i ≤ Constants.t2)
    (hp : ∀ i ∈ l, previous ≤ times i) :
    PrunedLateTimes k previous (l.map (fun i => (prunedLiveRawTime k (times i),i))) := by
  induction l generalizing previous with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hfirst,hsl⟩ := List.pairwise_cons.mp hs
    have hi := ht i (by simp)
    change validationEnd k ≤ prunedLiveRawTime k (times i) ∧
      Constants.t1 < prunedLiveTime k (prunedLiveRawTime k (times i)) ∧
      previous ≤ prunedLiveTime k (prunedLiveRawTime k (times i)) ∧
      prunedLiveTime k (prunedLiveRawTime k (times i)) ≤ Constants.t2 ∧ _
    rw [prunedLiveTime_rawTime k hk]
    refine ⟨prunedLiveRawTime_ge_validation k hk _ (by
      have ht1 : (0 : ℝ) ≤ Constants.t1 := by norm_num [Constants.t1]
      exact ht1.trans hi.1.le),hi.1,hp i (by simp),hi.2,?_⟩
    exact ih hsl (times i) (fun j hj => ht j (List.mem_cons_of_mem _ hj)) hfirst

/-- Total actual uncapped cardinality under canonical independent-clock
execution, in the precise form needed for early-pool concentration and the
exceptional-singleton tail. -/
theorem pruned_canonical_total_count {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1) :
    ((prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted.card : ℝ) ≤
      ((prunedFrozenPool k f s.memory ∩ S) ∩ sampleSet Constants.t1 times).card +
        Constants.sigma*k*(Constants.t2-Constants.t1) + epochWidth k+1 +
          (S.filter (fun e => s.memory.scale < f {e})).card := by
  let early := prunedCanonicalList k S times Constants.t1
  let R := S.filter (fun i => Constants.t1 < times i ∧ times i ≤ Constants.t2)
  let l := timedArrivals R times
  let late := l.map (fun i => (prunedLiveRawTime k (times i),i))
  have hpart : early ++ late = prunedCanonicalList k S times Constants.t2 :=
    prunedCanonicalList_partition k S times hinj Constants.t1 Constants.t2 (by norm_num [Constants.t1,Constants.t2])
  have hearly : ∀ x ∈ early, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hiS,hit⟩ := mem_filter.mp ((mem_timedArrivals _ _ _).mp hi)
    exact ⟨prunedLiveRawTime_ge_validation k hk _ (ht0 i hiS),by
      rw [prunedLiveTime_rawTime k hk]; exact hit⟩
  have hlt : ∀ i ∈ l, Constants.t1 < times i ∧ times i ≤ Constants.t2 :=
    fun i hi => (mem_filter.mp ((mem_timedArrivals R times i).mp hi)).2
  have hlate : PrunedLateTimes k Constants.t1 late :=
    prunedLateTimes_sorted k hk times l (timedArrivals_sorted R times) Constants.t1 hlt
      (fun i hi => (hlt i hi).1.le)
  have hl : (late.map Prod.snd).Nodup := by
    simpa [late,List.map_map,Function.comp_def] using timedArrivals_nodup R times
  have hSl : (late.map Prod.snd).toFinset ⊆ S := by
    intro i hi
    have hiR : i ∈ R := by simpa [late,l,List.map_map,Function.comp_def] using hi
    exact (mem_filter.mp hiR).1
  have hprefix : prunedFrozenPool k f s.memory ∩ (early.map Prod.snd).toFinset =
      (prunedFrozenPool k f s.memory ∩ S) ∩ sampleSet Constants.t1 times := by
    ext i
    simp [early,prunedCanonicalList,List.map_map,Function.comp_def,sampleSet,and_assoc]
  have h := pruned_actual_total_count k (by omega) f hf hn early late S hl hSl s hs hb hA hQ hT hearly hlate
  rw [hpart,hprefix] at h
  exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCanonicalRevenue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The complete actual live run satisfies the queue revenue lower bound
in canonical strict-prefix coordinates. The payment ledger is eliminated
using its bound by the actual output value, so no separate stochastic
integrability assertion about that ledger is needed. -/
theorem pruned_canonical_revenue {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1) :
    let all := prunedCanonicalList k S times Constants.t2
    IntervalIntegrable (prunedPrefixPrice k f s S times) volume 0 Constants.t2 ∧
    (Constants.sigma*k)*(∫ t in 0..Constants.t2, prunedPrefixPrice k f s S times t) -
      queueJumpError (prunedLambda k)*(f (prunedObserveRunList k f s all).accepted +
        (Constants.sigma*k*(Constants.t2-Constants.t1)+epochWidth k+1)*(s.memory.scale/k)) ≤
      prunedAcceptedCharge k f s all := by
  let early := prunedCanonicalList k S times Constants.t1
  let R := S.filter (fun i => Constants.t1 < times i ∧ times i ≤ Constants.t2)
  let l := timedArrivals R times
  let late := l.map (fun i => (prunedLiveRawTime k (times i),i))
  let mid := prunedObserveRunList k f s early
  have hpart : early ++ late = prunedCanonicalList k S times Constants.t2 :=
    prunedCanonicalList_partition k S times hinj Constants.t1 Constants.t2 (by norm_num [Constants.t1,Constants.t2])
  have hearly : ∀ x ∈ early, validationEnd k ≤ x.1 ∧ prunedLiveTime k x.1 ≤ Constants.t1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hiS,hit⟩ := mem_filter.mp ((mem_timedArrivals _ _ _).mp hi)
    exact ⟨prunedLiveRawTime_ge_validation k hk _ (ht0 i hiS),by
      rw [prunedLiveTime_rawTime k hk]; exact hit⟩
  have hm : PrunedStateInvariant f mid := by
    have aux : ∀ (l : List (ℝ × Fin n)) (q : ExecutionState (prunedQueryPolicy n k).toPolicy),
        PrunedStateInvariant f q → PrunedStateInvariant f (prunedObserveRunList k f q l) := by
      intro l
      induction l with
      | nil => intro q hq; exact hq
      | cons x l ih => intro q hq; exact ih _ (prunedUncappedObserve_invariant k f x.1 q x.2 hq).1
    exact aux early s hs
  have hmQ := prunedObserveRunList_early_queue k f early s hQ hT hearly
  have hmTime : max Constants.t1 mid.memory.lastTime = Constants.t1 := max_eq_left hmQ.2
  have hlt : ∀ i ∈ l, Constants.t1 < times i ∧ times i ≤ Constants.t2 :=
    fun i hi => (mem_filter.mp ((mem_timedArrivals R times i).mp hi)).2
  have hlate : PrunedLateTimes k Constants.t1 late :=
    prunedLateTimes_sorted k hk times l (timedArrivals_sorted R times) Constants.t1 hlt
      (fun i hi => (hlt i hi).1.le)
  have hlate' : PrunedLateTimes k (max Constants.t1 mid.memory.lastTime) late := by
    rw [hmTime]; exact hlate
  have hrev := pruned_full_prefix_revenue k hk f s hs hQ hT S times hinj early late hpart hearly hlate'
  have hcharge := prunedAcceptedCharge_full_queueRevenue k f early late s (fun x hx => (hearly x hx).2) hlate'
  have hval := pruned_actual_revenue_le_value k f hn late mid hm hlate'
  have hscale : mid.memory.scale = s.memory.scale := prunedObserveRunList_scale k f early s
  rw [hscale] at hval
  dsimp only at hcharge
  rw [← hcharge] at hval
  have hout : prunedObserveRunList k f mid late = prunedObserveRunList k f s (early++late) := by
    simp only [prunedObserveRunList,List.foldl_append,mid]
  rw [hout] at hval
  have hcount := pruned_actual_normal_count k (by omega) f hf hn mid hm hmQ.1 hmQ.2 late hlate
  have hmul := mul_le_mul_of_nonneg_right hcount (div_nonneg hs.scale (Nat.cast_nonneg k))
  have hD := queueJumpError_nonnegative _ (prunedLambda_pos k (by omega))
  have herr := mul_le_mul_of_nonneg_left (add_le_add hval hmul) hD
  rw [hpart] at hrev hval herr
  exact ⟨hrev.1,by linarith [hrev.2]⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.BernoulliFourth -/
section
/-! Fourth moments give a uniform O(k⁻²) queue-overload probability. This
polynomial tail suffices after the O(k) hazard prefactor and avoids needing the
paper's overly broad generic-sigma Chernoff assertion. -/
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def maskedCenteredSum (q : ℝ) :
    (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → ℝ
  | 0, _, _ => 0
  | n+1, mask, coins => (if mask 0 then coinValue (coins 0)-q else 0) +
      maskedCenteredSum q n (Fin.tail mask) (Fin.tail coins)

def maskSize : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, mask => (if mask 0 then 1 else 0) + maskSize n (Fin.tail mask)

private theorem average_split (q : ℝ) (n : ℕ)
    (F G : (Fin n → Bool) → ℝ) :
    q*markAverage q n F+(1-q)*markAverage q n G =
      markAverage q n (fun b => q*F b+(1-q)*G b) := by
  rw [markAverage_add, markAverage_mul_left, markAverage_mul_left]

/-- Exact first, second and fourth moments of a selected set of independent
centered Bernoulli coordinates, derived directly from finite product weights. -/
theorem maskedCenteredSum_moments (q : ℝ) (n : ℕ) (mask : Fin n → Bool) :
    markAverage q n (maskedCenteredSum q n mask) = 0 ∧
    markAverage q n (fun b => (maskedCenteredSum q n mask b)^2) =
      maskSize n mask*q*(1-q) ∧
    markAverage q n (fun b => (maskedCenteredSum q n mask b)^4) =
      maskSize n mask*q*(1-q)*(1-3*q*(1-q)) +
        3*(maskSize n mask : ℝ)*((maskSize n mask : ℝ)-1)*(q*(1-q))^2 := by
  induction n with
  | zero => simp [maskedCenteredSum, maskSize, markAverage_zero]
  | succ n ih =>
    obtain ⟨h1,h2,h4⟩ := ih (Fin.tail mask)
    cases hm : mask 0 with
    | false =>
      simp only [maskedCenteredSum, maskSize, hm, Bool.false_eq_true, ite_false,
        zero_add, Fin.tail_cons]
      constructor
      · rw [markAverage_succ]
        simp only [Fin.tail_cons]
        rw [h1]
        ring
      constructor
      · rw [markAverage_succ]
        simp only [Fin.tail_cons]
        rw [h2]
        ring
      · rw [markAverage_succ]
        simp only [Fin.tail_cons]
        rw [h4]
        ring
    | true =>
      simp only [maskSize, hm, ite_true, Nat.cast_add, Nat.cast_one]
      have hstep (p : ℕ) :
          markAverage q (n+1) (fun b => (maskedCenteredSum q (n+1) mask b)^p) =
            markAverage q n (fun b =>
              q*(maskedCenteredSum q n (Fin.tail mask) b+1-q)^p +
              (1-q)*(maskedCenteredSum q n (Fin.tail mask) b-q)^p) := by
        rw [markAverage_succ, average_split]
        congr 1
        funext b
        simp only [maskedCenteredSum, hm, ite_true, Fin.cons_zero, Fin.tail_cons,
          coinValue, Bool.false_eq_true, ite_false]
        congr 1 <;> congr 1 <;> ring
      constructor
      · have h := hstep 1
        simp only [pow_one] at h
        rw [h]
        convert h1 using 1
        congr 1
        funext b
        ring
      constructor
      · rw [hstep]
        calc
          _ = markAverage q n (fun b =>
              (maskedCenteredSum q n (Fin.tail mask) b)^2 + q*(1-q)) := by
            congr 1
            funext b
            ring
          _ = _ := by rw [markAverage_add, markAverage_const, h2]; ring
      · rw [hstep]
        calc
          _ = markAverage q n (fun b =>
              (maskedCenteredSum q n (Fin.tail mask) b)^4 +
              (6*q*(1-q))*(maskedCenteredSum q n (Fin.tail mask) b)^2 +
              (4*q*(1-q)*(1-2*q))*maskedCenteredSum q n (Fin.tail mask) b +
              q*(1-q)*(1-3*q*(1-q))) := by
            congr 1
            funext b
            ring
          _ = _ := by
            simp only [markAverage_add, markAverage_mul_left, markAverage_const,
              h1, h2, h4]
            ring

theorem maskedCenteredSum_eq_sum (q : ℝ) (n : ℕ) (mask coins : Fin n → Bool) :
    maskedCenteredSum q n mask coins =
      ∑ i, if mask i then coinValue (coins i)-q else 0 := by
  induction n with
  | zero => simp [maskedCenteredSum]
  | succ n ih => rw [Fin.sum_univ_succ]; exact congrArg _ (ih _ _)

theorem maskSize_eq_sum (n : ℕ) (mask : Fin n → Bool) :
    (maskSize n mask : ℝ) = ∑ i, if mask i then (1:ℝ) else 0 := by
  induction n with
  | zero => simp [maskSize]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [maskSize, Nat.cast_add]
    rw [ih]
    simp only [Fin.tail]
    cases mask 0 <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.cast_zero,
      Nat.cast_one, zero_add] <;> rfl

/-- The exact fourth centered moment, for any fixed subset of the universe. -/
theorem bernoulliCount_fourth (q : ℝ) (n : ℕ) (I : Finset (Fin n)) :
    markAverage q n (fun b => ((bernoulliCount b I : ℝ)-q*I.card)^4) =
      I.card*q*(1-q)*(1-3*q*(1-q)) +
        3*(I.card : ℝ)*((I.card : ℝ)-1)*(q*(1-q))^2 := by
  classical
  let mask : Fin n → Bool := fun i => decide (i ∈ I)
  have hsize : (maskSize n mask : ℝ) = I.card := by
    rw [maskSize_eq_sum]
    simp [mask]
  have hcenter (b : Fin n → Bool) :
      maskedCenteredSum q n mask b = (bernoulliCount b I : ℝ)-q*I.card := by
    rw [maskedCenteredSum_eq_sum, bernoulliCount_sum]
    simp [mask, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  simpa only [hsize, hcenter] using (maskedCenteredSum_moments q n mask).2.2

/-- Uniform fourth-moment bound depending on the budget, not the universe. -/
theorem bernoulliCount_fourth_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n)) (hI : I.card ≤ k) :
    markAverage q n (fun b => ((bernoulliCount b I : ℝ)-q*I.card)^4) ≤
      4*(k:ℝ)^2 := by
  rw [bernoulliCount_fourth]
  let v := q*(1-q)
  have hv0 : 0 ≤ v := mul_nonneg hq (sub_nonneg.mpr hq1)
  have hv1 : v ≤ 1 := by dsimp [v]; nlinarith [sq_nonneg q]
  have hv2 : v^2 ≤ 1 := by nlinarith
  have hv3 : v*(1-6*v) ≤ 1 := by nlinarith [sq_nonneg v]
  have hm0 : 0 ≤ (I.card : ℝ) := Nat.cast_nonneg _
  have hmk : (I.card : ℝ) ≤ k := by exact_mod_cast hI
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hquad := mul_le_mul_of_nonneg_left hv2 (by positivity : 0 ≤ 3*(I.card:ℝ)^2)
  have hlin := mul_le_mul_of_nonneg_left hv3 hm0
  have heq : (I.card:ℝ)*q*(1-q)*(1-3*q*(1-q)) +
      3*(I.card:ℝ)*((I.card:ℝ)-1)*(q*(1-q))^2 =
      3*(I.card:ℝ)^2*v^2+(I.card:ℝ)*(v*(1-6*v)) := by dsimp [v]; ring
  rw [heq]
  nlinarith [sq_nonneg ((k:ℝ)-(I.card:ℝ))]

/-- Fourth-moment Markov bound for any specified deviation event. -/
theorem bernoulliCount_fourth_tail (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n)) (hI : I.card ≤ k)
    (a : ℝ) (ha : 0 < a) (E : (Fin n → Bool) → Prop)
    (hdev : ∀ b, E b → a^4 ≤ ((bernoulliCount b I : ℝ)-q*I.card)^4) :
    markProbability q n E ≤ 4*(k:ℝ)^2/a^4 := by
  classical
  have hsum : markProbability q n E*a^4 ≤
      markAverage q n (fun b => ((bernoulliCount b I : ℝ)-q*I.card)^4) := by
    unfold markProbability markAverage
    rw [sum_mul]
    apply sum_le_sum
    intro b _
    by_cases he : E b
    · simp only [he, ite_true]
      exact mul_le_mul_of_nonneg_left (hdev b he) (markWeight_nonnegative q hq hq1 n b)
    · simp only [he, ite_false, zero_mul]
      exact mul_nonneg (markWeight_nonnegative q hq hq1 n b) (by positivity)
  exact (le_div_iff₀ (pow_pos ha 4)).mpr
    (hsum.trans (bernoulliCount_fourth_le q hq hq1 n k hk I hI))

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.QueueConcentration -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
open scoped Topology

/-- Explicit fourth-moment overload bound, uniform over all fixed comparator
subsets of size at most k. No restriction sigma≤2 is required. -/
theorem bernoulliCount_overload (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n k : ℕ) (hk : 1 ≤ k) (I : Finset (Fin n)) (hI : I.card ≤ k)
    (σ r : ℝ) (hσ : 1 < σ) (hr : 0 < r) (hrq : r ≤ q) :
    markProbability q n (fun b => σ*k*q < (bernoulliCount b I : ℝ)) ≤
      4 / ((σ-1)^4*r^4*(k:ℝ)^2) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < σ-1 := sub_pos.mpr hσ
  have ha : 0 < (σ-1)*k*r := by positivity
  have h := bernoulliCount_fourth_tail q hq hq1 n k hk I hI
    ((σ-1)*k*r) ha (fun b => σ*k*q < (bernoulliCount b I : ℝ)) (by
      intro b hb
      have hc : (I.card:ℝ) ≤ k := by exact_mod_cast hI
      have hm := mul_le_mul_of_nonneg_left hc hq
      have hqr := mul_le_mul_of_nonneg_left hrq (mul_nonneg hs.le hk0.le)
      have hd : (σ-1)*k*r ≤ (bernoulliCount b I : ℝ)-q*I.card := by nlinarith
      exact pow_le_pow_left₀ ha.le hd 4)
  convert h using 1 <;> field_simp <;> ring

theorem markAverage_complement (q : ℝ) (n : ℕ) (F : (Fin n → Bool) → ℝ) :
    markAverage q n (fun b => F (fun i => !(b i))) = markAverage (1-q) n F := by
  induction n with
  | zero =>
    rw [markAverage_zero, markAverage_zero]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [markAverage_succ, markAverage_succ]
    have hc (v : Bool) (b : Fin n → Bool) :
        (fun i : Fin (n+1) => !((Fin.cons v b : Fin (n+1) → Bool) i)) = Fin.cons (!v) (fun i => !(b i)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [hc, Bool.not_true, Bool.not_false]
    rw [ih (fun b => F (Fin.cons false b)), ih (fun b => F (Fin.cons true b))]
    ring

/-- Actual independent uniform timestamps induce the exact Bernoulli product
law on the future set, including the strict-survival convention. -/
theorem uniform_future_marks_average (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (n : ℕ) (F : (Fin n → Bool) → ℝ) :
    (∫ times, F (fun i => decide (t < times i)) ∂uniformClocks n) =
      markAverage (1-t) n F := by
  have he : (fun times : Fin n → ℝ => F (fun i => decide (t < times i))) =
      (fun times => (fun b => F (fun i => !(b i))) (privateMarks t times)) := by
    funext times
    congr 1
    funext i
    simp [privateMarks, ← decide_not, not_le]
  rw [he, uniform_marks_average t ht0 ht1 n (fun b => F (fun i => !(b i))),
    markAverage_complement]

/-- Overload probability for the actual unarrived comparator elements at a
fixed time. The O(k⁻²) bound is uniform in time up to T<1. -/
theorem uniform_future_count_overload (n k : ℕ) (hk : 1 ≤ k)
    (I : Finset (Fin n)) (hI : I.card ≤ k) (σ T t : ℝ)
    (hσ : 1 < σ) (hT : T < 1) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ times : Fin n → ℝ, if σ*k*(1-t) <
      ((I.filter (fun i => t < times i)).card : ℝ) then (1:ℝ) else 0 ∂uniformClocks n) ≤
        4 / ((σ-1)^4*(1-T)^4*(k:ℝ)^2) := by
  classical
  have h := bernoulliCount_overload (1-t) (by linarith) (by linarith)
    n k hk I hI σ (1-T) hσ (by linarith) (by linarith)
  have he := uniform_future_marks_average t ht0 (by linarith : t ≤ 1) n
    (fun b => if σ*k*(1-t) < (bernoulliCount b I : ℝ) then (1:ℝ) else 0)
  simp only [bernoulliCount, decide_eq_true_eq] at he
  rw [he]
  simp only [bernoulliCount] at h
  convert h using 1
  unfold markAverage markProbability
  apply sum_congr rfl
  intro b _
  change (markWeight (1-t) n b * (if σ*k*(1-t) <
    ((I.filter (fun i => b i = true)).card : ℝ) then (1:ℝ) else 0)) =
    (if σ*k*(1-t) < ((I.filter (fun i => b i = true)).card : ℝ)
      then markWeight (1-t) n b else 0)
  split_ifs <;> ring

/-- The overload term still vanishes after multiplication by the hazard's
linear budget factor. This expression is totalized at k=0. -/
theorem queue_overload_hazard_tendsto (σ T : ℝ) :
    Tendsto (fun k : ℕ => (k:ℝ)*(4/((σ-1)^4*(1-T)^4*(k:ℝ)^2))) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (k:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hh := h.const_mul (4/((σ-1)^4*(1-T)^4))
  simp only [mul_zero] at hh
  convert hh using 1
  funext k
  by_cases hk : (k:ℝ) = 0
  · simp [hk]
  · field_simp

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazardRate -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

noncomputable def futureComparatorCount {n : ℕ} (D : Finset (Fin n)) (t : ℝ)
    (times : Fin n → ℝ) : ℝ := ((D.filter (fun i => t < times i)).card : ℝ)

theorem measurable_futureComparatorCount {n : ℕ} (D : Finset (Fin n)) (t : ℝ) :
    Measurable (futureComparatorCount D t) := by
  have hm : Measurable (fun times : Fin n → ℝ => fun i => decide (t < times i)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      measurableSet_lt (measurable_const (a := t)) (measurable_pi_apply i)
  have hfin : Measurable (fun b : Fin n → Bool => ((D.filter (fun i => b i = true)).card : ℝ)) :=
    Measurable.of_discrete
  change Measurable (fun times : Fin n → ℝ => ((D.filter (fun i => t < times i)).card : ℝ))
  simpa only [Function.comp_def, decide_eq_true_eq] using hfin.comp hm

/-- A bounded predictable price pays the normal rate except on the overload
event, whose entire contribution is bounded uniformly below the horizon. -/
theorem hazard_overload_pointwise (p B y k σ T t : ℝ)
    (hp : 0 ≤ p) (hpB : p ≤ B) (hB : 0 ≤ B) (hy : 0 ≤ y) (hyk : y ≤ k)
    (hk : 0 ≤ k) (hσ : 0 ≤ σ) (hT : T < 1) (ht : t ≤ T) :
    p*y/(1-t) ≤ σ*k*p+(B*k/(1-T))*(if σ*k*(1-t) < y then 1 else 0) := by
  have hden : 0 < 1-t := by linarith
  have hTden : 0 < 1-T := by linarith
  split_ifs with hbad
  · simp only [mul_one]
    have hpy : p*y ≤ B*k := mul_le_mul hpB hyk hy hB
    have hb : p*y/(1-t) ≤ B*k/(1-T) :=
      (div_le_div_of_nonneg_right hpy hden.le).trans
        (div_le_div_of_nonneg_left (mul_nonneg hB hk) hTden (by linarith))
    linarith [mul_nonneg (mul_nonneg hσ hk) hp]
  · simp only [mul_zero, add_zero]
    apply (div_le_iff₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left (le_of_not_gt hbad) hp
    nlinarith

/-- Expected hazard overload estimate, with the actual binomial future-count
law and its uniform fourth-moment tail already discharged. -/
theorem uniform_expected_hazard_overload {n : ℕ} (k : ℕ) (hk : 1 ≤ k)
    (D : Finset (Fin n)) (hD : D.card ≤ k) (σ T t B : ℝ)
    (hσ : 1 < σ) (hT : T < 1) (ht0 : 0 ≤ t) (htT : t ≤ T) (hB : 0 ≤ B)
    (P : (Fin n → ℝ) → ℝ) (hP : Measurable P)
    (hp : ∀ᵐ times ∂uniformClocks n, 0 ≤ P times ∧ P times ≤ B) :
    (∫ times, P times*futureComparatorCount D t times/(1-t) ∂uniformClocks n) ≤
      σ*k*(∫ times, P times ∂uniformClocks n) +
        (B*k/(1-T))*(4/((σ-1)^4*(1-T)^4*(k:ℝ)^2)) := by
  have hden : 0 < 1-t := by linarith
  have hTden : 0 < 1-T := by linarith
  have hcount (times : Fin n → ℝ) : 0 ≤ futureComparatorCount D t times ∧
      futureComparatorCount D t times ≤ k := by
    constructor
    · exact Nat.cast_nonneg _
    · change ((D.filter (fun i => t < times i)).card : ℝ) ≤ k
      exact_mod_cast (card_filter_le D (fun i => t < times i)).trans hD
  have hPint : Integrable P (uniformClocks n) := by
    apply Integrable.of_bound hP.aestronglyMeasurable B
    filter_upwards [hp] with times hp
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2
  let bad := fun times : Fin n → ℝ => if σ*k*(1-t) < futureComparatorCount D t times then (1:ℝ) else 0
  have hbadm : Measurable bad := Measurable.ite
    (measurableSet_lt measurable_const (measurable_futureComparatorCount D t)) measurable_const measurable_const
  have hbadi : Integrable bad (uniformClocks n) := by
    apply Integrable.of_bound hbadm.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun times => by unfold bad; split_ifs <;> norm_num)
  have hprod : Integrable (fun times => P times*futureComparatorCount D t times/(1-t)) (uniformClocks n) := by
    apply Integrable.of_bound ((hP.mul (measurable_futureComparatorCount D t)).div_const _).aestronglyMeasurable
      (B*k/(1-t))
    filter_upwards [hp] with times hp
    have hz := div_nonneg (mul_nonneg hp.1 (hcount times).1) hden.le
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg hz]
    exact div_le_div_of_nonneg_right (mul_le_mul hp.2 (hcount times).2 (hcount times).1 hB) hden.le
  let C := B*k/(1-T)
  have havg := integral_mono_ae hprod ((hPint.const_mul (σ*k)).add (hbadi.const_mul C))
    (hp.mono (fun times hp => hazard_overload_pointwise (P times) B (futureComparatorCount D t times)
      k σ T t hp.1 hp.2 hB (hcount times).1 (hcount times).2 (Nat.cast_nonneg _) (by linarith) hT htT))
  simp only [Pi.add_apply] at havg
  rw [integral_add (hPint.const_mul (σ*k)) (hbadi.const_mul C), integral_const_mul, integral_const_mul] at havg
  have htail := uniform_future_count_overload n k hk D hD σ T t hσ hT ht0 htT
  change (∫ times, bad times ∂uniformClocks n) ≤ _ at htail
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) hTden.le
  have htail' := mul_le_mul_of_nonneg_left htail hC
  dsimp only [C] at *
  linarith

/-- The expected hazard bound instantiated at the actual bounded uncapped
PrunedGreedy queue price; no abstract predictable-price premise remains. -/
theorem pruned_expected_hazard_overload {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S D : Finset (Fin n)) (hD : D.card ≤ k)
    (σ T t : ℝ) (hσ : 1 < σ) (hT : T < 1) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    (∫ times, prunedPrefixPrice k f initial S times t*futureComparatorCount D t times/(1-t) ∂uniformClocks n) ≤
      σ*k*(∫ times, prunedPrefixPrice k f initial S times t ∂uniformClocks n) +
        (prunedPrice k initial.memory.scale (epochWidth k+1)*k/(1-T))*
          (4/((σ-1)^4*(1-T)^4*(k:ℝ)^2)) := by
  apply uniform_expected_hazard_overload k (by omega) D hD σ T t _ hσ hT ht0 htT
    (prunedPrice_nonnegative k initial.memory.scale _ hi.scale (by positivity))
    (fun times => prunedPrefixPrice k f initial S times t)
    (measurable_prunedPrefixPrice k f initial S id (fun j => measurable_pi_apply j) (fun _ => t) measurable_const)
  filter_upwards [uniform_timestamps_interior n] with times htimes
  exact prunedPrefixPrice_bounds k hk f hf hn initial hi hQ hlast S times (fun i _ => (htimes i).1) t

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHazardSum -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

noncomputable def prunedItemHazard {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy) (S : Finset (Fin n)) (i : Fin n)
    (x : (Fin n → ℝ) × ℝ) : ℝ :=
  if x.2 < x.1 i then prunedPrefixPrice k f initial S x.1 x.2/(1-x.2) else 0

theorem measurable_prunedItemHazard {n : ℕ} (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy) (S : Finset (Fin n)) (i : Fin n) :
    Measurable (prunedItemHazard k f initial S i) := by
  have hP := measurable_prunedPrefixPrice k f initial S Prod.fst
    (fun j => (measurable_pi_apply j).comp measurable_fst) Prod.snd measurable_snd
  exact Measurable.ite (measurableSet_lt measurable_snd ((measurable_pi_apply i).comp measurable_fst))
    (hP.div (measurable_const.sub measurable_snd)) measurable_const

theorem prunedItemHazard_window_integrable {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S : Finset (Fin n)) (i : Fin n)
    (T : ℝ) (hT : T < 1) :
    Integrable (timeWindow T (prunedItemHazard k f initial S i)) ((uniformClocks n).prod unitLaw) := by
  let B := prunedPrice k initial.memory.scale (epochWidth k+1)
  have hB : 0 ≤ B := prunedPrice_nonnegative k _ _ hi.scale (by positivity)
  have hden : 0 < 1-T := by linarith
  have hm : Measurable (timeWindow T (prunedItemHazard k f initial S i)) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) (measurable_prunedItemHazard k f initial S i) measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (B/(1-T))
  have hc := (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae
    (uniform_timestamps_interior n)
  filter_upwards [hc] with x hx
  by_cases ht : 0 ≤ x.2 ∧ x.2 ≤ T
  · have hb := prunedPrefixPrice_bounds k hk f hf hn initial hi hQ hlast S x.1
      (fun j _ => (hx j).1) x.2
    have hdt : 0 < 1-x.2 := by linarith
    rw [timeWindow, if_pos ht]
    unfold prunedItemHazard
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 hdt.le)]
      exact (div_le_div_of_nonneg_right hb.2 hdt.le).trans
        (div_le_div_of_nonneg_left hB hden (by linarith))
    · simp only [norm_zero]
      exact div_nonneg hB hden.le
  · simp only [timeWindow, ht, ↓reduceIte, norm_zero]
    exact div_nonneg hB hden.le

theorem prunedItemHazard_fixed_integrable {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    Integrable (fun times => prunedItemHazard k f initial S i (times,t)) (uniformClocks n) := by
  have hP := integrable_prunedPrefixPrice (uniformClocks n) k hk f hf hn initial hi hQ hlast S id
    (fun j => measurable_pi_apply j) (fun _ => t) measurable_const
    ((uniform_timestamps_interior n).mono (fun _ h j _ => (h j).1))
  convert (hP.div_const (1-t)).indicator (measurableSet_lt (measurable_const (a := t)) (measurable_pi_apply i)) using 1
  funext times
  simp only [prunedItemHazard, Set.indicator, Set.mem_setOf_eq]
  rfl

theorem prunedArrivalPrice_integrable {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S : Finset (Fin n)) (i : Fin n) (T : ℝ) :
    Integrable (fun times => if 0 ≤ times i ∧ times i ≤ T then
      prunedPrefixPrice k f initial S times (times i) else 0) (uniformClocks n) := by
  have hP := integrable_prunedPrefixPrice (uniformClocks n) k hk f hf hn initial hi hQ hlast S id
    (fun j => measurable_pi_apply j) (fun times => times i) (measurable_pi_apply i)
    ((uniform_timestamps_interior n).mono (fun _ h j _ => (h j).1))
  convert hP.indicator ((measurableSet_le (measurable_const (a := (0 : ℝ))) (measurable_pi_apply i)).inter
    (measurableSet_le (measurable_pi_apply i) (measurable_const (a := T)))) using 1
  funext times
  by_cases ht : 0 ≤ times i ∧ times i ≤ T <;> simp [ht]

/-- Summing the exact actual arrival-hazard identity gives the comparator's
full price charge, expressed by its actual unarrived count. -/
theorem pruned_comparator_hazard {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S D : Finset (Fin n))
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ times, (∑ i ∈ D, if 0 ≤ times i ∧ times i ≤ T then
      prunedPrefixPrice k f initial S times (times i) else 0) ∂uniformClocks n) =
    ∫ t in 0..T, ∫ times, prunedPrefixPrice k f initial S times t*
      futureComparatorCount D t times/(1-t) ∂uniformClocks n := by
  have hAi (i : Fin n) := prunedArrivalPrice_integrable k hk f hf hn initial hi hQ hlast S i T
  have hRi (i : Fin n) : IntervalIntegrable
      (fun t => ∫ times, prunedItemHazard k f initial S i (times,t) ∂uniformClocks n) volume 0 T :=
    timeWindow_time_integrable (uniformClocks n) T hT0 hT1.le _
      (prunedItemHazard_window_integrable k hk f hf hn initial hi hQ hlast S i T hT1)
  rw [integral_finset_sum D (fun i _ => hAi i)]
  calc
    _ = ∑ i ∈ D, ∫ t in 0..T, ∫ times, prunedItemHazard k f initial S i (times,t) ∂uniformClocks n := by
      apply sum_congr rfl
      intro i _
      exact pruned_arrival_hazard_strict k hk f hf hn initial hi hQ hlast S i T hT0 hT1
    _ = ∫ t in 0..T, ∑ i ∈ D, ∫ times, prunedItemHazard k f initial S i (times,t) ∂uniformClocks n :=
      (intervalIntegral.integral_finset_sum (fun i _ => hRi i)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← integral_finset_sum D (fun i _ => prunedItemHazard_fixed_integrable k hk f hf hn initial hi hQ hlast S i t)]
      apply integral_congr_ae
      filter_upwards with times
      have hcount : (∑ i ∈ D, if t < times i then (1:ℝ) else 0) = futureComparatorCount D t times := by
        simp [← sum_filter, futureComparatorCount]
      rw [← hcount, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      simp only [prunedItemHazard]
      split_ifs <;> simp

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedExpectedHazard -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

theorem pruned_expected_price_time_integrable {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S : Finset (Fin n))
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    IntervalIntegrable (fun t => ∫ times, prunedPrefixPrice k f initial S times t ∂uniformClocks n) volume 0 T := by
  have hclock := (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae
    (uniform_timestamps_interior n)
  have hG := integrable_prunedPrefixPrice ((uniformClocks n).prod unitLaw) k hk f hf hn initial hi hQ hlast S Prod.fst
    (fun j => (measurable_pi_apply j).comp measurable_fst) Prod.snd measurable_snd
    (hclock.mono (fun x hx j _ => (hx j).1))
  apply timeWindow_time_integrable (uniformClocks n) T hT0 hT1 (fun x => prunedPrefixPrice k f initial S x.1 x.2)
  convert hG.indicator ((measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const (a := T)))) using 1
  funext x
  by_cases hx : 0 ≤ x.2 ∧ x.2 ≤ T <;> simp [timeWindow,hx]

/-- Integrating the actual binomial overload bound controls the complete
comparator arrival-price charge. The explicit remainder is O(B/k), uniformly
in the ground-set size and the conditioned initial state. -/
theorem pruned_comparator_charge_expectation_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hi : PrunedStateInvariant f initial) (hQ : initial.memory.queue ≤ epochWidth k+1)
    (hlast : initial.memory.lastTime ≤ Constants.t1) (S D : Finset (Fin n)) (hD : D.card ≤ k)
    (σ T : ℝ) (hσ : 1 < σ) (hT0 : 0 ≤ T) (hT1 : T < 1) :
    (∫ times, (∑ i ∈ D, if 0 ≤ times i ∧ times i ≤ T then
      prunedPrefixPrice k f initial S times (times i) else 0) ∂uniformClocks n) ≤
    σ*k*(∫ t in 0..T, ∫ times, prunedPrefixPrice k f initial S times t ∂uniformClocks n) +
      T*(prunedPrice k initial.memory.scale (epochWidth k+1)*k/(1-T))*
        (4/((σ-1)^4*(1-T)^4*(k:ℝ)^2)) := by
  have hJ := pruned_expected_price_time_integrable k hk f hf hn initial hi hQ hlast S T hT0 hT1.le
  have hRi (i : Fin n) : IntervalIntegrable
      (fun t => ∫ times, prunedItemHazard k f initial S i (times,t) ∂uniformClocks n) volume 0 T :=
    timeWindow_time_integrable (uniformClocks n) T hT0 hT1.le _
      (prunedItemHazard_window_integrable k hk f hf hn initial hi hQ hlast S i T hT1)
  have hH : IntervalIntegrable
      (fun t => ∫ times, prunedPrefixPrice k f initial S times t*futureComparatorCount D t times/(1-t)
        ∂uniformClocks n) volume 0 T := by
    convert IntervalIntegrable.sum D (fun i _ => hRi i) using 1
    funext t
    simp only [Finset.sum_apply]
    rw [← integral_finset_sum D (fun i _ => prunedItemHazard_fixed_integrable k hk f hf hn initial hi hQ hlast S i t)]
    apply integral_congr_ae
    filter_upwards with times
    have hcount : (∑ i ∈ D, if t < times i then (1:ℝ) else 0) = futureComparatorCount D t times := by
      simp [← sum_filter, futureComparatorCount]
    rw [← hcount, mul_sum, sum_div]
    apply sum_congr rfl
    intro i _
    simp only [prunedItemHazard]
    split_ifs <;> simp
  let C := (prunedPrice k initial.memory.scale (epochWidth k+1)*k/(1-T))*
    (4/((σ-1)^4*(1-T)^4*(k:ℝ)^2))
  have hright := (hJ.const_mul (σ*k)).add (intervalIntegrable_const (c := C))
  have hmono := intervalIntegral.integral_mono_on hT0 hH hright
    (fun t ht => pruned_expected_hazard_overload k hk f hf hn initial hi hQ hlast S D hD σ T t
      hσ hT1 ht.1 ht.2)
  rw [intervalIntegral.integral_add (hJ.const_mul (σ*k)) (intervalIntegrable_const (c := C)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
  rw [pruned_comparator_hazard k hk f hf hn initial hi hQ hlast S D T hT0 hT1]
  simp only [sub_zero, smul_eq_mul] at hmono
  dsimp only [C] at hmono
  nlinarith only [hmono]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedGamma -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The actual comparator charge is bounded by the coordinate arrival
sum appearing in the proved hazard law. -/
theorem pruned_canonical_comparator_charge {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (S D : Finset (Fin n)) (hDS : D ⊆ S)
    (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i) (T : ℝ) :
    prunedComparatorCharge k f D s (prunedCanonicalList k S times T) ≤
      ∑ i ∈ D, if 0 ≤ times i ∧ times i ≤ T then prunedPrefixPrice k f s S times (times i) else 0 := by
  have h := prunedComparatorCharge_le_hazard_sum k hk f s hs S D times hinj T
  change prunedComparatorCharge k f D s (prunedCanonicalList k S times T) ≤ _ at h
  convert h using 1
  rw [sum_filter]
  have hsum := sum_subset hDS (fun i hiS hiD => show
      (if times i ≤ T then if i ∈ D then prunedPrefixPrice k f s S times (times i) else 0 else 0) = 0 by simp [hiD])
  rw [← hsum]
  apply sum_congr rfl
  intro i hiD
  simp only [hiD,↓reduceIte,ht0 i (hDS hiD),true_and]

/-- Actual fixed-pool live comparison after eliminating both finite payment
ledgers. The only remaining stochastic terms are the canonical prefix-price
integral and its coordinate arrival sum, whose expectations are controlled
by the proved actual hazard identity. -/
theorem pruned_canonical_gamma {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S D : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i) (c : ℝ) (hc : c ≤ Constants.t2)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    let all := prunedCanonicalList k S times Constants.t2
    f (Q ∩ sampleSet c times) + comparatorArrivalCredit f Q D c Constants.t2 times -
      f ((Q \ D) ∩ (sampleSet c times \ sampleSet Constants.t1 times)) +
      (Constants.sigma*k)*(∫ t in 0..Constants.t2, prunedPrefixPrice k f s S times t) -
      (∑ i ∈ D, if 0 ≤ times i ∧ times i ≤ Constants.t2 then
        prunedPrefixPrice k f s S times (times i) else 0) -
      queueJumpError (prunedLambda k)*
        ((Constants.sigma*k*(Constants.t2-Constants.t1)+epochWidth k+1)*(s.memory.scale/k)) ≤
      (1+queueJumpError (prunedLambda k))*f (prunedObserveRunList k f s all).accepted := by
  have hcmp := pruned_canonical_live_comparison k hk f hf hn S D times hinj ht0 c hc s hs hbase hA hD
  have hrev := (pruned_canonical_revenue k hk f hf hn S times hinj ht0 s hs hQ hT).2
  have hcharge := pruned_canonical_comparator_charge k hk f s hs S D (hD.trans inter_subset_right) times hinj ht0 Constants.t2
  dsimp only at hcmp hrev ⊢
  nlinarith only [hcmp,hrev,hcharge]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCanonicalRegularity -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

theorem prunedCanonicalRun_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n)
    (initial : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (S : Finset (Fin n)) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (t : Ω → ℝ) (htime : Measurable t) :
    PrunedRegular (fun ω => prunedObserveRunList k f initial (prunedCanonicalList k S (times ω) (t ω))) := by
  have hinit : PrunedRegular (fun _ : Ω => initial) := by
    exact .basic initial.memory initial.seen initial.accepted (fun _ => initial.memory.clocks)
      (fun _ => initial.memory.queue) (fun _ => initial.memory.lastTime) measurable_const measurable_const
  have hfold (l : List (Fin n)) : PrunedRegular (fun ω =>
      l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) initial) := by
    have aux : ∀ (l : List (Fin n)) (s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy),
        PrunedRegular s → PrunedRegular (fun ω =>
          l.foldl (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) (s ω)) := by
      intro l
      induction l with
      | nil => intro s hs; exact hs
      | cons i l ih =>
        intro s hs
        exact ih _ (prunedUncappedObserveAt_regular k f i _
          (measurable_const.add (measurable_const.mul (ht i))) hs)
    exact aux l _ hinit
  have hbefore : Measurable (fun ω i => decide (times ω i ≤ t ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_le (ht i) htime
  convert PrunedRegular.select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) ω =>
      ((S.filter (fun i => choice.2 i)).toList.mergeSort (fun a b => choice.1 (a,b))).foldl
        (fun q i => prunedUncappedObserveAt k f (prunedLiveRawTime k (times ω i)) q i) initial)
    (fun _ => hfold _) (fun _ => initial) hinit
    (fun ω => ((fun ij => decide (times ω ij.1 ≤ times ω ij.2)),
      (fun i => decide (times ω i ≤ t ω))))
    ((measurable_time_comparisons times ht).prodMk hbefore) using 1
  funext ω
  simp only [prunedObserveRunList, prunedCanonicalList, List.foldl_map, timedArrivals, decide_eq_true_eq]

theorem prunedCanonicalValue_integrable {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (S : Finset (Fin n)) (T : ℝ) :
    Integrable (fun times => f (prunedObserveRunList k f s (prunedCanonicalList k S times T)).accepted)
      (uniformClocks n) := by
  exact finite_value_integrable (uniformClocks n) _
    (prunedCanonicalRun_regular k f s S id (fun i => measurable_pi_apply i) (fun _ => T) measurable_const).accepted f

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPriceFubini -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- Fubini and pathwise integrability for the implemented full-live queue
price, with all hypotheses discharged from its execution invariant. -/
theorem pruned_prefix_price_fubini {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedStateInvariant f s) (hQ : s.memory.queue ≤ epochWidth k+1)
    (hT : s.memory.lastTime ≤ Constants.t1) (S : Finset (Fin n))
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    Integrable (fun times => ∫ t in 0..T, prunedPrefixPrice k f s S times t) (uniformClocks n) ∧
    (∫ times, (∫ t in 0..T, prunedPrefixPrice k f s S times t) ∂uniformClocks n) =
      ∫ t in 0..T, ∫ times, prunedPrefixPrice k f s S times t ∂uniformClocks n := by
  have hclock := (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae
    (uniform_timestamps_interior n)
  have hG := integrable_prunedPrefixPrice ((uniformClocks n).prod unitLaw) k hk f hf hn s hs hQ hT S Prod.fst
    (fun j => (measurable_pi_apply j).comp measurable_fst) Prod.snd measurable_snd
    (hclock.mono (fun x hx j _ => (hx j).1))
  have hw : Integrable (timeWindow T (fun x => prunedPrefixPrice k f s S x.1 x.2))
      ((uniformClocks n).prod unitLaw) := by
    convert hG.indicator ((measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const (a := T)))) using 1
    funext x
    by_cases hx : 0 ≤ x.2 ∧ x.2 ≤ T <;> simp [timeWindow,hx]
  exact ⟨timeWindow_path_integrable _ T hT0 hT1 _ hw,timeWindow_fubini _ T hT0 hT1 _ hw⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.DenseExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- `lem:dense` under the actual independent timestamp law: the expected pool
prefix plus the integrated expected arrival-coordinate marginals captures the
specified fraction of the fixed retained optimum. -/
theorem dense_expected_marginals {n : ℕ} (f : Objective n) (hf : Submodular f)
    (hn : Nonnegative f) (P D : Finset (Fin n)) (hDP : D ⊆ P)
    (T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
    (T-denseCut T)*f D ≤
      (∫ times, f (P ∩ sampleSet (denseCut T) times) ∂uniformClocks n) +
        ∫ t in denseCut T..T, ∑ i ∈ D,
          ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n := by
  obtain ⟨hc0,hcT,_⟩ := denseCut_properties hT0 hT1
  rw [uniform_prefix_blockExtension f P D hDP (denseCut T) hc0.le (hcT.trans hT1).le]
  have he : (∫ t in denseCut T..T, ∑ i ∈ D,
      ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n) =
      ∫ t in denseCut T..T, blockPartial f D.toList (P\D).toList t t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hcT.le] at ht
    exact (blockPartial_expected_marginals f P D hDP t
      (hc0.le.trans ht.1) (ht.2.trans hT1.le)).symm
  rw [he]
  exact dense_finset f hf hn P D hDP T hT0 hT1

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SamplingCreditExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

theorem expectedDeleted_intervalIntegrable {n : ℕ} (f : Objective n)
    (P : Finset (Fin n)) (i : Fin n) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t => ∫ times, deletedPoolMarginal f P i t times ∂uniformClocks n)
      volume a b := by
  have hc : Continuous (fun t => sample (fun S => f (insert i S)-f S) (P.erase i).toList t ∅) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (sample_hasDerivAt (fun S => f (insert i S)-f S) (P.erase i).toList ∅ t).continuousAt)
  apply (intervalIntegrable_congr ?_).mp (hc.intervalIntegrable a b)
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  exact (deletedPoolMarginal_average f P i t (ha.trans ht.1.le) (ht.2.trans hb)).symm

theorem blockPartial_diagonal_continuous {n : ℕ} (f : Objective n)
    (D U : List (Fin n)) : Continuous (fun t => blockPartial f D U t t) := by
  exact sampleDeriv_continuous_variable (fun t => sample f U t) id
    (fun A => continuous_iff_continuousAt.mpr (fun t => (sample_hasDerivAt f U A t).continuousAt))
    continuous_id D ∅

/-- Exact expected comparator marginal ledger through a fixed live time. -/
theorem poolArrivalWindow_sum_average {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (hDP : D ⊆ P) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ times, ∑ i ∈ D, poolArrivalWindow f P i T times ∂uniformClocks n) =
      ∫ t in 0..T, blockPartial f D.toList (P\D).toList t t := by
  rw [integral_finsetSum D (fun i _ => poolArrivalWindow_integrable f P i T)]
  simp_rw [poolArrivalWindow_average f P _ T hT0 hT1]
  rw [← intervalIntegral.integral_finset_sum
    (fun i (_ : i ∈ D) => expectedDeleted_intervalIntegrable f P i 0 T le_rfl hT0 hT1)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hT0] at ht
  exact (blockPartial_expected_marginals f P D hDP t ht.1 (ht.2.trans hT1)).symm

/-- Conditioning on each actual comparator arrival yields the dense partial
integral over exactly (c,T], without an independence premise. -/
theorem comparatorArrivalCredit_average {n : ℕ} (f : Objective n)
    (P D : Finset (Fin n)) (hDP : D ⊆ P) (c T : ℝ)
    (hc : 0 ≤ c) (hcT : c ≤ T) (hT1 : T ≤ 1) :
    (∫ times, comparatorArrivalCredit f P D c T times ∂uniformClocks n) =
      ∫ t in c..T, blockPartial f D.toList (P\D).toList t t := by
  have hs (t : ℝ) : Integrable (fun times => ∑ i ∈ D, poolArrivalWindow f P i t times)
      (uniformClocks n) := by
    exact integrable_finsetSum D (fun i _ => poolArrivalWindow_integrable f P i t)
  simp_rw [comparatorArrivalCredit_sub_windows f P D c T hc hcT]
  rw [integral_sub (hs T) (hs c), poolArrivalWindow_sum_average f P D hDP T (hc.trans hcT) hT1,
    poolArrivalWindow_sum_average f P D hDP c hc (hcT.trans hT1)]
  have hcont := blockPartial_diagonal_continuous f D.toList (P\D).toList
  exact intervalIntegral.integral_interval_sub_left
    (hcont.intervalIntegrable 0 T) (hcont.intervalIntegrable 0 c)

/-- Full probabilistic dense comparison in `lem:pruned`: the two terms are
expectations of actual timestamp-prefix and actual arrival-marginal ledgers. -/
theorem dense_arrival_bound {n : ℕ} (f : Objective n) (hf : Submodular f)
    (hn : Nonnegative f) (P D : Finset (Fin n)) (hDP : D ⊆ P)
    (T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
    (T-denseCut T)*f D ≤
      (∫ times, f (P ∩ sampleSet (denseCut T) times) ∂uniformClocks n) +
      ∫ times, comparatorArrivalCredit f P D (denseCut T) T times ∂uniformClocks n := by
  obtain ⟨hc0,hcT,_⟩ := denseCut_properties hT0 hT1
  rw [comparatorArrivalCredit_average f P D hDP _ T hc0.le hcT.le hT1.le,
    uniform_prefix_blockExtension f P D hDP _ hc0.le (hcT.trans hT1).le]
  exact dense_finset f hf hn P D hDP T hT0 hT1

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedGammaExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- Explicit finite-budget queue/hazard error at a fixed training scale. -/
noncomputable def prunedGammaError (k : ℕ) (M : ℝ) : ℝ :=
  queueJumpError (prunedLambda k)*
    ((Constants.sigma*k*(Constants.t2-Constants.t1)+epochWidth k+1)*(M/k)) +
  Constants.t2*(prunedPrice k M (epochWidth k+1)*k/(1-Constants.t2))*
    (4/((Constants.sigma-1)^4*(1-Constants.t2)^4*(k:ℝ)^2))

/-- Expected actual full-live comparison. The initial state and frozen pool
are arbitrary conditioned data; the live timestamps are independent uniforms.
All finite payment ledgers cancel through the proved execution-based revenue
and hazard identities. -/
theorem pruned_expected_gamma {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S D : Finset (Fin n)) (hcard : D.card ≤ k) (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ Constants.t2)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    (∫ times, f (Q ∩ sampleSet c times) ∂uniformClocks n) +
      (∫ times, comparatorArrivalCredit f Q D c Constants.t2 times ∂uniformClocks n) -
      (∫ times, f ((Q \ D) ∩ (sampleSet c times \ sampleSet Constants.t1 times)) ∂uniformClocks n) -
      prunedGammaError k s.memory.scale ≤
      (1+queueJumpError (prunedLambda k))*(∫ times,
        f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n) := by
  let Q := prunedFrozenPool k f s.memory ∩ S
  let V := fun times => f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted
  let A := fun times => f (Q ∩ sampleSet c times)
  let B := fun times => comparatorArrivalCredit f Q D c Constants.t2 times
  let U := fun times => f ((Q \ D) ∩ (sampleSet c times \ sampleSet Constants.t1 times))
  let P := fun times => ∫ t in 0..Constants.t2, prunedPrefixPrice k f s S times t
  let H := fun times => ∑ i ∈ D, if 0 ≤ times i ∧ times i ≤ Constants.t2 then
    prunedPrefixPrice k f s S times (times i) else 0
  let J := queueJumpError (prunedLambda k)*
    ((Constants.sigma*k*(Constants.t2-Constants.t1)+epochWidth k+1)*(s.memory.scale/k))
  have hq : s.memory.queue ≤ epochWidth k+1 := by rw [hQ]; positivity
  have h20 : (0 : ℝ) ≤ Constants.t2 := by norm_num [Constants.t2]
  have h21 : Constants.t2 < 1 := by norm_num [Constants.t2]
  have hVi : Integrable V (uniformClocks n) := prunedCanonicalValue_integrable k f s S Constants.t2
  have hAi : Integrable A (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _ (sampleSet_measurable n c) (fun R => f (Q ∩ R))
  have hUi : Integrable U (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _
      ((sampleSet_measurable n c).prodMk (sampleSet_measurable n Constants.t1))
      (fun R => f ((Q \ D) ∩ (R.1 \ R.2)))
  have hBi : Integrable B (uniformClocks n) := by
    have hsum (t : ℝ) := integrable_finsetSum D (fun i _ => poolArrivalWindow_integrable f Q i t)
    convert (hsum Constants.t2).sub (hsum c) using 1
    funext times
    exact comparatorArrivalCredit_sub_windows f Q D c Constants.t2 hc0 hc times
  have hPi := pruned_prefix_price_fubini k hk f hf hn s hs hq hT S Constants.t2 h20 h21.le
  have hPiI : Integrable P (uniformClocks n) := hPi.1
  have hHi : Integrable H (uniformClocks n) := integrable_finsetSum D
    (fun i _ => prunedArrivalPrice_integrable k hk f hf hn s hs hq hT S i Constants.t2)
  have hpoint : ∀ᵐ times ∂uniformClocks n,
      A times+B times-U times+(Constants.sigma*k)*P times-H times-J ≤
      (1+queueJumpError (prunedLambda k))*V times := by
    filter_upwards [uniform_timestamps_interior n,uniform_timestamps_distinct n] with times ht hinj
    exact pruned_canonical_gamma k hk f hf hn S D times hinj (fun i _ => (ht i).1) c hc s hs hbase hA hQ hT hD
  have hAB : Integrable (fun x => A x+B x) (uniformClocks n) := hAi.add hBi
  have hABU : Integrable (fun x => A x+B x-U x) (uniformClocks n) := hAB.sub hUi
  have hABUP : Integrable (fun x => A x+B x-U x+(Constants.sigma*k)*P x) (uniformClocks n) :=
    hABU.add (hPiI.const_mul (Constants.sigma*k))
  have hABUPH : Integrable (fun x => A x+B x-U x+(Constants.sigma*k)*P x-H x) (uniformClocks n) :=
    hABUP.sub hHi
  have hleft : Integrable (fun x => A x+B x-U x+(Constants.sigma*k)*P x-H x-J) (uniformClocks n) :=
    hABUPH.sub (integrable_const J)
  have havg := integral_mono_ae hleft (hVi.const_mul (1+queueJumpError (prunedLambda k))) hpoint
  rw [integral_sub hABUPH (integrable_const J),integral_sub hABUP hHi,
    integral_add hABU (hPiI.const_mul (Constants.sigma*k)),integral_sub hAB hUi,
    integral_add hAi hBi,integral_const_mul,integral_const,integral_const_mul] at havg
  have hh := pruned_comparator_charge_expectation_bound k hk f hf hn s hs hq hT S D hcard
    Constants.sigma Constants.t2 (by norm_num [Constants.sigma]) h20 h21
  change (∫ times, H times ∂uniformClocks n) ≤ _ at hh
  change (∫ times, A times ∂uniformClocks n)+(∫ times, B times ∂uniformClocks n)-
    (∫ times, U times ∂uniformClocks n)-prunedGammaError k s.memory.scale ≤ _
  have hfub : (∫ times, P times ∂uniformClocks n) = _ := hPi.2
  rw [hfub] at havg
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at havg
  unfold prunedGammaError
  dsimp only [J] at havg
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Excess -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Maximum sum of two disjoint feasible values in the definition preceding
`lem:excess`. Both sets may be empty. -/
noncomputable def disjointPairValue {n : ℕ} (k : ℕ) (f : Objective n) : ℝ :=
  ((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    (fun p => p.1.card ≤ k ∧ p.2.card ≤ k ∧ Disjoint p.1 p.2)).sup'
      (by exact ⟨(∅, ∅), by simp⟩) (fun p => f p.1 + f p.2)

/-- The paper's excess; results using its ratio assume positive optimum. -/
noncomputable def excess {n : ℕ} (k : ℕ) (f : Objective n) : ℝ :=
  disjointPairValue k f / optimum k f - 1

theorem le_disjointPairValue {n k : ℕ} (f : Objective n)
    (X Y : Finset (Fin n)) (hX : X.card ≤ k) (hY : Y.card ≤ k)
    (hXY : Disjoint X Y) : f X + f Y ≤ disjointPairValue k f := by
  unfold disjointPairValue
  exact Finset.le_sup' (fun p : Finset (Fin n) × Finset (Fin n) => f p.1 + f p.2) (b := (X, Y)) (by simp [hX, hY, hXY])

theorem disjointPairValue_le {n k : ℕ} (f : Objective n) :
    disjointPairValue k f ≤ 2 * optimum k f := by
  apply Finset.sup'_le
  intro p hp
  obtain ⟨hX, hY, _⟩ := (Finset.mem_filter.mp hp).2
  linarith [le_optimum k f p.1 hX, le_optimum k f p.2 hY]

theorem exists_optimum {n : ℕ} (k : ℕ) (f : Objective n) :
    ∃ O, IsOptimum k f O ∧ f O = optimum k f := by
  obtain ⟨O, hO, hval⟩ := Finset.exists_mem_eq_sup'
    (s := (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k))
    (by exact ⟨∅, by simp⟩) f
  have hcard : O.card ≤ k := (mem_filter.mp hO).2
  refine ⟨O, ⟨hcard, ?_⟩, hval.symm⟩
  intro S hS
  rw [hval.symm]
  exact le_optimum k f S hS

theorem excess_bounds {n k : ℕ} (f : Objective n) (hn : Nonnegative f)
    (hW : 0 < optimum k f) : 0 ≤ excess k f ∧ excess k f ≤ 1 := by
  obtain ⟨O, hO, hval⟩ := exists_optimum k f
  have hl := le_disjointPairValue f O ∅ hO.1 (by simp) (by simp)
  rw [hval] at hl
  have hu := disjointPairValue_le (k := k) f
  dsimp [excess]
  constructor
  · rw [sub_nonneg, le_div_iff₀ hW]
    linarith [hn ∅]
  · have hh : disjointPairValue k f / optimum k f ≤ 2 :=
      (div_le_iff₀ hW).mpr hu
    linarith

theorem excess_pair_bound {n k : ℕ} (f : Objective n) (hW : 0 < optimum k f)
    (X Y : Finset (Fin n)) (hX : X.card ≤ k) (hY : Y.card ≤ k)
    (hXY : Disjoint X Y) :
    f X + f Y ≤ (1 + excess k f) * optimum k f := by
  have he : (1 + excess k f) * optimum k f = disjointPairValue k f := by
    dsimp [excess]
    field_simp
    <;> ring
  rw [he]
  exact le_disjointPairValue f X Y hX hY hXY

/-- `lem:excess`(a), monotonicity on subsets of an optimum. -/
theorem optimum_subset_monotone {n k : ℕ} {f : Objective n}
    (hf : Submodular f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    {J J' : Finset (Fin n)} (hJJ : J ⊆ J') (hJO : J' ⊆ O) : f J ≤ f J' := by
  let C := (O \ J') ∪ J
  have hC : C ⊆ O := union_subset sdiff_subset (hJJ.trans hJO)
  have hu : J' ∪ C = O := by
    ext e
    simp only [C, mem_union, mem_sdiff]
    constructor
    · rintro (he | ⟨he, _⟩ | he)
      · exact hJO he
      · exact he
      · exact hJJ.trans hJO he
    · intro he
      by_cases hj : e ∈ J' <;> simp [he, hj]
  have hi : J' ∩ C = J := by
    ext e
    simp only [C, mem_inter, mem_union, mem_sdiff]
    grind
  have hs := hf J' C
  rw [hu, hi] at hs
  have hc := hO.2 C ((card_le_card hC).trans hO.1)
  linarith

/-- Additivity of the chain minorant over its support. -/
theorem chainCharge_eq_sum {n : ℕ} (f : Objective n) (l : List (Fin n))
    (A S : Finset (Fin n)) :
    chainCharge f A l S = ∑ e ∈ S, chainCharge f A l {e} := by
  induction l generalizing A with
  | nil => simp [chainCharge]
  | cons e l ih =>
    simp only [chainCharge, ih, sum_add_distrib, mem_singleton]
    congr 1
    simp

/-- The complete chain telescopes, without any normalization assumption. -/
theorem chainCharge_full {n : ℕ} (f : Objective n) (l : List (Fin n))
    (A S : Finset (Fin n)) (hS : l.toFinset ⊆ S) :
    chainCharge f A l S = f (A ∪ l.toFinset) - f A := by
  induction l generalizing A with
  | nil => simp [chainCharge]
  | cons e l ih =>
    have he : e ∈ S := hS (by simp)
    have hl : l.toFinset ⊆ S := (by intro x hx; exact hS (by simp [hx]))
    rw [chainCharge, ite_eq_left he, ih _ hl]
    have hset : insert e A ∪ l.toFinset = A ∪ (e :: l).toFinset := by
      ext x; simp
    rw [hset]
    ring

/-- Marginal weight of an element in the stated order of the optimum. -/
noncomputable def optimumWeight {n : ℕ} (f : Objective n) (l : List (Fin n))
    (e : Fin n) : ℝ := chainCharge f ∅ l {e}

theorem chainCharge_nonneg_on_optimum {n k : ℕ} {f : Objective n}
    (hf : Submodular f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (A S : Finset (Fin n)) (hAO : A ∪ l.toFinset ⊆ O) :
    0 ≤ chainCharge f A l S := by
  induction l generalizing A with
  | nil => simp [chainCharge]
  | cons e l ih =>
    have hset : insert e A ∪ l.toFinset = A ∪ (e :: l).toFinset := by
      ext x; simp
    have hrest := ih (insert e A) (by rwa [hset])
    have hstep : f A ≤ f (insert e A) :=
      optimum_subset_monotone hf hO (subset_insert _ _) (by
        intro x hx
        apply hAO
        simp only [mem_insert] at hx
        rcases hx with rfl | hx
        · simp
        · simp [hx])
    simp only [chainCharge]
    split_ifs <;> linarith

/-- The nonnegative weights and complete sum in `lem:excess`. -/
theorem optimumWeight_properties {n k : ℕ} {f : Objective n}
    (hf : Submodular f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.toFinset = O) :
    (∀ e, 0 ≤ optimumWeight f l e) ∧
      (∑ e ∈ O, optimumWeight f l e) = f O - f ∅ := by
  constructor
  · intro e
    exact chainCharge_nonneg_on_optimum hf hO l ∅ {e} (by simp [hl])
  · simp only [optimumWeight]
    rw [← chainCharge_eq_sum, chainCharge_full]
    · simp [hl]
    · rw [hl]

/-- `lem:excess`(a), the modular minorant for every subset of the optimum. -/
theorem optimumWeight_lower {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) (J : Finset (Fin n)) (hJ : J ⊆ l.toFinset) :
    f ∅ + ∑ e ∈ J, optimumWeight f l e ≤ f J := by
  have h := chain_lower_bound hf l hl J hJ
  rw [chainCharge_eq_sum] at h
  exact h

/-- `lem:excess`(b), expressed using an arbitrary upper bound for all disjoint
feasible pairs. Instantiating `d = excess k f` is justified by `excess_pair_bound`. -/
theorem excess_feasible_bound {n k : ℕ} {f : Objective n} (hf : Submodular f)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (d : ℝ) (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + d) * f O)
    (X : Finset (Fin n)) (hX : X.card ≤ k) :
    f X ≤ (∑ e ∈ X ∩ O, optimumWeight f l e) + d * f O := by
  have hpair := hpairs X (O \ X) hX ((card_le_card sdiff_subset).trans hO.1)
    disjoint_sdiff_self_right
  have hlow := optimumWeight_lower hf l hl (O \ X) (by rw [hcover]; exact sdiff_subset)
  have hsum := (optimumWeight_properties hf hO l hcover).2
  have hpart : (∑ e ∈ O \ X, optimumWeight f l e) +
      (∑ e ∈ X ∩ O, optimumWeight f l e) = ∑ e ∈ O, optimumWeight f l e := by
    rw [inter_comm X O]
    rw [add_comm]
    exact sum_inter_add_sum_sdiff O X _
  nlinarith



/-- Sum of all deletion losses is at most the total gain over the empty set.
This is the deterministic averaging step used in `lem:excess`(c). -/
theorem sum_deletion_losses {n : ℕ} {f : Objective n} (hf : Submodular f)
    (X : Finset (Fin n)) :
    (∑ e ∈ X, (f X - f (X.erase e))) ≤ f X - f ∅ := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert a X ha ih =>
    rw [sum_insert ha]
    have hsum : (∑ e ∈ X, (f (insert a X) - f ((insert a X).erase e))) ≤
        ∑ e ∈ X, (f X - f (X.erase e)) := by
      apply sum_le_sum
      intro e he
      have hea : e ≠ a := by intro h; subst e; exact ha he
      have hm := diminishing_returns hf (erase_subset e X) ha
      rw [erase_insert_of_ne hea.symm]
      linarith
    rw [erase_insert ha]
    linarith

/-- A sharp deterministic substitute for averaging over uniformly chosen
k-subsets: bounding every feasible subset bounds an arbitrary set proportionally
to its size. No independence, normalization, or monotonicity is required. -/
theorem submodular_card_bound {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {k : ℕ} (hk : 0 < k) (B : ℝ)
    (X : Finset (Fin n)) (hkX : k ≤ X.card)
    (hbound : ∀ R, R ⊆ X → R.card ≤ k → f R ≤ B) :
    (k : ℝ) * f X ≤ X.card * B := by
  revert hkX hbound
  induction X using Finset.strongInductionOn
  rename_i X ih
  intro hkX hbound
  by_cases heq : X.card = k
  · rw [heq]
    exact mul_le_mul_of_nonneg_left (hbound X Subset.rfl (by omega)) (by positivity)
  have hlt : k < X.card := by omega
  have hcard : 1 ≤ X.card := by omega
  have hsum : ∑ e ∈ X, (k : ℝ) * f (X.erase e) ≤
      ∑ _e ∈ X, ((X.card : ℝ) - 1) * B := by
    apply sum_le_sum
    intro e he
    have hrec := ih (X.erase e) (erase_ssubset he) (by
      rw [card_erase_of_mem he]; omega) (by
        intro R hR hRk
        exact hbound R (hR.trans (erase_subset _ _)) hRk)
    simpa only [card_erase_of_mem he, Nat.cast_sub hcard, Nat.cast_one] using hrec
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hdel := sum_deletion_losses hf X
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hdel
  have hnonneg := hn ∅
  have hmul := mul_le_mul_of_nonneg_left hdel (show 0 ≤ (k : ℝ) by positivity)
  have hpos : 0 < (X.card : ℝ) - 1 := by
    have hh : (1 : ℝ) < X.card := by exact_mod_cast (show 1 < X.card by omega)
    linarith
  have hfinal : ((X.card : ℝ) - 1) * ((k : ℝ) * f X) ≤
      ((X.card : ℝ) - 1) * (X.card * B) := by
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hnonneg]
  exact (mul_le_mul_iff_right₀ hpos).mp hfinal

/-- `lem:excess`(c), including the sharp factor `max {1, |X|/k}` for
sets of arbitrary size disjoint from the optimum. The positive-budget assumption
is the one implicit in the paper's quotient. -/
theorem excess_disjoint_bound {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (hk : 0 < k)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (d : ℝ) (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + d) * f O)
    (X : Finset (Fin n)) (hXO : Disjoint X O) :
    f X ≤ max 1 ((X.card : ℝ) / k) * (d * f O) := by
  have hsmall (R : Finset (Fin n)) (hR : R ⊆ X) (hRk : R.card ≤ k) :
      f R ≤ d * f O := by
    have h := hpairs R O hRk hO.1 (hXO.mono_left hR)
    nlinarith
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  by_cases hX : X.card ≤ k
  · have hratio : (X.card : ℝ) / k ≤ 1 :=
      (div_le_one hkR).mpr (by exact_mod_cast hX)
    rw [max_eq_left hratio, one_mul]
    exact hsmall X Subset.rfl hX
  · have hkX : k ≤ X.card := by omega
    have hratio : 1 ≤ (X.card : ℝ) / k :=
      (one_le_div hkR).mpr (by exact_mod_cast hkX)
    rw [max_eq_right hratio]
    have h := submodular_card_bound hf hn hk (d * f O) X hkX hsmall
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hkR).mpr
    nlinarith



/-- The maximum defining excess is attained by two disjoint feasible sets. -/
theorem exists_excess_pair {n k : ℕ} (f : Objective n) (hW : 0 < optimum k f) :
    ∃ X Y : Finset (Fin n), X.card ≤ k ∧ Y.card ≤ k ∧ Disjoint X Y ∧
      f X + f Y = (1 + excess k f) * optimum k f := by
  obtain ⟨p, hp, hval⟩ := Finset.exists_mem_eq_sup'
    (s := (univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      (fun p => p.1.card ≤ k ∧ p.2.card ≤ k ∧ Disjoint p.1 p.2))
    (by exact ⟨(∅, ∅), by simp⟩) (fun p => f p.1 + f p.2)
  obtain ⟨hX, hY, hdis⟩ := (mem_filter.mp hp).2
  refine ⟨p.1, p.2, hX, hY, hdis, ?_⟩
  have hval' : disjointPairValue k f = f p.1 + f p.2 := hval
  rw [excess, hval']
  field_simp
  <;> ring



theorem optimum_value_eq {n k : ℕ} {f : Objective n}
    {O : Finset (Fin n)} (hO : IsOptimum k f O) : f O = optimum k f := by
  obtain ⟨O', hO', hval⟩ := exists_optimum k f
  apply le_antisymm (le_optimum k f O hO.1)
  rw [← hval]
  exact hO.2 O' hO'.1

/-- Full `lem:excess`: the ordered optimum weights are nonnegative and sum to
`W-f(∅)`; (a) they minorize every subset and the optimum restriction is monotone;
(b) feasible sets are bounded by their optimum weights plus `d W`; (c) disjoint
sets have value at most `max {1, |X|/k} d W`. Here `d` is the paper's exact excess,
`W = f O > 0`, and `k > 0` makes the paper's quotient well-defined. -/
theorem excess_structure {n k : ℕ} {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f) (hk : 0 < k)
    {O : Finset (Fin n)} (hO : IsOptimum k f O) (hW : 0 < f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O) :
    (∀ e, 0 ≤ optimumWeight f l e) ∧
    (∑ e ∈ O, optimumWeight f l e) = f O - f ∅ ∧
    (∀ J, J ⊆ O → f ∅ + ∑ e ∈ J, optimumWeight f l e ≤ f J) ∧
    (∀ J J', J ⊆ J' → J' ⊆ O → f J ≤ f J') ∧
    (∀ X, X.card ≤ k →
      f X ≤ (∑ e ∈ X ∩ O, optimumWeight f l e) + excess k f * f O) ∧
    (∀ X, Disjoint X O →
      f X ≤ max 1 ((X.card : ℝ) / k) * (excess k f * f O)) := by
  have heq := optimum_value_eq hO
  have hpos : 0 < optimum k f := by rwa [← heq]
  have hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + excess k f) * f O := by
    intro X Y hX hY hXY
    rw [heq]
    exact excess_pair_bound f hpos X Y hX hY hXY
  obtain ⟨hweights, hsum⟩ := optimumWeight_properties hf hO l hcover
  refine ⟨hweights, hsum, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    exact optimumWeight_lower hf l hl J (by rwa [hcover])
  · intro J J' hJJ hJO
    exact optimum_subset_monotone hf hO hJJ hJO
  · intro X hX
    exact excess_feasible_bound hf hO l hl hcover (excess k f) hpairs X hX
  · intro X hXO
    exact excess_disjoint_bound hf hn hk hO (excess k f) hpairs X hXO

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.BranchStatements -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- A branch guarantee with a single error sequence, uniform in n and f.
The zero-optimum case is recovered from nonnegativity at assembly time. -/
def UniformBranchBound (Q : QueryFamily) (a b : ℝ) : Prop :=
  ∃ err : ℕ → ℝ, (∀ k, 0 ≤ err k) ∧ Tendsto err atTop (𝓝 0) ∧
    ∀ k n, 1 ≤ k → k ≤ n → ∀ f : Objective n,
      Nonnegative f → Submodular f → 0 < optimum k f →
      (a + b * excess k f - err k) * optimum k f ≤
        @expectedValue (Q.Seed n k) (Q.ms n k) n (Q.law n k) (Q.policy n k).toPolicy k f

/-- Exact sufficient algorithmic input for the final mixture. Both branches
must be genuine query-bounded online algorithms. It packages the conclusions
of `lem:two-comparators` and `lem:pruned`, including their uniform errors and
concrete query implementations. The theorem `branchGuarantees` in
`HeadlineTheorems.lean` supplies unconditional witnesses for this proposition. -/
def BranchGuarantees : Prop :=
  ∃ Q₁ Q₂ : QueryFamily,
    UniformBranchBound Q₁ Constants.h Constants.u ∧
    UniformBranchBound Q₂ (Constants.g * (1 - 2*Constants.eta)) (-Constants.C)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Statements -/
section
/-! Faithful headline statements for W5. No headline is asserted here. -/
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- The explicit polynomial query allowance used by our statement layer.
It permits exact historical attenuation and the greedy training computation.
A proof of the target must supply actual QueryPolicy implementations within
this bound; this definition alone does not establish their implementation. -/
def polynomialQueryBound (n k : ℕ) : ℕ := 1 + n * (n * k + k + 10)

/-- `thm:beyond`: "There is a randomized algorithm that knows only n and k,
accepts at most k elements on every execution, makes polynomially many value
queries, each on a subset of the elements that have arrived, and satisfies
E[f(A)] ≥ (1/e + 3.5·10⁻⁶ − o(1)) OPT ... uniformly in n ≥ k and f."

The polynomial is explicit. `QueryPolicy` enforces the information and query
constraints. The seed spaces and laws may depend on n and k but precede f;
they are independent of the uniformly random permutation. The error is a
single nonnegative sequence tending to zero, independent of n and f. -/
def BeyondGuarantee : Prop :=
  ∃ (Ω : ℕ → ℕ → Type) (ms : ∀ n k, MeasurableSpace (Ω n k))
    (law : ∀ n k, @Measure (Ω n k) (ms n k))
    (Q : ∀ n k, QueryPolicy (Ω n k) n) (err : ℕ → ℝ),
    (∀ n k, @IsProbabilityMeasure (Ω n k) (ms n k) (law n k)) ∧
    (∀ n k, @Admissible (Ω n k) (ms n k) n (law n k) (Q n k).toPolicy k) ∧
    (∀ n k, (Q n k).queryBound ≤ polynomialQueryBound n k) ∧
    (∀ k, 0 ≤ err k) ∧ Tendsto err atTop (𝓝 0) ∧
    ∀ k n, 1 ≤ k → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
      (Real.exp (-1) + (0.0000035 : ℝ) - err k) * optimum k f ≤
        @expectedValue (Ω n k) (ms n k) n (law n k) (Q n k).toPolicy k f

/-- `lem:two-comparators`: the finite value guarantee for the actual switched
AP policy. "Suppose T_zeta > zeta ... E[f(A)] ≥ [(1-p)e^{-T_zeta}
((1+d)(1-e^{-zeta})+T_zeta-zeta)-200/(k+1)^3]W."
The statement includes admissibility, preventing totalized-integral shortcuts.
The excess is the finite maximum from the paper. The positive-optimum
hypothesis is explicit because d divides by W. Proved by `twoComparatorGuarantee` in `SwitchedTheorem.lean`. -/
def TwoComparatorGuarantee : Prop :=
  ∀ n k, 1 ≤ k → k ≤ n → ∀ ζ : ℝ, 0 ≤ ζ → ζ < 1/2 →
    ζ < switchedHorizon k ζ →
    Admissible (pricingLaw n) (twoComparatorPolicy n k ζ) k ∧
    ∀ f : Objective n, Nonnegative f → Submodular f → 0 < optimum k f →
      ((1 - sampleCutoff k) * Real.exp (-switchedHorizon k ζ) *
        ((1 + excess k f) * (1 - Real.exp (-ζ)) + switchedHorizon k ζ - ζ) -
          200 / ((k : ℝ) + 1)^3) * optimum k f ≤
        expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f

/-- Lower half of `cor:general-between`: "liminf_k rho_k ≥ 1/e + 3.5·10⁻⁶."
We use the equivalent eventual-epsilon formulation, avoiding conventions for
liminf at a possibly improper filter. The file proving this target must justify
that the real supremum defining rho_k is nonempty and bounded. -/
def GeneralLowerBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
    Real.exp (-1) + (0.0000035 : ℝ) - ε ≤ optimalRatio k

end SubmodularSecretary.BeyondMain
end

/-! ## HardnessAsymptotics -/
section
namespace SubmodularSecretary.Hardness
open Filter Topology

/-- The finite single-block benchmark converges to 1-1/e. -/
theorem sparse_benchmark_limit :
    Tendsto (fun r : ℕ => 1-(1-1/(r : ℝ))^r + 2/(r : ℝ)^2)
      atTop (𝓝 (1-Real.exp (-1))) := by
  have hp := Real.tendsto_one_add_div_pow_exp (-1)
  have hp' : Tendsto (fun r : ℕ => (1-1/(r : ℝ))^r) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [neg_div, one_div, sub_eq_add_neg] using hp
  have he : Tendsto (fun r : ℕ => 2/(r : ℝ)^2) atTop (𝓝 (0 : ℝ)) := by
    simpa [div_pow, div_eq_mul_inv] using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).const_mul 2
  simpa using (hp'.const_sub 1).add he

end Hardness
open Filter Topology MeasureTheory

/-- The sparse polynomial-size 1-1/e+o(1) hardness consequence, uniform over
private random tapes and algorithm families. -/
theorem sparseAsymptoticHardness : SparseAsymptoticHardness := by
  intro ε hε
  have he := Hardness.sparse_benchmark_limit.eventually_lt_const
    (show 1-Real.exp (-1) < 1-Real.exp (-1)+ε/2 by linarith)
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp he
  let r := max 2 r₀
  have hr : 2 ≤ r := le_max_left _ _
  have hbenchmark : 1-(1-1/(r : ℝ))^r + 2/(r : ℝ)^2 < 1-Real.exp (-1)+ε/2 :=
    hr₀ r (le_max_right _ _)
  have htail := (tendsto_const_div_atTop_nhds_zero_nat (4*(r : ℝ))).eventually_lt_const
    (show (0 : ℝ) < ε/2 by linarith)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp htail
  refine ⟨max 64 (max (r^(3*r)) k₁), le_max_left _ _, ?_⟩
  intro k hk Ω _ law hlaw P ha
  have : IsProbabilityMeasure law := hlaw
  have hkr : r^(3*r) ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkk : k₁ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨n, f, hkn, hnk, hf, ho, hv⟩ := Hardness.polynomial_sparse_hardness k r hr hkr law P ha
  refine ⟨n, f, hkn, hnk, hf, ho, ?_⟩
  have hsmall := hk₁ k hkk
  linarith

end SubmodularSecretary
end

/-! ## MonotoneTightness -/
section
namespace SubmodularSecretary
open MeasureTheory Filter
open scoped Topology

/-- Both sides use Model.lean's independent-seed, uniform-permutation model.
The lower bound uses the single, μ-independent family attenuatedPricing. -/
def MonotoneTightness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    (∀ n, k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
      MonotoneObjective f → 0 < optimum k f →
      1-Real.exp (-1)-ε ≤ competitiveRatio (pricingLaw n) (attenuatedPricing n k) k f) ∧
    (∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : (n : ℕ) → Policy Ω n, (∀ n, Admissible law (P n) k) →
        ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧
          0 < optimum k f ∧ competitiveRatio law (P n) k f ≤ 1-Real.exp (-1)+ε)

/-- An arbitrary tolerance version of the existing eventual horizon estimate. -/
theorem eventually_logBudget_sqrt_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → logBudget k/Real.sqrt k ≤ δ := by
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)/Real.sqrt k) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)/2) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ)/Real.sqrt k < δ/2 :=
    ht.eventually (gt_mem_nhds (by linarith))
  apply eventually_atTop.mp
  filter_upwards [hg, eventually_ge_atTop 2] with k hg hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : logBudget k ≤ 2*Real.log (k : ℝ) := by
    have h := Real.log_le_log (by positivity : 0 < (k : ℝ)+1)
      (show (k : ℝ)+1 ≤ (k : ℝ)^2 by nlinarith)
    simpa only [logBudget, Real.log_pow, Nat.cast_ofNat] using h
  have hdiv := div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg (k : ℝ))
  simp only [mul_div_assoc] at hdiv
  linarith

/-- The asymptotically optimal monotone ratio, with both quantifiers and both
bounds in the same online model. -/
theorem monotoneTightness : MonotoneTightness := by
  intro ε hε
  obtain ⟨c,k₁,hc,hk₁,hlower⟩ := monotoneAsymptoticGuarantee
  obtain ⟨k₂,hk₂,hupper⟩ := sparseAsymptoticHardness ε hε
  obtain ⟨k₃,hsmall⟩ := eventually_logBudget_sqrt_le (ε/(c+1)) (div_pos hε (by linarith))
  refine ⟨max k₁ (max k₂ k₃), hk₁.trans (le_max_left _ _), ?_⟩
  intro k hk
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk3 : k₃ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  refine ⟨?_, hupper k hk2⟩
  intro n hkn f hn hf hm hopt
  have hmain := hlower k n hk1 hkn f hn hf hm
  have herror : c*logBudget k/Real.sqrt k ≤ ε := by
    rw [mul_div_assoc]
    calc
      _ ≤ c*(ε/(c+1)) := mul_le_mul_of_nonneg_left (hsmall k hk3) hc
      _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (show 0 < c+1 by linarith)]
        nlinarith
  unfold competitiveRatio
  rw [attenuatedPricing_expectedValue]
  apply (le_div_iff₀ hopt).mpr
  have h := mul_le_mul_of_nonneg_left
    (show 1-Real.exp (-1)-ε ≤ 1-Real.exp (-1)-c*logBudget k/Real.sqrt k by linarith) hopt.le
  calc
    _ = optimum k f * (1-Real.exp (-1)-ε) := mul_comm _ _
    _ ≤ optimum k f * (1-Real.exp (-1)-c*logBudget k/Real.sqrt k) := h
    _ ≤ _ := hmain

end SubmodularSecretary
end

/-! ## BeyondMain.Asymptotics -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

/-- The existing pricing horizon converges to one, uniformly (it depends only
on the budget). This reuses the audited horizon bounds. -/
theorem pricingStop_tendsto_one : Tendsto pricingStop atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hδ : 0 < min (1/1680 : ℝ) (ε/1680) := by positivity
  obtain ⟨k₀, hk₀⟩ := eventually_logBudget_sqrt_le _ hδ
  refine ⟨max k₀ 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hsmall := hk₀ k ((le_max_left _ _).trans hk)
  have hbound := (pricingStop_bounds k hk1 (hsmall.trans (min_le_left _ _))).2
  have hupper := pricingStop_lt_one k hk1
  rw [Real.dist_eq, abs_of_nonpos (by linarith : pricingStop k - 1 ≤ 0)]
  have he := hsmall.trans (min_le_right _ _)
  simp only [mul_div_assoc] at hbound
  linarith

/-- The switch condition in `lem:two-comparators` holds for every sufficiently
large budget, with a threshold independent of n and f. -/
theorem eventually_switchedHorizon_gt {ζ : ℝ} (hζ : ζ < 1/2) :
    ∀ᶠ k : ℕ in atTop, ζ < switchedHorizon k ζ := by
  have ht := pricingStop_tendsto_one.sub_const ζ
  have h : ζ < 1 - ζ := by linarith
  exact ht.eventually (lt_mem_nhds h)

/-- Coefficients of the finite two-comparator guarantee before cap loss. -/
noncomputable def comparatorIntercept (k : ℕ) (ζ : ℝ) : ℝ :=
  (1-sampleCutoff k) * Real.exp (-switchedHorizon k ζ) *
    (1-Real.exp (-ζ)+switchedHorizon k ζ-ζ)

noncomputable def comparatorSlope (k : ℕ) (ζ : ℝ) : ℝ :=
  (1-sampleCutoff k) * Real.exp (-switchedHorizon k ζ) * (1-Real.exp (-ζ))

noncomputable def limitIntercept (ζ : ℝ) : ℝ :=
  ((2-2*ζ)*Real.exp ζ-1)/Real.exp 1

noncomputable def limitSlope (ζ : ℝ) : ℝ :=
  (Real.exp ζ-1)/Real.exp 1

/-- Exact algebra, including unnormalized objectives through their value W. -/
theorem comparator_coefficient_split (k : ℕ) (ζ d : ℝ) :
    (1-sampleCutoff k)*Real.exp (-switchedHorizon k ζ)*
      ((1+d)*(1-Real.exp (-ζ))+switchedHorizon k ζ-ζ) =
        comparatorIntercept k ζ + comparatorSlope k ζ*d := by
  unfold comparatorIntercept comparatorSlope
  ring

/-- Passing from coefficient convergence to a bound uniform in the unknown
instance excess d∈[0,1]. -/
theorem affine_uniform_error (a b a₀ b₀ d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    a₀+b₀*d-(|a-a₀|+|b-b₀|) ≤ a+b*d := by
  have ha := neg_abs_le (a-a₀)
  have hb := neg_abs_le (b-b₀)
  have hmul := mul_le_mul_of_nonneg_right hb hd0
  have he := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (b-b₀))
  nlinarith

theorem limitIntercept_formula (ζ : ℝ) :
    Real.exp (-(1-ζ)) * (1-Real.exp (-ζ)+(1-ζ)-ζ) = limitIntercept ζ := by
  rw [show -(1-ζ) = ζ-1 by ring, Real.exp_sub, Real.exp_neg]
  unfold limitIntercept
  field_simp
  <;> ring

theorem limitSlope_formula (ζ : ℝ) :
    Real.exp (-(1-ζ)) * (1-Real.exp (-ζ)) = limitSlope ζ := by
  rw [show -(1-ζ) = ζ-1 by ring, Real.exp_sub, Real.exp_neg]
  unfold limitSlope
  field_simp
  <;> ring

theorem comparatorIntercept_tendsto (ζ : ℝ) :
    Tendsto (fun k => comparatorIntercept k ζ) atTop (𝓝 (limitIntercept ζ)) := by
  have hp : Tendsto sampleCutoff atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hT : Tendsto (fun k => switchedHorizon k ζ) atTop (𝓝 (1-ζ)) :=
    pricingStop_tendsto_one.sub_const ζ
  have hh := ((hp.const_sub 1).mul hT.neg.rexp).mul
    ((hT.const_add (1-Real.exp (-ζ))).sub_const ζ)
  simpa only [comparatorIntercept, sub_zero, one_mul, limitIntercept_formula] using
    (hh : Tendsto (fun k => (1-sampleCutoff k)*Real.exp (-switchedHorizon k ζ)*
      (1-Real.exp (-ζ)+switchedHorizon k ζ-ζ)) atTop
      (𝓝 ((1-0)*Real.exp (-(1-ζ))*(1-Real.exp (-ζ)+(1-ζ)-ζ))))

theorem comparatorSlope_tendsto (ζ : ℝ) :
    Tendsto (fun k => comparatorSlope k ζ) atTop (𝓝 (limitSlope ζ)) := by
  have hp : Tendsto sampleCutoff atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have hT : Tendsto (fun k => switchedHorizon k ζ) atTop (𝓝 (1-ζ)) :=
    pricingStop_tendsto_one.sub_const ζ
  have hh := ((hp.const_sub 1).mul hT.neg.rexp).mul_const (1-Real.exp (-ζ))
  simpa only [comparatorSlope, sub_zero, one_mul, limitSlope_formula] using
    (hh : Tendsto (fun k => (1-sampleCutoff k)*Real.exp (-switchedHorizon k ζ)*(1-Real.exp (-ζ)))
      atTop (𝓝 ((1-0)*Real.exp (-(1-ζ))*(1-Real.exp (-ζ)))))

noncomputable def comparatorError (k : ℕ) (ζ : ℝ) : ℝ :=
  |comparatorIntercept k ζ-limitIntercept ζ| + |comparatorSlope k ζ-limitSlope ζ| +
    200/((k : ℝ)+1)^3

theorem comparatorError_nonnegative (k : ℕ) (ζ : ℝ) : 0 ≤ comparatorError k ζ := by
  unfold comparatorError
  positivity

theorem comparatorError_tendsto (ζ : ℝ) :
    Tendsto (fun k => comparatorError k ζ) atTop (𝓝 0) := by
  have ha := ((comparatorIntercept_tendsto ζ).sub_const (limitIntercept ζ)).abs
  have hb := ((comparatorSlope_tendsto ζ).sub_const (limitSlope ζ)).abs
  have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3 |>.const_mul 200
  have h := (ha.add hb).add hc
  simpa [comparatorError, div_pow, div_eq_mul_inv] using h

/-- Asymptotic portion of `lem:two-comparators`, conditional only on its named
finite performance statement. The error sequence is explicit and independent
of n, f and d; no per-instance limiting argument is used. -/
theorem uniform_twoComparator_of_finite (hfinite : TwoComparatorGuarantee)
    (ζ : ℝ) (hζ0 : 0 ≤ ζ) (hζ : ζ < 1/2) :
    ∃ k₀ : ℕ, ∀ k n, k₀ ≤ k → k ≤ n → ∀ f : Objective n,
      Nonnegative f → Submodular f → 0 < optimum k f →
      (limitIntercept ζ + limitSlope ζ * excess k f - comparatorError k ζ) * optimum k f ≤
        expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (eventually_switchedHorizon_gt hζ)
  refine ⟨max k₀ 1, ?_⟩
  intro k n hk hkn f hn hf hW
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hT := hk₀ k ((le_max_left _ _).trans hk)
  have h := (hfinite n k hk1 hkn ζ hζ0 hζ hT).2 f hn hf hW
  obtain ⟨hd0, hd1⟩ := excess_bounds f hn hW
  have hc := affine_uniform_error (comparatorIntercept k ζ) (comparatorSlope k ζ)
    (limitIntercept ζ) (limitSlope ζ) (excess k f) hd0 hd1
  rw [comparator_coefficient_split] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ hW.le
  unfold comparatorError
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

theorem validationFraction_tendsto : Tendsto validationFraction atTop (𝓝 0) := by
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The concrete pruned price slope tends to zero, uniformly in the instance. -/
theorem prunedLambda_tendsto : Tendsto prunedLambda atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k₀,hk₀⟩ := eventually_logBudget_sqrt_le (ε/2) (by linarith)
  refine ⟨max k₀ 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hk0
  have hlog : 0 ≤ Real.log ((k:ℝ)+1) := Real.log_nonneg (by linarith)
  have hc : Real.sqrt (k:ℝ) ≤ (⌈Real.sqrt (k:ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hp : 0 ≤ prunedLambda k := by unfold prunedLambda; positivity
  have hb : prunedLambda k ≤ logBudget k/Real.sqrt (k:ℝ) :=
    div_le_div_of_nonneg_left hlog hs hc
  have he := hk₀ k ((le_max_left _ _).trans hk)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  linarith

/-- The queue barrier is sublinear, including its exact ceiling. -/
theorem epochWidth_relative_tendsto :
    Tendsto (fun k : ℕ => (epochWidth k : ℝ)/(k:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => Real.sqrt (k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hc := tendsto_nat_ceil_div_atTop.comp hs
  have hi := tendsto_inv_atTop_zero.comp hs
  have hh := hc.mul hi
  simp only [mul_zero] at hh
  convert hh using 1
  funext k
  change (⌈Real.sqrt (k:ℝ)⌉₊ : ℝ)/(k:ℝ) =
    ((⌈Real.sqrt (k:ℝ)⌉₊ : ℝ)/Real.sqrt (k:ℝ))*(Real.sqrt (k:ℝ))⁻¹
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg k)]

/-- The exceptional threshold diverges while its relative budget cost vanishes. -/
theorem exceptionalThreshold_tendsto :
    Tendsto (fun k : ℕ => ⌊Real.sqrt (k:ℝ)⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- The exact exceptional-count failure probability tends to zero. -/
theorem exceptionalFailure_tendsto (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    Tendsto (fun k : ℕ => (1-η)^⌊Real.sqrt (k:ℝ)⌋₊) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-η)
    (by linarith : 1-η < 1)).comp exceptionalThreshold_tendsto

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedErrorRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

theorem prunedLambda_positive (k : ℕ) (hk : 1 ≤ k) : 0 < prunedLambda k := by
  have hb : (0:ℝ) < epochWidth k := by exact_mod_cast epochWidth_pos k hk
  have hl : 0 < Real.log ((k:ℝ)+1) := Real.log_pos (by exact_mod_cast Nat.lt_add_of_pos_left hk)
  exact div_pos hl hb

theorem prunedJumpError_tendsto :
    Tendsto (fun k => queueJumpError (prunedLambda k)) atTop (𝓝 0) := by
  have hl : ∀ᶠ k in atTop, prunedLambda k ≤ 1 :=
    prunedLambda_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  apply squeeze_zero' ?_ ?_ (by simpa using prunedLambda_tendsto.const_mul 3)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact queueJumpError_nonnegative _ (prunedLambda_positive k hk)
  · filter_upwards [eventually_ge_atTop 1, hl] with k hk hl
    exact queueJumpError_le _ (prunedLambda_positive k hk) hl

/-- Exact normalized queue overhead, with one terminal queue increment. -/
theorem queueOverhead_tendsto :
    Tendsto (fun k : ℕ => ((epochWidth k : ℝ)+1)/(k:ℝ)) atTop (𝓝 0) := by
  have h := epochWidth_relative_tendsto.add (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  simpa only [← add_div, add_zero] using h

/-- The full revenue-jump loss is uniformly vanishing whenever pool values
are bounded by the fixed multiple C of OPT. -/
noncomputable def prunedRevenueError (C σ : ℝ) (k : ℕ) : ℝ :=
  max 0 (queueJumpError (prunedLambda k)) *
    (|C|+|σ|+((epochWidth k : ℝ)+1)/(k:ℝ))

theorem prunedRevenueError_nonnegative (C σ : ℝ) (k : ℕ) :
    0 ≤ prunedRevenueError C σ k := by unfold prunedRevenueError; positivity

theorem prunedRevenueError_tendsto (C σ : ℝ) :
    Tendsto (prunedRevenueError C σ) atTop (𝓝 0) := by
  have hj := (tendsto_const_nhds (x := (0:ℝ))).max prunedJumpError_tendsto
  have hb := queueOverhead_tendsto.const_add (|C|+|σ|)
  change Tendsto (fun k => max 0 (queueJumpError (prunedLambda k)) *
    (|C|+|σ|+((epochWidth k:ℝ)+1)/(k:ℝ))) atTop (𝓝 0)
  simpa only [max_self, zero_mul, add_zero] using hj.mul hb

/-- The certified capacity has a strict gap, so all uniform sublinear count
terms are absorbed for sufficiently large budgets. -/
theorem eventually_pruned_budget_margin (poolErr countErr : ℕ → ℝ)
    (hp : Tendsto poolErr atTop (𝓝 0)) (hc : Tendsto countErr atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop,
      (Constants.rho+poolErr k)*Constants.t1 +
      Constants.sigma*(Constants.t2-Constants.t1) + countErr k +
      2*(epochWidth k:ℝ)/(k:ℝ) + 1/(k:ℝ) < 1 := by
  have h := (((((hp.const_add Constants.rho).mul_const Constants.t1).add_const
    (Constants.sigma*(Constants.t2-Constants.t1))).add hc).add
      (epochWidth_relative_tendsto.const_mul 2)).add
        (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hcap : Constants.rho*Constants.t1+Constants.sigma*(Constants.t2-Constants.t1) < 1 := by
    norm_num [Constants.rho,Constants.t1,Constants.t2,Constants.sigma]
  simp only [add_zero, mul_zero] at h
  have he := h.eventually (gt_mem_nhds hcap)
  simpa only [mul_div_assoc] using he

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPriceBound -/
section
namespace SubmodularSecretary.BeyondMain

/-- Exact one-unit increase of the exponential queue price. -/
theorem queuePrice_succ (scale lam q : ℝ) :
    queuePrice scale lam (q+1) =
      Real.exp lam*queuePrice scale lam q+scale*(Real.exp lam-1) := by
  unfold queuePrice
  rw [mul_add, mul_one, Real.exp_add]
  ring

/-- The price throughout the executed queue is at most 2M once the vanishing
slope is at most log(3/2). This is the precise eventual hypothesis behind the
paper's large-budget 2M bound. -/
theorem prunedPrice_barrier_plus_one_le (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : 0 ≤ M)
    (hlam : prunedLambda k ≤ Real.log (3/2 : ℝ)) :
    prunedPrice k M (epochWidth k+1) ≤ 2*M := by
  have he : Real.exp (prunedLambda k) ≤ (3/2 : ℝ) :=
    (Real.exp_le_exp.mpr hlam).trans_eq (Real.exp_log (by norm_num))
  have hmk : M/(k : ℝ) ≤ M := div_le_self hM (by exact_mod_cast hk)
  have hmk0 : 0 ≤ M/(k : ℝ) := div_nonneg hM (Nat.cast_nonneg _)
  have hshift : prunedPrice k M (epochWidth k+1) =
      Real.exp (prunedLambda k)*M+(M/k)*(Real.exp (prunedLambda k)-1) := by
    change queuePrice (M/k) (prunedLambda k) (epochWidth k+1) = _
    rw [queuePrice_succ]
    change Real.exp (prunedLambda k)*prunedPrice k M (epochWidth k)+_ = _
    rw [prunedPrice_barrier k hk M]
  rw [hshift]
  have h₁ := mul_le_mul_of_nonneg_right he hM
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right he 1) hmk0
  nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedGammaRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

/-- Uniform normalized error for the actual full-live queue analysis. -/
noncomputable def prunedGammaRate (k : ℕ) : ℝ :=
  max 0 (queueJumpError (prunedLambda k))*
    (Constants.sigma*(Constants.t2-Constants.t1)+((epochWidth k:ℝ)+1)/(k:ℝ)) +
    (8*Constants.t2/((Constants.sigma-1)^4*(1-Constants.t2)^5))/(k:ℝ)

theorem prunedGammaRate_nonnegative (k : ℕ) : 0 ≤ prunedGammaRate k := by
  have hdt : 0 ≤ Constants.t2-Constants.t1 := by norm_num [Constants.t1,Constants.t2]
  have hs : 0 ≤ Constants.sigma := by norm_num [Constants.sigma]
  have ht : 0 ≤ Constants.t2 := by norm_num [Constants.t2]
  have h1 : 0 ≤ 1-Constants.t2 := by norm_num [Constants.t2]
  unfold prunedGammaRate
  positivity

theorem prunedGammaRate_tendsto : Tendsto prunedGammaRate atTop (𝓝 0) := by
  have hj := (tendsto_const_nhds (x := (0:ℝ))).max prunedJumpError_tendsto
  have hn := queueOverhead_tendsto.const_add (Constants.sigma*(Constants.t2-Constants.t1))
  have ht := tendsto_const_div_atTop_nhds_zero_nat
    (8*Constants.t2/((Constants.sigma-1)^4*(1-Constants.t2)^5))
  change Tendsto (fun k => max 0 (queueJumpError (prunedLambda k))*
    (Constants.sigma*(Constants.t2-Constants.t1)+((epochWidth k:ℝ)+1)/(k:ℝ)) +
    (8*Constants.t2/((Constants.sigma-1)^4*(1-Constants.t2)^5))/(k:ℝ)) atTop (𝓝 0)
  simpa only [max_self,zero_mul,zero_add] using (hj.mul hn).add ht

theorem prunedGammaError_le_rate (k : ℕ) (hk : 2 ≤ k) (M : ℝ) (hM : 0 ≤ M)
    (hlam : prunedLambda k ≤ Real.log (3/2)) :
    prunedGammaError k M ≤ prunedGammaRate k*M := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hD := queueJumpError_nonnegative _ (prunedLambda_pos k (by omega))
  have hp := prunedPrice_barrier_plus_one_le k (by omega) M hM hlam
  have hT : 0 < 1-Constants.t2 := by norm_num [Constants.t2]
  have hσ : 0 < Constants.sigma-1 := by norm_num [Constants.sigma]
  have h2 : 0 ≤ Constants.t2 := by norm_num [Constants.t2]
  have hcoef : 0 ≤ 4/((Constants.sigma-1)^4*(1-Constants.t2)^4*(k:ℝ)^2) := by positivity
  have hover := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp hk0.le) hT.le) h2) hcoef
  unfold prunedGammaError
  apply (add_le_add (le_refl _) hover).trans_eq
  unfold prunedGammaRate
  rw [max_eq_right hD]
  field_simp [ne_of_gt hk0,ne_of_gt hT,ne_of_gt hσ]
  <;> ring

theorem eventually_prunedGammaError_le_rate : ∀ᶠ k : ℕ in atTop,
    ∀ M : ℝ, 0 ≤ M → prunedGammaError k M ≤ prunedGammaRate k*M := by
  have hl : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have he := prunedLambda_tendsto.eventually (ge_mem_nhds hl)
  filter_upwards [eventually_ge_atTop 2,he] with k hk hlam
  intro M hM
  exact prunedGammaError_le_rate k hk M hM hlam

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedDenseValue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The dense comparator guarantee for the implemented fixed-pool live
execution, with its actual middle-window loss and a uniform vanishing queue
error. This is the live-phase inequality before averaging training data. -/
theorem pruned_dense_live_value {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S D : Finset (Fin n)) (hcard : D.card ≤ k)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S)
    (hlam : prunedLambda k ≤ Real.log (3/2)) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    Constants.g*f D -
      (∫ times, f ((Q \ D) ∩ (sampleSet Constants.c times \ sampleSet Constants.t1 times)) ∂uniformClocks n) -
      prunedGammaRate k*s.memory.scale ≤
      (1+queueJumpError (prunedLambda k))*(∫ times,
        f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n) := by
  have h20 : 0 < Constants.t2 := by norm_num [Constants.t2]
  have h21 : Constants.t2 < 1 := by norm_num [Constants.t2]
  obtain ⟨hc0,hcT,_⟩ := denseCut_properties h20 h21
  have hc : denseCut Constants.t2 = Constants.c := rfl
  rw [hc] at hc0 hcT
  have hgamma := pruned_expected_gamma k hk f hf hn S D hcard Constants.c hc0.le hcT.le
    s hs hbase hA hQ hT hD
  have hdense := dense_arrival_bound f hf hn (prunedFrozenPool k f s.memory ∩ S) D hD Constants.t2 h20 h21
  rw [hc] at hdense
  have herr := prunedGammaError_le_rate k hk s.memory.scale hs.scale hlam
  dsimp only at hgamma ⊢
  change Constants.g*f D ≤ _ at hdense
  linarith

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.PrunedLiveValue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable def prunedLiveError (k : ℕ) : ℝ :=
  prunedGammaRate k + max 0 (queueJumpError (prunedLambda k))*Constants.g

theorem prunedLiveError_nonnegative (k : ℕ) : 0 ≤ prunedLiveError k := by
  obtain ⟨_,hc,_⟩ := denseCut_properties (show 0 < Constants.t2 by norm_num [Constants.t2])
    (show Constants.t2 < 1 by norm_num [Constants.t2])
  have hg : 0 ≤ Constants.g := sub_nonneg.mpr hc.le
  exact add_nonneg (prunedGammaRate_nonnegative k) (mul_nonneg (le_max_left ..) hg)

theorem prunedLiveError_tendsto : Tendsto prunedLiveError atTop (𝓝 0) := by
  have hj := ((tendsto_const_nhds (x := (0:ℝ))).max prunedJumpError_tendsto).mul_const Constants.g
  change Tendsto (fun k => prunedGammaRate k +
    max 0 (queueJumpError (prunedLambda k))*Constants.g) atTop (𝓝 0)
  simpa only [max_self,zero_mul,zero_add] using prunedGammaRate_tendsto.add hj

/-- Actual fixed-pool uncapped live performance, in additive-error form.
The error depends only on k and tends uniformly to zero; the middle-window
value is retained for the separate excess/concentration estimate. -/
theorem pruned_live_value {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S D : Finset (Fin n)) (hcard : D.card ≤ k)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S)
    (hscale : s.memory.scale ≤ optimum k f)
    (hlam : prunedLambda k ≤ Real.log (3/2)) :
    let Q := prunedFrozenPool k f s.memory ∩ S
    Constants.g*f D -
      (∫ times, f ((Q \ D) ∩ (sampleSet Constants.c times \ sampleSet Constants.t1 times)) ∂uniformClocks n) -
      prunedLiveError k*optimum k f ≤
      ∫ times, f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n := by
  have h := pruned_dense_live_value k hk f hf hn S D hcard s hs hbase hA hQ hT hD hlam
  let U := ∫ times, f (((prunedFrozenPool k f s.memory ∩ S) \ D) ∩
    (sampleSet Constants.c times \ sampleSet Constants.t1 times)) ∂uniformClocks n
  let V := ∫ times, f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n
  have hU : 0 ≤ U := integral_nonneg (fun times => hn _)
  obtain ⟨_,hc,_⟩ := denseCut_properties (show 0 < Constants.t2 by norm_num [Constants.t2])
    (show Constants.t2 < 1 by norm_num [Constants.t2])
  have hg : 0 ≤ Constants.g := sub_nonneg.mpr hc.le
  have hW := optimum_nonnegative k f hn
  have hcomp := mul_le_mul_of_nonneg_left (le_optimum k f D hcard) hg
  have hD0 := queueJumpError_nonnegative _ (prunedLambda_pos k (by omega))
  have hr := prunedGammaRate_nonnegative k
  have hM := mul_le_mul_of_nonneg_left hscale hr
  change Constants.g*f D-U-prunedGammaRate k*s.memory.scale ≤
    (1+queueJumpError (prunedLambda k))*V at h
  change Constants.g*f D-U-prunedLiveError k*optimum k f ≤ V
  unfold prunedLiveError
  rw [max_eq_right hD0]
  by_cases hV : V ≤ Constants.g*optimum k f
  · have hdv := mul_le_mul_of_nonneg_left hV hD0
    nlinarith only [h,hM,hdv]
  · have herr : 0 ≤ (prunedGammaRate k+queueJumpError (prunedLambda k)*Constants.g)*optimum k f := by positivity
    linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedValueBound -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- A pool of at most m budget-sized blocks has value at most (m+1)OPT.
The harmless extra block retains nonnormalized nonnegative objectives,
including the empty set and budget zero. -/
theorem value_le_multiple_optimum {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (m : ℕ) (A : Finset (Fin n))
    (hcard : A.card ≤ m*k) : f A ≤ ((m : ℝ)+1)*optimum k f := by
  induction m generalizing A with
  | zero =>
    have hA : A = ∅ := card_eq_zero.mp (by simpa using hcard)
    subst A
    simpa using le_optimum k f ∅ (by simp)
  | succ m ih =>
    have hW : 0 ≤ optimum k f := optimum_nonnegative k f hn
    by_cases hsmall : A.card ≤ k
    · have hv := le_optimum k f A hsmall
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      push_cast
      nlinarith
    · have hkA : k ≤ A.card := Nat.le_of_lt (not_le.mp hsmall)
      obtain ⟨B,hBA,hBk⟩ := exists_subset_card_eq hkA
      have hrest : (A \ B).card ≤ m*k := by
        rw [card_sdiff_of_subset hBA,hBk]
        rw [Nat.succ_mul] at hcard
        omega
      have hv := ih (A \ B) hrest
      have hB := le_optimum k f B hBk.le
      have hsub := hf B (A \ B)
      rw [union_sdiff_of_subset hBA] at hsub
      have hI := hn (B ∩ (A \ B))
      push_cast
      nlinarith

/-- The actual live accepted set is contained in the effective unobserved
pool, despite the frozen key predicate being defined on the whole ground set. -/
theorem pruned_canonical_accepted_subset {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (S : Finset (Fin n)) (times : Fin n → ℝ) (T : ℝ)
    (ht0 : ∀ i ∈ S, 0 ≤ times i)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅) :
    (prunedObserveRunList k f s (prunedCanonicalList k S times T)).accepted ⊆
      prunedFrozenPool k f s.memory ∩ S := by
  have htime : ∀ x ∈ prunedCanonicalList k S times T, validationEnd k ≤ x.1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have hiS := (mem_filter.mp ((mem_timedArrivals _ _ _).mp hi)).1
    exact prunedLiveRawTime_ge_validation k hk _ (ht0 i hiS)
  have h := prunedObserveRunList_accepted_pool k f (prunedFrozenPool k f s.memory)
    (prunedCanonicalList k S times T) s hs hb rfl htime
  rw [hA,empty_union] at h
  apply h.trans
  apply inter_subset_inter_left
  intro i hi
  have hi' : i ∈ S.filter (fun j => times j ≤ T) := by
    simpa only [prunedCanonicalList,List.map_map,Function.comp_def,List.map_id',
      List.mem_toFinset,mem_timedArrivals] using hi
  exact (mem_filter.mp hi').1

/-- A uniform pointwise bound for the actual uncapped live output, conditional
only on the fixed effective pool's size. This permits rare cap-loss estimates
without a factor depending on n. -/
theorem pruned_canonical_value_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (T : ℝ)
    (ht0 : ∀ i ∈ S, 0 ≤ times i)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (m : ℕ) (hpool : (prunedFrozenPool k f s.memory ∩ S).card ≤ m*k) :
    f (prunedObserveRunList k f s (prunedCanonicalList k S times T)).accepted ≤
      ((m : ℝ)+1)*optimum k f := by
  apply value_le_multiple_optimum k f hf hn m
  exact (card_le_card (pruned_canonical_accepted_subset k hk f S times T ht0 s hs hb hA)).trans hpool

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.RetentionCore -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Deterministic Step 2 of `lem:retention`. Its score premise says precisely
that elements of `C \ J` have marginal against the training set at most `τ`.
This lemma has no probabilistic or algorithmic premise. -/
theorem retention_loss_bound {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (C B J : Finset (Fin n)) (τ : ℝ) (hτ : 0 ≤ τ)
    (hscore : ∀ e ∈ C \ J, f (insert e B) - f B ≤ τ) :
    f (C ∪ B) - f B - (C \ J).card * τ ≤ f (C ∩ J) := by
  have hu : ((C ∩ J) ∪ B) ∪ (C \ J) = C ∪ B := by
    ext e
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have hgain := union_gain_le_positive_marginals hf ((C ∩ J) ∪ B) (C \ J)
  rw [hu] at hgain
  have hsum : (∑ e ∈ C \ J, max (f (insert e ((C ∩ J) ∪ B)) - f ((C ∩ J) ∪ B)) 0)
      ≤ (C \ J).card * τ := by
    calc
      _ ≤ ∑ _e ∈ C \ J, τ := by
        apply sum_le_sum
        intro e he
        exact (positive_marginal_antitone hf (subset_union_right : B ⊆ (C ∩ J) ∪ B) e).trans
          (max_le (hscore e he) hτ)
      _ = _ := by simp
  have hadd := subadditive hf hn (C ∩ J) B
  linarith

/-- Finite-law optimal-chain union bound used in Step 1 of `lem:retention`.
Only outside-optimum membership upper bounds are required; correlations are
arbitrary. The chain is an explicitly supplied order of `O`. -/
theorem finite_union_minorant {n : ℕ} {Ω : Type*} [Fintype Ω]
    {f : Objective n} (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (R : Ω → Finset (Fin n)) (q : ℝ) (hq : 0 ≤ q)
    (hout : ∀ e, e ∉ O → (∑ ω, if e ∈ R ω then weight ω else 0) ≤ q) :
    f ∅ + (∑ ω, weight ω * ∑ e ∈ R ω ∩ O, optimumWeight f l e) - q * f O ≤
      ∑ ω, weight ω * f (R ω) := by
  classical
  have hbound (e : Fin n) :
      (∑ ω, if e ∈ R ω \ O then weight ω else 0) ≤ q := by
    by_cases he : e ∈ O
    · simpa [he] using hq
    · simpa [he] using hout e he
  have hμ : ∀ B, O ⊆ B → (0 : ℝ) * f O ≤ f B := by
    intro B _
    simpa using hn B
  have hU := random_union_monotonicity_bound f hf O 0 hμ weight hw hwsum
    (fun ω => R ω \ O) q hq hbound
  have heq (ω : Ω) : O ∪ (R ω \ O) = O ∪ R ω := by
    ext e
    simp only [mem_union, mem_sdiff]
    tauto
  simp only [zero_add, sub_zero, one_mul, heq] at hU
  have hpoint : (∑ ω, weight ω * (f (O ∪ R ω) + f ∅ +
      (∑ e ∈ R ω ∩ O, optimumWeight f l e) - f O)) ≤
      ∑ ω, weight ω * f (R ω) := by
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    have hsub := hf O (R ω)
    have hlow := optimumWeight_lower hf l hl (R ω ∩ O) (by
      rw [hcover]; exact inter_subset_right)
    rw [inter_comm O (R ω)] at hsub
    linarith
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] at hpoint
  rw [← sum_mul, ← sum_mul, hwsum, one_mul, one_mul] at hpoint
  linarith

/-- Finite-law form of Step 1 of `lem:retention`, with `C₀ = O \ S` and
`B ⊆ S`. Correct one-element sample probabilities suffice, even when the
training set `B` depends on all sample coins. This is a supporting lemma,
not the complete retention guarantee. -/
theorem finite_training_union_bound {n : ℕ} {Ω : Type*} [Fintype Ω]
    {f : Objective n} (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (S B : Ω → Finset (Fin n)) (hBS : ∀ ω, B ω ⊆ S ω)
    (η : ℝ) (hη : 0 ≤ η)
    (hsample : ∀ e, (∑ ω, if e ∈ S ω then weight ω else 0) = η) :
    (1 - 2 * η) * f O + (∑ ω, weight ω * ∑ e ∈ B ω ∩ O, optimumWeight f l e) ≤
      ∑ ω, weight ω * f ((O \ S ω) ∪ B ω) := by
  classical
  let R := fun ω => (O \ S ω) ∪ B ω
  have hout (e : Fin n) (he : e ∉ O) :
      (∑ ω, if e ∈ R ω then weight ω else 0) ≤ η := by
    rw [← hsample e]
    apply sum_le_sum
    intro ω _
    by_cases hB : e ∈ B ω
    · simp [R, he, hB, hBS ω hB]
    · simp [R, he, hB]
      split_ifs <;> first | exact hw ω | rfl
  have hmain := finite_union_minorant hf hn O l hl hcover weight hw hwsum R η hη hout
  have hpart (ω : Ω) :
      (∑ e ∈ R ω ∩ O, optimumWeight f l e) =
      (∑ e ∈ O \ S ω, optimumWeight f l e) +
        ∑ e ∈ B ω ∩ O, optimumWeight f l e := by
    have heq : R ω ∩ O = (O \ S ω) ∪ (B ω ∩ O) := by
      ext e
      simp only [R, mem_inter, mem_union, mem_sdiff]
      tauto
    rw [heq, sum_union]
    exact disjoint_left.mpr (by
      intro e he hB
      exact (mem_sdiff.mp he).2 (hBS ω (mem_inter.mp hB).1))
  have hsampling : (∑ ω, weight ω * ∑ e ∈ O \ S ω, optimumWeight f l e) =
      (1 - η) * (f O - f ∅) := by
    have hchain : (∑ e ∈ O, optimumWeight f l e) = f O - f ∅ := by
      simp only [optimumWeight]
      rw [← chainCharge_eq_sum, chainCharge_full]
      · simp [hcover]
      · rw [hcover]
    calc
      _ = ∑ e ∈ O, (∑ ω, if e ∉ S ω then weight ω else 0) * optimumWeight f l e := by
        simp only [sdiff_eq_filter, sum_filter, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro e he
        apply sum_congr rfl
        intro ω _
        split_ifs <;> simp_all
      _ = ∑ e ∈ O, (1 - η) * optimumWeight f l e := by
        apply sum_congr rfl
        intro e he
        congr 1
        have hsplit : (∑ ω, if e ∉ S ω then weight ω else 0) +
            (∑ ω, if e ∈ S ω then weight ω else 0) = 1 := by
          rw [← sum_add_distrib]
          convert hwsum using 1
          apply sum_congr rfl
          intro ω _
          split_ifs <;> simp_all
        rw [hsample] at hsplit
        linarith
      _ = _ := by rw [← mul_sum, hchain]
  simp only [hpart, mul_add, sum_add_distrib] at hmain
  rw [hsampling] at hmain
  dsimp [R] at hmain
  nlinarith [mul_nonneg hη (hn ∅)]

/-- Finite-law Step 3 of `lem:retention`: subtracting the training value
cancels its optimum-chain weight, leaving the loss `d W`. This has the explicit
feasible-pair bound as a premise and is not the full retention theorem. -/
theorem finite_training_gain_bound {n k : ℕ} {Ω : Type*} [Fintype Ω]
    {f : Objective n} (hf : Submodular f) (hn : Nonnegative f)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (S B : Ω → Finset (Fin n)) (hBS : ∀ ω, B ω ⊆ S ω)
    (hBk : ∀ ω, (B ω).card ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (hsample : ∀ e, (∑ ω, if e ∈ S ω then weight ω else 0) = η)
    (d : ℝ) (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + d) * f O) :
    (1 - 2 * η - d) * f O ≤
      ∑ ω, weight ω * (f ((O \ S ω) ∪ B ω) - f (B ω)) := by
  have hU := finite_training_union_bound hf hn O l hl hcover weight hw hwsum S B hBS η hη hsample
  have hB : (∑ ω, weight ω * f (B ω)) ≤
      (∑ ω, weight ω * ∑ e ∈ B ω ∩ O, optimumWeight f l e) + d * f O := by
    calc
      _ ≤ ∑ ω, weight ω * ((∑ e ∈ B ω ∩ O, optimumWeight f l e) + d * f O) := by
        apply sum_le_sum
        intro ω _
        exact mul_le_mul_of_nonneg_left
          (excess_feasible_bound hf hO l hl hcover d hpairs (B ω) (hBk ω)) (hw ω)
      _ = _ := by rw [sum_congr rfl (fun ω _ => mul_add _ _ _), sum_add_distrib,
        ← sum_mul, hwsum, one_mul]
  simp only [mul_sub, sum_sub_distrib]
  linarith



/-- The validation reduction in `lem:retention`, for a fixed retained optimum
subset. The only probabilistic assumptions are deletion marginal bounds and an
explicit good event ensuring containment in the final pool. Its exceptional
probability is charged exactly, not hidden in an asymptotic term. -/
theorem finite_validation_retention {n k : ℕ} {Ω : Type*} [Fintype Ω]
    {f : Objective n} (hf : Submodular f) (hn : Nonnegative f)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (Z : Finset (Fin n)) (hZO : Z ⊆ O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (V D : Ω → Finset (Fin n)) (hDO : ∀ ω, D ω ⊆ O)
    (q : ℝ) (hq : 0 ≤ q)
    (hdelete : ∀ e, (∑ ω, if e ∈ V ω then weight ω else 0) ≤ q)
    (good : Ω → Prop) [DecidablePred good]
    (hgood : ∀ ω, good ω → Z \ V ω ⊆ D ω) :
    (1 - q) * f Z - (∑ ω, if good ω then 0 else weight ω) * f O ≤
      ∑ ω, weight ω * f (D ω) := by
  classical
  let g : Objective n := fun T => f (Z \ T)
  have hg : Submodular g := by
    intro A B
    have hu : (Z \ A) ∪ (Z \ B) = Z \ (A ∩ B) := by
      ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hi : (Z \ A) ∩ (Z \ B) = Z \ (A ∪ B) := by
      ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have h := hf (Z \ A) (Z \ B)
    rw [hu, hi] at h
    dsimp [g]
    linarith
  have hgn : Nonnegative g := fun T => hn (Z \ T)
  have hr := random_set_nonnegative_bound g hg hgn weight hw hwsum V q hq hdelete
  simp only [g, sdiff_empty] at hr
  have hp : (∑ ω, (weight ω * f (Z \ V ω) -
      (if good ω then 0 else weight ω) * f O)) ≤
      ∑ ω, weight ω * f (D ω) := by
    apply sum_le_sum
    intro ω _
    by_cases hω : good ω
    · simp only [hω, ite_true, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left
        (optimum_subset_monotone hf hO (hgood ω hω) (hDO ω)) (hw ω)
    · simp only [hω, ite_false]
      have hval := hO.2 (Z \ V ω) ((card_le_card (sdiff_subset.trans hZO)).trans hO.1)
      have hmul := mul_le_mul_of_nonneg_left hval (hw ω)
      nlinarith [mul_nonneg (hw ω) (hn (D ω))]
  rw [sum_sub_distrib, ← sum_mul] at hp
  linarith



/-- Fixed-pool reduction `eq:keep` in `lem:retention`, with an explicit scan
loss `L` and exact scan-failure mass. The adaptive scan and its concentration
bound are premises, not conclusions of this supporting theorem. -/
theorem finite_fixed_pool_retention {n k : ℕ} {Ω : Type*} [Fintype Ω]
    {f : Objective n} (hf : Submodular f) (hn : Nonnegative f)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (S B J : Ω → Finset (Fin n)) (hBS : ∀ ω, B ω ⊆ S ω)
    (hBk : ∀ ω, (B ω).card ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (hsample : ∀ e, (∑ ω, if e ∈ S ω then weight ω else 0) = η)
    (d : ℝ) (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + d) * f O)
    (τ : Ω → ℝ) (hτ : ∀ ω, 0 ≤ τ ω)
    (hscore : ∀ ω e, e ∈ (O \ S ω) \ J ω → f (insert e (B ω)) - f (B ω) ≤ τ ω)
    (good : Ω → Prop) [DecidablePred good] (L : ℝ) (hL : 0 ≤ L)
    (hscan_loss : ∀ ω, good ω → (((O \ S ω) \ J ω).card : ℝ) * τ ω ≤ L) :
    (1 - 2 * η - d) * f O - L -
        2 * (∑ ω, if good ω then 0 else weight ω) * f O ≤
      ∑ ω, weight ω * f ((O \ S ω) ∩ J ω) := by
  have hbase := finite_training_gain_bound hf hn hO l hl hcover weight hw hwsum
    S B hBS hBk η hη hsample d hpairs
  have hp : (∑ ω, weight ω * (f ((O \ S ω) ∪ B ω) - f (B ω))) ≤
      ∑ ω, weight ω * (f ((O \ S ω) ∩ J ω) + L +
        (if good ω then 0 else 2 * f O)) := by
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    by_cases hω : good ω
    · simp only [hω, ite_true, add_zero]
      have h := retention_loss_bound hf hn (O \ S ω) (B ω) (J ω) (τ ω) (hτ ω) (hscore ω)
      linarith [hscan_loss ω hω]
    · simp only [hω, ite_false]
      have hC := hO.2 (O \ S ω) ((card_le_card sdiff_subset).trans hO.1)
      have hB := hO.2 (B ω) (hBk ω)
      have hsub := subadditive hf hn (O \ S ω) (B ω)
      linarith [hn (B ω), hn ((O \ S ω) ∩ J ω)]
  have hcharge : (∑ ω, weight ω * (if good ω then 0 else 2 * f O)) =
      2 * (∑ ω, if good ω then 0 else weight ω) * f O := by
    calc
      _ = ∑ ω, (if good ω then 0 else weight ω) * (2 * f O) := by
        apply sum_congr rfl
        intro ω _
        split_ifs <;> ring
      _ = _ := by rw [← sum_mul]; ring
  simp only [mul_add, sum_add_distrib] at hp
  rw [hcharge, ← sum_mul, hwsum, one_mul] at hp
  linarith

/-- Finite-law assembly of the value part of `lem:retention`, conditional on
explicit quantitative scan-loss and scan/pool failure bounds. Training and
validation laws are arbitrary finite laws; validation may depend on training.
This theorem DOES NOT establish the adaptive scan bounds, pool-size bounds,
exceptional-count bounds, or uniform asymptotics. Those are remaining obligations.
The displayed loss is `q + 2 εScan + εPool`, with no hidden error term. -/
theorem finite_retention_from_certificates {n k : ℕ} {Ω Γ : Type*}
    [Fintype Ω] [Fintype Γ] {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f)
    {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (S B J : Ω → Finset (Fin n)) (hBS : ∀ ω, B ω ⊆ S ω)
    (hBk : ∀ ω, (B ω).card ≤ k) (η : ℝ) (hη : 0 ≤ η)
    (hsample : ∀ e, (∑ ω, if e ∈ S ω then weight ω else 0) = η)
    (d : ℝ) (hd : 0 ≤ d)
    (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1 + d) * f O)
    (τ : Ω → ℝ) (hτ : ∀ ω, 0 ≤ τ ω)
    (hscore : ∀ ω e, e ∈ (O \ S ω) \ J ω → f (insert e (B ω)) - f (B ω) ≤ τ ω)
    (scanGood : Ω → Prop) [DecidablePred scanGood]
    (K εScan : ℝ) (hK : 0 ≤ K)
    (hscan_loss : ∀ ω, scanGood ω → (((O \ S ω) \ J ω).card : ℝ) * τ ω ≤ K * d * f O)
    (hscan_failure : (∑ ω, if scanGood ω then 0 else weight ω) ≤ εScan)
    (validationWeight : Ω → Γ → ℝ)
    (hv : ∀ ω γ, 0 ≤ validationWeight ω γ)
    (hvsum : ∀ ω, ∑ γ, validationWeight ω γ = 1)
    (V D : Ω → Γ → Finset (Fin n)) (hDO : ∀ ω γ, D ω γ ⊆ O)
    (q εPool : ℝ) (hq : 0 ≤ q)
    (hdelete : ∀ ω e, (∑ γ, if e ∈ V ω γ then validationWeight ω γ else 0) ≤ q)
    (poolGood : Ω → Γ → Prop) [∀ ω, DecidablePred (poolGood ω)]
    (hpool_containment : ∀ ω γ, poolGood ω γ → ((O \ S ω) ∩ J ω) \ V ω γ ⊆ D ω γ)
    (hpool_failure : ∀ ω, (∑ γ, if poolGood ω γ then 0 else validationWeight ω γ) ≤ εPool) :
    (1 - 2 * η - (1 + K) * d - q - 2 * εScan - εPool) * f O ≤
      ∑ ω, weight ω * ∑ γ, validationWeight ω γ * f (D ω γ) := by
  have hW : 0 ≤ f O := hn O
  have hfixed := finite_fixed_pool_retention hf hn hO l hl hcover weight hw hwsum
    S B J hBS hBk η hη hsample d hpairs τ hτ hscore scanGood
    (K * d * f O) (mul_nonneg (mul_nonneg hK hd) hW) hscan_loss
  have hfixed' : (1 - 2 * η - (1 + K) * d - 2 * εScan) * f O ≤
      ∑ ω, weight ω * f ((O \ S ω) ∩ J ω) := by
    have herr := mul_le_mul_of_nonneg_right hscan_failure hW
    nlinarith
  have hvalidation (ω : Ω) :
      f ((O \ S ω) ∩ J ω) - (q + εPool) * f O ≤
        ∑ γ, validationWeight ω γ * f (D ω γ) := by
    have hZO : (O \ S ω) ∩ J ω ⊆ O := inter_subset_left.trans sdiff_subset
    have hz := hO.2 ((O \ S ω) ∩ J ω) ((card_le_card hZO).trans hO.1)
    have hr := finite_validation_retention hf hn hO ((O \ S ω) ∩ J ω) hZO
      (validationWeight ω) (hv ω) (hvsum ω) (V ω) (D ω) (hDO ω) q hq (hdelete ω)
      (poolGood ω) (hpool_containment ω)
    have hqz := mul_le_mul_of_nonneg_left hz hq
    have herr := mul_le_mul_of_nonneg_right (hpool_failure ω) hW
    nlinarith
  have hsum : (∑ ω, weight ω * (f ((O \ S ω) ∩ J ω) - (q + εPool) * f O)) ≤
      ∑ ω, weight ω * ∑ γ, validationWeight ω γ * f (D ω γ) := by
    exact sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hvalidation ω) (hw ω))
  simp only [mul_sub, sum_sub_distrib] at hsum
  rw [← sum_mul, hwsum, one_mul] at hsum
  nlinarith



/-- The exact zero-error fraction comparison in Step 4 of `lem:retention`:
the ratio is largest when `z = 0`. This algebraic fact does not supply the
probabilistic scan estimate or its vanishing error terms. -/
theorem retention_fraction_le (η ρ z : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1 - η < ρ) (hz : 0 ≤ z) (hza : z ≤ 1 - η) :
    (1 - η) * (1 - η - z) / (η * (ρ - z)) ≤ (1 - η)^2 / (η * ρ) := by
  have ha : 0 < 1 - η := sub_pos.mpr hη1
  have hr : 0 < ρ := ha.trans hρ
  have hrz : 0 < ρ - z := sub_pos.mpr (hza.trans_lt hρ)
  apply (div_le_div_iff₀ (mul_pos hη hrz) (mul_pos hη hr)).mpr
  have hprod : 0 ≤ (1 - η) * η * z * (ρ - (1 - η)) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le hη.le) hz) (sub_pos.mpr hρ).le
  nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCoins -/
section
/-! Exact deferred decisions for adaptively revealing independent sample coins.
The tree can choose the next label as an arbitrary function of all past answers.
Its type removes a chosen label, so repeated or future-coin queries are impossible.
This is the probabilistic coupling ingredient in `lem:retention`, not yet the
deterministic identification of the paper's training algorithm with such a tree. -/
namespace SubmodularSecretary.BeyondMain
open Finset

inductive TrainingOrder : ℕ → Type
  | nil : TrainingOrder 0
  | cons {n : ℕ} (next : Fin (n+1)) (branch : Bool → TrainingOrder n) :
      TrainingOrder (n+1)

namespace TrainingOrder

def reveal : {n : ℕ} → TrainingOrder n → (Fin n → Bool) → (Fin n → Bool)
  | 0, .nil, _ => Fin.elim0
  | _+1, .cons i branch, coins =>
      Fin.cons (coins i) (reveal (branch (coins i)) (fun j => coins (i.succAbove j)))

def restore : {n : ℕ} → TrainingOrder n → (Fin n → Bool) → (Fin n → Bool)
  | 0, .nil, _ => Fin.elim0
  | _+1, .cons i branch, tape =>
      Fin.insertNth i (tape 0) (restore (branch (tape 0)) (Fin.tail tape))

theorem restore_reveal {n : ℕ} (tree : TrainingOrder n) (coins : Fin n → Bool) :
    tree.restore (tree.reveal coins) = coins := by
  induction tree with
  | nil => exact Subsingleton.elim _ _
  | cons i branch ih =>
      simp only [reveal, restore, Fin.cons_zero, Fin.tail_cons, ih]
      exact Fin.insertNth_self_removeNth i coins

theorem reveal_restore {n : ℕ} (tree : TrainingOrder n) (tape : Fin n → Bool) :
    tree.reveal (tree.restore tape) = tape := by
  induction tree with
  | nil => exact Subsingleton.elim _ _
  | cons i branch ih =>
      simp only [restore, reveal, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ih]
      exact Fin.cons_self_tail tape

def equiv {n : ℕ} (tree : TrainingOrder n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := tree.reveal
  invFun := tree.restore
  left_inv := tree.restore_reveal
  right_inv := tree.reveal_restore

/-- Adaptive revelation preserves the exact product weight, including at
q=0 and q=1. No division by probabilities or conditioning on null events. -/
theorem weight_reveal (q : ℝ) {n : ℕ} (tree : TrainingOrder n) (coins : Fin n → Bool) :
    markWeight q n (tree.reveal coins) = markWeight q n coins := by
  induction tree with
  | nil => simp [markWeight]
  | @cons n i branch ih =>
      change (∏ j, if ((Fin.cons (coins i)
        ((branch (coins i)).reveal (fun j => coins (i.succAbove j)))) : Fin (n+1) → Bool) j
          = true then q else 1-q) = _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      change (if coins i then q else 1-q) *
        markWeight q n ((branch (coins i)).reveal (fun j => coins (i.succAbove j))) = _
      rw [ih]
      exact (Fin.prod_univ_succAbove (fun j => if coins j then q else 1-q) i).symm

/-- Exact law of all revealed coins for every adaptive no-repeat reveal tree:
they are independent Bernoulli(q), in order, with no independence assumption
about the choices of labels. Applies to every real-valued tape functional. -/
theorem average_reveal (q : ℝ) {n : ℕ} (tree : TrainingOrder n)
    (F : (Fin n → Bool) → ℝ) :
    markAverage q n (fun coins => F (tree.reveal coins)) = markAverage q n F := by
  unfold markAverage
  calc
    _ = ∑ coins, markWeight q n (tree.reveal coins) * F (tree.reveal coins) := by
      apply sum_congr rfl
      intro coins _
      rw [weight_reveal]
    _ = _ := tree.equiv.sum_comp (fun tape => markWeight q n tape * F tape)

theorem probability_reveal (q : ℝ) {n : ℕ} (tree : TrainingOrder n)
    (E : (Fin n → Bool) → Prop) :
    markProbability q n (fun coins => E (tree.reveal coins)) = markProbability q n E := by
  classical
  have h := tree.average_reveal q (fun tape => if E tape then 1 else 0)
  simpa only [markProbability, markAverage, mul_ite, mul_one, mul_zero] using h

end TrainingOrder
end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingProgram -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem bestTraining_valid {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (i : Fin n) (h : bestTraining S B v answer = some i) :
    i ∈ S ∧ i ∉ B ∧ v < answer i := by
  classical
  let good := fun j => j ∈ S ∧ j ∉ B ∧ v < answer j
  let pick := fun (best : Option (Fin n)) j =>
    if good j then match best with
      | none => some j
      | some t => if keyLess (answer t,t) (answer j,j) then some j else best
    else best
  have hfold (l : List (Fin n)) (best : Option (Fin n))
      (hb : ∀ j, best = some j → good j) :
      ∀ j, l.foldl pick best = some j → good j := by
    induction l generalizing best with
    | nil => exact hb
    | cons j l ih =>
      apply ih
      intro z hz
      dsimp [pick] at hz
      split_ifs at hz with hj
      · cases best with
        | none => cases hz; exact hj
        | some t =>
          dsimp only at hz
          split_ifs at hz with hkey
          · cases hz; exact hj
          · exact hb z hz
      · exact hb z hz
  exact hfold (List.finRange n) none (by simp) i h

theorem bestTraining_eq_none_iff {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) :
    bestTraining S B v answer = none ↔ ∀ i ∈ S, i ∉ B → answer i ≤ v := by
  classical
  let good := fun i => i ∈ S ∧ i ∉ B ∧ v < answer i
  let pick := fun (best : Option (Fin n)) i =>
    if good i then match best with
      | none => some i
      | some j => if keyLess (answer j,j) (answer i,i) then some i else best
    else best
  have hs (best : Option (Fin n)) (i : Fin n) :
      pick best i = none ↔ best = none ∧ ¬good i := by
    cases best <;> dsimp [pick] <;> split_ifs <;> simp_all
  have hl (l : List (Fin n)) (best : Option (Fin n)) :
      l.foldl pick best = none ↔ best = none ∧ ∀ i ∈ l, ¬good i := by
    induction l generalizing best with
    | nil => simp
    | cons i l ih =>
      rw [List.foldl_cons, ih, hs]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto
  change (List.finRange n).foldl pick none = none ↔ _
  rw [hl]
  simp [good, not_lt]

theorem trainingRound_eval {n : ℕ} (f : Objective n) (seen S B : Finset (Fin n))
    (v : ℝ) :
    (trainingRound seen S B v).eval (fun T => f T.val) =
      (bestTraining S B v (fun i => f (insert i B ∩ seen))).map
        (fun i => (insert i B, f (insert i B ∩ seen))) := by
  classical
  have ht (i : Fin n) :
      (QueryProgram.tabulate seen (trainingRequests seen B)).eval (fun T => f T.val)
        ⟨insert i B ∩ seen, inter_subset_right⟩ = f (insert i B ∩ seen) :=
    QueryProgram.eval_tabulate _ _ _ (by simp [trainingRequests])
  simp only [trainingRound, QueryProgram.eval_pad, QueryProgram.eval_map, ht]

/-- Answers on unavailable or nonsampled labels cannot affect the greedy
choice, even though its fixed query budget tabulates all labels. -/
theorem bestTraining_congr {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer answer' : Fin n → ℝ) (heq : ∀ i ∈ S, answer i = answer' i) :
    bestTraining S B v answer = bestTraining S B v answer' := by
  classical
  let pick := fun (a : Fin n → ℝ) (best : Option (Fin n)) i =>
    if i ∈ S ∧ i ∉ B ∧ v < a i then match best with
      | none => some i
      | some j => if keyLess (a j,j) (a i,i) then some i else best
    else best
  have step (best : Option (Fin n)) (hb : ∀ j, best = some j → j ∈ S) (i : Fin n) :
      pick answer best i = pick answer' best i ∧
        ∀ j, pick answer best i = some j → j ∈ S := by
    by_cases hi : i ∈ S
    · have hei := heq i hi
      cases best with
      | none => simp only [pick, hi, hei, true_and]; split_ifs <;> simp_all
      | some j =>
        have hej := heq j (hb j rfl)
        simp only [pick, hi, hei, hej, true_and]
        split_ifs <;> simp_all
    · simp only [pick, hi, false_and, ite_false]
      exact ⟨trivial, hb⟩
  have fold (l : List (Fin n)) (best : Option (Fin n))
      (hb : ∀ j, best = some j → j ∈ S) :
      l.foldl (pick answer) best = l.foldl (pick answer') best := by
    induction l generalizing best with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons]
      rw [ih _ (step best hb i).2, (step best hb i).1]
  exact fold (List.finRange n) none (by simp)

theorem trainingRound_eval_sample {n : ℕ} (f : Objective n)
    (seen S B : Finset (Fin n)) (hS : S ⊆ seen) (hB : B ⊆ S) :
    (trainingRound seen S B (f B)).eval (fun T => f T.val) =
      (bestTraining S B (f B) (fun i => f (insert i B))).map
        (fun i => (insert i B, f (insert i B))) := by
  classical
  rw [trainingRound_eval]
  have hc := bestTraining_congr S B (f B) (fun i => f (insert i B ∩ seen))
    (fun i => f (insert i B)) (fun i hi => by
      rw [inter_eq_left.mpr ((insert_subset hi hB).trans hS)])
  rw [hc]
  cases hh : bestTraining S B (f B) (fun i => f (insert i B)) with
  | none => rfl
  | some i =>
    have hi := (bestTraining_valid S B (f B) (fun i => f (insert i B)) i hh).1
    simp [inter_eq_left.mpr ((insert_subset hi hB).trans hS)]

/-- Enlarging the observed prefix after training does not affect its result.
This identifies sample-only evaluation with the actual step program, whose
observed prefix also contains the current post-training arrival. -/
theorem trainingProgram_seen_irrelevant {n : ℕ} (f : Objective n)
    (seen seen' S : Finset (Fin n)) (hS : S ⊆ seen) (hS' : S ⊆ seen') (fuel : ℕ)
    (B : Finset (Fin n)) (hB : B ⊆ S) :
    (trainingProgram seen S B (f B) fuel).eval (fun T => f T.val) =
      (trainingProgram seen' S B (f B) fuel).eval (fun T => f T.val) := by
  classical
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
    simp only [trainingProgram, QueryProgram.eval_pad, QueryProgram.eval_bind,
      trainingRound_eval_sample f seen S B hS hB,
      trainingRound_eval_sample f seen' S B hS' hB]
    cases hh : bestTraining S B (f B) (fun i => f (insert i B)) with
    | none => rfl
    | some i =>
      have hi := (bestTraining_valid S B (f B) (fun i => f (insert i B)) i hh).1
      exact ih (insert i B) (insert_subset hi hB)

/-- Actual query-program invariants, with no greedy-analysis premise: the
training base lies in the sample, contains its initial base, has at most one
new element per round, and stores exactly its oracle value. -/
theorem trainingProgram_invariants {n : ℕ} (f : Objective n)
    (seen S : Finset (Fin n)) (hS : S ⊆ seen) (fuel : ℕ)
    (B : Finset (Fin n)) (hB : B ⊆ S) :
    let result := (trainingProgram seen S B (f B) fuel).eval (fun T => f T.val)
    B ⊆ result.1 ∧ result.1 ⊆ S ∧ result.1.card ≤ B.card + fuel ∧ result.2 = f result.1 := by
  classical
  induction fuel generalizing B with
  | zero => simp [trainingProgram, QueryProgram.eval, hB]
  | succ fuel ih =>
    simp only [trainingProgram, QueryProgram.eval_pad, QueryProgram.eval_bind,
      trainingRound_eval]
    cases hh : bestTraining S B (f B) (fun i => f (insert i B ∩ seen)) with
    | none => simp [QueryProgram.eval, hB]
    | some i =>
      obtain ⟨hiS, hiB, hgain⟩ := bestTraining_valid S B (f B)
        (fun i => f (insert i B ∩ seen)) i hh
      have hi : insert i B ⊆ S := insert_subset hiS hB
      have hseen : insert i B ∩ seen = insert i B := inter_eq_left.mpr (hi.trans hS)
      simp only [Option.map_some, hseen]
      have hr := ih (insert i B) hi
      refine ⟨(subset_insert i B).trans hr.1, hr.2.1, ?_, hr.2.2.2⟩
      have hc : (insert i B).card = B.card+1 := card_insert_of_notMem hiB
      rw [hc] at hr
      omega

/-- The actual training program either uses all its rounds or leaves no
positive sample marginal. This gives the saturated-training case in Step 4. -/
theorem trainingProgram_stopping {n : ℕ} (f : Objective n)
    (seen S : Finset (Fin n)) (hS : S ⊆ seen) (fuel : ℕ)
    (B : Finset (Fin n)) (hB : B ⊆ S) :
    let result := (trainingProgram seen S B (f B) fuel).eval (fun T => f T.val)
    result.1.card = B.card+fuel ∨
      ∀ i ∈ S, i ∉ result.1 → f (insert i result.1) ≤ f result.1 := by
  classical
  induction fuel generalizing B with
  | zero => simp [trainingProgram, QueryProgram.eval]
  | succ fuel ih =>
    simp only [trainingProgram, QueryProgram.eval_pad, QueryProgram.eval_bind,
      trainingRound_eval_sample f seen S B hS hB]
    cases hh : bestTraining S B (f B) (fun i => f (insert i B)) with
    | none =>
      right
      exact (bestTraining_eq_none_iff S B (f B) (fun i => f (insert i B))).mp hh
    | some i =>
      obtain ⟨hiS, hiB, _⟩ := bestTraining_valid S B (f B) (fun i => f (insert i B)) i hh
      have hr := ih (insert i B) (insert_subset hiS hB)
      rcases hr with hcard | hstop
      · left
        simpa [card_insert_of_notMem hiB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcard
      · exact Or.inr hstop

noncomputable def trainingSample {n : ℕ} (coins : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => coins i = true)

noncomputable def trainingBase {n : ℕ} (f : Objective n) (k : ℕ)
    (coins : Fin n → Bool) : Finset (Fin n) :=
  ((trainingProgram (trainingSample coins) (trainingSample coins) ∅ (f ∅) k).eval
    (fun T => f T.val)).1

theorem trainingBase_subset {n : ℕ} (f : Objective n) (k : ℕ) (coins : Fin n → Bool) :
    trainingBase f k coins ⊆ trainingSample coins :=
  (trainingProgram_invariants f (trainingSample coins) (trainingSample coins) (Subset.refl _) k ∅
    (empty_subset _)).2.1

theorem trainingBase_card {n : ℕ} (f : Objective n) (k : ℕ) (coins : Fin n → Bool) :
    (trainingBase f k coins).card ≤ k := by
  simpa [trainingBase] using
    (trainingProgram_invariants f (trainingSample coins) (trainingSample coins) (Subset.refl _) k ∅
      (empty_subset _)).2.2.1

theorem trainingSample_marginal {n : ℕ} (q : ℝ) (i : Fin n) :
    (∑ coins, if i ∈ trainingSample coins then markWeight q n coins else 0) = q := by
  classical
  have h := markAverage_coordinate q n i coinValue
  simpa [markAverage, trainingSample, coinValue, mul_ite] using h

/-- Step 3 of `lem:retention` for the actual finite-query training program,
with the actual independent Bernoulli sample law. The residual scan-loss
estimate of Step 4 and the timestamp/policy bridge remain separate. -/
theorem trainingBase_gain {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = O)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (d : ℝ)
    (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X + f Y ≤ (1+d)*f O) :
    (1-2*q-d)*f O ≤ markAverage q n (fun coins =>
      f ((O \ trainingSample coins) ∪ trainingBase f k coins) - f (trainingBase f k coins)) := by
  apply finite_training_gain_bound hf hn hO l hl hcover (markWeight q n)
    (markWeight_nonnegative q hq hq1 n)
  · simpa [markAverage] using markAverage_const q n 1
  · exact trainingBase_subset f k
  · exact trainingBase_card f k
  · exact hq
  · exact trainingSample_marginal q
  · exact hpairs

/-- Step 3 with the paper's exact excess and actual training program, with
all feasibility and sample-marginal hypotheses discharged. -/
theorem trainingBase_gain_excess {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-2*q-excess k f)*optimum k f ≤ markAverage q n (fun coins =>
      f ((O \ trainingSample coins) ∪ trainingBase f k coins) - f (trainingBase f k coins)) := by
  classical
  have h := trainingBase_gain hf hn hO O.toList O.nodup_toList (by simp)
    q hq hq1 (excess k f) (by
      intro X Y hX hY hXY
      rw [optimum_value_eq hO]
      exact excess_pair_bound f hW X Y hX hY hXY)
  simpa only [optimum_value_eq hO] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingSelection -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem keyLess_irrefl {n : ℕ} (a : PrunedKey n) : ¬ keyLess a a := by
  simp [keyLess]

theorem keyLess_trans {n : ℕ} {a b c : PrunedKey n}
    (hab : keyLess a b) (hbc : keyLess b c) : keyLess a c := by
  rcases hab with hab | ⟨hab, hi⟩ <;> rcases hbc with hbc | ⟨hbc, hj⟩
  · exact Or.inl (hab.trans hbc)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨hab.trans hbc, hi.trans hj⟩

theorem keyLess_trichotomy {n : ℕ} (a b : PrunedKey n) :
    keyLess a b ∨ a = b ∨ keyLess b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2 b.2 with hi | hi | hi
    · exact Or.inl (Or.inr ⟨h,hi⟩)
    · exact Or.inr (Or.inl (Prod.ext h hi))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm,hi⟩))
  · exact Or.inr (Or.inr (Or.inl h))

theorem keyNotLess_trans {n : ℕ} {a b c : PrunedKey n}
    (hab : ¬ keyLess a b) (hbc : ¬ keyLess b c) : ¬ keyLess a c := by
  intro hac
  rcases keyLess_trichotomy a b with h | h | h
  · exact hab h
  · subst b; exact hbc hac
  · exact hbc (keyLess_trans h hac)

theorem keyNotLess_antisymm {n : ℕ} {a b : PrunedKey n}
    (hab : ¬ keyLess a b) (hba : ¬ keyLess b a) : a = b := by
  rcases keyLess_trichotomy a b with h | h | h
  · exact (hab h).elim
  · exact h
  · exact (hba h).elim

noncomputable def trainingPick {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (best : Option (Fin n)) (i : Fin n) : Option (Fin n) := by
  classical
  exact if i ∈ S ∧ i ∉ B ∧ v < answer i then match best with
    | none => some i
    | some j => if keyLess (answer j,j) (answer i,i) then some i else best
  else best

theorem trainingPick_old {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (j e : Fin n) :
    ∃ i, trainingPick S B v answer (some j) e = some i ∧
      ¬keyLess (answer i,i) (answer j,j) := by
  classical
  unfold trainingPick
  dsimp only
  split_ifs with he hj
  · refine ⟨e, rfl, ?_⟩
    intro h
    exact keyLess_irrefl _ (keyLess_trans hj h)
  · exact ⟨j,rfl,keyLess_irrefl _⟩
  · exact ⟨j,rfl,keyLess_irrefl _⟩

theorem trainingPick_new {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (best : Option (Fin n)) (e : Fin n)
    (he : e ∈ S ∧ e ∉ B ∧ v < answer e) :
    ∃ i, trainingPick S B v answer best e = some i ∧
      ¬keyLess (answer i,i) (answer e,e) := by
  classical
  unfold trainingPick
  rw [if_pos he]
  cases best with
  | none => exact ⟨e,rfl,keyLess_irrefl _⟩
  | some j =>
    dsimp only
    split_ifs with hj
    · exact ⟨e,rfl,keyLess_irrefl _⟩
    · exact ⟨j,rfl,hj⟩

theorem trainingFold_old {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (l : List (Fin n)) (j : Fin n) :
    ∃ i, l.foldl (trainingPick S B v answer) (some j) = some i ∧
      ¬keyLess (answer i,i) (answer j,j) := by
  induction l generalizing j with
  | nil => exact ⟨j,rfl,keyLess_irrefl _⟩
  | cons e l ih =>
    obtain ⟨t, ht, hdom⟩ := trainingPick_old S B v answer j e
    obtain ⟨i, hi, hidom⟩ := ih t
    exact ⟨i, by simpa [List.foldl_cons, ht] using hi, keyNotLess_trans hidom hdom⟩

theorem trainingFold_candidate {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (l : List (Fin n)) (best : Option (Fin n)) (e : Fin n)
    (hem : e ∈ l) (he : e ∈ S ∧ e ∉ B ∧ v < answer e) :
    ∃ i, l.foldl (trainingPick S B v answer) best = some i ∧
      ¬keyLess (answer i,i) (answer e,e) := by
  induction l generalizing best with
  | nil => simp at hem
  | cons t l ih =>
    rcases List.mem_cons.mp hem with h | h
    · subst t
      obtain ⟨j,hj,hdom⟩ := trainingPick_new S B v answer best e he
      obtain ⟨i,hi,hidom⟩ := trainingFold_old S B v answer l j
      exact ⟨i, by simpa [List.foldl_cons, hj] using hi, keyNotLess_trans hidom hdom⟩
    · exact ih _ h

/-- Full-key maximality, including the algorithm's fixed label tie break. -/
theorem bestTraining_maximal {n : ℕ} (S B : Finset (Fin n)) (v : ℝ)
    (answer : Fin n → ℝ) (i : Fin n) (hi : bestTraining S B v answer = some i)
    (j : Fin n) (hj : j ∈ S ∧ j ∉ B ∧ v < answer j) :
    ¬keyLess (answer i,i) (answer j,j) := by
  obtain ⟨t,ht,hdom⟩ := trainingFold_candidate S B v answer (List.finRange n) none j
    (by simp) hj
  change bestTraining S B v answer = some t at ht
  rw [hi] at ht
  cases ht
  exact hdom

/-- Restricting candidates preserves a maximizer whenever it remains present. -/
theorem bestTraining_restrict {n : ℕ} (S T B : Finset (Fin n)) (hTS : T ⊆ S)
    (v : ℝ) (answer : Fin n → ℝ) (i : Fin n)
    (hi : bestTraining S B v answer = some i) (hiT : i ∈ T) :
    bestTraining T B v answer = some i := by
  have hiv := bestTraining_valid S B v answer i hi
  cases ht : bestTraining T B v answer with
  | none =>
    have h := (bestTraining_eq_none_iff T B v answer).mp ht i hiT hiv.2.1
    exact (not_lt_of_ge h hiv.2.2).elim
  | some j =>
    have hjv := bestTraining_valid T B v answer j ht
    have hij := bestTraining_maximal S B v answer i hi j ⟨hTS hjv.1,hjv.2⟩
    have hji := bestTraining_maximal T B v answer j ht i ⟨hiT,hiv.2⟩
    have heq := congrArg Prod.snd (keyNotLess_antisymm hij hji)
    simpa using congrArg some heq.symm

theorem bestTraining_set_congr {n : ℕ} (S T B : Finset (Fin n))
    (h : ∀ i, i ∉ B → (i ∈ S ↔ i ∈ T)) (v : ℝ) (answer : Fin n → ℝ) :
    bestTraining S B v answer = bestTraining T B v answer := by
  classical
  unfold bestTraining
  congr 1
  funext best i
  have hc : (i ∈ S ∧ i ∉ B ∧ v < answer i) ↔ (i ∈ T ∧ i ∉ B ∧ v < answer i) := by
    by_cases hi : i ∈ B
    · simp [hi]
    · simp [hi, h i hi]
  simp only [hc]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingScan -/
section
/-! The full-universe deferred-decision scan and its exact equality to the
sample-only query program. The scan examines one membership coin at a time;
its maximizer is computed before that membership test. -/
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def trainingGreedy {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, B => B
  | fuel+1, B => match bestTraining S B (f B) (fun i => f (insert i B)) with
      | none => B
      | some i => trainingGreedy f S fuel (insert i B)

theorem trainingProgram_eq_greedy {n : ℕ} (f : Objective n)
    (seen S : Finset (Fin n)) (hS : S ⊆ seen) (fuel : ℕ)
    (B : Finset (Fin n)) (hB : B ⊆ S) :
    (trainingProgram seen S B (f B) fuel).eval (fun T => f T.val) =
      (trainingGreedy f S fuel B, f (trainingGreedy f S fuel B)) := by
  classical
  induction fuel generalizing B with
  | zero => rfl
  | succ fuel ih =>
    simp only [trainingProgram, QueryProgram.eval_pad, QueryProgram.eval_bind,
      trainingRound_eval_sample f seen S B hS hB, trainingGreedy]
    cases hh : bestTraining S B (f B) (fun i => f (insert i B)) with
    | none => rfl
    | some i =>
      have hi := (bestTraining_valid S B (f B) (fun i => f (insert i B)) i hh).1
      exact ih (insert i B) (insert_subset hi hB)

/-- The first fuel counts examined labels, the second counts remaining heads.
The next label is chosen using R and B, before consulting membership in S.
Thus rejected labels reveal only a tail and leave B unchanged. -/
noncomputable def trainingScan {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    ℕ → ℕ → Finset (Fin n) → Finset (Fin n) → Finset (Fin n)
  | 0, _, _, B => B
  | _+1, 0, _, B => B
  | steps+1, heads+1, R, B =>
      match bestTraining R B (f B) (fun i => f (insert i B)) with
      | none => B
      | some i => if i ∈ S then trainingScan f S steps heads (R.erase i) (insert i B)
          else trainingScan f S steps (heads+1) (R.erase i) B

/-- Exact scan/greedy equivalence. The invariant S\B⊆R says that every
sampled label not yet selected remains unexamined; discarded tails cannot
affect the next sample maximizer. No submodularity is needed for this equality. -/
theorem trainingScan_eq_greedy {n : ℕ} (f : Objective n) (S : Finset (Fin n))
    (steps heads : ℕ) (R B : Finset (Fin n)) (hsteps : R.card ≤ steps)
    (hcover : S \ B ⊆ R) :
    trainingScan f S steps heads R B = trainingGreedy f S heads B := by
  classical
  induction steps generalizing heads R B with
  | zero =>
    have hR : R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hsteps)
    have hn : bestTraining S B (f B) (fun i => f (insert i B)) = none := by
      apply (bestTraining_eq_none_iff _ _ _ _).mpr
      intro i hi hiB
      have hm := hcover (mem_sdiff.mpr ⟨hi,hiB⟩)
      simp [hR] at hm
    cases heads <;> simp [trainingScan, trainingGreedy, hn]
  | succ steps ih =>
    cases heads with
    | zero => rfl
    | succ heads =>
      cases hh : bestTraining R B (f B) (fun i => f (insert i B)) with
      | none =>
        have hn : bestTraining S B (f B) (fun i => f (insert i B)) = none := by
          apply (bestTraining_eq_none_iff _ _ _ _).mpr
          intro i hi hiB
          exact (bestTraining_eq_none_iff _ _ _ _).mp hh i
            (hcover (mem_sdiff.mpr ⟨hi,hiB⟩)) hiB
        simp [trainingScan, hh, trainingGreedy, hn]
      | some i =>
        obtain ⟨hiR,hiB,hgain⟩ := bestTraining_valid R B (f B)
          (fun i => f (insert i B)) i hh
        have hc : (R.erase i).card ≤ steps := by
          rw [card_erase_of_mem hiR]
          have hp := card_pos.mpr ⟨i,hiR⟩
          omega
        by_cases hiS : i ∈ S
        · have hchoice := bestTraining_restrict R (S \ B) B hcover (f B)
            (fun i => f (insert i B)) i hh (mem_sdiff.mpr ⟨hiS,hiB⟩)
          have hset := bestTraining_set_congr (S \ B) S B (by
            intro j hj
            simp [hj]) (f B) (fun i => f (insert i B))
          rw [hset] at hchoice
          have hcover' : S \ insert i B ⊆ R.erase i := by
            intro j hj
            obtain ⟨hjS,hjB⟩ := mem_sdiff.mp hj
            have hjne : j ≠ i := by intro heq; subst j; exact hjB (mem_insert_self _ _)
            refine mem_erase.mpr ⟨hjne,hcover (mem_sdiff.mpr ⟨hjS,?_⟩)⟩
            intro hmem
            exact hjB (mem_insert_of_mem hmem)
          simpa only [trainingScan, hh, hiS, ite_true, trainingGreedy, hchoice] using
            ih heads (R.erase i) (insert i B) hc hcover'
        · have hcover' : S \ B ⊆ R.erase i := by
            intro j hj
            have hjS := (mem_sdiff.mp hj).1
            have hjne : j ≠ i := by intro heq; subst j; exact hiS hjS
            exact mem_erase.mpr ⟨hjne,hcover hj⟩
          simpa only [trainingScan, hh, hiS, ite_false] using
            ih (heads+1) (R.erase i) B hc hcover'

/-- The actual finite-query training base is exactly the deferred-decision
scan, after at most n revealed label coins and at most k heads. -/
theorem trainingBase_eq_scan {n : ℕ} (f : Objective n) (k : ℕ)
    (coins : Fin n → Bool) :
    trainingBase f k coins = trainingScan f (trainingSample coins) n k univ ∅ := by
  unfold trainingBase
  rw [trainingProgram_eq_greedy f _ _ (Subset.refl _) k ∅ (empty_subset _)]
  exact (trainingScan_eq_greedy f (trainingSample coins) n k univ ∅ (by simp)
    (subset_univ _)).symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingConcentration -/
section
/-! A finite maximal inequality for the training scan. Stopping the centered
sum at its first crossing gives an O(N/a²) bound, sufficient at N=O(k) and
a=k^(2/3). Unlike a union of single-prefix Chebyshev bounds, this vanishes.
No martingale theorem, infinite product, or conditional independence is assumed. -/
namespace SubmodularSecretary.BeyondMain
open Finset

/-- All centered partial sums, including the initial and final values. -/
def trainingPrefixes (q : ℝ) : (n : ℕ) → ℝ → (Fin n → Bool) → List ℝ
  | 0, x, _ => [x]
  | n+1, x, tape =>
      x :: trainingPrefixes q n (x + coinValue (tape 0) - q) (Fin.tail tape)

noncomputable def trainingStoppedSum (q a : ℝ) : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ
  | 0, x, _ => x
  | n+1, x, tape => if a^2 ≤ x^2 then x else
      trainingStoppedSum q a n (x + coinValue (tape 0) - q) (Fin.tail tape)

theorem trainingStoppedSum_moment (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℝ) (n : ℕ) (x : ℝ) :
    markAverage q n (fun tape => (trainingStoppedSum q a n x tape)^2) ≤
      x^2 + n*q*(1-q) := by
  induction n generalizing x with
  | zero => simp [markAverage_zero, trainingStoppedSum]
  | succ n ih =>
    by_cases hstop : a^2 ≤ x^2
    · simp only [trainingStoppedSum, hstop, ite_true, markAverage_const]
      have hv : 0 ≤ (n+1 : ℝ)*q*(1-q) := by positivity
      push_cast
      linarith
    · simp only [trainingStoppedSum, hstop, ite_false]
      rw [markAverage_succ]
      simp only [Fin.cons_zero, Fin.tail_cons, coinValue, ite_true, Bool.false_eq_true,
        ite_false, add_zero]
      have ht := mul_le_mul_of_nonneg_left (ih (x+1-q)) hq
      have hf := mul_le_mul_of_nonneg_left (ih (x-q)) (sub_nonneg.mpr hq1)
      push_cast
      nlinarith

theorem trainingStoppedSum_crossing (q a : ℝ) (n : ℕ) (x : ℝ)
    (tape : Fin n → Bool)
    (h : ∃ y ∈ trainingPrefixes q n x tape, a^2 ≤ y^2) :
    a^2 ≤ (trainingStoppedSum q a n x tape)^2 := by
  induction n generalizing x with
  | zero => simpa [trainingPrefixes, trainingStoppedSum] using h
  | succ n ih =>
    by_cases hstop : a^2 ≤ x^2
    · simp [trainingStoppedSum, hstop]
    · simp only [trainingStoppedSum, hstop, ite_false]
      apply ih
      rcases h with ⟨y, hy, ha⟩
      rcases List.mem_cons.mp hy with heq | htail
      · subst y
        exact (hstop ha).elim
      · exact ⟨y, htail, ha⟩

/-- Simultaneous concentration of every prefix, under the actual Bernoulli
product weights. The number of prefixes is not an extra union-bound factor. -/
theorem trainingPrefixes_maximal (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun tape =>
      ∃ y ∈ trainingPrefixes q n 0 tape, a^2 ≤ y^2) ≤ n*q*(1-q)/a^2 := by
  classical
  let E := fun tape => ∃ y ∈ trainingPrefixes q n 0 tape, a^2 ≤ y^2
  have hsum : markProbability q n E * a^2 ≤
      markAverage q n (fun tape => (trainingStoppedSum q a n 0 tape)^2) := by
    unfold markProbability markAverage
    rw [sum_mul]
    apply sum_le_sum
    intro tape _
    by_cases he : E tape
    · simp only [he, ite_true]
      exact mul_le_mul_of_nonneg_left (trainingStoppedSum_crossing q a n 0 tape he)
        (markWeight_nonnegative q hq hq1 n tape)
    · simp only [he, ite_false, zero_mul]
      exact mul_nonneg (markWeight_nonnegative q hq hq1 n tape) (sq_nonneg _)
  have hm := trainingStoppedSum_moment q hq hq1 a n 0
  simp only [zero_pow (by omega : 2 ≠ 0), zero_add] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (hsum.trans hm)

/-- The same uniform-prefix bound for coins revealed in any adaptive order.
`TrainingOrder` enforces that labels cannot be queried twice and the next label
depends only on revealed answers. The algorithm-specific scan embedding is
still a separate obligation; this result proves its probabilistic ingredient. -/
theorem trainingAdaptive_maximal (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (tree : TrainingOrder n) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun coins =>
      ∃ y ∈ trainingPrefixes q n 0 (tree.reveal coins), a^2 ≤ y^2) ≤
      n*q*(1-q)/a^2 := by
  rw [tree.probability_reveal q (fun tape =>
    ∃ y ∈ trainingPrefixes q n 0 tape, a^2 ≤ y^2)]
  exact trainingPrefixes_maximal q hq hq1 n a ha

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingPredictable -/
section
/-! Uniform concentration when only predictable selected coins are counted.
The bound depends on the number of selected coins, not on the total universe.
This addresses the outside-optimum subsequence in `lem:retention`: membership
of the next chosen label in O is known before its training coin is revealed. -/
namespace SubmodularSecretary.BeyondMain
open Finset

def trainingSelectedPrefixes {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q : ℝ) :
    (n : ℕ) → ℕ → State → ℝ → (Fin n → Bool) → List ℝ
  | 0, _, _, x, _ => [x]
  | _+1, 0, _, x, _ => [x]
  | n+1, budget+1, s, x, tape => x ::
      if candidate s then
        trainingSelectedPrefixes candidate update q n budget (update s (tape 0))
          (x + coinValue (tape 0) - q) (Fin.tail tape)
      else trainingSelectedPrefixes candidate update q n (budget+1)
        (update s (tape 0)) x (Fin.tail tape)

noncomputable def trainingSelectedStop {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q a : ℝ) :
    (n : ℕ) → ℕ → State → ℝ → (Fin n → Bool) → ℝ
  | 0, _, _, x, _ => x
  | _+1, 0, _, x, _ => x
  | n+1, budget+1, s, x, tape => if a^2 ≤ x^2 then x else
      if candidate s then
        trainingSelectedStop candidate update q a n budget (update s (tape 0))
          (x + coinValue (tape 0) - q) (Fin.tail tape)
      else trainingSelectedStop candidate update q a n (budget+1)
        (update s (tape 0)) x (Fin.tail tape)

theorem trainingSelectedStop_moment {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (a : ℝ) (n budget : ℕ) (s : State) (x : ℝ) :
    markAverage q n (fun tape =>
      (trainingSelectedStop candidate update q a n budget s x tape)^2) ≤
      x^2 + budget*q*(1-q) := by
  have hv (b : ℕ) : 0 ≤ (b : ℝ)*q*(1-q) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg b) hq) (sub_nonneg.mpr hq1)
  induction n generalizing budget s x with
  | zero =>
      simp only [markAverage_zero, trainingSelectedStop]
      linarith [hv budget]
  | succ n ih =>
    cases budget with
    | zero => simp [trainingSelectedStop, markAverage_const]
    | succ budget =>
      by_cases hstop : a^2 ≤ x^2
      · simp only [trainingSelectedStop, hstop, ite_true, markAverage_const]
        linarith [hv (budget+1)]
      · simp only [trainingSelectedStop, hstop, ite_false]
        rw [markAverage_succ]
        by_cases hcan : candidate s = true
        · simp only [hcan, ite_true, Fin.cons_zero, Fin.tail_cons, coinValue,
            Bool.false_eq_true, ite_false, add_zero]
          have ht := mul_le_mul_of_nonneg_left (ih budget (update s true) (x+1-q)) hq
          have hf := mul_le_mul_of_nonneg_left (ih budget (update s false) (x-q))
            (sub_nonneg.mpr hq1)
          push_cast
          nlinarith
        · simp only [hcan, Bool.false_eq_true, ite_false, Fin.cons_zero, Fin.tail_cons]
          have ht := mul_le_mul_of_nonneg_left (ih (budget+1) (update s true) x) hq
          have hf := mul_le_mul_of_nonneg_left (ih (budget+1) (update s false) x)
            (sub_nonneg.mpr hq1)
          nlinarith

theorem trainingSelectedStop_crossing {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q a : ℝ) (n budget : ℕ) (s : State)
    (x : ℝ) (tape : Fin n → Bool)
    (h : ∃ y ∈ trainingSelectedPrefixes candidate update q n budget s x tape,
      a^2 ≤ y^2) :
    a^2 ≤ (trainingSelectedStop candidate update q a n budget s x tape)^2 := by
  induction n generalizing budget s x with
  | zero => simpa [trainingSelectedPrefixes, trainingSelectedStop] using h
  | succ n ih =>
    cases budget with
    | zero => simpa [trainingSelectedPrefixes, trainingSelectedStop] using h
    | succ budget =>
      by_cases hstop : a^2 ≤ x^2
      · simp [trainingSelectedStop, hstop]
      · simp only [trainingSelectedStop, hstop, ite_false]
        have ht : ∃ y ∈ (if candidate s then
            trainingSelectedPrefixes candidate update q n budget (update s (tape 0))
              (x + coinValue (tape 0) - q) (Fin.tail tape)
          else trainingSelectedPrefixes candidate update q n (budget+1)
              (update s (tape 0)) x (Fin.tail tape)), a^2 ≤ y^2 := by
          rcases h with ⟨y, hy, ha⟩
          rcases List.mem_cons.mp hy with heq | htail
          · subst y
            exact (hstop ha).elim
          · exact ⟨y, htail, ha⟩
        split_ifs with hcan
        · rw [if_pos hcan] at ht
          exact ih budget _ _ _ ht
        · rw [if_neg hcan] at ht
          exact ih (budget+1) _ _ _ ht

/-- Uniform over the ground-set size n, and over every adaptive predictable
selection rule: failure probability for all prefixes of at most budget selected
coins is at most budget*q*(1-q)/a². In particular budget=O(k), a=k^(2/3)
gives a vanishing error without any factor depending on n. -/
theorem trainingSelected_maximal {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n budget : ℕ) (s : State) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun tape => ∃ y ∈
      trainingSelectedPrefixes candidate update q n budget s 0 tape, a^2 ≤ y^2) ≤
      budget*q*(1-q)/a^2 := by
  classical
  let E := fun tape => ∃ y ∈
    trainingSelectedPrefixes candidate update q n budget s 0 tape, a^2 ≤ y^2
  have hsum : markProbability q n E * a^2 ≤
      markAverage q n (fun tape =>
        (trainingSelectedStop candidate update q a n budget s 0 tape)^2) := by
    unfold markProbability markAverage
    rw [sum_mul]
    apply sum_le_sum
    intro tape _
    by_cases he : E tape
    · simp only [he, ite_true]
      exact mul_le_mul_of_nonneg_left
        (trainingSelectedStop_crossing candidate update q a n budget s 0 tape he)
        (markWeight_nonnegative q hq hq1 n tape)
    · simp only [he, ite_false, zero_mul]
      exact mul_nonneg (markWeight_nonnegative q hq hq1 n tape) (sq_nonneg _)
  have hm := trainingSelectedStop_moment candidate update q hq hq1 a n budget s 0
  simp only [zero_pow (by omega : 2 ≠ 0), zero_add] at hm
  exact (le_div_iff₀ (sq_pos_of_pos ha)).mpr (hsum.trans hm)

/-- Combining deferred decisions and predictable subsequence selection.
The law on the left is the original independently assigned label coins,
not fresh coins introduced as an unproved premise. -/
theorem trainingAdaptiveSelected_maximal {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n budget : ℕ) (tree : TrainingOrder n) (s : State) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun coins => ∃ y ∈
      trainingSelectedPrefixes candidate update q n budget s 0 (tree.reveal coins),
        a^2 ≤ y^2) ≤ budget*q*(1-q)/a^2 := by
  rw [tree.probability_reveal q (fun tape => ∃ y ∈
    trainingSelectedPrefixes candidate update q n budget s 0 tape, a^2 ≤ y^2)]
  exact trainingSelected_maximal candidate update q hq hq1 n budget s a ha

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

/-- A harmless k+1 totalization of the k^(2/3) scan deviation scale. -/
noncomputable def trainingDeviation (k : ℕ) : ℝ := ((k : ℝ)+1)^(2/3 : ℝ)

/-- Explicit uniform scan concentration error for at most C(k+1) selected
coins. It does not depend on n, the objective, or the adaptive scan choices. -/
noncomputable def trainingFailure (C q : ℝ) (k : ℕ) : ℝ :=
  C*q*(1-q)*((k : ℝ)+1)^(-(1/3 : ℝ))

theorem trainingDeviation_pos (k : ℕ) : 0 < trainingDeviation k := by
  unfold trainingDeviation
  positivity

theorem trainingFailure_tendsto (C q : ℝ) :
    Tendsto (trainingFailure C q) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp ht
  change Tendsto (fun k : ℕ => C*q*(1-q)*((k : ℝ)+1)^(-(1/3 : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero] using hp.const_mul (C*q*(1-q))

theorem trainingDeviation_relative_tendsto :
    Tendsto (fun k => trainingDeviation k / ((k : ℝ)+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp ht
  convert hp using 1
  funext k
  unfold trainingDeviation
  rw [← Real.rpow_sub_one (by positivity : ((k : ℝ)+1) ≠ 0)]
  norm_num

theorem trainingFailure_formula (C q : ℝ) (k : ℕ) :
    C*((k : ℝ)+1)*q*(1-q)/(trainingDeviation k)^2 = trainingFailure C q k := by
  have hx : 0 < (k : ℝ)+1 := by positivity
  have hp : (trainingDeviation k)^2 = ((k : ℝ)+1)^(4/3 : ℝ) := by
    unfold trainingDeviation
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  have he : ((k : ℝ)+1) / ((k : ℝ)+1)^(4/3 : ℝ) =
      ((k : ℝ)+1)^(-(1/3 : ℝ)) := by
    calc
      _ = ((k : ℝ)+1)^(1 : ℝ) / ((k : ℝ)+1)^(4/3 : ℝ) := by rw [Real.rpow_one]
      _ = ((k : ℝ)+1)^((1 : ℝ)-4/3) := (Real.rpow_sub hx _ _).symm
      _ = _ := by norm_num
  rw [hp]
  unfold trainingFailure
  calc
    _ = C*q*(1-q)*(((k : ℝ)+1) / ((k : ℝ)+1)^(4/3 : ℝ)) := by ring
    _ = _ := by rw [he]

/-- Explicit vanishing maximal-deviation estimate for any adaptive
predictably selected subsequence of the original label coins. This is uniform
in n. Matching the concrete training scan to the selectors remains separate. -/
theorem trainingAdaptiveSelected_uniform {State : Type*} (candidate : State → Bool)
    (update : State → Bool → State) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n budget k : ℕ) (tree : TrainingOrder n) (s : State) (C : ℝ)
    (hbudget : (budget : ℝ) ≤ C*((k : ℝ)+1)) :
    markProbability q n (fun coins => ∃ y ∈
      trainingSelectedPrefixes candidate update q n budget s 0 (tree.reveal coins),
        (trainingDeviation k)^2 ≤ y^2) ≤ trainingFailure C q k := by
  have h := trainingAdaptiveSelected_maximal candidate update q hq hq1 n budget tree s
    (trainingDeviation k) (trainingDeviation_pos k)
  refine h.trans ?_
  rw [← trainingFailure_formula]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hq)
    (sub_nonneg.mpr hq1)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingQueries -/
section
namespace SubmodularSecretary.BeyondMain

/-- A terminating adaptive query tree. The tag records the actual selected
label, while the index identifies its position among the remaining coins.
The next query and tag are fixed before the current answer is supplied. -/
inductive TrainingQuery (Tag Result : Type) : ℕ → Type
  | done {n : ℕ} (result : Result) : TrainingQuery Tag Result n
  | ask {n : ℕ} (index : Fin (n+1)) (tag : Tag)
      (branch : Bool → TrainingQuery Tag Result n) : TrainingQuery Tag Result (n+1)

namespace TrainingOrder

def standard : (n : ℕ) → TrainingOrder n
  | 0 => .nil
  | n+1 => .cons 0 (fun _ => standard n)

end TrainingOrder

namespace TrainingQuery

def order {Tag Result : Type} : {n : ℕ} → TrainingQuery Tag Result n → TrainingOrder n
  | n, .done _ => TrainingOrder.standard n
  | _+1, .ask i _ branch => .cons i (fun b => order (branch b))

def read {Tag Result : Type} : {n : ℕ} → TrainingQuery Tag Result n → (Fin n → Bool) → Result
  | _, .done r, _ => r
  | _+1, .ask i _ branch, coins =>
      read (branch (coins i)) (fun j => coins (i.succAbove j))

def replay {Tag Result : Type} : {n : ℕ} → TrainingQuery Tag Result n → (Fin n → Bool) → Result
  | _, .done r, _ => r
  | _+1, .ask _ _ branch, tape => replay (branch (tape 0)) (Fin.tail tape)

theorem read_eq_replay {Tag Result : Type} {n : ℕ} (tree : TrainingQuery Tag Result n)
    (coins : Fin n → Bool) : tree.read coins = tree.replay (tree.order.reveal coins) := by
  induction tree with
  | done => rfl
  | ask i tag branch ih =>
      simp only [read, order, TrainingOrder.reveal, replay, Fin.cons_zero, Fin.tail_cons]
      exact ih _ _

/-- Deferred decisions for arbitrary early-stopping adaptive labeled queries.
Both sides are actual finite product-law expectations. -/
theorem average_read {Tag Result : Type} {n : ℕ} (tree : TrainingQuery Tag Result n)
    (q : ℝ) (F : Result → ℝ) :
    markAverage q n (fun coins => F (tree.read coins)) =
      markAverage q n (fun tape => F (tree.replay tape)) := by
  simp only [tree.read_eq_replay]
  exact tree.order.average_reveal q (fun tape => F (tree.replay tape))

abbrev State (Tag Result : Type) := Σ n, TrainingQuery Tag Result n

def selected {Tag Result : Type} (select : Tag → Bool) : State Tag Result → Bool
  | ⟨_, .done _⟩ => false
  | ⟨_, .ask _ tag _⟩ => select tag

def advance {Tag Result : Type} : State Tag Result → Bool → State Tag Result
  | ⟨n, .done r⟩, _ => ⟨n,.done r⟩
  | ⟨n+1, .ask _ _ branch⟩, b => ⟨n,branch b⟩

/-- Concentration of any fixed class of queried labels, under the original
label-coin law. Early termination simply ends the predictable selection.
The error is independent of the universe size n. -/
theorem selected_maximal {Tag Result : Type} {n : ℕ} (tree : TrainingQuery Tag Result n)
    (select : Tag → Bool) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (budget : ℕ) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun coins => ∃ y ∈
      trainingSelectedPrefixes (selected select) advance q n budget ⟨n,tree⟩ 0
        (tree.order.reveal coins), a^2 ≤ y^2) ≤ budget*q*(1-q)/a^2 :=
  trainingAdaptiveSelected_maximal (selected select) advance q hq hq1 n budget
    tree.order ⟨n,tree⟩ a ha

end TrainingQuery
end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingScanCoins -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def trainingIndex {n m : ℕ} (labels : Fin (m+1) → Fin n)
    (e : Fin n) : Fin (m+1) := by
  classical
  exact if h : ∃ i, labels i = e then Classical.choose h else 0

theorem trainingIndex_spec {n m : ℕ} (labels : Fin (m+1) → Fin n)
    (e : Fin n) (he : e ∈ univ.image labels) : labels (trainingIndex labels e) = e := by
  classical
  have hx : ∃ i, labels i = e := by
    obtain ⟨i,_,hi⟩ := mem_image.mp he
    exact ⟨i,hi⟩
  simp only [trainingIndex, dif_pos hx]
  exact Classical.choose_spec hx

theorem trainingRange_remove {n m : ℕ} (labels : Fin (m+1) → Fin n)
    (hinj : Function.Injective labels) (i : Fin (m+1)) :
    univ.image (fun j => labels (i.succAbove j)) = (univ.image labels).erase (labels i) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j (hinj h),
      mem_image.mpr ⟨i.succAbove j, mem_univ _, rfl⟩⟩
  · intro he
    obtain ⟨hne,hm⟩ := mem_erase.mp he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    have hji : j ≠ i := by intro h; subst j; exact hne rfl
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hji
    exact mem_image.mpr ⟨t,mem_univ _,by rw [ht]⟩

/-- The actual full-universe greedy scan as a causal tagged query tree.
The branch receives only the membership coin of the just-chosen largest key.
All other membership coins remain inaccessible. -/
noncomputable def trainingScanQuery {n : ℕ} (f : Objective n) :
    (m : ℕ) → ℕ → (Fin m → Fin n) → Finset (Fin n) →
      TrainingQuery (Fin n) (Finset (Fin n)) m
  | 0, _, _, B => .done B
  | _+1, 0, _, B => .done B
  | m+1, heads+1, labels, B =>
      match bestTraining (univ.image labels) B (f B) (fun i => f (insert i B)) with
      | none => .done B
      | some e =>
          let i := trainingIndex labels e
          .ask i e (fun b => if b then
            trainingScanQuery f m heads (fun j => labels (i.succAbove j)) (insert e B)
          else trainingScanQuery f m (heads+1) (fun j => labels (i.succAbove j)) B)

/-- Exact identification of the tagged decision tree with the set-based
scan, including its early stopping and all adaptive label choices. -/
theorem trainingScanQuery_read {n : ℕ} (f : Objective n) (m heads : ℕ)
    (labels : Fin m → Fin n) (hinj : Function.Injective labels)
    (B : Finset (Fin n)) (coins : Fin n → Bool) :
    (trainingScanQuery f m heads labels B).read (fun j => coins (labels j)) =
      trainingScan f (trainingSample coins) m heads (univ.image labels) B := by
  classical
  induction m generalizing heads B with
  | zero => rfl
  | succ m ih =>
    cases heads with
    | zero => rfl
    | succ heads =>
      cases hh : bestTraining (univ.image labels) B (f B) (fun i => f (insert i B)) with
      | none => simp [trainingScanQuery, hh, TrainingQuery.read, trainingScan]
      | some e =>
        have he := (bestTraining_valid (univ.image labels) B (f B)
          (fun i => f (insert i B)) e hh).1
        have hidx := trainingIndex_spec labels e he
        let i := trainingIndex labels e
        have hsubinj : Function.Injective (fun j => labels (i.succAbove j)) :=
          hinj.comp Fin.succAbove_right_injective
        have hR := trainingRange_remove labels hinj i
        change univ.image (fun j => labels (i.succAbove j)) =
          (univ.image labels).erase (labels i) at hR
        have hie : labels i = e := hidx
        rw [hie] at hR
        cases hb : coins e with
        | false =>
          have h := ih (heads := heads+1) (labels := fun j => labels (i.succAbove j))
            (hinj := hsubinj) (B := B)
          rw [hR] at h
          simpa [trainingScanQuery, hh, TrainingQuery.read, trainingScan,
            trainingSample, hidx, hb, i] using h
        | true =>
          have h := ih (heads := heads) (labels := fun j => labels (i.succAbove j))
            (hinj := hsubinj) (B := insert e B)
          rw [hR] at h
          simpa [trainingScanQuery, hh, TrainingQuery.read, trainingScan,
            trainingSample, hidx, hb, i] using h

noncomputable def trainingTree {n : ℕ} (f : Objective n) (k : ℕ) :
    TrainingQuery (Fin n) (Finset (Fin n)) n := trainingScanQuery f n k id ∅

theorem trainingTree_read {n : ℕ} (f : Objective n) (k : ℕ) (coins : Fin n → Bool) :
    (trainingTree f k).read coins = trainingBase f k coins := by
  have h := trainingScanQuery_read f n k id Function.injective_id ∅ coins
  simpa [trainingTree, trainingBase_eq_scan] using h

/-- Exact deferred-decision coupling for the actual query-program training
base. The original independent membership coins and the fresh adaptive tape
give the same expectation for every function of the training result. -/
theorem trainingBase_fresh_law {n : ℕ} (f : Objective n) (k : ℕ) (q : ℝ)
    (F : Finset (Fin n) → ℝ) :
    markAverage q n (fun coins => F (trainingBase f k coins)) =
      markAverage q n (fun tape => F ((trainingTree f k).replay tape)) := by
  simpa only [trainingTree_read] using (trainingTree f k).average_read q F

/-- Simultaneous concentration for the outside-O coins of the actual
adaptive greedy scan, with any chosen head budget and selected-coin budget.
The probability is under the original independently assigned sample coins. -/
theorem trainingScan_outsider_maximal {n : ℕ} (f : Objective n) (heads : ℕ)
    (O : Finset (Fin n)) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (budget : ℕ) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun coins => ∃ y ∈
      trainingSelectedPrefixes (TrainingQuery.selected (fun i => decide (i ∉ O)))
        TrainingQuery.advance q n budget ⟨n,trainingTree f heads⟩ 0
          ((trainingTree f heads).order.reveal coins), a^2 ≤ y^2) ≤
      budget*q*(1-q)/a^2 := by
  classical
  exact (trainingTree f heads).selected_maximal (fun i => decide (i ∉ O))
    q hq hq1 budget a ha

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingTrace -/
section
namespace SubmodularSecretary.BeyondMain

namespace TrainingQuery

def traceRead {Tag Result : Type} :
    {n : ℕ} → TrainingQuery Tag Result n → (Fin n → Bool) → List (Tag × Bool)
  | _, .done _, _ => []
  | _+1, .ask i tag branch, coins =>
      (tag,coins i) :: traceRead (branch (coins i)) (fun j => coins (i.succAbove j))

def traceReplay {Tag Result : Type} :
    {n : ℕ} → TrainingQuery Tag Result n → (Fin n → Bool) → List (Tag × Bool)
  | _, .done _, _ => []
  | _+1, .ask _ tag branch, tape =>
      (tag,tape 0) :: traceReplay (branch (tape 0)) (Fin.tail tape)

theorem traceRead_eq_replay {Tag Result : Type} {n : ℕ}
    (tree : TrainingQuery Tag Result n) (coins : Fin n → Bool) :
    tree.traceRead coins = tree.traceReplay (tree.order.reveal coins) := by
  induction tree with
  | done => rfl
  | ask i tag branch ih =>
      simp only [traceRead, order, TrainingOrder.reveal, traceReplay,
        Fin.cons_zero, Fin.tail_cons, ih]

end TrainingQuery

/-- Centered sums along an explicitly recorded scan trace, stopping after
budget selected labels. This representation exposes the actual labels and coin
outcomes, rather than an abstract stochastic-process state. -/
def trainingTracePrefixes {Tag : Type} (select : Tag → Bool) (q : ℝ) :
    ℕ → ℝ → List (Tag × Bool) → List ℝ
  | 0, x, _ => [x]
  | _+1, x, [] => [x]
  | budget+1, x, (tag,b)::rest => x :: if select tag then
      trainingTracePrefixes select q budget (x+coinValue b-q) rest
    else trainingTracePrefixes select q (budget+1) x rest

namespace TrainingQuery

theorem selectedPrefixes_done {Tag Result : Type} (select : Tag → Bool)
    (q : ℝ) (n m budget : ℕ) (r : Result) (x y : ℝ) (tape : Fin m → Bool) :
    y ∈ trainingSelectedPrefixes (selected select) advance q m budget
      ⟨n,TrainingQuery.done r⟩ x tape ↔ y = x := by
  induction m generalizing budget with
  | zero => simp [trainingSelectedPrefixes]
  | succ m ih =>
    cases budget <;> simp [trainingSelectedPrefixes, selected, advance, ih]

theorem selectedPrefixes_mem_trace {Tag Result : Type} {n : ℕ}
    (tree : TrainingQuery Tag Result n) (select : Tag → Bool) (q : ℝ)
    (budget : ℕ) (x y : ℝ) (tape : Fin n → Bool) :
    y ∈ trainingSelectedPrefixes (selected select) advance q n budget ⟨n,tree⟩ x tape ↔
      y ∈ trainingTracePrefixes select q budget x (tree.traceReplay tape) := by
  induction tree generalizing budget x with
  | @done n r =>
      rw [selectedPrefixes_done]
      cases budget <;> simp [traceReplay, trainingTracePrefixes]
  | ask i tag branch ih =>
      cases budget with
      | zero => simp [trainingSelectedPrefixes, trainingTracePrefixes]
      | succ budget =>
        simp only [trainingSelectedPrefixes, selected, advance, traceReplay,
          trainingTracePrefixes]
        by_cases hb : select tag = true <;>
          simp only [hb, Bool.false_eq_true, ite_false, ite_true, List.mem_cons, ih]

/-- Uniform prefix concentration stated directly for the actual query trace
on the original independently assigned coins. -/
theorem trace_selected_maximal {Tag Result : Type} {n : ℕ}
    (tree : TrainingQuery Tag Result n) (select : Tag → Bool) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (budget : ℕ) (a : ℝ) (ha : 0 < a) :
    markProbability q n (fun coins => ∃ y ∈
      trainingTracePrefixes select q budget 0 (tree.traceRead coins), a^2 ≤ y^2) ≤
        budget*q*(1-q)/a^2 := by
  have h := tree.selected_maximal select q hq hq1 budget a ha
  convert h using 1
  congr 1
  funext coins
  apply propext
  simp only [tree.traceRead_eq_replay,
    tree.selectedPrefixes_mem_trace select q budget 0]

end TrainingQuery
end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingPath -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- A finite prefix of the full-universe scan, retaining its actual labels,
coin outcomes, maximum-key tests, and resulting auxiliary set. -/
inductive TrainingPath {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    Finset (Fin n) → Finset (Fin n) → List (Fin n × Bool) → Finset (Fin n) → Prop
  | nil (R B) : TrainingPath f S R B [] B
  | tail {R B e l D}
      (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
      (coin : e ∉ S) (next : TrainingPath f S (R.erase e) B l D) :
      TrainingPath f S R B ((e,false)::l) D
  | head {R B e l D}
      (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
      (coin : e ∈ S) (next : TrainingPath f S (R.erase e) (insert e B) l D) :
      TrainingPath f S R B ((e,true)::l) D

def trainingHeadCount {n : ℕ} : List (Fin n × Bool) → ℕ
  | [] => 0
  | (_,b)::l => (if b then 1 else 0) + trainingHeadCount l

theorem bestTraining_sample_pick {n : ℕ} (f : Objective n) (R S B : Finset (Fin n))
    (hcover : S \ B ⊆ R) (i : Fin n) (hiS : i ∈ S)
    (hi : bestTraining R B (f B) (fun i => f (insert i B)) = some i) :
    bestTraining S B (f B) (fun i => f (insert i B)) = some i := by
  have hiv := bestTraining_valid R B (f B) (fun i => f (insert i B)) i hi
  have h := bestTraining_restrict R (S \ B) B hcover (f B)
    (fun i => f (insert i B)) i hi (mem_sdiff.mpr ⟨hiS,hiv.2.1⟩)
  rw [bestTraining_set_congr (S \ B) S B (by intro j hj; simp [hj])] at h
  exact h

/-- Every prefix's heads are exactly the sample Greedy choices, not just a
set of the same size. Tails can be skipped without altering this identity. -/
theorem TrainingPath.final_eq_greedy {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {l : List (Fin n × Bool)} (path : TrainingPath f S R B l D)
    (hcover : S \ B ⊆ R) : D = trainingGreedy f S (trainingHeadCount l) B := by
  induction path with
  | nil => rfl
  | @tail R B e l D pick coin next ih =>
    have hc : S \ B ⊆ R.erase e := by
      intro i hi
      refine mem_erase.mpr ⟨?_,hcover hi⟩
      intro heq
      subst i
      exact coin (mem_sdiff.mp hi).1
    simpa [trainingHeadCount] using ih hc
  | @head R B e l D pick coin next ih =>
    have hs := bestTraining_sample_pick f R S B hcover e coin pick
    have hc : S \ insert e B ⊆ R.erase e := by
      intro i hi
      obtain ⟨hiS,hiB⟩ := mem_sdiff.mp hi
      refine mem_erase.mpr ⟨?_,hcover (mem_sdiff.mpr ⟨hiS,?_⟩)⟩
      · intro heq; subst i; exact hiB (mem_insert_self _ _)
      · intro hm; exact hiB (mem_insert_of_mem hm)
    simpa [trainingHeadCount, Nat.add_comm 1, trainingGreedy, hs] using ih hc

theorem trainingGreedy_extensive {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (k : ℕ) : B ⊆ trainingGreedy f S k B := by
  induction k generalizing B with
  | zero => exact Subset.refl _
  | succ k ih =>
    unfold trainingGreedy
    cases h : bestTraining S B (f B) (fun i => f (insert i B)) with
    | none => exact Subset.refl _
    | some i => exact (subset_insert i B).trans (ih (insert i B))

theorem trainingGreedy_stays {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (h : bestTraining S B (f B) (fun i => f (insert i B)) = none) (k : ℕ) :
    trainingGreedy f S k B = B := by
  cases k <;> simp [trainingGreedy, h]

theorem trainingGreedy_add {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (a b : ℕ) :
    trainingGreedy f S (a+b) B = trainingGreedy f S b (trainingGreedy f S a B) := by
  induction a generalizing B with
  | zero => simp [trainingGreedy]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [trainingGreedy]
    cases h : bestTraining S B (f B) (fun i => f (insert i B)) with
    | none => exact (trainingGreedy_stays f S B h b).symm
    | some i => exact ih (insert i B)

theorem trainingGreedy_mono_budget {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    {a b : ℕ} (hab : a ≤ b) : trainingGreedy f S a B ⊆ trainingGreedy f S b B := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [trainingGreedy_add]
  exact trainingGreedy_extensive f S _ c

/-- High-marginal scan prefixes can contain at most k heads if every
unselected sample marginal after k greedy choices is below tau. This is
exactly the second case of retention Step 4, without an asymptotic premise. -/
def trainingHigh {n : ℕ} (f : Objective n) (τ : ℝ) :
    Finset (Fin n) → List (Fin n × Bool) → Prop
  | _, [] => True
  | B, (e,b)::l => τ ≤ f (insert e B)-f B ∧
      trainingHigh f τ (if b then insert e B else B) l

theorem TrainingPath.high_heads_le {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {l : List (Fin n × Bool)} (path : TrainingPath f S R B l D)
    (hcover : S \ B ⊆ R) (τ : ℝ) (high : trainingHigh f τ B l)
    (k : ℕ)
    (hstop : ∀ i ∈ S, i ∉ trainingGreedy f S k B →
      f (insert i (trainingGreedy f S k B))-f (trainingGreedy f S k B) < τ) :
    trainingHeadCount l ≤ k := by
  induction path generalizing k with
  | nil => simp [trainingHeadCount]
  | @tail R B e l D pick coin next ih =>
    have hc : S \ B ⊆ R.erase e := by
      intro i hi
      refine mem_erase.mpr ⟨?_,hcover hi⟩
      intro heq; subst i; exact coin (mem_sdiff.mp hi).1
    simpa [trainingHeadCount] using ih hc high.2 k hstop
  | @head R B e l D pick coin next ih =>
    have hv := bestTraining_valid R B (f B) (fun i => f (insert i B)) e pick
    have hs := bestTraining_sample_pick f R S B hcover e coin pick
    cases k with
    | zero =>
      have hh := hstop e coin hv.2.1
      exact (not_le_of_gt hh high.1).elim
    | succ k =>
      have hc : S \ insert e B ⊆ R.erase e := by
        intro i hi
        obtain ⟨hiS,hiB⟩ := mem_sdiff.mp hi
        refine mem_erase.mpr ⟨?_,hcover (mem_sdiff.mpr ⟨hiS,?_⟩)⟩
        · intro heq; subst i; exact hiB (mem_insert_self _ _)
        · intro hm; exact hiB (mem_insert_of_mem hm)
      have ht : ∀ i ∈ S, i ∉ trainingGreedy f S k (insert e B) →
          f (insert i (trainingGreedy f S k (insert e B))) -
            f (trainingGreedy f S k (insert e B)) < τ := by
        simpa only [trainingGreedy, hs] using hstop
      have h := ih hc high.2 k ht
      simpa [trainingHeadCount, Nat.add_comm 1] using Nat.succ_le_succ h

/-- The high-marginal prefix is contained in the actual k-head training set. -/
theorem TrainingPath.high_subset_greedy {n : ℕ} {f : Objective n}
    {S R B D : Finset (Fin n)} {l : List (Fin n × Bool)}
    (path : TrainingPath f S R B l D) (hcover : S \ B ⊆ R) (τ : ℝ)
    (high : trainingHigh f τ B l) (k : ℕ)
    (hstop : ∀ i ∈ S, i ∉ trainingGreedy f S k B →
      f (insert i (trainingGreedy f S k B))-f (trainingGreedy f S k B) < τ) :
    D ⊆ trainingGreedy f S k B := by
  rw [path.final_eq_greedy hcover]
  exact trainingGreedy_mono_budget f S B (path.high_heads_le hcover τ high k hstop)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingRun -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- A complete scan with its actual stopping reason: head budget exhausted
or no positive remaining marginal. -/
inductive TrainingRun {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Fin n) → List (Fin n × Bool) → Finset (Fin n) → Prop
  | cap (R B) : TrainingRun f S 0 R B [] B
  | exhausted {heads R B}
      (pick : bestTraining R B (f B) (fun i => f (insert i B)) = none) :
      TrainingRun f S heads R B [] B
  | tail {heads R B e l D}
      (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
      (coin : e ∉ S) (next : TrainingRun f S (heads+1) (R.erase e) B l D) :
      TrainingRun f S (heads+1) R B ((e,false)::l) D
  | head {heads R B e l D}
      (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
      (coin : e ∈ S) (next : TrainingRun f S heads (R.erase e) (insert e B) l D) :
      TrainingRun f S (heads+1) R B ((e,true)::l) D

theorem TrainingRun.path {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {heads : ℕ} {l : List (Fin n × Bool)} (run : TrainingRun f S heads R B l D) :
    TrainingPath f S R B l D := by
  induction run with
  | cap => exact .nil _ _
  | exhausted => exact .nil _ _
  | tail pick coin next ih => exact .tail pick coin ih
  | head pick coin next ih => exact .head pick coin ih

theorem TrainingRun.headCount_le {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {heads : ℕ} {l : List (Fin n × Bool)} (run : TrainingRun f S heads R B l D) :
    trainingHeadCount l ≤ heads := by
  induction run with
  | cap => simp [trainingHeadCount]
  | exhausted => simp [trainingHeadCount]
  | tail pick coin next ih => simpa [trainingHeadCount] using ih
  | head pick coin next ih => simpa [trainingHeadCount, Nat.add_comm 1] using Nat.succ_le_succ ih

/-- The actual causal query tree satisfies the complete scan relation,
including both its output and its full trace of revealed membership coins. -/
theorem trainingScanQuery_run {n : ℕ} (f : Objective n) (m heads : ℕ)
    (labels : Fin m → Fin n) (hinj : Function.Injective labels)
    (B : Finset (Fin n)) (coins : Fin n → Bool) :
    TrainingRun f (trainingSample coins) heads (univ.image labels) B
      ((trainingScanQuery f m heads labels B).traceRead (fun j => coins (labels j)))
      ((trainingScanQuery f m heads labels B).read (fun j => coins (labels j))) := by
  classical
  induction m generalizing heads B with
  | zero =>
    apply TrainingRun.exhausted
    apply (bestTraining_eq_none_iff _ _ _ _).mpr
    intro i hi
    simp at hi
  | succ m ih =>
    cases heads with
    | zero => exact .cap _ _
    | succ heads =>
      cases hh : bestTraining (univ.image labels) B (f B) (fun i => f (insert i B)) with
      | none =>
        simpa [trainingScanQuery, hh, TrainingQuery.traceRead, TrainingQuery.read] using
          (TrainingRun.exhausted (f := f) (S := trainingSample coins) (heads := heads+1) hh)
      | some e =>
        have he := (bestTraining_valid (univ.image labels) B (f B)
          (fun i => f (insert i B)) e hh).1
        have hidx := trainingIndex_spec labels e he
        let i := trainingIndex labels e
        have hsubinj : Function.Injective (fun j => labels (i.succAbove j)) :=
          hinj.comp Fin.succAbove_right_injective
        have hR := trainingRange_remove labels hinj i
        have hie : labels i = e := hidx
        rw [hie] at hR
        cases hb : coins e with
        | false =>
          have h := ih (heads := heads+1) (labels := fun j => labels (i.succAbove j))
            (hinj := hsubinj) (B := B)
          rw [hR] at h
          have hc : e ∉ trainingSample coins := by simp [trainingSample, hb]
          have hr := TrainingRun.tail hh hc h
          simpa [trainingScanQuery, hh, TrainingQuery.traceRead, TrainingQuery.read,
            hidx, hb, i] using hr
        | true =>
          have h := ih (heads := heads) (labels := fun j => labels (i.succAbove j))
            (hinj := hsubinj) (B := insert e B)
          rw [hR] at h
          have hc : e ∈ trainingSample coins := by simp [trainingSample, hb]
          have hr := TrainingRun.head hh hc h
          simpa [trainingScanQuery, hh, TrainingQuery.traceRead, TrainingQuery.read,
            hidx, hb, i] using hr

theorem trainingTree_run {n : ℕ} (f : Objective n) (heads : ℕ) (coins : Fin n → Bool) :
    TrainingRun f (trainingSample coins) heads univ ∅
      ((trainingTree f heads).traceRead coins) (trainingBase f heads coins) := by
  have h := trainingScanQuery_run f n heads id Function.injective_id ∅ coins
  simpa [trainingTree, ← trainingTree_read] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingThreshold -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

def trainingRemaining {n : ℕ} : Finset (Fin n) → List (Fin n × Bool) → Finset (Fin n)
  | R, [] => R
  | R, (e,_)::l => trainingRemaining (R.erase e) l

theorem bestTraining_below_threshold {n : ℕ} (f : Objective n) (R B : Finset (Fin n))
    (e : Fin n) (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
    (τ : ℝ) (hτ : 0 < τ) (hsmall : f (insert e B)-f B < τ) :
    ∀ i ∈ R, f (insert i B)-f B < τ := by
  intro i hi
  by_cases hiB : i ∈ B
  · simpa [insert_eq_of_mem hiB] using hτ
  · by_cases hp : f B < f (insert i B)
    · have hm := bestTraining_maximal R B (f B) (fun i => f (insert i B)) e pick i
        ⟨hi,hiB,hp⟩
      have hle : f (insert i B) ≤ f (insert e B) :=
        le_of_not_gt (fun hlt => hm (Or.inl hlt))
      linarith
    · linarith [not_lt.mp hp]

/-- Stop a completed scan before its first marginal below tau. The result
is a genuine prefix of its revealed trace. Either all remaining marginals
are below tau, or every permitted head has already been used. -/
theorem TrainingRun.threshold_prefix {n : ℕ} {f : Objective n}
    {S R B D : Finset (Fin n)} {heads : ℕ} {l : List (Fin n × Bool)}
    (run : TrainingRun f S heads R B l D) (τ : ℝ) (hτ : 0 < τ) :
    ∃ pre H, pre.IsPrefix l ∧ TrainingPath f S R B pre H ∧ trainingHigh f τ B pre ∧
      ((∀ i ∈ trainingRemaining R pre, f (insert i H)-f H < τ) ∨
        trainingHeadCount pre = heads) := by
  induction run with
  | cap R B =>
    exact ⟨[],B,⟨[],rfl⟩,.nil R B,trivial,Or.inr rfl⟩
  | @exhausted heads R B pick =>
    refine ⟨[],B,⟨[],rfl⟩,.nil R B,trivial,Or.inl ?_⟩
    intro i hi
    by_cases hiB : i ∈ B
    · simpa [insert_eq_of_mem hiB] using hτ
    · have h := (bestTraining_eq_none_iff _ _ _ _).mp pick i hi hiB
      linarith
  | @tail heads R B e l D pick coin next ih =>
    by_cases hg : τ ≤ f (insert e B)-f B
    · obtain ⟨pre,H,hpref,hpath,hhigh,hend⟩ := ih
      refine ⟨(e,false)::pre,H,?_,.tail pick coin hpath,⟨hg,hhigh⟩,?_⟩
      · obtain ⟨suffix,hs⟩ := hpref
        exact ⟨suffix,by simpa using congrArg (List.cons (e,false)) hs⟩
      · rcases hend with hlow | hcount
        · exact Or.inl hlow
        · exact Or.inr (by simpa [trainingHeadCount] using hcount)
    · refine ⟨[],B,⟨(e,false)::l,rfl⟩,.nil R B,trivial,Or.inl ?_⟩
      exact bestTraining_below_threshold f R B e pick τ hτ (lt_of_not_ge hg)
  | @head heads R B e l D pick coin next ih =>
    by_cases hg : τ ≤ f (insert e B)-f B
    · obtain ⟨pre,H,hpref,hpath,hhigh,hend⟩ := ih
      refine ⟨(e,true)::pre,H,?_,.head pick coin hpath,⟨hg,hhigh⟩,?_⟩
      · obtain ⟨suffix,hs⟩ := hpref
        exact ⟨suffix,by simpa using congrArg (List.cons (e,true)) hs⟩
      · rcases hend with hlow | hcount
        · exact Or.inl hlow
        · exact Or.inr (by simp [trainingHeadCount, hcount, Nat.add_comm])
    · refine ⟨[],B,⟨(e,true)::l,rfl⟩,.nil R B,trivial,Or.inl ?_⟩
      exact bestTraining_below_threshold f R B e pick τ hτ (lt_of_not_ge hg)

/-- In the second case of retention Step 4, the threshold prefix contains
only heads from the actual k-head training base and leaves every unexamined
score below tau. The spare (k+1)-st head cannot cause early termination. -/
theorem TrainingRun.case_two_prefix {n : ℕ} {f : Objective n}
    {S R B D : Finset (Fin n)} {k : ℕ} {l : List (Fin n × Bool)}
    (run : TrainingRun f S (k+1) R B l D) (hcover : S \ B ⊆ R)
    (τ : ℝ) (hτ : 0 < τ)
    (hstop : ∀ i ∈ S, i ∉ trainingGreedy f S k B →
      f (insert i (trainingGreedy f S k B))-f (trainingGreedy f S k B) < τ) :
    ∃ pre H, pre.IsPrefix l ∧ TrainingPath f S R B pre H ∧ trainingHigh f τ B pre ∧
      H ⊆ trainingGreedy f S k B ∧
      ∀ i ∈ trainingRemaining R pre, f (insert i H)-f H < τ := by
  obtain ⟨pre,H,hpref,hpath,hhigh,hend⟩ := run.threshold_prefix τ hτ
  have hc := hpath.high_heads_le hcover τ hhigh k hstop
  have hs := hpath.high_subset_greedy hcover τ hhigh k hstop
  refine ⟨pre,H,hpref,hpath,hhigh,hs,?_⟩
  rcases hend with hlow | hcount
  · exact hlow
  · omega

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingGain -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

def trainingOutsideHeads {n : ℕ} (O : Finset (Fin n))
    (l : List (Fin n × Bool)) : ℕ :=
  (l.filter (fun p => p.2 && decide (p.1 ∉ O))).length

def trainingOutsideTails {n : ℕ} (O : Finset (Fin n))
    (l : List (Fin n × Bool)) : ℕ :=
  (l.filter (fun p => !p.2 && decide (p.1 ∉ O))).length

/-- Outsider heads of any actual high-marginal scan prefix cost at least
tau each. Removing the optimum heads can only increase those gains, so they
telescope against the outsider-only set. -/
theorem TrainingPath.outside_gain_bound {n : ℕ} {f : Objective n}
    {S R B D : Finset (Fin n)} {l : List (Fin n × Bool)}
    (path : TrainingPath f S R B l D) (hf : Submodular f)
    (O : Finset (Fin n)) (τ : ℝ) (high : trainingHigh f τ B l) :
    (trainingOutsideHeads O l : ℝ)*τ ≤ f (D \ O)-f (B \ O) := by
  induction path with
  | nil => simp [trainingOutsideHeads]
  | @tail R B e l D pick coin next ih =>
    simpa [trainingOutsideHeads] using ih high.2
  | @head R B e l D pick coin next ih =>
    have ht := ih high.2
    by_cases he : e ∈ O
    · rw [insert_sdiff_of_mem B he] at ht
      simpa [trainingOutsideHeads, he] using ht
    · have heB := (bestTraining_valid R B (f B) (fun i => f (insert i B)) e pick).2.1
      have hg := diminishing_returns hf (sdiff_subset : B \ O ⊆ B) heB
      rw [insert_sdiff_of_notMem B he] at ht
      have hpos := high.1
      simp only [trainingOutsideHeads, Bool.true_and, he, not_false_eq_true,
        decide_true, List.filter_cons_of_pos, List.length_cons, Nat.cast_add, Nat.cast_one]
      change (((trainingOutsideHeads O l : ℝ)+1)*τ) ≤ _
      linarith

/-- The paper's exact excess bounds all high-prefix outsider heads, once
the prefix has at most k heads. This does not hide a scan or marginal premise. -/
theorem TrainingPath.outside_gain_excess {n k : ℕ} {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f) {O : Finset (Fin n)}
    (hO : IsOptimum k f O) (hW : 0 < optimum k f)
    {S R D : Finset (Fin n)} {l : List (Fin n × Bool)}
    (path : TrainingPath f S R ∅ l D) (hD : D.card ≤ k)
    (τ : ℝ) (high : trainingHigh f τ ∅ l) :
    (trainingOutsideHeads O l : ℝ)*τ ≤ excess k f * optimum k f := by
  have h := path.outside_gain_bound hf O τ high
  have hd : Disjoint (D \ O) O := disjoint_left.mpr (by
    intro i hi hiO
    exact (mem_sdiff.mp hi).2 hiO)
  have hp := excess_pair_bound f hW (D \ O) O
    ((card_le_card sdiff_subset).trans hD) hO.1 hd
  rw [optimum_value_eq hO] at hp
  simp only [empty_sdiff] at h
  nlinarith [hn ∅]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingTraceCounts -/
section
namespace SubmodularSecretary.BeyondMain

def trainingTraceCount {Tag : Type} (select : Tag → Bool) : List (Tag × Bool) → ℕ
  | [] => 0
  | (tag,_)::l => (if select tag then 1 else 0) + trainingTraceCount select l

def trainingTraceBalance {Tag : Type} (select : Tag → Bool) (q : ℝ) :
    List (Tag × Bool) → ℝ
  | [] => 0
  | (tag,b)::l => (if select tag then coinValue b-q else 0) + trainingTraceBalance select q l

theorem trainingTraceBalance_zero_count {Tag : Type} (select : Tag → Bool)
    (q : ℝ) (l : List (Tag × Bool)) (h : trainingTraceCount select l = 0) :
    trainingTraceBalance select q l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hs : select p.1 = true
    · simp [trainingTraceCount, hs] at h
    · simp only [trainingTraceCount, hs, Bool.false_eq_true, ite_false, zero_add] at h
      simp [trainingTraceBalance, hs, ih h]

theorem trainingTracePrefixes_self {Tag : Type} (select : Tag → Bool)
    (q x : ℝ) (budget : ℕ) (l : List (Tag × Bool)) :
    x ∈ trainingTracePrefixes select q budget x l := by
  cases budget <;> cases l <;> simp [trainingTracePrefixes]

/-- Every prefix with at most budget selected coins appears in the maximal
deviation event. It may be chosen after seeing the entire sample. -/
theorem trainingTraceBalance_prefix_mem {Tag : Type} (select : Tag → Bool)
    (q : ℝ) (pre suffix : List (Tag × Bool)) (budget : ℕ) (x : ℝ)
    (hcount : trainingTraceCount select pre ≤ budget) :
    x + trainingTraceBalance select q pre ∈
      trainingTracePrefixes select q budget x (pre++suffix) := by
  induction pre generalizing budget x with
  | nil => simpa [trainingTraceBalance] using trainingTracePrefixes_self select q x budget suffix
  | cons p pre ih =>
    cases budget with
    | zero =>
      have hz := trainingTraceBalance_zero_count select q (p::pre) (Nat.eq_zero_of_le_zero hcount)
      simp [trainingTracePrefixes, hz]
    | succ budget =>
      by_cases hs : select p.1 = true
      · have hc : trainingTraceCount select pre ≤ budget := by
          simpa [trainingTraceCount, hs, Nat.add_comm 1] using hcount
        have hm := ih budget (x+coinValue p.2-q) hc
        simp only [List.cons_append, trainingTracePrefixes, hs, ite_true, List.mem_cons,
          trainingTraceBalance]
        right
        convert hm using 1 <;> ring
      · have hc : trainingTraceCount select pre ≤ budget+1 := by
          simpa [trainingTraceCount, hs] using hcount
        have hm := ih (budget+1) x hc
        simpa [trainingTracePrefixes, trainingTraceBalance, hs] using Or.inr hm

theorem trainingTraceCount_outside {n : ℕ} (O : Finset (Fin n))
    (l : List (Fin n × Bool)) :
    trainingTraceCount (fun i => decide (i ∉ O)) l =
      trainingOutsideHeads O l + trainingOutsideTails O l := by
  induction l with
  | nil => simp [trainingTraceCount, trainingOutsideHeads, trainingOutsideTails]
  | cons p l ih =>
    rcases p with ⟨e,b⟩
    by_cases he : e ∈ O <;> cases b <;>
      simp [trainingTraceCount, trainingOutsideHeads, trainingOutsideTails, he] at * <;> omega

theorem trainingTraceBalance_outside {n : ℕ} (O : Finset (Fin n)) (q : ℝ)
    (l : List (Fin n × Bool)) :
    trainingTraceBalance (fun i => decide (i ∉ O)) q l =
      (trainingOutsideHeads O l : ℝ) -
        q * (trainingOutsideHeads O l + trainingOutsideTails O l : ℕ) := by
  induction l with
  | nil => simp [trainingTraceBalance, trainingOutsideHeads, trainingOutsideTails]
  | cons p l ih =>
    rcases p with ⟨e,b⟩
    by_cases he : e ∈ O <;> cases b <;>
      simp [trainingTraceBalance, trainingOutsideHeads, trainingOutsideTails, he, coinValue] at * <;>
      push_cast at * <;> linarith

/-- The exact heads/tails inequality on any adaptively selected good prefix.
The prefix is not required to be fixed before the sample is drawn. -/
theorem trainingTrace_good_prefix_counts {n : ℕ} (O : Finset (Fin n))
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (pre suffix : List (Fin n × Bool))
    (budget : ℕ) (hcount : trainingOutsideHeads O pre + trainingOutsideTails O pre ≤ budget)
    (good : ∀ y ∈ trainingTracePrefixes (fun i => decide (i ∉ O)) q budget 0 (pre++suffix),
      y^2 < a^2) :
    q * (trainingOutsideTails O pre : ℝ) ≤
      (1-q) * trainingOutsideHeads O pre + a := by
  have hc : trainingTraceCount (fun i => decide (i ∉ O)) pre ≤ budget := by
    simpa only [trainingTraceCount_outside] using hcount
  have hm := trainingTraceBalance_prefix_mem (fun i => decide (i ∉ O)) q pre suffix budget 0 hc
  rw [zero_add, trainingTraceBalance_outside] at hm
  have hg := good _ hm
  push_cast at hg
  have hl := (abs_lt_of_sq_lt_sq' hg ha.le).1
  linarith

def trainingTraceTake {Tag : Type} (select : Tag → Bool) : ℕ → List (Tag × Bool) → List (Tag × Bool)
  | 0, _ => []
  | _+1, [] => []
  | budget+1, p::l => p :: if select p.1 then trainingTraceTake select budget l
      else trainingTraceTake select (budget+1) l

theorem trainingTraceTake_prefix {Tag : Type} (select : Tag → Bool)
    (budget : ℕ) (l : List (Tag × Bool)) : (trainingTraceTake select budget l).IsPrefix l := by
  induction l generalizing budget with
  | nil => cases budget <;> exact ⟨[],rfl⟩
  | cons p l ih =>
    cases budget with
    | zero => exact ⟨p::l,rfl⟩
    | succ budget =>
      by_cases hs : select p.1 = true
      · obtain ⟨suffix,h⟩ := ih budget
        exact ⟨suffix,by simpa [trainingTraceTake,hs] using congrArg (List.cons p) h⟩
      · obtain ⟨suffix,h⟩ := ih (budget+1)
        exact ⟨suffix,by simpa [trainingTraceTake,hs] using congrArg (List.cons p) h⟩

theorem trainingTraceTake_count {Tag : Type} (select : Tag → Bool)
    (budget : ℕ) (l : List (Tag × Bool)) :
    trainingTraceCount select (trainingTraceTake select budget l) =
      min budget (trainingTraceCount select l) := by
  induction l generalizing budget with
  | nil => cases budget <;> simp [trainingTraceTake,trainingTraceCount]
  | cons p l ih =>
    cases budget with
    | zero => simp [trainingTraceTake,trainingTraceCount]
    | succ budget =>
      by_cases hs : select p.1 = true <;>
        simp [trainingTraceTake,trainingTraceCount,hs,ih,Nat.add_comm 1,Nat.add_min_add_right]

theorem trainingTraceCount_append {Tag : Type} (select : Tag → Bool)
    (l r : List (Tag × Bool)) :
    trainingTraceCount select (l++r) = trainingTraceCount select l + trainingTraceCount select r := by
  induction l with
  | nil => simp [trainingTraceCount]
  | cons p l ih => simp [trainingTraceCount,ih,Nat.add_assoc]

theorem trainingHeadCount_append {n : ℕ} (l r : List (Fin n × Bool)) :
    trainingHeadCount (l++r) = trainingHeadCount l + trainingHeadCount r := by
  induction l with
  | nil => simp [trainingHeadCount]
  | cons p l ih => simp [trainingHeadCount,ih,Nat.add_assoc]

theorem trainingOutsideHeads_le {n : ℕ} (O : Finset (Fin n)) (l : List (Fin n × Bool)) :
    trainingOutsideHeads O l ≤ trainingHeadCount l := by
  induction l with
  | nil => simp [trainingOutsideHeads,trainingHeadCount]
  | cons p l ih =>
    rcases p with ⟨e,b⟩
    by_cases he : e ∈ O <;> cases b <;>
      simp [trainingOutsideHeads,trainingHeadCount,he] at * <;> omega

/-- The scan cannot exhaust its selected-coin budget on the good event:
doing so would force more heads than its deterministic head cap allows.
No independent padding coins are needed. -/
theorem trainingTrace_good_count_lt {n : ℕ} (O : Finset (Fin n)) (q a : ℝ)
    (ha : 0 < a) (heads budget : ℕ) (hgap : (heads : ℝ)+a < q*budget)
    (l : List (Fin n × Bool)) (hheads : trainingHeadCount l ≤ heads)
    (good : ∀ y ∈ trainingTracePrefixes (fun i => decide (i ∉ O)) q budget 0 l, y^2 < a^2) :
    trainingTraceCount (fun i => decide (i ∉ O)) l < budget := by
  by_contra hnot
  have hb : budget ≤ trainingTraceCount (fun i => decide (i ∉ O)) l := Nat.le_of_not_gt hnot
  let pre := trainingTraceTake (fun i => decide (i ∉ O)) budget l
  have hc : trainingTraceCount (fun i => decide (i ∉ O)) pre = budget := by
    dsimp [pre]
    rw [trainingTraceTake_count, min_eq_left hb]
  obtain ⟨suffix,hsuffix⟩ := trainingTraceTake_prefix (fun i => decide (i ∉ O)) budget l
  have hm := trainingTraceBalance_prefix_mem (fun i => decide (i ∉ O)) q pre suffix budget 0 hc.le
  have heq : pre++suffix = l := hsuffix
  rw [heq,zero_add,trainingTraceBalance_outside] at hm
  have hg := good _ hm
  rw [trainingTraceCount_outside] at hc
  have hcnt : trainingHeadCount pre ≤ heads := by
    rw [← heq,trainingHeadCount_append] at hheads
    omega
  have ho := (trainingOutsideHeads_le O pre).trans hcnt
  rw [hc] at hg
  have hl := (abs_lt_of_sq_lt_sq' hg ha.le).1
  have hoR : (trainingOutsideHeads O pre : ℝ) ≤ heads := by exact_mod_cast ho
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingScanConcentration -/
section
namespace SubmodularSecretary.BeyondMain

/-- Uniform outsider-count control for every prefix of the actual scan.
The prefix may be chosen using the final trained set and its score threshold. -/
def TrainingScanGood {n : ℕ} (f : Objective n) (heads : ℕ) (O : Finset (Fin n))
    (q a : ℝ) (budget : ℕ) (coins : Fin n → Bool) : Prop :=
  let trace := (trainingTree f heads).traceRead coins
  trainingTraceCount (fun i => decide (i ∉ O)) trace < budget ∧
  ∀ pre, pre.IsPrefix trace → q*(trainingOutsideTails O pre : ℝ) ≤
    (1-q)*trainingOutsideHeads O pre+a

theorem trainingScanGood_of_maximal {n : ℕ} (f : Objective n) (heads : ℕ)
    (O : Finset (Fin n)) (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (budget : ℕ)
    (hgap : (heads : ℝ)+a < q*budget) (coins : Fin n → Bool)
    (good : ∀ y ∈ trainingTracePrefixes (fun i => decide (i ∉ O)) q budget 0
      ((trainingTree f heads).traceRead coins), y^2 < a^2) :
    TrainingScanGood f heads O q a budget coins := by
  have hheads := (trainingTree_run f heads coins).headCount_le
  have htotal := trainingTrace_good_count_lt O q a ha heads budget hgap
    ((trainingTree f heads).traceRead coins) hheads good
  refine ⟨htotal,?_⟩
  intro pre hpref
  obtain ⟨suffix,hsuffix⟩ := hpref
  have hc : trainingTraceCount (fun i => decide (i ∉ O)) pre ≤ budget := by
    rw [← hsuffix,trainingTraceCount_append] at htotal
    omega
  rw [trainingTraceCount_outside] at hc
  apply trainingTrace_good_prefix_counts O q a hq ha pre suffix budget hc
  simpa only [hsuffix] using good

/-- Exact finite failure probability for all adaptively chosen scan prefixes.
There is no unproved independence or execution assumption in this theorem. -/
theorem trainingScanGood_failure {n : ℕ} (f : Objective n) (heads : ℕ)
    (O : Finset (Fin n)) (q a : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (ha : 0 < a)
    (budget : ℕ) (hgap : (heads : ℝ)+a < q*budget) :
    markProbability q n (fun coins => ¬TrainingScanGood f heads O q a budget coins) ≤
      budget*q*(1-q)/a^2 := by
  apply le_trans (markProbability_mono q hq.le hq1 n
    (fun coins => ¬TrainingScanGood f heads O q a budget coins)
    (fun coins => ∃ y ∈ trainingTracePrefixes (fun i => decide (i ∉ O)) q budget 0
      ((trainingTree f heads).traceRead coins), a^2 ≤ y^2) ?_)
  · exact (trainingTree f heads).trace_selected_maximal (fun i => decide (i ∉ O))
      q hq.le hq1 budget a ha
  · intro coins hbad
    by_contra hnone
    apply hbad
    apply trainingScanGood_of_maximal f heads O q a hq ha budget hgap coins
    intro y hy
    exact lt_of_not_ge (fun h => hnone ⟨y,hy,h⟩)

/-- Explicit uniform vanishing error for the actual adaptive scan. The
deterministic budget hypotheses are independent of n and f. -/
theorem trainingScanGood_uniform {n : ℕ} (f : Objective n) (heads k : ℕ)
    (O : Finset (Fin n)) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (budget : ℕ) (C : ℝ) (hbudget : (budget : ℝ) ≤ C*((k : ℝ)+1))
    (hgap : (heads : ℝ)+trainingDeviation k < q*budget) :
    markProbability q n (fun coins =>
      ¬TrainingScanGood f heads O q (trainingDeviation k) budget coins) ≤ trainingFailure C q k := by
  have h := trainingScanGood_failure f heads O q (trainingDeviation k) hq hq1
    (trainingDeviation_pos k) budget hgap
  refine h.trans ?_
  rw [← trainingFailure_formula]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget hq.le)
      (sub_nonneg.mpr hq1)) (sq_nonneg _)

/-- An explicit linear selected-coin budget. Using an integer coefficient
avoids an additional ceiling error at each k. -/
noncomputable def trainingScanBudget (q : ℝ) (k : ℕ) : ℕ := ⌈3/q⌉₊*(k+1)

theorem trainingDeviation_le (k : ℕ) : trainingDeviation k ≤ (k : ℝ)+1 := by
  have h := Real.rpow_le_rpow_of_exponent_le
    (by have := Nat.cast_nonneg (α := ℝ) k; linarith : (1 : ℝ) ≤ (k : ℝ)+1)
    (by norm_num : (2/3 : ℝ) ≤ 1)
  simpa [trainingDeviation] using h

theorem trainingScanBudget_gap (q : ℝ) (hq : 0 < q) (k : ℕ) :
    ((k+1 : ℕ) : ℝ)+trainingDeviation k < q*trainingScanBudget q k := by
  have hceil : (3 : ℝ)/q ≤ ⌈3/q⌉₊ := Nat.le_ceil _
  have hqL : (3 : ℝ) ≤ q*⌈3/q⌉₊ := by
    simpa [mul_comm] using (div_le_iff₀ hq).mp hceil
  have hm := mul_le_mul_of_nonneg_right hqL
    (by positivity : 0 ≤ (k : ℝ)+1)
  have hd := trainingDeviation_le k
  unfold trainingScanBudget
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Complete uniform failure bound for the actual (k+1)-head scan, with
all auxiliary budget and gap conditions discharged. trainingFailure_tendsto
proves its right side tends to zero, independently of n and f. -/
theorem trainingScanGood_certified {n : ℕ} (f : Objective n) (k : ℕ)
    (O : Finset (Fin n)) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    markProbability q n (fun coins =>
      ¬TrainingScanGood f (k+1) O q (trainingDeviation k) (trainingScanBudget q k) coins) ≤
      trainingFailure (⌈3/q⌉₊ : ℝ) q k := by
  apply trainingScanGood_uniform f (k+1) k O q hq hq1 (trainingScanBudget q k)
    (⌈3/q⌉₊ : ℝ)
  · simp [trainingScanBudget]
  · exact trainingScanBudget_gap q hq k

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingSampleCounts -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

def TrainingCountGood {n : ℕ} (q a : ℝ) (O : Finset (Fin n)) (coins : Fin n → Bool) : Prop :=
  |((trainingSample coins ∩ O).card : ℝ)-q*O.card| ≤ a

theorem trainingSample_count {n : ℕ} (O : Finset (Fin n)) (coins : Fin n → Bool) :
    (trainingSample coins ∩ O).card = bernoulliCount coins O := by
  unfold bernoulliCount
  congr 1
  ext i
  simp [trainingSample, and_comm]

theorem trainingCountGood_bounds {n k : ℕ} (q a : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (O : Finset (Fin n)) (hO : O.card ≤ k) (coins : Fin n → Bool)
    (good : TrainingCountGood q a O coins) :
    ((trainingSample coins ∩ O).card : ℝ) ≤ q*k+a ∧
      ((O \ trainingSample coins).card : ℝ) ≤ (1-q)*k+a := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp good
  have hOreal : (O.card : ℝ) ≤ k := by exact_mod_cast hO
  have hu := mul_le_mul_of_nonneg_left hOreal hq
  have hl := mul_le_mul_of_nonneg_left hOreal (sub_nonneg.mpr hq1)
  have hc := card_sdiff_add_card_inter O (trainingSample coins)
  rw [inter_comm O (trainingSample coins)] at hc
  have hcr : ((O \ trainingSample coins).card : ℝ) +
      ((trainingSample coins ∩ O).card : ℝ) = O.card := by exact_mod_cast hc
  constructor <;> linarith

theorem trainingCountGood_failure {n : ℕ} (q a : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (O : Finset (Fin n)) :
    markProbability q n (fun coins => ¬TrainingCountGood q a O coins) ≤
      O.card*q*(1-q)/a^2 := by
  apply bernoulliCount_chebyshev q hq hq1 n O a ha
  intro coins hbad
  change ¬|((trainingSample coins ∩ O).card : ℝ)-q*O.card| ≤ a at hbad
  rw [trainingSample_count] at hbad
  have hlt := lt_of_not_ge hbad
  have hsq := (sq_le_sq₀ ha.le (abs_nonneg ((bernoulliCount coins O : ℝ)-q*O.card))).mpr hlt.le
  simpa only [sq_abs] using hsq

theorem trainingCountGood_uniform {n k : ℕ} (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (O : Finset (Fin n)) (hO : O.card ≤ k) :
    markProbability q n (fun coins => ¬TrainingCountGood q (trainingDeviation k) O coins) ≤
      trainingFailure 1 q k := by
  have h := trainingCountGood_failure q (trainingDeviation k) hq hq1 (trainingDeviation_pos k) O
  refine h.trans ?_
  rw [← trainingFailure_formula]
  have hc : (O.card : ℝ) ≤ (k : ℝ)+1 := by
    have hc' : (O.card : ℝ) ≤ k := by exact_mod_cast hO
    linarith
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hq) (sub_nonneg.mpr hq1)

theorem markProbability_not_and_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (E F : (Fin n → Bool) → Prop) :
    markProbability q n (fun coins => ¬(E coins ∧ F coins)) ≤
      markProbability q n (fun coins => ¬E coins) + markProbability q n (fun coins => ¬F coins) := by
  classical
  unfold markProbability
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro coins _
  have hw := markWeight_nonnegative q hq hq1 n coins
  by_cases he : E coins <;> by_cases hf : F coins <;> simp [he,hf] <;> linarith

/-- Joint probability certificate used in retention Step 4, for the actual
adaptive training scan and the actual optimum sample count. -/
theorem trainingJointGood_failure {n k : ℕ} (f : Objective n) (O : Finset (Fin n))
    (hO : O.card ≤ k) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    markProbability q n (fun coins => ¬(
      TrainingScanGood f (k+1) O q (trainingDeviation k) (trainingScanBudget q k) coins ∧
      TrainingCountGood q (trainingDeviation k) O coins)) ≤
        trainingFailure ((⌈3/q⌉₊ : ℝ)+1) q k := by
  have h := markProbability_not_and_le q hq.le hq1 n
    (TrainingScanGood f (k+1) O q (trainingDeviation k) (trainingScanBudget q k))
    (TrainingCountGood q (trainingDeviation k) O)
  have hs := trainingScanGood_certified f k O q hq hq1
  have hc := trainingCountGood_uniform q hq.le hq1 O hO
  have heq : trainingFailure (⌈3/q⌉₊ : ℝ) q k + trainingFailure 1 q k =
      trainingFailure ((⌈3/q⌉₊ : ℝ)+1) q k := by unfold trainingFailure; ring
  exact h.trans (heq ▸ add_le_add hs hc)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PoolCountConcentration -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

def PoolCountGood {n : ℕ} (P : Finset (Fin n)) (q a : ℝ) (times : Fin n → ℝ) : Prop :=
  |((P.filter (fun i => times i ≤ q)).card : ℝ)-q*P.card| ≤ a

theorem measurable_privateMarks (n : ℕ) (q : ℝ) :
    Measurable (privateMarks q : (Fin n → ℝ) → (Fin n → Bool)) :=
  Measurable.of_eval (fun i => (measurable_private_mark q).comp (measurable_pi_apply i))

theorem poolCountGood_integrable {n : ℕ} (P : Finset (Fin n)) (q a : ℝ) :
    Integrable (fun times => if ¬PoolCountGood P q a times then (1:ℝ) else 0)
      (uniformClocks n) := by
  convert finite_value_integrable (uniformClocks n) (privateMarks q) (measurable_privateMarks n q)
    (fun b => if ¬|((bernoulliCount b P : ℕ):ℝ)-q*P.card| ≤ a then 1 else 0) using 1
  funext times
  simp only [PoolCountGood, bernoulliCount, privateMarks, decide_eq_true_eq]
  split_ifs <;> simp_all

/-- Two-sided count concentration for a fixed pool under actual timestamps. -/
theorem uniform_pool_count_failure {n : ℕ} (P : Finset (Fin n)) (q a : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 < a) :
    (∫ times, if ¬PoolCountGood P q a times then (1:ℝ) else 0 ∂uniformClocks n) ≤
      P.card*q*(1-q)/a^2 := by
  have he := uniform_marks_average q hq0 hq1 n
    (fun b => if ¬|((bernoulliCount b P : ℕ):ℝ)-q*P.card| ≤ a then (1:ℝ) else 0)
  have h := bernoulliCount_chebyshev q hq0 hq1 n P a ha
    (fun b => ¬|((bernoulliCount b P : ℕ):ℝ)-q*P.card| ≤ a) (by
      intro b hb
      have hab : a ≤ |(bernoulliCount b P : ℝ)-q*P.card| := (lt_of_not_ge hb).le
      simpa only [sq_abs] using (sq_le_sq₀ ha.le (abs_nonneg _)).mpr hab)
  have hp : markAverage q n
      (fun b => if ¬|(bernoulliCount b P : ℝ)-q*P.card| ≤ a then (1:ℝ) else 0) =
      markProbability q n (fun b => ¬|(bernoulliCount b P : ℝ)-q*P.card| ≤ a) := by
    unfold markAverage markProbability
    apply sum_congr rfl
    intro b _
    dsimp only
    by_cases hb : |(bernoulliCount b P : ℝ)-q*P.card| ≤ a <;> simp [hb]
  have hid : (fun times : Fin n → ℝ => if ¬PoolCountGood P q a times then (1:ℝ) else 0) =
      (fun times => if ¬|(bernoulliCount (privateMarks q times) P : ℝ)-q*P.card| ≤ a then (1:ℝ) else 0) := by
    funext times
    simp only [PoolCountGood, bernoulliCount, privateMarks, decide_eq_true_eq]
    split_ifs <;> simp_all
  rw [hid]
  exact he.trans_le (hp.trans_le h)

theorem uniform_pool_count_failure_rate {n k : ℕ} (P : Finset (Fin n)) (q C : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hP : (P.card : ℝ) ≤ C*((k:ℝ)+1)) :
    (∫ times, if ¬PoolCountGood P q (trainingDeviation k) times then (1:ℝ) else 0
      ∂uniformClocks n) ≤ trainingFailure C q k := by
  apply (uniform_pool_count_failure P q _ hq0 hq1 (trainingDeviation_pos k)).trans
  rw [← trainingFailure_formula]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP hq0) (sub_nonneg.mpr hq1))
    (sq_nonneg _)

/-- Endpoint deviations control the middle window without a conditional
independence assumption or a separate concentration theorem for the window. -/
theorem pool_window_count_of_good {n : ℕ} (P : Finset (Fin n)) (a b d : ℝ)
    (hab : a ≤ b) (times : Fin n → ℝ)
    (ha : PoolCountGood P a d times) (hb : PoolCountGood P b d times) :
    ((P.filter (fun i => a < times i ∧ times i ≤ b)).card : ℝ) ≤ (b-a)*P.card+2*d := by
  obtain ⟨ha0,ha1⟩ := abs_le.mp ha
  obtain ⟨hb0,hb1⟩ := abs_le.mp hb
  have hsub : P.filter (fun i => times i ≤ a) ⊆ P.filter (fun i => times i ≤ b) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hab⟩
  have he : P.filter (fun i => a < times i ∧ times i ≤ b) =
      (P.filter (fun i => times i ≤ b)) \ (P.filter (fun i => times i ≤ a)) := by
    ext i
    simp only [mem_filter, mem_sdiff, not_and, not_le]
    aesop
  have hc := card_sdiff_add_card_eq_card hsub
  rw [← he] at hc
  have hcr : ((P.filter (fun i => a < times i ∧ times i ≤ b)).card : ℝ) +
      (P.filter (fun i => times i ≤ a)).card = (P.filter (fun i => times i ≤ b)).card := by
    exact_mod_cast hc
  nlinarith

/-- Uniform simultaneous endpoint estimate, sufficient for both early count
and middle-window count bounds used in the cap and excess arguments. -/
theorem uniform_pool_two_counts_failure {n k : ℕ} (P : Finset (Fin n)) (a b C : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hP : (P.card : ℝ) ≤ C*((k:ℝ)+1)) :
    (∫ times, if ¬(PoolCountGood P a (trainingDeviation k) times ∧
      PoolCountGood P b (trainingDeviation k) times) then (1:ℝ) else 0 ∂uniformClocks n) ≤
        trainingFailure C a k + trainingFailure C b k := by
  let F := fun times : Fin n → ℝ => if ¬PoolCountGood P a (trainingDeviation k) times then (1:ℝ) else 0
  let G := fun times : Fin n → ℝ => if ¬PoolCountGood P b (trainingDeviation k) times then (1:ℝ) else 0
  have hI : Integrable (fun times => if ¬(PoolCountGood P a (trainingDeviation k) times ∧
      PoolCountGood P b (trainingDeviation k) times) then (1:ℝ) else 0) (uniformClocks n) := by
    convert finite_value_integrable (uniformClocks n)
      (fun times => (privateMarks a times, privateMarks b times))
      ((measurable_privateMarks n a).prodMk (measurable_privateMarks n b))
      (fun pair => if ¬(|(bernoulliCount pair.1 P : ℝ)-a*P.card| ≤ trainingDeviation k ∧
        |(bernoulliCount pair.2 P : ℝ)-b*P.card| ≤ trainingDeviation k) then 1 else 0) using 1
    funext times
    simp only [PoolCountGood, bernoulliCount, privateMarks, decide_eq_true_eq]
    split_ifs <;> simp_all
  have hF : Integrable F (uniformClocks n) := poolCountGood_integrable P a _
  have hG : Integrable G (uniformClocks n) := poolCountGood_integrable P b _
  calc
    _ ≤ ∫ times, F times + G times ∂uniformClocks n := by
      apply integral_mono hI (hF.add hG)
      intro times
      dsimp [F,G]
      split_ifs <;> norm_num at * <;> tauto
    _ = (∫ times, F times ∂uniformClocks n) + ∫ times, G times ∂uniformClocks n :=
      integral_add hF hG
    _ ≤ _ := add_le_add (uniform_pool_count_failure_rate P a C ha0 ha1 hP)
      (uniform_pool_count_failure_rate P b C hb0 hb1 hP)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedOutsiderExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Expected value of the actual middle-window outsider set. Endpoint count
concentration supplies the sharp excess factor; a fixed-pool cardinality bound
controls the exceptional event without any dependence on n. -/
theorem pruned_outsider_window_expectation {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O)
    (d : ℝ) (hd : 0 ≤ d)
    (hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X+f Y ≤ (1+d)*f O)
    (Q D : Finset (Fin n)) (hcover : Q ∩ O ⊆ D)
    (m : ℕ) (hQm : Q.card ≤ m*k) (L : ℝ) (hQL : (Q.card : ℝ) ≤ L*k)
    (a c : ℝ) (ha0 : 0 ≤ a) (hac : a ≤ c) (hc1 : c ≤ 1) :
    (∫ times, f ((Q \ D) ∩ (sampleSet c times \ sampleSet a times)) ∂uniformClocks n) ≤
      (max 1 ((c-a)*L+2*trainingDeviation k/k)*d +
        ((m : ℝ)+1)*(trainingFailure m a k+trainingFailure m c k))*f O := by
  let U := fun times : Fin n → ℝ => (Q \ D) ∩ (sampleSet c times \ sampleSet a times)
  let Good := fun times : Fin n → ℝ => PoolCountGood Q a (trainingDeviation k) times ∧
    PoolCountGood Q c (trainingDeviation k) times
  let Bad := fun times : Fin n → ℝ => if ¬Good times then (1:ℝ) else 0
  let A := max 1 ((c-a)*L+2*trainingDeviation k/k)*(d*f O)
  let B := ((m : ℝ)+1)*f O
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hW : optimum k f = f O := (optimum_value_eq hO).symm
  have hUi : Integrable (fun times => f (U times)) (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _
      ((sampleSet_measurable n c).prodMk (sampleSet_measurable n a))
      (fun p => f ((Q \ D) ∩ (p.1 \ p.2)))
  have hBi : Integrable Bad (uniformClocks n) := by
    convert finite_value_integrable (uniformClocks n)
      (fun times => (privateMarks a times, privateMarks c times))
      ((measurable_privateMarks n a).prodMk (measurable_privateMarks n c))
      (fun p => if ¬(|(bernoulliCount p.1 Q : ℝ)-a*Q.card| ≤ trainingDeviation k ∧
        |(bernoulliCount p.2 Q : ℝ)-c*Q.card| ≤ trainingDeviation k) then (1:ℝ) else 0) using 1
    funext times
    simp only [Bad,Good,PoolCountGood,bernoulliCount,privateMarks,decide_eq_true_eq]
    split_ifs <;> simp_all
  have hA0 : 0 ≤ A := mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) (mul_nonneg hd (hn O))
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (hn O)
  have hUQ (times : Fin n → ℝ) : U times ⊆ Q := inter_subset_left.trans sdiff_subset
  have hUO (times : Fin n → ℝ) : Disjoint (U times) O := by
    apply disjoint_left.mpr
    intro i hi hiO
    have hh := mem_sdiff.mp (mem_inter.mp hi).1
    exact hh.2 (hcover (mem_inter.mpr ⟨hh.1,hiO⟩))
  have hglobal (times : Fin n → ℝ) : f (U times) ≤ B := by
    have h := value_le_multiple_optimum k f hf hn m (U times) ((card_le_card (hUQ times)).trans hQm)
    simpa only [hW] using h
  have hgood (times : Fin n → ℝ) (hg : Good times) : f (U times) ≤ A := by
    have hwindow := pool_window_count_of_good Q a c (trainingDeviation k) hac times hg.1 hg.2
    have hsub : U times ⊆ Q.filter (fun i => a < times i ∧ times i ≤ c) := by
      intro i hi
      obtain ⟨hiQD,hiwin⟩ := mem_inter.mp hi
      have hiQ := (mem_sdiff.mp hiQD).1
      obtain ⟨hic,hia⟩ := mem_sdiff.mp hiwin
      simp only [sampleSet,mem_filter,mem_univ,true_and] at hic hia
      exact mem_filter.mpr ⟨hiQ,not_le.mp hia,hic⟩
    have hcR : ((U times).card : ℝ) ≤ (Q.filter (fun i => a < times i ∧ times i ≤ c)).card := by
      exact_mod_cast card_le_card hsub
    have hratio : ((U times).card : ℝ)/k ≤ (c-a)*L+2*trainingDeviation k/k := by
      have hmul := mul_le_mul_of_nonneg_left hQL (sub_nonneg.mpr hac)
      apply (div_le_iff₀ hkR).mpr
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkR
      field_simp [hk0]
      nlinarith
    have hex := excess_disjoint_bound hf hn hk hO d hpairs (U times) (hUO times)
    exact hex.trans (mul_le_mul_of_nonneg_right (max_le_max_left 1 hratio) (mul_nonneg hd (hn O)))
  have hpoint (times : Fin n → ℝ) : f (U times) ≤ A+B*Bad times := by
    by_cases hg : Good times
    · simpa only [Bad,not_not.mpr hg,↓reduceIte,mul_zero,add_zero] using hgood times hg
    · have hh := hglobal times
      simp only [Bad,hg,not_false_eq_true,↓reduceIte,mul_one]
      linarith
  have havg := integral_mono hUi ((integrable_const A).add (hBi.const_mul B)) hpoint
  simp only [Pi.add_apply] at havg
  rw [integral_add (integrable_const A) (hBi.const_mul B),integral_const,integral_const_mul] at havg
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at havg
  have hpool : (Q.card : ℝ) ≤ (m : ℝ)*((k : ℝ)+1) := by
    have hqm : (Q.card : ℝ) ≤ (m : ℝ)*k := by exact_mod_cast hQm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hfail := uniform_pool_two_counts_failure (k := k) Q a c m ha0 (hac.trans hc1)
    (ha0.trans hac) hc1 hpool
  change (∫ times, Bad times ∂uniformClocks n) ≤ _ at hfail
  have herr := mul_le_mul_of_nonneg_left hfail hB0
  change (∫ times, f (U times) ∂uniformClocks n) ≤ _
  dsimp only [A,B] at havg herr
  nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedOutsiderRates -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

noncomputable def prunedOutsiderError (m : ℕ) (a c ε : ℝ) (k : ℕ) : ℝ :=
  (c-a)*ε + 2*(trainingDeviation k/k) +
    ((m : ℝ)+1)*(trainingFailure m a k+trainingFailure m c k)

theorem trainingDeviation_budget_tendsto :
    Tendsto (fun k : ℕ => trainingDeviation k/(k : ℝ)) atTop (𝓝 0) := by
  have h := trainingDeviation_relative_tendsto.mul
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : ℝ)+1/(k : ℝ)) atTop (𝓝 (1+0)))
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkp : (k : ℝ)+1 ≠ 0 := by positivity
  field_simp [hk0,hkp]
  <;> ring

theorem prunedOutsiderError_tendsto (m : ℕ) (a c : ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => prunedOutsiderError m a c (ε k) k) atTop (𝓝 0) := by
  have h := ((hε.const_mul (c-a)).add (trainingDeviation_budget_tendsto.const_mul 2)).add
    (((trainingFailure_tendsto m a).add (trainingFailure_tendsto m c)).const_mul ((m : ℝ)+1))
  change Tendsto (fun k => (c-a)*ε k+2*(trainingDeviation k/k)+
    ((m : ℝ)+1)*(trainingFailure m a k+trainingFailure m c k)) atTop (𝓝 0)
  simpa only [mul_zero,add_zero] using h

theorem prunedOutsiderError_nonnegative (m k : ℕ) (a c ε : ℝ)
    (ha0 : 0 ≤ a) (hac : a ≤ c) (hc1 : c ≤ 1) (hε : 0 ≤ ε) :
    0 ≤ prunedOutsiderError m a c ε k := by
  have ha1 : 0 ≤ 1-a := sub_nonneg.mpr (hac.trans hc1)
  have hc0 : 0 ≤ c := ha0.trans hac
  have hc1' : 0 ≤ 1-c := sub_nonneg.mpr hc1
  unfold prunedOutsiderError trainingFailure
  exact add_nonneg
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hac) hε)
      (mul_nonneg (by norm_num) (div_nonneg (trainingDeviation_pos k).le (Nat.cast_nonneg _))))
    (mul_nonneg (by positivity) (add_nonneg (by positivity) (by positivity)))

/-- The paper's asymptotic outsider coefficient with an explicit uniform
vanishing error, instantiated with the proved exact finite excess. -/
theorem pruned_outsider_window_excess {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hW : 0 < optimum k f)
    (Q D : Finset (Fin n)) (hcover : Q ∩ O ⊆ D)
    (m : ℕ) (hQm : Q.card ≤ m*k) (ρ ε : ℝ) (hε : 0 ≤ ε)
    (hQρ : (Q.card : ℝ) ≤ (ρ+ε)*k)
    (a c : ℝ) (ha0 : 0 ≤ a) (hac : a ≤ c) (hc1 : c ≤ 1) :
    (∫ times, f ((Q \ D) ∩ (sampleSet c times \ sampleSet a times)) ∂uniformClocks n) ≤
      (max 1 ((c-a)*ρ)*excess k f + prunedOutsiderError m a c ε k)*optimum k f := by
  have hval := optimum_value_eq hO
  have hd := excess_bounds f hn hW
  have hpairs : ∀ X Y : Finset (Fin n), X.card ≤ k → Y.card ≤ k →
      Disjoint X Y → f X+f Y ≤ (1+excess k f)*f O := by
    intro X Y hX hY hXY
    simpa only [hval] using excess_pair_bound f hW X Y hX hY hXY
  have h := pruned_outsider_window_expectation k hk f hf hn O hO (excess k f) hd.1 hpairs
    Q D hcover m hQm (ρ+ε) hQρ a c ha0 hac hc1
  rw [hval] at h
  let δ := (c-a)*ε+2*trainingDeviation k/k
  have hδ : 0 ≤ δ := add_nonneg (mul_nonneg (sub_nonneg.mpr hac) hε)
    (div_nonneg (mul_nonneg (by norm_num) (trainingDeviation_pos k).le) (Nat.cast_nonneg _))
  have hmax : max 1 ((c-a)*(ρ+ε)+2*trainingDeviation k/k) ≤ max 1 ((c-a)*ρ)+δ := by
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right hδ)
    · have hh := add_le_add_right (le_max_right 1 ((c-a)*ρ)) δ
      dsimp only [δ] at hh ⊢
      nlinarith
  have hm := mul_le_mul_of_nonneg_right hmax hd.1
  have hδd := mul_le_mul_of_nonneg_left hd.2 hδ
  have hcoef : max 1 ((c-a)*(ρ+ε)+2*trainingDeviation k/k)*excess k f +
      ((m : ℝ)+1)*(trainingFailure m a k+trainingFailure m c k) ≤
      max 1 ((c-a)*ρ)*excess k f+prunedOutsiderError m a c ε k := by
    have heq : 2*trainingDeviation k/k = 2*(trainingDeviation k/k) := by ring
    dsimp only [δ] at hm hδd
    unfold prunedOutsiderError
    rw [← heq]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hcoef hW.le)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedGoodPool -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable def prunedGoodPoolError (m : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  prunedLiveError k + prunedOutsiderError m Constants.t1 Constants.c ε k

theorem prunedGoodPoolError_tendsto (m : ℕ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => prunedGoodPoolError m (ε k) k) atTop (𝓝 0) := by
  simpa only [prunedGoodPoolError,add_zero] using
    prunedLiveError_tendsto.add (prunedOutsiderError_tendsto m Constants.t1 Constants.c ε hε)

theorem prunedGoodPoolError_nonnegative (m k : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ prunedGoodPoolError m ε k := by
  have ha0 : 0 ≤ Constants.t1 := by norm_num [Constants.t1]
  have hac : Constants.t1 ≤ Constants.c := by
    have h := Constants.c_bounds.1
    norm_num [Constants.t1] at *
    linarith
  have hc1 : Constants.c ≤ 1 := by linarith [Constants.c_bounds.2]
  exact add_nonneg (prunedLiveError_nonnegative k)
    (prunedOutsiderError_nonnegative m k _ _ _ ha0 hac hc1 hε)

/-- Full actual fixed-good-pool live guarantee. The comparator is retained
from an optimum, and the sole pool assumptions are its explicit deterministic
cardinality bounds. Every queue, arrival, dense, and excess term has now been
eliminated in favor of uniform errors depending only on the budget. -/
theorem pruned_good_pool_value {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hW : 0 < optimum k f)
    (S D : Finset (Fin n)) (hcard : D.card ≤ k)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hbase : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (hD : D ⊆ prunedFrozenPool k f s.memory ∩ S)
    (hcover : (prunedFrozenPool k f s.memory ∩ S) ∩ O ⊆ D)
    (hscale : s.memory.scale ≤ optimum k f)
    (m : ℕ) (hQm : (prunedFrozenPool k f s.memory ∩ S).card ≤ m*k)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hQρ : ((prunedFrozenPool k f s.memory ∩ S).card : ℝ) ≤ (Constants.rho+ε)*k)
    (hlam : prunedLambda k ≤ Real.log (3/2)) :
    Constants.g*f D - max 1 (Constants.rho*(Constants.c-Constants.t1))*excess k f*optimum k f -
      prunedGoodPoolError m ε k*optimum k f ≤
      ∫ times, f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n := by
  have hlive := pruned_live_value k hk f hf hn S D hcard s hs hbase hA hQ hT hD hscale hlam
  have ha0 : 0 ≤ Constants.t1 := by norm_num [Constants.t1]
  have hac : Constants.t1 ≤ Constants.c := by
    have h := Constants.c_bounds.1
    norm_num [Constants.t1] at *
    linarith
  have hc1 : Constants.c ≤ 1 := by linarith [Constants.c_bounds.2]
  have hU := pruned_outsider_window_excess k (by omega) f hf hn O hO hW
    (prunedFrozenPool k f s.memory ∩ S) D hcover m hQm Constants.rho ε hε hQρ
    Constants.t1 Constants.c ha0 hac hc1
  rw [mul_comm (Constants.c-Constants.t1) Constants.rho] at hU
  dsimp only at hlive
  unfold prunedGoodPoolError
  nlinarith only [hlive,hU]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingProcessed -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

def trainingProcessed {n : ℕ} (l : List (Fin n × Bool)) : Finset (Fin n) :=
  (l.map Prod.fst).toFinset

theorem trainingRemaining_eq {n : ℕ} (R : Finset (Fin n)) (l : List (Fin n × Bool)) :
    trainingRemaining R l = R \ trainingProcessed l := by
  induction l generalizing R with
  | nil => simp [trainingRemaining, trainingProcessed]
  | cons p l ih =>
    rw [trainingRemaining, ih]
    ext i
    simp only [trainingProcessed, List.map_cons, List.toFinset_cons, mem_sdiff,
      mem_erase, mem_insert]
    tauto

theorem TrainingPath.coin_correct {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {l : List (Fin n × Bool)} (path : TrainingPath f S R B l D) :
    ∀ p ∈ l, p.2 = decide (p.1 ∈ S) := by
  induction path with
  | nil => simp
  | tail pick coin next ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [coin]
    · exact ih p hp
  | head pick coin next ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [coin]
    · exact ih p hp

/-- Every final-score-above-threshold label must have been examined by a
threshold prefix whose auxiliary set is contained in the training base. -/
theorem training_threshold_processed {n : ℕ} {f : Objective n} (hf : Submodular f)
    (R D B J : Finset (Fin n)) (l : List (Fin n × Bool)) (hJR : J ⊆ R)
    (hDB : D ⊆ B) (τ : ℝ) (hτ : 0 < τ)
    (hscore : ∀ i ∈ J, τ ≤ f (insert i B)-f B)
    (hlow : ∀ i ∈ trainingRemaining R l, f (insert i D)-f D < τ) :
    J ⊆ trainingProcessed l := by
  intro i hi
  by_contra hnot
  have hrem : i ∈ trainingRemaining R l := by
    rw [trainingRemaining_eq]
    exact mem_sdiff.mpr ⟨hJR hi,hnot⟩
  have hiB : i ∉ B := by
    intro hm
    have hs := hscore i hi
    rw [insert_eq_of_mem hm, sub_self] at hs
    exact not_le_of_gt hτ hs
  have hd := diminishing_returns hf hDB hiB
  have hs := hscore i hi
  have hl := hlow i hrem
  linarith

/-- J consists of nonsampled labels. Once all its labels have been examined,
its outside-O part supplies at least that many outside-O tails in the trace. -/
theorem TrainingPath.outside_tails_cover {n : ℕ} {f : Objective n}
    {S R B D : Finset (Fin n)} {l : List (Fin n × Bool)}
    (path : TrainingPath f S R B l D) (J O : Finset (Fin n))
    (hJS : ∀ i ∈ J, i ∉ S) (hproc : J ⊆ trainingProcessed l) :
    (J \ O).card ≤ trainingOutsideTails O l := by
  classical
  let tails := l.filter (fun p => !p.2 && decide (p.1 ∉ O))
  have hsub : J \ O ⊆ (tails.map Prod.fst).toFinset := by
    intro i hi
    obtain ⟨hiJ,hiO⟩ := mem_sdiff.mp hi
    obtain ⟨p,hp,hpi⟩ := List.mem_map.mp (List.mem_toFinset.mp (hproc hiJ))
    have hc := path.coin_correct p hp
    have hb : p.2 = false := by simpa [hpi, hJS i hiJ] using hc
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨p,?_,hpi⟩
    apply List.mem_filter.mpr
    exact ⟨hp,by simp [hb,hpi,hiO]⟩
  exact (card_le_card hsub).trans (by
    simpa [tails,trainingOutsideTails] using List.toFinset_card_le (tails.map Prod.fst))

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.TrainingSaturation -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem TrainingPath.extensive {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {l : List (Fin n × Bool)} (path : TrainingPath f S R B l D) : B ⊆ D := by
  induction path with
  | nil => exact Subset.refl _
  | tail pick coin next ih => exact ih
  | head pick coin next ih => exact (subset_insert _ _).trans ih

theorem TrainingPath.outside_card {n : ℕ} {f : Objective n} {S R B D : Finset (Fin n)}
    {l : List (Fin n × Bool)} (path : TrainingPath f S R B l D) (O : Finset (Fin n)) :
    (D \ O).card = (B \ O).card + trainingOutsideHeads O l := by
  induction path with
  | nil => simp [trainingOutsideHeads]
  | tail pick coin next ih => simpa [trainingOutsideHeads] using ih
  | @head R B e l D pick coin next ih =>
    by_cases he : e ∈ O
    · simpa [trainingOutsideHeads, he, insert_sdiff_of_mem B he] using ih
    · have heB := (bestTraining_valid R B (f B) (fun i => f (insert i B)) e pick).2.1
      have heD : e ∉ B \ O := fun h => heB (mem_sdiff.mp h).1
      rw [insert_sdiff_of_notMem B he, card_insert_of_notMem heD] at ih
      simpa [trainingOutsideHeads, he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem bestTraining_above_remaining {n : ℕ} {f : Objective n} (hf : Submodular f)
    (R B D : Finset (Fin n)) (hBD : B ⊆ D) (e y : Fin n)
    (pick : bestTraining R B (f B) (fun i => f (insert i B)) = some e)
    (hyR : y ∈ R) (hyD : y ∉ D) (τ : ℝ) (hτ : 0 < τ)
    (hyscore : τ ≤ f (insert y D)-f D) : τ ≤ f (insert e B)-f B := by
  have hyB : y ∉ B := fun h => hyD (hBD h)
  have hdy := diminishing_returns hf hBD hyD
  have hpos : f B < f (insert y B) := by linarith
  have hmax := bestTraining_maximal R B (f B) (fun i => f (insert i B)) e pick y
    ⟨hyR,hyB,hpos⟩
  have hv : f (insert y B) ≤ f (insert e B) :=
    le_of_not_gt (fun h => hmax (Or.inl h))
  linarith

/-- A positive remaining sample marginal lower-bounds every query marginal
of the preceding greedy scan, by diminishing returns and maximum-key choice. -/
theorem TrainingPath.high_of_remaining {n : ℕ} {f : Objective n} (hf : Submodular f)
    {S R B D : Finset (Fin n)} {l : List (Fin n × Bool)}
    (path : TrainingPath f S R B l D) (hcover : S \ B ⊆ R)
    (y : Fin n) (hyS : y ∈ S) (hyD : y ∉ D) (τ : ℝ) (hτ : 0 < τ)
    (hyscore : τ ≤ f (insert y D)-f D) : trainingHigh f τ B l := by
  induction path with
  | nil => trivial
  | @tail R B e l D pick coin next ih =>
    have hBD := next.extensive
    have hyB : y ∉ B := fun h => hyD (hBD h)
    have hg := bestTraining_above_remaining hf R B D hBD e y pick
      (hcover (mem_sdiff.mpr ⟨hyS,hyB⟩)) hyD τ hτ hyscore
    have hc : S \ B ⊆ R.erase e := by
      intro i hi
      refine mem_erase.mpr ⟨?_,hcover hi⟩
      intro heq; subst i; exact coin (mem_sdiff.mp hi).1
    exact ⟨hg,ih hc hyD hyscore⟩
  | @head R B e l D pick coin next ih =>
    have hBD := (subset_insert e B).trans next.extensive
    have hyB : y ∉ B := fun h => hyD (hBD h)
    have hg := bestTraining_above_remaining hf R B D hBD e y pick
      (hcover (mem_sdiff.mpr ⟨hyS,hyB⟩)) hyD τ hτ hyscore
    have hc : S \ insert e B ⊆ R.erase e := by
      intro i hi
      obtain ⟨hiS,hiB⟩ := mem_sdiff.mp hi
      refine mem_erase.mpr ⟨?_,hcover (mem_sdiff.mpr ⟨hiS,?_⟩)⟩
      · intro heq; subst i; exact hiB (mem_insert_self _ _)
      · intro hm; exact hiB (mem_insert_of_mem hm)
    exact ⟨hg,ih hc hyD hyscore⟩

/-- The first case of retention Step 4, for the actual training program:
a leftover sample score at least tau forces saturation and pays at least
(k-|S∩O|) tau in outsider gains. No scan-failure premise is needed here. -/
theorem training_saturated_loss {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (coins : Fin n → Bool) (τ : ℝ) (hτ : 0 < τ)
    (y : Fin n) (hyS : y ∈ trainingSample coins) (hyB : y ∉ trainingBase f k coins)
    (hyscore : τ ≤ f (insert y (trainingBase f k coins))-f (trainingBase f k coins)) :
    ((k : ℝ) - ((trainingSample coins ∩ O).card : ℝ))*τ ≤
      excess k f * optimum k f := by
  have run := trainingTree_run f k coins
  have path := run.path
  have high := path.high_of_remaining hf (subset_univ _) y hyS hyB τ hτ hyscore
  have hg := path.outside_gain_excess hf hn hO hW (trainingBase_card f k coins) τ high
  have hcard : (trainingBase f k coins).card = k := by
    have hs := trainingProgram_stopping f (trainingSample coins) (trainingSample coins)
      (Subset.refl _) k ∅ (empty_subset _)
    rcases hs with hs | hs
    · simpa [trainingBase] using hs
    · have hy := hs y hyS hyB
      change f (insert y (trainingBase f k coins)) ≤ f (trainingBase f k coins) at hy
      linarith
  have hout := path.outside_card O
  simp only [empty_sdiff, card_empty, zero_add] at hout
  have hsplit := card_sdiff_add_card_inter (trainingBase f k coins) O
  have hsub : trainingBase f k coins ∩ O ⊆ trainingSample coins ∩ O := by
    intro i hi
    exact mem_inter.mpr ⟨trainingBase_subset f k coins (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩
  have hinter := card_le_card hsub
  have hcount : k ≤ trainingOutsideHeads O ((trainingTree f k).traceRead coins) +
      (trainingSample coins ∩ O).card := by omega
  have hcountR : (k : ℝ) - ((trainingSample coins ∩ O).card : ℝ) ≤
      trainingOutsideHeads O ((trainingTree f k).traceRead coins) := by
    have hc : (k : ℝ) ≤ (trainingOutsideHeads O ((trainingTree f k).traceRead coins) : ℝ) +
        ((trainingSample coins ∩ O).card : ℝ) := by exact_mod_cast hcount
    linarith
  exact (mul_le_mul_of_nonneg_right hcountR hτ.le).trans hg

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCaseTwo -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- The second case of retention Step 4 for the actual training algorithm.
The witness h is the outsider-head count of an actual adaptively selected
scan prefix. Every probabilistic assumption is isolated in TrainingScanGood,
whose failure probability is already proved uniformly in the universe size. -/
theorem training_case_two_count_gain {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (coins : Fin n → Bool) (J : Finset (Fin n))
    (hJS : ∀ i ∈ J, i ∉ trainingSample coins) (τ : ℝ) (hτ : 0 < τ)
    (hJscore : ∀ i ∈ J, τ ≤ f (insert i (trainingBase f k coins))-f (trainingBase f k coins))
    (hstop : ∀ i ∈ trainingSample coins, i ∉ trainingBase f k coins →
      f (insert i (trainingBase f k coins))-f (trainingBase f k coins) < τ)
    (q a : ℝ) (hq : 0 ≤ q) (budget : ℕ)
    (good : TrainingScanGood f (k+1) O q a budget coins) :
    ∃ h : ℝ, 0 ≤ h ∧ h*τ ≤ excess k f*optimum k f ∧
      q*((J \ O).card : ℝ) ≤ (1-q)*h+a := by
  have hB : trainingBase f k coins = trainingGreedy f (trainingSample coins) k ∅ :=
    (trainingBase_eq_scan f k coins).trans
      (trainingScan_eq_greedy f (trainingSample coins) n k univ ∅ (by simp) (subset_univ _))
  have hstop' : ∀ i ∈ trainingSample coins, i ∉ trainingGreedy f (trainingSample coins) k ∅ →
      f (insert i (trainingGreedy f (trainingSample coins) k ∅)) -
        f (trainingGreedy f (trainingSample coins) k ∅) < τ := by
    simpa only [← hB] using hstop
  have run := trainingTree_run f (k+1) coins
  obtain ⟨pre,H,hpref,hpath,hhigh,hsub,hlow⟩ :=
    run.case_two_prefix (subset_univ _) τ hτ hstop'
  rw [← hB] at hsub
  have hH : H.card ≤ k := (card_le_card hsub).trans (trainingBase_card f k coins)
  have hgain := hpath.outside_gain_excess hf hn hO hW hH τ hhigh
  have hproc := training_threshold_processed hf univ H (trainingBase f k coins) J pre
    (subset_univ _) hsub τ hτ hJscore hlow
  have htail := hpath.outside_tails_cover J O hJS hproc
  have hgood := good.2 pre hpref
  refine ⟨trainingOutsideHeads O pre, Nat.cast_nonneg _, hgain, ?_⟩
  have htailR : ((J \ O).card : ℝ) ≤ trainingOutsideTails O pre := by exact_mod_cast htail
  exact (mul_le_mul_of_nonneg_left htailR hq).trans hgood

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.RetentionFractions -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

/-- Uniform ratio comparison including both the sample-count deviation delta
and the validation-rank shortfall epsilon. The denominator gap is explicit. -/
theorem retention_fraction_perturbed_le (η ρ z δ ε : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hδ : 0 ≤ δ)
    (hz : 0 ≤ z) (hza : z ≤ 1-η+δ)
    (hgap : 1-η+δ < ρ-ε-δ/η) :
    (1-η)*(1-η+δ-z)/(η*(ρ-ε-z-δ/η)) ≤
      (1-η)*(1-η+δ)/(η*(ρ-ε-δ/η)) := by
  have ha : 0 < 1-η+δ := by linarith
  have hr : 0 < ρ-ε-δ/η := ha.trans hgap
  have hrz : 0 < ρ-ε-z-δ/η := by linarith
  apply (div_le_div_iff₀ (mul_pos hη hrz) (mul_pos hη hr)).mpr
  have hp : 0 ≤ (1-η)*η*z*((ρ-ε-δ/η)-(1-η+δ)) := by positivity
  nlinarith

/-- The two scan cases combined in a single coefficient. This is an explicit
scalar expression, not an algorithmic retention assumption. -/
noncomputable def retentionScanFactor (η ρ δ ε : ℝ) : ℝ :=
  max ((1-η+δ)/(1-η-δ)) ((1-η)*(1-η+δ)/(η*(ρ-ε-δ/η)))

/-- Case 1: a full training base, all of whose chosen gains exceed tau. -/
theorem retention_case_one_loss (η δ k missing heads τ loss : ℝ)
    (hk : 0 < k) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ) (hgap : 0 < 1-η-δ)
    (hmissing : missing ≤ (1-η+δ)*k)
    (hheads : (1-η-δ)*k ≤ heads) (hgain : heads*τ ≤ loss) :
    missing*τ ≤ ((1-η+δ)/(1-η-δ))*loss := by
  have hN : 0 ≤ 1-η+δ := by linarith
  have ht := mul_le_mul_of_nonneg_right hheads hτ
  have hm := mul_le_mul_of_nonneg_right hmissing hτ
  have hl : (1-η-δ)*(k*τ) ≤ loss := by nlinarith
  have hx : k*τ ≤ loss/(1-η-δ) := (le_div_iff₀ hgap).mpr (by nlinarith)
  have hy := mul_le_mul_of_nonneg_left hx hN
  calc
    missing*τ ≤ (1-η+δ)*(k*τ) := by nlinarith
    _ ≤ (1-η+δ)*(loss/(1-η-δ)) := hy
    _ = _ := by ring

/-- Case 2: the retained outsider tails force enough outsider heads in the
actual high-gain prefix. All count and concentration premises are explicit. -/
theorem retention_case_two_loss (η ρ δ ε z k missing tails heads τ loss : ℝ)
    (hη : 0 < η) (hη1 : η < 1) (hk : 0 < k) (hτ : 0 ≤ τ)
    (hδ : 0 ≤ δ) (hz : 0 ≤ z) (hza : z ≤ 1-η+δ)
    (hgap : 1-η+δ < ρ-ε-δ/η) (hloss : 0 ≤ loss)
    (hmissing : missing ≤ (1-η+δ-z)*k)
    (htails : (ρ-ε-z)*k ≤ tails)
    (hcount : η*tails-δ*k ≤ (1-η)*heads)
    (hgain : heads*τ ≤ loss) :
    missing*τ ≤ ((1-η)*(1-η+δ)/(η*(ρ-ε-δ/η)))*loss := by
  have hden : 0 < η*(ρ-ε-z-δ/η) := mul_pos hη (by linarith)
  have hN : 0 ≤ 1-η+δ-z := by linarith
  have ht := mul_le_mul_of_nonneg_right htails hη.le
  have hc : (η*(ρ-ε-z)-δ)*k ≤ (1-η)*heads := by nlinarith
  have hct := mul_le_mul_of_nonneg_right hc hτ
  have hg := mul_le_mul_of_nonneg_left hgain (by linarith : 0 ≤ 1-η)
  have heq : η*(ρ-ε-z-δ/η) = η*(ρ-ε-z)-δ := by field_simp
  have hx : k*τ ≤ (1-η)*loss/(η*(ρ-ε-z-δ/η)) := by
    apply (le_div_iff₀ hden).mpr
    rw [heq]
    nlinarith
  have hm := mul_le_mul_of_nonneg_right hmissing hτ
  have hn := mul_le_mul_of_nonneg_left hx hN
  calc
    missing*τ ≤ ((1-η)*(1-η+δ-z)/(η*(ρ-ε-z-δ/η)))*loss := by
      calc
        _ ≤ (1-η+δ-z)*((1-η)*loss/(η*(ρ-ε-z-δ/η))) := by nlinarith
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (retention_fraction_perturbed_le η ρ z δ ε hη hη1 hδ hz hza hgap) hloss

/-- Quantitative scan factors converge to precisely the coefficient K from
`lem:retention` whenever the two uniform normalized deviations vanish. -/
theorem retentionScanFactor_tendsto (η ρ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1-η < ρ) (δ ε : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => retentionScanFactor η ρ (δ k) (ε k)) atTop
      (𝓝 (max 1 ((1-η)^2/(η*ρ)))) := by
  have ha : (1-η : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hr : (η*ρ : ℝ) ≠ 0 := ne_of_gt (mul_pos hη (by linarith))
  have h1 := ((tendsto_const_nhds.add hδ).div (tendsto_const_nhds.sub hδ)
    (by simpa using ha) : Tendsto (fun k => (1-η+δ k)/(1-η-δ k)) atTop _)
  have h2 := ((tendsto_const_nhds.mul (tendsto_const_nhds.add hδ)).div
    (tendsto_const_nhds.mul ((tendsto_const_nhds.sub hε).sub (hδ.div_const η)))
    (by simpa using hr) : Tendsto
      (fun k => (1-η)*(1-η+δ k)/(η*(ρ-ε k-δ k/η))) atTop _)
  have h := h1.max h2
  simpa [retentionScanFactor, ha, pow_two] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingLoss -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Retention Step 4 for the actual training program, including both scan
cases and the finite sample and scan deviations. The candidate set may be
chosen after training; only its size, nonsample membership, and score cutoff
are required. The two good events have a joint uniform probability bound in
`trainingJointGood_failure`. -/
theorem training_threshold_loss {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (hk : 0 < k) (coins : Fin n → Bool)
    (J : Finset (Fin n)) (hJS : ∀ i ∈ J, i ∉ trainingSample coins)
    (q ρ δ ε τ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hgap1 : 0 < 1-q-δ) (hgap2 : 1-q+δ < ρ-ε-δ/q)
    (hJcard : (ρ-ε)*(k : ℝ) ≤ J.card)
    (hJscore : ∀ i ∈ J, τ ≤ f (insert i (trainingBase f k coins))-f (trainingBase f k coins))
    (budget : ℕ) (hscan : TrainingScanGood f (k+1) O q (δ*k) budget coins)
    (hcount : TrainingCountGood q (δ*k) O coins) :
    (((O \ trainingSample coins) \ J).card : ℝ)*τ ≤
      retentionScanFactor q ρ δ ε * (excess k f * optimum k f) := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcounts := trainingCountGood_bounds q (δ*k) hq.le hq1.le O hO.1 coins hcount
  have hloss : 0 ≤ excess k f * optimum k f :=
    mul_nonneg (excess_bounds f hn hW).1 hW.le
  have hmissing : (((O \ trainingSample coins) \ J).card : ℝ) ≤ (1-q+δ)*k := by
    have hc : (((O \ trainingSample coins) \ J).card : ℝ) ≤
        ((O \ trainingSample coins).card : ℝ) := by
      exact_mod_cast card_le_card sdiff_subset
    nlinarith [hcounts.2]
  by_cases hsat : ∃ y ∈ trainingSample coins, y ∉ trainingBase f k coins ∧
      τ ≤ f (insert y (trainingBase f k coins))-f (trainingBase f k coins)
  · obtain ⟨y,hyS,hyB,hyscore⟩ := hsat
    have hgain := training_saturated_loss hf hn hO hW coins τ hτ y hyS hyB hyscore
    have hh : (1-q-δ)*(k : ℝ) ≤ (k : ℝ)-((trainingSample coins ∩ O).card : ℝ) := by
      nlinarith [hcounts.1]
    have h := retention_case_one_loss q δ k _ _ τ _ hkR hτ.le hδ hgap1
      hmissing hh hgain
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hloss)
  · have hstop : ∀ i ∈ trainingSample coins, i ∉ trainingBase f k coins →
        f (insert i (trainingBase f k coins))-f (trainingBase f k coins) < τ := by
      intro i hiS hiB
      exact lt_of_not_ge (fun h => hsat ⟨i,hiS,hiB,h⟩)
    obtain ⟨heads,hheads,hgain,hbalance⟩ := training_case_two_count_gain hf hn hO hW
      coins J hJS τ hτ hJscore hstop q (δ*k) hq.le budget hscan
    let C := O \ trainingSample coins
    let z : ℝ := ((C ∩ J).card : ℝ) / k
    have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hkR.le
    have hzk : z*(k : ℝ) = ((C ∩ J).card : ℝ) := by
      dsimp [z]
      exact div_mul_cancel₀ _ (ne_of_gt hkR)
    have hCcard : (C.card : ℝ) ≤ (1-q+δ)*(k : ℝ) := by
      dsimp [C]
      nlinarith [hcounts.2]
    have hinter : ((C ∩ J).card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast card_le_card inter_subset_left
    have hza : z ≤ 1-q+δ := by nlinarith
    have hsplit : ((C \ J).card : ℝ)+((C ∩ J).card : ℝ) = C.card := by
      exact_mod_cast card_sdiff_add_card_inter C J
    have hm : ((C \ J).card : ℝ) ≤ (1-q+δ-z)*(k : ℝ) := by nlinarith
    have hJO : J ∩ O = C ∩ J := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiJ,hiO⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hiO,hJS i hiJ⟩,hiJ⟩
      · intro hi
        obtain ⟨hiC,hiJ⟩ := mem_inter.mp hi
        exact mem_inter.mpr ⟨hiJ,(mem_sdiff.mp hiC).1⟩
    have hJsplit : ((J \ O).card : ℝ)+((C ∩ J).card : ℝ) = J.card := by
      rw [← hJO]
      exact_mod_cast card_sdiff_add_card_inter J O
    have ht : (ρ-ε-z)*(k : ℝ) ≤ ((J \ O).card : ℝ) := by nlinarith
    have hc : q*((J \ O).card : ℝ)-δ*k ≤ (1-q)*heads := by linarith
    have h := retention_case_two_loss q ρ δ ε z k _ _ heads τ _ hq hq1 hkR hτ.le
      hδ hz hza hgap2 hloss hm ht hc hgain
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hloss)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.ValidationPool -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Rank zero has the largest positive score/key. The list contains precisely
the positive-score elements outside training, in descending fixed key order. -/
def rankPrefix (n R : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val < R)

@[simp] theorem mem_rankPrefix {n R : ℕ} (i : Fin n) : i ∈ rankPrefix n R ↔ i.val < R := by
  simp [rankPrefix]

theorem rankPrefix_card (n R : ℕ) : (rankPrefix n R).card = min n R :=
  Fin.card_filter_val_lt

def validationSet {n : ℕ} (b : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => b i = true)

/-- Online classification of a later ranked element: it is unvalidated and
fewer than `m` validated elements precede it. For `m>0`, this is exactly the
strict cutoff at the m-th largest validated key; if fewer than m keys were
validated, every unvalidated positive-score element is in the pool. -/
def validationPool {n : ℕ} (m : ℕ) (b : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => b i = false ∧ bernoulliCount b (rankPrefix n i.val) < m)

theorem bernoulliCount_mono {n : ℕ} (b : Fin n → Bool) {I J : Finset (Fin n)}
    (hIJ : I ⊆ J) : bernoulliCount b I ≤ bernoulliCount b J :=
  card_le_card (filter_subset_filter _ hIJ)

theorem validationPool_lower {n m R : ℕ} (b : Fin n → Bool)
    (hcount : bernoulliCount b (rankPrefix n R) < m) :
    rankPrefix n R \ validationSet b ⊆ validationPool m b := by
  intro i hi
  obtain ⟨hiR, hiV⟩ := mem_sdiff.mp hi
  have hi : i.val < R := (mem_rankPrefix i).mp hiR
  have hb : b i = false := by
    have hb' : b i ≠ true := by simpa [validationSet] using hiV
    cases h : b i <;> simp_all
  have hsub : rankPrefix n i.val ⊆ rankPrefix n R := by
    intro j hj
    simp only [mem_rankPrefix] at *
    omega
  have hc := (bernoulliCount_mono b hsub).trans_lt hcount
  simp [validationPool, hb, hc]

theorem validationPool_upper {n m R : ℕ} (b : Fin n → Bool)
    (hcount : m ≤ bernoulliCount b (rankPrefix n R)) :
    validationPool m b ⊆ rankPrefix n R := by
  intro i hi
  have hc := (mem_filter.mp hi).2.2
  by_contra h
  have hRi : R ≤ i.val := by simpa using Nat.le_of_not_gt (by simpa using h)
  have hsub : rankPrefix n R ⊆ rankPrefix n i.val := by
    intro j hj
    simp only [mem_rankPrefix] at *
    omega
  have hle := bernoulliCount_mono b hsub
  omega

theorem validationPool_upper_short {n m R : ℕ} (b : Fin n → Bool) (hn : n ≤ R) :
    validationPool m b ⊆ rankPrefix n R := by
  intro i _
  exact (mem_rankPrefix i).mpr (i.isLt.trans_le hn)

/-- The exact deterministic sandwich from the pool paragraph of `lem:retention`.
It includes the short-list case of fewer than `Rplus` positive scores. -/
theorem validationPool_sandwich {n m Rminus Rplus : ℕ} (b : Fin n → Bool)
    (hminus : bernoulliCount b (rankPrefix n Rminus) < m)
    (hplus : n ≤ Rplus ∨ m ≤ bernoulliCount b (rankPrefix n Rplus)) :
    rankPrefix n Rminus \ validationSet b ⊆ validationPool m b ∧
      validationPool m b ⊆ rankPrefix n Rplus := by
  refine ⟨validationPool_lower b hminus, ?_⟩
  rcases hplus with hshort | hcount
  · exact validationPool_upper_short b hshort
  · exact validationPool_upper b hcount

/-- Independent validation coins: lower sandwich failure has probability at
most `q R/a²` whenever the validation threshold exceeds `q R` by at least `a`.
The number of ranked elements `n` is arbitrary and does not enter the bound. -/
theorem validationPool_lower_failure (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n m R : ℕ) (a : ℝ) (ha : 0 < a) (hgap : a ≤ m - q * R) :
    markProbability q n (fun b => ¬ rankPrefix n R \ validationSet b ⊆ validationPool m b) ≤
      q * R / a^2 := by
  have hcard : ((rankPrefix n R).card : ℝ) ≤ R := by
    rw [rankPrefix_card]
    exact_mod_cast Nat.min_le_right n R
  have hdev (b : Fin n → Bool)
      (hb : ¬ rankPrefix n R \ validationSet b ⊆ validationPool m b) :
      a^2 ≤ ((bernoulliCount b (rankPrefix n R) : ℝ) - q * (rankPrefix n R).card)^2 := by
    have hc : m ≤ bernoulliCount b (rankPrefix n R) := by
      by_contra h
      exact hb (validationPool_lower b (Nat.lt_of_not_ge h))
    have hcR : (m : ℝ) ≤ bernoulliCount b (rankPrefix n R) := by exact_mod_cast hc
    have hm := mul_le_mul_of_nonneg_left hcard hq
    have hd : a ≤ (bernoulliCount b (rankPrefix n R) : ℝ) - q * (rankPrefix n R).card := by linarith
    exact (sq_le_sq₀ ha.le (ha.le.trans hd)).mpr hd
  have ht := bernoulliCount_chebyshev q hq hq1 n (rankPrefix n R) a ha _ hdev
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg a)
  have hmean := mul_le_mul_of_nonneg_left hcard hq
  have hv : 0 ≤ (rankPrefix n R).card * q := mul_nonneg (by positivity) hq
  nlinarith [mul_nonneg hv hq]

/-- Independent validation coins: upper sandwich failure is uniformly bounded
in the ranking length. If the ranking is shorter than `R`, the failure event
is empty. Otherwise its count has mean `q R` and variance at most `q R`. -/
theorem validationPool_upper_failure (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n m R : ℕ) (a : ℝ) (ha : 0 < a) (hgap : a ≤ q * R - m) :
    markProbability q n (fun b => ¬ validationPool m b ⊆ rankPrefix n R) ≤
      q * R / a^2 := by
  classical
  by_cases hshort : n ≤ R
  · have he : markProbability q n (fun b => ¬ validationPool m b ⊆ rankPrefix n R) = 0 := by
      simp [markProbability, validationPool_upper_short _ hshort]
    rw [he]
    positivity
  have hRn : R ≤ n := by omega
  have hcard : (rankPrefix n R).card = R := by rw [rankPrefix_card, Nat.min_eq_right hRn]
  have hdev (b : Fin n → Bool) (hb : ¬ validationPool m b ⊆ rankPrefix n R) :
      a^2 ≤ ((bernoulliCount b (rankPrefix n R) : ℝ) - q * (rankPrefix n R).card)^2 := by
    have hc : bernoulliCount b (rankPrefix n R) < m := by
      by_contra h
      exact hb (validationPool_upper b (Nat.le_of_not_gt h))
    have hcR : (bernoulliCount b (rankPrefix n R) : ℝ) ≤ m := by exact_mod_cast hc.le
    rw [hcard]
    have hd : a ≤ q * R - (bernoulliCount b (rankPrefix n R) : ℝ) := by linarith
    have hs := (sq_le_sq₀ ha.le (ha.le.trans hd)).mpr hd
    nlinarith
  have ht := bernoulliCount_chebyshev q hq hq1 n (rankPrefix n R) a ha _ hdev
  rw [hcard] at ht
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg a)
  have hv : 0 ≤ (R : ℝ) * q := mul_nonneg (by positivity) hq
  nlinarith [mul_nonneg hv hq]

/-- Quantitative pool sandwich in `lem:retention`, under the actual independent
Bernoulli validation law. The error is explicit and independent of the ranking
length `n`: `q Rminus/a² + q Rplus/b²`. Choosing the paper's ranks gives a
vanishing error once the positive gap inequalities are established. -/
theorem validationPool_failure (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n m Rminus Rplus : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hminus : a ≤ m - q * Rminus) (hplus : b ≤ q * Rplus - m) :
    markProbability q n (fun coins => ¬
      (rankPrefix n Rminus \ validationSet coins ⊆ validationPool m coins ∧
       validationPool m coins ⊆ rankPrefix n Rplus)) ≤
      q * Rminus / a^2 + q * Rplus / b^2 := by
  classical
  have hpoint : markProbability q n (fun coins => ¬
      (rankPrefix n Rminus \ validationSet coins ⊆ validationPool m coins ∧
       validationPool m coins ⊆ rankPrefix n Rplus)) ≤
      markProbability q n (fun coins => ¬ rankPrefix n Rminus \ validationSet coins ⊆ validationPool m coins) +
      markProbability q n (fun coins => ¬ validationPool m coins ⊆ rankPrefix n Rplus) := by
    unfold markProbability
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro coins _
    have hw := markWeight_nonnegative q hq hq1 n coins
    split_ifs <;> first | linarith | tauto
  exact hpoint.trans (add_le_add
    (validationPool_lower_failure q hq hq1 n m Rminus a ha hminus)
    (validationPool_upper_failure q hq hq1 n m Rplus b hb hplus))

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingValidation -/
section
namespace SubmodularSecretary.BeyondMain
attribute [local instance] Classical.propDecidable

theorem keyLess_of_notLess_of_less {n : ℕ} {a b c : PrunedKey n}
    (hab : ¬keyLess a b) (hac : keyLess a c) : keyLess b c := by
  rcases keyLess_trichotomy b a with h | h | h
  · exact keyLess_trans h hac
  · simpa only [h] using hac
  · exact (hab h).elim

/-- For a descending key list and an unvalidated key, being above the r-th
cutoff is equivalent to fewer than r preceding validated keys. -/
theorem sortedKey_cutoff_count {n : ℕ} (keys : List (PrunedKey n))
    (hs : keys.Pairwise (fun a b => ¬keyLess a b)) (e : PrunedKey n)
    (he : e ∉ keys) (r : ℕ) :
    (match keys[r]? with | none => True | some threshold => keyLess threshold e) ↔
      (keys.filter (fun a => decide (keyLess e a))).length < r+1 := by
  classical
  induction keys generalizing r with
  | nil => simp
  | cons a keys ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hs
    have hea : e ≠ a := fun h => he (by simp [h])
    have het : e ∉ keys := fun h => he (List.mem_cons_of_mem _ h)
    rcases keyLess_trichotomy a e with hae | hae | hea'
    · have hall : ∀ t ∈ keys, keyLess t e := fun t ht =>
        keyLess_of_notLess_of_less (ha t ht) hae
      have hna : ¬keyLess e a := fun h => keyLess_irrefl _ (keyLess_trans h hae)
      have hfilter : keys.filter (fun t => decide (keyLess e t)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht
        simpa using (fun h : keyLess e t => keyLess_irrefl _ (keyLess_trans h (hall t ht)))
      cases r with
      | zero => simp [hae,hna,hfilter]
      | succ r =>
        simp only [List.getElem?_cons_succ, List.filter_cons, hna, decide_false,
          Bool.false_eq_true, ↓reduceIte, hfilter, List.length_nil]
        cases hget : keys[r]? with
        | none => simp
        | some t => simp [hall t (List.mem_of_getElem? hget)]
    · exact (hea hae.symm).elim
    · have hna : ¬keyLess a e := fun h => keyLess_irrefl _ (keyLess_trans h hea')
      cases r with
      | zero => simp [hea',hna]
      | succ r => simpa [hea', Nat.add_lt_add_iff_right] using ih ht het r

/-- The actual merge-sort used by `validationThreshold` has the required
descending full-key order, including the fixed label tiebreak. -/
theorem validationKeys_sorted {n : ℕ} (keys : List (PrunedKey n)) :
    (keys.mergeSort (fun a b => !decide (keyLess a b))).Pairwise
      (fun a b => ¬keyLess a b) := by
  classical
  have h := List.pairwise_mergeSort (le := fun a b : PrunedKey n => !decide (keyLess a b))
    (fun a b c hab hbc => by
      have hab' : ¬keyLess a b := by simpa using hab
      have hbc' : ¬keyLess b c := by simpa using hbc
      simpa using keyNotLess_trans hab' hbc')
    (fun a b => by
      by_cases h : keyLess a b
      · have hn : ¬keyLess b a := fun hb => keyLess_irrefl _ (keyLess_trans h hb)
        simp [h,hn]
      · simp [h]) keys
  simpa using h

/-- Exact refinement of the implemented m-th sorted validation key into the
rank-count pool test. This is for the actual `validationThreshold` definition,
with the necessary positive-rank and unvalidated-key hypotheses explicit. -/
theorem validationThreshold_count {n : ℕ} (k : ℕ) (keys : List (PrunedKey n))
    (hm : 0 < validationRank k) (e : PrunedKey n) (he : e ∉ keys) :
    (match validationThreshold k keys with
      | none => True | some threshold => keyLess threshold e) ↔
      (keys.filter (fun a => decide (keyLess e a))).length < validationRank k := by
  classical
  let sorted := keys.mergeSort (fun a b => !decide (keyLess a b))
  have hp : sorted.Perm keys := List.mergeSort_perm _ _
  have he' : e ∉ sorted := fun h => he (hp.mem_iff.mp h)
  have h := sortedKey_cutoff_count sorted (validationKeys_sorted keys) e he'
    (validationRank k-1)
  have hr : validationRank k-1+1 = validationRank k := by omega
  have hf := (hp.filter (fun a => decide (keyLess e a))).length_eq
  rw [hr,hf] at h
  unfold validationThreshold
  split_ifs with hshort
  · have hlen : keys.length < validationRank k := by omega
    have hc := List.length_filter_le (fun a => decide (keyLess e a)) keys
    exact iff_of_true trivial (hc.trans_lt hlen)
  · exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingRanking -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- All positive frozen marginal keys outside the training sample, sorted
in exactly the descending full-key order used by validation. -/
noncomputable def trainingRanking {n : ℕ} (f : Objective n)
    (S B : Finset (Fin n)) : List (PrunedKey n) :=
  ((univ.filter (fun i => i ∉ S ∧ 0 < f (insert i B)-f B)).toList.map
    (fun i => (f (insert i B)-f B,i))).mergeSort (fun a b => !decide (keyLess a b))

theorem trainingRanking_sorted {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) :
    (trainingRanking f S B).Pairwise (fun a b => ¬keyLess a b) :=
  validationKeys_sorted _

theorem trainingRanking_nodup {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) :
    (trainingRanking f S B).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) (nodup_toList _)

theorem mem_trainingRanking {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (a : PrunedKey n) : a ∈ trainingRanking f S B ↔
      a.2 ∉ S ∧ 0 < a.1 ∧ a.1 = f (insert a.2 B)-f B := by
  simp only [trainingRanking,List.mem_mergeSort,List.mem_map,mem_toList,mem_filter,mem_univ,
    true_and]
  constructor
  · rintro ⟨i,⟨hi,hpos⟩,h⟩
    subst a
    exact ⟨hi,hpos,rfl⟩
  · rintro ⟨hi,hpos,heq⟩
    exact ⟨a.2,⟨hi,by simpa only [← heq] using hpos⟩,Prod.ext heq.symm rfl⟩

theorem sortedKey_index_lt {n : ℕ} (keys : List (PrunedKey n))
    (hs : keys.Pairwise (fun a b => ¬keyLess a b)) (hd : keys.Nodup)
    (i j : Fin keys.length) : keyLess keys[i.val] keys[j.val] ↔ j.val < i.val := by
  constructor
  · intro h
    by_contra hj
    rcases lt_or_eq_of_le (Nat.le_of_not_gt hj) with hi | hi
    · exact (hs.rel_getElem_of_lt i.isLt j.isLt hi) h
    · have hij : i = j := Fin.ext hi
      subst j
      exact keyLess_irrefl _ h
  · intro hji
    have h := hs.rel_getElem_of_lt j.isLt i.isLt hji
    rcases keyLess_trichotomy keys[i.val] keys[j.val] with ht | he | ht
    · exact ht
    · have hij := hd.eq_of_getElem_eq i.isLt j.isLt he
      omega
    · exact (h ht).elim

/-- Validation keys in a frozen descending ranking; their original arrival
order may differ, and the threshold theorem below is permutation invariant. -/
noncomputable def rankedValidationKeys {n : ℕ} (keys : List (PrunedKey n))
    (b : Fin keys.length → Bool) : List (PrunedKey n) :=
  ((validationSet b).toList).map (fun i => keys[i.val])

theorem rankedValidationKeys_notMem {n : ℕ} (keys : List (PrunedKey n))
    (hd : keys.Nodup) (b : Fin keys.length → Bool) (i : Fin keys.length)
    (hi : b i = false) : keys[i.val] ∉ rankedValidationKeys keys b := by
  intro h
  obtain ⟨j,hj,he⟩ := List.mem_map.mp h
  have hji : j = i := Fin.ext (hd.eq_of_getElem_eq j.isLt i.isLt he)
  subst j
  have hb : b i = true := by simpa [validationSet] using hj
  simp_all

theorem rankedValidationKeys_count {n : ℕ} (keys : List (PrunedKey n))
    (hs : keys.Pairwise (fun a b => ¬keyLess a b)) (hd : keys.Nodup)
    (b : Fin keys.length → Bool) (i : Fin keys.length) :
    ((rankedValidationKeys keys b).filter (fun a => decide (keyLess keys[i.val] a))).length =
      bernoulliCount b (rankPrefix keys.length i.val) := by
  unfold rankedValidationKeys
  rw [List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter _), List.toFinset_filter]
  simp only [toList_toFinset, Function.comp_apply, decide_eq_true_eq]
  congr 1
  ext j
  simp [validationSet, bernoulliCount, rankPrefix, sortedKey_index_lt keys hs hd, and_comm]

/-- Exact equivalence between the implemented sorted-key cutoff and the
independent-ranked-coin pool from `ValidationPool`. -/
theorem rankedValidation_pool_iff {n : ℕ} (keys : List (PrunedKey n))
    (hs : keys.Pairwise (fun a b => ¬keyLess a b)) (hd : keys.Nodup)
    (b : Fin keys.length → Bool) (k : ℕ) (hm : 0 < validationRank k)
    (actual : List (PrunedKey n)) (hp : actual.Perm (rankedValidationKeys keys b))
    (i : Fin keys.length) :
    (b i = false ∧ match validationThreshold k actual with
      | none => True | some threshold => keyLess threshold keys[i.val]) ↔
      i ∈ validationPool (validationRank k) b := by
  by_cases hi : b i = false
  · have he := rankedValidationKeys_notMem keys hd b i hi
    have he' : keys[i.val] ∉ actual := fun h => he (hp.mem_iff.mp h)
    have hcut := validationThreshold_count k actual hm keys[i.val] he'
    have hlen := (hp.filter (fun a => decide (keyLess keys[i.val] a))).length_eq
    rw [hlen, rankedValidationKeys_count keys hs hd] at hcut
    cases ht : validationThreshold k actual <;> simpa [validationPool,hi,ht] using hcut
  · simp [validationPool,hi]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingRankCutoff -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def trainingRankLabel {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (i : Fin (trainingRanking f S B).length) : Fin n :=
  (trainingRanking f S B)[i.val].2

theorem trainingRankLabel_properties {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (i : Fin (trainingRanking f S B).length) :
    trainingRankLabel f S B i ∉ S ∧ 0 < (trainingRanking f S B)[i.val].1 ∧
      (trainingRanking f S B)[i.val].1 =
        f (insert (trainingRankLabel f S B i) B)-f B :=
  (mem_trainingRanking f S B _).mp (List.getElem_mem i.isLt)

theorem trainingRankLabel_injective {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) :
    Function.Injective (trainingRankLabel f S B) := by
  intro i j hij
  have hi := trainingRankLabel_properties f S B i
  have hj := trainingRankLabel_properties f S B j
  have he : (trainingRanking f S B)[i.val] = (trainingRanking f S B)[j.val] := by
    apply Prod.ext
    · rw [hi.2.2,hj.2.2,hij]
    · exact hij
  exact Fin.ext ((trainingRanking_nodup f S B).eq_of_getElem_eq i.isLt j.isLt he)

noncomputable def trainingRankSet {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (R : ℕ) : Finset (Fin n) :=
  (rankPrefix (trainingRanking f S B).length R).image (trainingRankLabel f S B)

noncomputable def trainingRankCutoff {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (R : ℕ) : ℝ :=
  match (trainingRanking f S B)[R]? with | none => 0 | some a => a.1

theorem trainingRankSet_card {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) (R : ℕ) :
    (trainingRankSet f S B R).card = min (trainingRanking f S B).length R := by
  rw [trainingRankSet,card_image_of_injective _ (trainingRankLabel_injective f S B),rankPrefix_card]

theorem trainingRankSet_nonsample {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) (R : ℕ)
    (e : Fin n) (he : e ∈ trainingRankSet f S B R) : e ∉ S := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact (trainingRankLabel_properties f S B i).1

theorem trainingRankCutoff_nonnegative {n : ℕ} (f : Objective n) (S B : Finset (Fin n)) (R : ℕ) :
    0 ≤ trainingRankCutoff f S B R := by
  unfold trainingRankCutoff
  cases h : (trainingRanking f S B)[R]? with
  | none => rfl
  | some a => exact ((mem_trainingRanking f S B a).mp (List.mem_of_getElem? h)).2.1.le

theorem trainingRankCutoff_positive_card {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (R : ℕ) (hτ : 0 < trainingRankCutoff f S B R) :
    (trainingRankSet f S B R).card = R := by
  rw [trainingRankSet_card]
  apply Nat.min_eq_right
  by_contra h
  have hg : (trainingRanking f S B)[R]? = none := List.getElem?_eq_none (by omega)
  simp [trainingRankCutoff,hg] at hτ

theorem trainingRankCutoff_prefix_score {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (R : ℕ) (e : Fin n) (he : e ∈ trainingRankSet f S B R) :
    trainingRankCutoff f S B R ≤ f (insert e B)-f B := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  have hip := trainingRankLabel_properties f S B i
  rw [← hip.2.2]
  have hiR : i.val < R := mem_rankPrefix i |>.mp hi
  unfold trainingRankCutoff
  cases hget : (trainingRanking f S B)[R]? with
  | none => exact hip.2.1.le
  | some a =>
    obtain ⟨hR,ha⟩ := List.getElem?_eq_some_iff.mp hget
    subst a
    have h := (trainingRanking_sorted f S B).rel_getElem_of_lt i.isLt hR hiR
    exact le_of_not_gt (fun hh => h (Or.inl hh))

theorem trainingRankCutoff_outside_score {n : ℕ} (f : Objective n) (S B : Finset (Fin n))
    (R : ℕ) (e : Fin n) (heS : e ∉ S) (heJ : e ∉ trainingRankSet f S B R) :
    f (insert e B)-f B ≤ trainingRankCutoff f S B R := by
  by_cases hp : 0 < f (insert e B)-f B
  · have hm : (f (insert e B)-f B,e) ∈ trainingRanking f S B :=
      (mem_trainingRanking f S B _).mpr ⟨heS,hp,rfl⟩
    obtain ⟨j,hj,hkey⟩ := List.mem_iff_getElem.mp hm
    let i : Fin (trainingRanking f S B).length := ⟨j,hj⟩
    have hie : trainingRankLabel f S B i = e := congrArg Prod.snd hkey
    have hiR : R ≤ j := by
      by_contra h
      apply heJ
      exact mem_image.mpr ⟨i,(mem_rankPrefix i).mpr (by dsimp [i]; omega),hie⟩
    have hR : R < (trainingRanking f S B).length := hiR.trans_lt hj
    have hc : trainingRankCutoff f S B R = (trainingRanking f S B)[R].1 := by
      simp [trainingRankCutoff,List.getElem?_eq_getElem hR]
    have hscore : (trainingRanking f S B)[j].1 = f (insert e B)-f B := congrArg Prod.fst hkey
    rw [hc,← hscore]
    rcases lt_or_eq_of_le hiR with hlt | heq
    · have h := (trainingRanking_sorted f S B).rel_getElem_of_lt hR hj hlt
      exact le_of_not_gt (fun hh => h (Or.inl hh))
    · subst j
      rfl
  · exact (le_of_not_gt hp).trans (trainingRankCutoff_nonnegative f S B R)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingFiniteRetention -/
section
namespace SubmodularSecretary.BeyondMain
open Finset Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

noncomputable def trainingRelativeDeviation (k : ℕ) : ℝ := trainingDeviation k / k

theorem trainingRelativeDeviation_nonnegative (k : ℕ) : 0 ≤ trainingRelativeDeviation k :=
  div_nonneg (trainingDeviation_pos k).le (Nat.cast_nonneg k)

theorem trainingRelativeDeviation_mul {k : ℕ} (hk : 0 < k) :
    trainingRelativeDeviation k * k = trainingDeviation k := by
  exact div_mul_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hk)

theorem trainingRelativeDeviation_tendsto :
    Tendsto trainingRelativeDeviation atTop (𝓝 0) := by
  have hratio : Tendsto (fun k : ℕ => 1+1/(k : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_add (1 : ℝ)
  have hprod := trainingDeviation_relative_tendsto.mul hratio
  simp only [zero_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold trainingRelativeDeviation
  field_simp
  <;> ring

theorem retentionScanFactor_nonnegative (q ρ δ ε : ℝ) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hgap : 0 < 1-q-δ) : 0 ≤ retentionScanFactor q ρ δ ε :=
  (div_nonneg (by linarith : 0 ≤ 1-q+δ) hgap.le).trans (le_max_left _ _)

/-- The exact Step 4 loss for the actual top-R frozen keys, including the
short-list case. There are no remaining cutoff or greedy execution premises. -/
theorem training_rank_loss {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (hk : 0 < k) (coins : Fin n → Bool) (R : ℕ)
    (q ρ δ ε : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : 0 ≤ δ)
    (hgap1 : 0 < 1-q-δ) (hgap2 : 1-q+δ < ρ-ε-δ/q)
    (hR : (ρ-ε)*(k : ℝ) ≤ R)
    (budget : ℕ) (hscan : TrainingScanGood f (k+1) O q (δ*k) budget coins)
    (hcount : TrainingCountGood q (δ*k) O coins) :
    (((O \ trainingSample coins) \
        trainingRankSet f (trainingSample coins) (trainingBase f k coins) R).card : ℝ) *
      trainingRankCutoff f (trainingSample coins) (trainingBase f k coins) R ≤
        retentionScanFactor q ρ δ ε * (excess k f * optimum k f) := by
  by_cases hτ : 0 < trainingRankCutoff f (trainingSample coins) (trainingBase f k coins) R
  · apply training_threshold_loss hf hn hO hW hk coins _
      (trainingRankSet_nonsample f _ _ R) q ρ δ ε _ hq hq1 hδ hτ hgap1 hgap2
      _ (trainingRankCutoff_prefix_score f _ _ R) budget hscan hcount
    rw [trainingRankCutoff_positive_card f _ _ R hτ]
    exact hR
  · have hzero := le_antisymm (le_of_not_gt hτ)
      (trainingRankCutoff_nonnegative f (trainingSample coins) (trainingBase f k coins) R)
    rw [hzero,mul_zero]
    exact mul_nonneg (retentionScanFactor_nonnegative q ρ δ ε hq1 hδ hgap1)
      (mul_nonneg (excess_bounds f hn hW).1 hW.le)

/-- Fixed-pool retention for the actual greedy training algorithm and actual
top-R frozen marginal ranking under independent Bernoulli sample coins.
The displayed error is explicit and uniform in n and f. Validation deletion
and the live-phase timestamp execution are separate from this theorem. -/
theorem training_fixed_pool_retention {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (hk : 0 < k) (R : ℕ)
    (q ρ ε : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hgap1 : 0 < 1-q-trainingRelativeDeviation k)
    (hgap2 : 1-q+trainingRelativeDeviation k < ρ-ε-trainingRelativeDeviation k/q)
    (hR : (ρ-ε)*(k : ℝ) ≤ R) :
    (1-2*q-(1+retentionScanFactor q ρ (trainingRelativeDeviation k) ε)*excess k f -
      2*trainingFailure ((⌈3/q⌉₊ : ℝ)+1) q k)*optimum k f ≤
      markAverage q n (fun coins =>
        f ((O \ trainingSample coins) ∩
          trainingRankSet f (trainingSample coins) (trainingBase f k coins) R)) := by
  let good := fun coins =>
    TrainingScanGood f (k+1) O q (trainingDeviation k) (trainingScanBudget q k) coins ∧
    TrainingCountGood q (trainingDeviation k) O coins
  let K := retentionScanFactor q ρ (trainingRelativeDeviation k) ε
  have hK : 0 ≤ K := retentionScanFactor_nonnegative q ρ _ ε hq1
    (trainingRelativeDeviation_nonnegative k) hgap1
  have hδ := trainingRelativeDeviation_mul hk
  have hscan (coins : Fin n → Bool) (hc : good coins) :
      (((O \ trainingSample coins) \
        trainingRankSet f (trainingSample coins) (trainingBase f k coins) R).card : ℝ) *
      trainingRankCutoff f (trainingSample coins) (trainingBase f k coins) R ≤
        K * (excess k f * optimum k f) := by
    apply training_rank_loss hf hn hO hW hk coins R q ρ _ ε hq hq1
      (trainingRelativeDeviation_nonnegative k) hgap1 hgap2 hR (trainingScanBudget q k)
    · simpa only [hδ] using hc.1
    · simpa only [hδ] using hc.2
  have h := finite_fixed_pool_retention hf hn hO O.toList O.nodup_toList (by simp)
    (markWeight q n) (markWeight_nonnegative q hq.le hq1.le n)
    (by simpa [markAverage] using markAverage_const q n 1)
    trainingSample (trainingBase f k)
    (fun coins => trainingRankSet f (trainingSample coins) (trainingBase f k coins) R)
    (trainingBase_subset f k) (trainingBase_card f k) q hq.le (trainingSample_marginal q)
    (excess k f) (by
      intro X Y hX hY hXY
      rw [optimum_value_eq hO]
      exact excess_pair_bound f hW X Y hX hY hXY)
    (fun coins => trainingRankCutoff f (trainingSample coins) (trainingBase f k coins) R)
    (fun coins => trainingRankCutoff_nonnegative f _ _ R)
    (by
      intro coins e he
      obtain ⟨heC,heJ⟩ := mem_sdiff.mp he
      exact trainingRankCutoff_outside_score f _ _ R e (mem_sdiff.mp heC).2 heJ)
    good (K*(excess k f*optimum k f))
    (mul_nonneg hK (mul_nonneg (excess_bounds f hn hW).1 hW.le)) hscan
  have hp := trainingJointGood_failure f O hO.1 q hq hq1.le
  have he : (∑ coins, if good coins then 0 else markWeight q n coins) =
      markProbability q n (fun coins => ¬good coins) := by
    unfold markProbability
    apply sum_congr rfl
    intro coins _
    by_cases hc : good coins <;> simp [hc]
  rw [he,optimum_value_eq hO] at h
  have herr := mul_le_mul_of_nonneg_right hp hW.le
  change _ ≤ markAverage q n _ at h
  dsimp only [K] at h
  nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingValidationLaw -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

def labeledRankSet {n N : ℕ} (labels : Fin N → Fin n) (R : ℕ) : Finset (Fin n) :=
  (rankPrefix N R).image labels

def labeledValidationPool {n N : ℕ} (labels : Fin N → Fin n) (m : ℕ)
    (coins : Fin n → Bool) : Finset (Fin n) :=
  (validationPool m (coins ∘ labels)).image labels

theorem labeledRankSet_card {n N : ℕ} (labels : Fin N → Fin n)
    (hl : Function.Injective labels) (R : ℕ) :
    (labeledRankSet labels R).card = min N R := by
  rw [labeledRankSet,card_image_of_injective _ hl,rankPrefix_card]

theorem bernoulliCount_image {n N : ℕ} (labels : Fin N → Fin n)
    (hl : Function.Injective labels) (I : Finset (Fin N)) (coins : Fin n → Bool) :
    bernoulliCount coins (I.image labels) = bernoulliCount (coins ∘ labels) I := by
  unfold bernoulliCount
  rw [filter_image,card_image_of_injective _ hl]
  rfl

theorem labeledValidationPool_lower {n N m R : ℕ} (labels : Fin N → Fin n)
    (coins : Fin n → Bool)
    (hc : bernoulliCount (coins ∘ labels) (rankPrefix N R) < m) :
    labeledRankSet labels R \ trainingSample coins ⊆ labeledValidationPool labels m coins := by
  intro e he
  obtain ⟨heJ,heV⟩ := mem_sdiff.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp heJ
  apply mem_image.mpr
  refine ⟨i,validationPool_lower (coins ∘ labels) hc (mem_sdiff.mpr ⟨hi,?_⟩),rfl⟩
  simpa [validationSet,trainingSample,Function.comp_def] using heV

theorem labeledValidationPool_upper {n N m R : ℕ} (labels : Fin N → Fin n)
    (coins : Fin n → Bool)
    (hc : N ≤ R ∨ m ≤ bernoulliCount (coins ∘ labels) (rankPrefix N R)) :
    labeledValidationPool labels m coins ⊆ labeledRankSet labels R := by
  apply image_subset_image
  rcases hc with hc | hc
  · exact validationPool_upper_short _ hc
  · exact validationPool_upper _ hc

/-- The actual label-wise Bernoulli law, after any deterministic injective
ranking, has the same uniform lower-pool concentration estimate. Independence
of the ranked projection is derived through the exact image count identity;
it is not an additional hypothesis. -/
theorem labeledValidationPool_lower_failure {n N : ℕ} (labels : Fin N → Fin n)
    (hl : Function.Injective labels) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (m R : ℕ) (a : ℝ) (ha : 0 < a) (hgap : a ≤ m-q*R) :
    markProbability q n (fun coins =>
      ¬labeledRankSet labels R \ trainingSample coins ⊆ labeledValidationPool labels m coins) ≤
      q*R/a^2 := by
  let J := labeledRankSet labels R
  have hcard : (J.card : ℝ) ≤ R := by
    rw [labeledRankSet_card labels hl]
    exact_mod_cast Nat.min_le_right N R
  have hdev (coins : Fin n → Bool)
      (hbad : ¬J \ trainingSample coins ⊆ labeledValidationPool labels m coins) :
      a^2 ≤ ((bernoulliCount coins J : ℝ)-q*J.card)^2 := by
    have hc : m ≤ bernoulliCount (coins ∘ labels) (rankPrefix N R) := by
      by_contra h
      exact hbad (labeledValidationPool_lower labels coins (Nat.lt_of_not_ge h))
    have hcount : m ≤ bernoulliCount coins J := by
      simpa only [J,labeledRankSet,bernoulliCount_image labels hl] using hc
    have hcR : (m : ℝ) ≤ bernoulliCount coins J := by exact_mod_cast hcount
    have hmean := mul_le_mul_of_nonneg_left hcard hq
    have hdiff : a ≤ (bernoulliCount coins J : ℝ)-q*J.card := by linarith
    exact (sq_le_sq₀ ha.le (ha.le.trans hdiff)).mpr hdiff
  have ht := bernoulliCount_chebyshev q hq hq1 n J a ha _ hdev
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg a)
  have hm := mul_le_mul_of_nonneg_left hcard hq
  have hv : 0 ≤ (J.card : ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hq
  nlinarith [mul_nonneg hv hq]

theorem labeledValidationPool_upper_failure {n N : ℕ} (labels : Fin N → Fin n)
    (hl : Function.Injective labels) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (m R : ℕ) (a : ℝ) (ha : 0 < a) (hgap : a ≤ q*R-m) :
    markProbability q n (fun coins =>
      ¬labeledValidationPool labels m coins ⊆ labeledRankSet labels R) ≤ q*R/a^2 := by
  by_cases hshort : N ≤ R
  · have he : markProbability q n (fun coins =>
        ¬labeledValidationPool labels m coins ⊆ labeledRankSet labels R) = 0 := by
      simp [markProbability,labeledValidationPool_upper labels _ (Or.inl hshort)]
    rw [he]
    positivity
  let J := labeledRankSet labels R
  have hcard : J.card = R := by
    rw [labeledRankSet_card labels hl,Nat.min_eq_right (by omega)]
  have hdev (coins : Fin n → Bool)
      (hbad : ¬labeledValidationPool labels m coins ⊆ J) :
      a^2 ≤ ((bernoulliCount coins J : ℝ)-q*J.card)^2 := by
    have hc : bernoulliCount (coins ∘ labels) (rankPrefix N R) < m := by
      by_contra h
      exact hbad (labeledValidationPool_upper labels coins (Or.inr (Nat.le_of_not_gt h)))
    have hcount : bernoulliCount coins J < m := by
      simpa only [J,labeledRankSet,bernoulliCount_image labels hl] using hc
    have hcR : (bernoulliCount coins J : ℝ) ≤ m := by exact_mod_cast hcount.le
    rw [hcard]
    have hdiff : a ≤ q*R-(bernoulliCount coins J : ℝ) := by linarith
    have hs := (sq_le_sq₀ ha.le (ha.le.trans hdiff)).mpr hdiff
    nlinarith
  have ht := bernoulliCount_chebyshev q hq hq1 n J a ha _ hdev
  rw [hcard] at ht
  apply ht.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg a)
  have hv : 0 ≤ (R : ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hq
  nlinarith [mul_nonneg hv hq]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingRetention -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- The ranked validation pool with the actual greedy training base. Both
inputs are original-label coin masks, so its law is independent of the
sample-dependent ranking length. -/
noncomputable def trainingRankedPool {n : ℕ} (f : Objective n) (k m : ℕ)
    (sample validation : Fin n → Bool) : Finset (Fin n) :=
  labeledValidationPool (trainingRankLabel f (trainingSample sample) (trainingBase f k sample))
    m validation

theorem training_validation_retention {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (sample : Fin n → Bool) (m R : ℕ) (q a : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hgap : a ≤ m-q*R) :
    f ((O \ trainingSample sample) ∩
        trainingRankSet f (trainingSample sample) (trainingBase f k sample) R) -
      (q+q*R/a^2)*f O ≤
      markAverage q n (fun validation => f (O ∩ trainingRankedPool f k m sample validation)) := by
  let labels := trainingRankLabel f (trainingSample sample) (trainingBase f k sample)
  let J := labeledRankSet labels R
  let Z := (O \ trainingSample sample) ∩ J
  let good := fun validation =>
    J \ trainingSample validation ⊆ labeledValidationPool labels m validation
  have hZO : Z ⊆ O := inter_subset_left.trans sdiff_subset
  have h := finite_validation_retention hf hn hO Z hZO
    (markWeight q n) (markWeight_nonnegative q hq hq1 n)
    (by simpa [markAverage] using markAverage_const q n 1)
    trainingSample (fun validation => O ∩ trainingRankedPool f k m sample validation)
    (fun _ => inter_subset_left) q hq (fun e => (trainingSample_marginal q e).le)
    good (by
      intro validation hg e he
      obtain ⟨heZ,heV⟩ := mem_sdiff.mp he
      exact mem_inter.mpr ⟨hZO heZ,hg (mem_sdiff.mpr ⟨(mem_inter.mp heZ).2,heV⟩)⟩)
  have hp := labeledValidationPool_lower_failure labels
    (trainingRankLabel_injective f _ _) q hq hq1 m R a ha hgap
  have he : (∑ validation, if good validation then 0 else markWeight q n validation) =
      markProbability q n (fun validation => ¬good validation) := by
    unfold markProbability
    apply sum_congr rfl
    intro validation _
    by_cases hg : good validation <;> simp [hg]
  rw [he] at h
  have herr := mul_le_mul_of_nonneg_right hp (hn O)
  have hz := mul_le_mul_of_nonneg_left
    (hO.2 Z ((card_le_card hZO).trans hO.1)) hq
  change _ ≤ markAverage q n _ at h
  change f Z - (q+q*R/a^2)*f O ≤ _
  nlinarith

/-- The finite value guarantee of `lem:retention` under the original-label
independent training and validation Bernoulli laws. The greedy scan, top-R
cutoff, and validation-pool concentration are all discharged; the explicit
remaining numeric gaps concern only scalar parameters, uniformly in n and f.
The policy's timestamp conditioning is a separate transport obligation. -/
theorem training_retention {n k : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) {O : Finset (Fin n)} (hO : IsOptimum k f O)
    (hW : 0 < optimum k f) (hk : 0 < k) (m R : ℕ)
    (η ρ ε q a : ℝ) (hη : 0 < η) (hη1 : η < 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 < a) (hvalidation : a ≤ m-q*R)
    (hgap1 : 0 < 1-η-trainingRelativeDeviation k)
    (hgap2 : 1-η+trainingRelativeDeviation k < ρ-ε-trainingRelativeDeviation k/η)
    (hR : (ρ-ε)*(k : ℝ) ≤ R) :
    (1-2*η-(1+retentionScanFactor η ρ (trainingRelativeDeviation k) ε)*excess k f -
      q-2*trainingFailure ((⌈3/η⌉₊ : ℝ)+1) η k-q*R/a^2)*optimum k f ≤
      markAverage η n (fun sample => markAverage q n
        (fun validation => f (O ∩ trainingRankedPool f k m sample validation))) := by
  have ht := training_fixed_pool_retention hf hn hO hW hk R η ρ ε hη hη1 hgap1 hgap2 hR
  have hv := markAverage_mono η hη.le hη1.le n _ _
    (fun sample => training_validation_retention hf hn hO sample m R q a hq hq1 ha hvalidation)
  have he : markAverage η n (fun sample =>
      f ((O \ trainingSample sample) ∩
        trainingRankSet f (trainingSample sample) (trainingBase f k sample) R) -
      (q+q*R/a^2)*f O) =
    markAverage η n (fun sample =>
      f ((O \ trainingSample sample) ∩
        trainingRankSet f (trainingSample sample) (trainingBase f k sample) R)) -
      (q+q*R/a^2)*f O := by
    simp only [markAverage,mul_sub,sum_sub_distrib,← sum_mul]
    have hw : ∑ sample : Fin n → Bool, markWeight η n sample = 1 := by
      simpa [markAverage] using markAverage_const η n 1
    rw [hw,one_mul]
  rw [he,optimum_value_eq hO] at hv
  nlinarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingValidationRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

noncomputable def trainingRankWidth (k : ℕ) : ℝ := (k : ℝ)^(-(1/8 : ℝ))
noncomputable def trainingRankMinus (ρ : ℝ) (k : ℕ) : ℕ :=
  ⌊(ρ-trainingRankWidth k)*(k : ℝ)⌋₊
noncomputable def trainingRankPlus (ρ : ℝ) (k : ℕ) : ℕ :=
  ⌊(ρ+trainingRankWidth k)*(k : ℝ)⌋₊
noncomputable def trainingRankError (k : ℕ) : ℝ := trainingRankWidth k+1/(k : ℝ)
noncomputable def trainingValidationDeviation (k : ℕ) : ℝ := (k : ℝ)^(5/8 : ℝ)/2

theorem trainingRankWidth_tendsto : Tendsto trainingRankWidth atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

theorem trainingRankError_tendsto : Tendsto trainingRankError atTop (𝓝 0) := by
  change Tendsto (fun k => trainingRankWidth k+1/(k : ℝ)) atTop (𝓝 0)
  simpa only [add_zero] using
    trainingRankWidth_tendsto.add tendsto_one_div_atTop_nhds_zero_nat

theorem trainingRankMinus_lower (ρ : ℝ) {k : ℕ} (hk : 0 < k) :
    (ρ-trainingRankError k)*(k : ℝ) ≤ trainingRankMinus ρ k := by
  have h := (Nat.sub_one_lt_floor ((ρ-trainingRankWidth k)*(k : ℝ))).le
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have he : (ρ-trainingRankError k)*(k : ℝ) = (ρ-trainingRankWidth k)*(k : ℝ)-1 := by
    unfold trainingRankError
    field_simp
    <;> ring
  rw [he]
  exact h

theorem trainingValidation_signal {k : ℕ} (hk : 0 < k) :
    validationFraction k * trainingRankWidth k * (k : ℝ) = (k : ℝ)^(5/8 : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  change (k : ℝ)^(-(1/4 : ℝ))*(k : ℝ)^(-(1/8 : ℝ))*(k : ℝ) = _
  calc
    _ = (k : ℝ)^(-(1/4 : ℝ))*(k : ℝ)^(-(1/8 : ℝ))*(k : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
    _ = (k : ℝ)^((-(1/4 : ℝ)) + (-(1/8 : ℝ)) + 1) := by
      rw [← Real.rpow_add hkR,← Real.rpow_add hkR]
    _ = _ := by norm_num

/-- Both floor effects are explicit in the validation mean gaps. -/
theorem trainingValidation_rank_gaps (ρ : ℝ) {k : ℕ} (hk : 0 < k)
    (hρ : trainingRankWidth k ≤ ρ) (hq1 : validationFraction k ≤ 1)
    (hsignal : 2 ≤ (k : ℝ)^(5/8 : ℝ)) :
    trainingValidationDeviation k ≤
        (⌊validationFraction k*ρ*(k : ℝ)⌋₊ : ℝ)-validationFraction k*trainingRankMinus ρ k ∧
    trainingValidationDeviation k ≤
        validationFraction k*trainingRankPlus ρ k-(⌊validationFraction k*ρ*(k : ℝ)⌋₊ : ℝ) := by
  have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
  have hs : 0 ≤ trainingRankWidth k := by unfold trainingRankWidth; positivity
  have hρ0 : 0 ≤ ρ := hs.trans hρ
  have hkm : 0 ≤ (ρ-trainingRankWidth k)*(k : ℝ) := mul_nonneg (sub_nonneg.mpr hρ) (Nat.cast_nonneg _)
  have hkmul : 0 ≤ validationFraction k*ρ*(k : ℝ) := by positivity
  have hmlow := (Nat.sub_one_lt_floor (validationFraction k*ρ*(k : ℝ))).le
  have hmhigh := Nat.floor_le hkmul
  have hrmlow := Nat.floor_le hkm
  have hrphigh := (Nat.sub_one_lt_floor ((ρ+trainingRankWidth k)*(k : ℝ))).le
  have hrm := mul_le_mul_of_nonneg_left hrmlow hq
  have hrp := mul_le_mul_of_nonneg_left hrphigh hq
  have hsig := trainingValidation_signal hk
  change _ ≤ _ - validationFraction k * (⌊(ρ-trainingRankWidth k)*(k : ℝ)⌋₊ : ℝ) ∧
    _ ≤ validationFraction k * (⌊(ρ+trainingRankWidth k)*(k : ℝ)⌋₊ : ℝ) - _
  unfold trainingValidationDeviation
  constructor <;> nlinarith

theorem eventually_trainingValidation_rank_gaps (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop,
      0 < trainingValidationDeviation k ∧
      trainingValidationDeviation k ≤
        (⌊validationFraction k*ρ*(k : ℝ)⌋₊ : ℝ)-validationFraction k*trainingRankMinus ρ k ∧
      trainingValidationDeviation k ≤
        validationFraction k*trainingRankPlus ρ k-(⌊validationFraction k*ρ*(k : ℝ)⌋₊ : ℝ) := by
  have hw := trainingRankWidth_tendsto.eventually (ge_mem_nhds hρ)
  have hq := validationFraction_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  have ht : Tendsto (fun k : ℕ => (k : ℝ)^(5/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hw,hq,ht.eventually (eventually_ge_atTop 2)] with k hk hw hq ht
  have hk0 : 0 < k := by omega
  refine ⟨?_,trainingValidation_rank_gaps ρ hk0 hw hq ht⟩
  unfold trainingValidationDeviation
  positivity

theorem trainingValidation_ratio {k : ℕ} (hk : 0 < k) :
    validationFraction k*(k : ℝ)/(trainingValidationDeviation k)^2 =
      4*(k : ℝ)^(-(1/2 : ℝ)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hn : validationFraction k*(k : ℝ) = (k : ℝ)^(3/4 : ℝ) := by
    unfold validationFraction
    calc
      _ = (k : ℝ)^(-(1/4 : ℝ))*(k : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
      _ = (k : ℝ)^((-(1/4 : ℝ))+1) := (Real.rpow_add hkR _ _).symm
      _ = _ := by norm_num
  have hd : (trainingValidationDeviation k)^2 = (k : ℝ)^(5/4 : ℝ)/4 := by
    unfold trainingValidationDeviation
    rw [div_pow,← Real.rpow_natCast,← Real.rpow_mul hkR.le]
    norm_num
  rw [hn,hd]
  calc
    _ = 4*((k : ℝ)^(3/4 : ℝ)/(k : ℝ)^(5/4 : ℝ)) := by ring
    _ = 4*(k : ℝ)^((3/4 : ℝ)-(5/4 : ℝ)) := by rw [← Real.rpow_sub hkR]
    _ = _ := by norm_num

noncomputable def trainingValidationFailure (ρ : ℝ) (k : ℕ) : ℝ :=
  validationFraction k * trainingRankPlus ρ k / (trainingValidationDeviation k)^2

theorem trainingValidationFailure_nonnegative (ρ : ℝ) (k : ℕ) :
    0 ≤ trainingValidationFailure ρ k := by
  unfold trainingValidationFailure validationFraction
  positivity

/-- The validation sandwich error is O(k^(-1/2)) under the paper's exact
floor ranks and has no dependence on the universe or objective. -/
theorem trainingValidationFailure_bound (ρ : ℝ) (hρ : 0 ≤ ρ) {k : ℕ} (hk : 0 < k)
    (hs : trainingRankWidth k ≤ 1) :
    trainingValidationFailure ρ k ≤ 4*(ρ+1)*(k : ℝ)^(-(1/2 : ℝ)) := by
  have hwidth : 0 ≤ trainingRankWidth k := by unfold trainingRankWidth; positivity
  have hrank : (trainingRankPlus ρ k : ℝ) ≤ (ρ+1)*(k : ℝ) := by
    exact (Nat.floor_le (mul_nonneg (add_nonneg hρ hwidth) (Nat.cast_nonneg k))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k))
  have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
  have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrank hq)
    (sq_nonneg (trainingValidationDeviation k))
  unfold trainingValidationFailure
  refine h.trans_eq ?_
  calc
    _ = (ρ+1)*(validationFraction k*(k : ℝ)/(trainingValidationDeviation k)^2) := by ring
    _ = _ := by rw [trainingValidation_ratio hk]; ring

theorem trainingValidationFailure_tendsto (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Tendsto (trainingValidationFailure ρ) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hb : Tendsto (fun k : ℕ => 4*(ρ+1)*(k : ℝ)^(-(1/2 : ℝ))) atTop (𝓝 0) := by
    simpa using hp.const_mul (4*(ρ+1))
  apply squeeze_zero' (Eventually.of_forall (trainingValidationFailure_nonnegative ρ)) ?_ hb
  have hs := trainingRankWidth_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 1,hs] with k hk hs
  exact trainingValidationFailure_bound ρ hρ (by omega) hs

theorem trainingRankMinus_le_plus (ρ : ℝ) (k : ℕ) :
    trainingRankMinus ρ k ≤ trainingRankPlus ρ k := by
  apply Nat.floor_mono
  have hs : 0 ≤ trainingRankWidth k := by unfold trainingRankWidth; positivity
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)

theorem eventually_validationRank_positive :
    ∀ᶠ k : ℕ in atTop, 0 < validationRank k := by
  filter_upwards [eventually_trainingValidation_rank_gaps Constants.rho
    (by norm_num [Constants.rho])] with k hk
  have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
  have hc : 0 ≤ validationFraction k*(trainingRankMinus Constants.rho k : ℝ) :=
    mul_nonneg hq (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) < ⌊validationFraction k*Constants.rho*(k : ℝ)⌋₊ := by
    linarith [hk.1,hk.2.1]
  exact_mod_cast hpos

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingUniformRetention -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

noncomputable def trainingRetentionError (η ρ : ℝ) (k : ℕ) : ℝ :=
  |retentionScanFactor η ρ (trainingRelativeDeviation k) (trainingRankError k) -
    max 1 ((1-η)^2/(η*ρ))| + validationFraction k +
    2*trainingFailure ((⌈3/η⌉₊ : ℝ)+1) η k + trainingValidationFailure ρ k

theorem trainingRetentionError_nonnegative (η ρ : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ) :
    0 ≤ trainingRetentionError η ρ k := by
  unfold trainingRetentionError trainingFailure validationFraction
  have hv := trainingValidationFailure_nonnegative ρ k
  have hh : 0 ≤ 1-η := by linarith
  positivity

theorem trainingRetentionError_tendsto (η ρ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1-η < ρ) : Tendsto (trainingRetentionError η ρ) atTop (𝓝 0) := by
  have hK := retentionScanFactor_tendsto η ρ hη hη1 hρ
    trainingRelativeDeviation trainingRankError
    trainingRelativeDeviation_tendsto trainingRankError_tendsto
  have hD := (hK.sub_const (max 1 ((1-η)^2/(η*ρ)))).abs
  have h := ((hD.add validationFraction_tendsto).add
    ((trainingFailure_tendsto ((⌈3/η⌉₊ : ℝ)+1) η).const_mul 2)).add
      (trainingValidationFailure_tendsto ρ (by linarith))
  change Tendsto (fun k => |retentionScanFactor η ρ (trainingRelativeDeviation k) (trainingRankError k) -
    max 1 ((1-η)^2/(η*ρ))| + validationFraction k +
    2*trainingFailure ((⌈3/η⌉₊ : ℝ)+1) η k + trainingValidationFailure ρ k) atTop (𝓝 0)
  simpa using h

theorem eventually_training_scan_gaps (η ρ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1-η < ρ) :
    ∀ᶠ k : ℕ in atTop,
      0 < 1-η-trainingRelativeDeviation k ∧
      1-η+trainingRelativeDeviation k <
        ρ-trainingRankError k-trainingRelativeDeviation k/η := by
  have h1 : Tendsto (fun k => 1-η-trainingRelativeDeviation k) atTop (𝓝 (1-η)) := by
    simpa using (tendsto_const_nhds (x := 1-η)).sub trainingRelativeDeviation_tendsto
  have h2 : Tendsto (fun k =>
      ρ-trainingRankError k-trainingRelativeDeviation k/η-(1-η+trainingRelativeDeviation k))
      atTop (𝓝 (ρ-(1-η))) := by
    have h := (((tendsto_const_nhds (x := ρ)).sub trainingRankError_tendsto).sub
      (trainingRelativeDeviation_tendsto.div_const η)).sub
        ((tendsto_const_nhds (x := 1-η)).add trainingRelativeDeviation_tendsto)
    simpa using h
  filter_upwards [h1.eventually (lt_mem_nhds (by linarith : (0:ℝ) < 1-η)),
    h2.eventually (lt_mem_nhds (by linarith : (0:ℝ) < ρ-(1-η)))] with k hk1 hk2
  exact ⟨hk1,by linarith⟩

/-- Uniform asymptotic retention for the explicit greedy/ranked Bernoulli
implementation. For all sufficiently large budgets the error depends only
on k and the fixed scalar parameters; the universe and objective are arbitrary.
The expected value is still expressed in two original-label independent coin
masks. Its identification with the timestamp policy is a separate theorem. -/
theorem training_uniform_retention (η ρ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1-η < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n), Submodular f → Nonnegative f →
      ∀ O : Finset (Fin n), IsOptimum k f O → 0 < optimum k f →
      (1-2*η-(1+max 1 ((1-η)^2/(η*ρ)))*excess k f-trainingRetentionError η ρ k)*optimum k f ≤
        markAverage η n (fun sample => markAverage (validationFraction k) n
          (fun validation => f (O ∩ trainingRankedPool f k
            ⌊validationFraction k*ρ*(k : ℝ)⌋₊ sample validation))) := by
  have hρ0 : 0 < ρ := by linarith
  have hq1 := validationFraction_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [eventually_ge_atTop 1,hq1,eventually_trainingValidation_rank_gaps ρ hρ0,
    eventually_training_scan_gaps η ρ hη hη1 hρ] with k hk hq1 hvalidation hgaps
  intro n f hf hn O hO hW
  have hk0 : 0 < k := by omega
  have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
  have ht := training_retention hf hn hO hW hk0
    ⌊validationFraction k*ρ*(k : ℝ)⌋₊ (trainingRankMinus ρ k)
    η ρ (trainingRankError k) (validationFraction k) (trainingValidationDeviation k)
    hη hη1 hq hq1 hvalidation.1 hvalidation.2.1 hgaps.1 hgaps.2
    (trainingRankMinus_lower ρ hk0)
  have hRank : (trainingRankMinus ρ k : ℝ) ≤ trainingRankPlus ρ k := by
    exact_mod_cast trainingRankMinus_le_plus ρ k
  have hPool := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRank hq)
    (sq_nonneg (trainingValidationDeviation k))
  change validationFraction k*(trainingRankMinus ρ k : ℝ)/(trainingValidationDeviation k)^2 ≤
    trainingValidationFailure ρ k at hPool
  have hd := excess_bounds f hn hW
  let K := retentionScanFactor η ρ (trainingRelativeDeviation k) (trainingRankError k)
  let K0 := max 1 ((1-η)^2/(η*ρ))
  have habs : K-K0 ≤ |K-K0| := le_abs_self _
  have hmul := mul_le_mul_of_nonneg_right habs hd.1
  have hunit := mul_le_mul_of_nonneg_left hd.2 (abs_nonneg (K-K0))
  have hcoeff : 1-2*η-(1+K0)*excess k f-trainingRetentionError η ρ k ≤
      1-2*η-(1+K)*excess k f-validationFraction k-
      2*trainingFailure ((⌈3/η⌉₊ : ℝ)+1) η k-
      validationFraction k*(trainingRankMinus ρ k : ℝ)/(trainingValidationDeviation k)^2 := by
    unfold trainingRetentionError
    change _ ≤ _ at hmul hunit
    dsimp only [K,K0] at *
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcoeff hW.le).trans ht

/-- The same uniform estimate includes zero-optimum instances, by
nonnegativity of the actual finite expectation. -/
theorem training_uniform_retention_all (η ρ : ℝ) (hη : 0 < η) (hη1 : η < 1)
    (hρ : 1-η < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n), Submodular f → Nonnegative f →
      ∀ O : Finset (Fin n), IsOptimum k f O →
      (1-2*η-(1+max 1 ((1-η)^2/(η*ρ)))*excess k f-trainingRetentionError η ρ k)*optimum k f ≤
        markAverage η n (fun sample => markAverage (validationFraction k) n
          (fun validation => f (O ∩ trainingRankedPool f k
            ⌊validationFraction k*ρ*(k : ℝ)⌋₊ sample validation))) := by
  have hq1 := validationFraction_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [training_uniform_retention η ρ hη hη1 hρ,hq1] with k hk hq1
  intro n f hf hn O hO
  by_cases hW : 0 < optimum k f
  · exact hk n f hf hn O hO hW
  · have hnonneg : 0 ≤ optimum k f := by rw [← optimum_value_eq hO]; exact hn O
    have hzero : optimum k f = 0 := le_antisymm (le_of_not_gt hW) hnonneg
    rw [hzero,mul_zero]
    have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
    have h := markAverage_mono η hη.le hη1.le n (fun _ => 0)
      (fun sample => markAverage (validationFraction k) n (fun validation =>
        f (O ∩ trainingRankedPool f k ⌊validationFraction k*ρ*(k : ℝ)⌋₊ sample validation))) (by
      intro sample
      have hv := markAverage_mono (validationFraction k) hq hq1 n (fun _ => 0)
        (fun validation => f (O ∩ trainingRankedPool f k
          ⌊validationFraction k*ρ*(k : ℝ)⌋₊ sample validation)) (fun validation => hn _)
      simpa only [markAverage_const] using hv)
    simpa only [markAverage_const] using h

theorem certified_training_retention :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n), Submodular f → Nonnegative f →
      ∀ O : Finset (Fin n), IsOptimum k f O →
      (1-2*Constants.eta-(1+Constants.K)*excess k f-
        trainingRetentionError Constants.eta Constants.rho k)*optimum k f ≤
        markAverage Constants.eta n (fun sample => markAverage (validationFraction k) n
          (fun validation => f (O ∩ trainingRankedPool f k (validationRank k) sample validation))) := by
  have hK : max 1 ((1-Constants.eta)^2/(Constants.eta*Constants.rho)) = Constants.K := by
    rw [Constants.K,mul_comm Constants.rho Constants.eta]
  have h := training_uniform_retention_all Constants.eta Constants.rho
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
    (by norm_num [Constants.eta,Constants.rho])
  simpa only [hK,validationRank] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedFinalRates -/
section
namespace SubmodularSecretary.BeyondMain
open Filter
open scoped Topology

/-- Uniform total pruned-branch error: training retention, fixed-pool live
analysis, hard-cap loss, and the validation/exceptional bad-mask probabilities.
Every summand depends only on the budget. -/
noncomputable def prunedFinalError (k : ℕ) : ℝ :=
  Constants.g*trainingRetentionError Constants.eta Constants.rho k +
  prunedGoodPoolError 10 (trainingRankWidth k) k +
  11*trainingFailure 10 Constants.t1 k +
  Constants.g*(trainingValidationFailure Constants.rho k +
    (1-Constants.eta)^⌊Real.sqrt (k : ℝ)⌋₊)

theorem prunedFinalError_nonnegative (k : ℕ) : 0 ≤ prunedFinalError k := by
  have heta : 0 ≤ Constants.eta := by norm_num [Constants.eta]
  have heta1 : Constants.eta ≤ 1 := by norm_num [Constants.eta]
  have hretain := trainingRetentionError_nonnegative Constants.eta Constants.rho heta heta1 k
  have hpool := prunedGoodPoolError_nonnegative 10 k (trainingRankWidth k)
    (by unfold trainingRankWidth; positivity)
  have hvalidate := trainingValidationFailure_nonnegative Constants.rho k
  have hfail : 0 ≤ trainingFailure 10 Constants.t1 k := by
    unfold trainingFailure
    norm_num [Constants.t1]
    positivity
  have hg : 0 ≤ Constants.g := by
    have hc := Constants.c_bounds.2
    unfold Constants.g
    norm_num [Constants.t2] at ⊢
    linarith
  have hex : 0 ≤ (1-Constants.eta)^⌊Real.sqrt (k : ℝ)⌋₊ :=
    pow_nonneg (sub_nonneg.mpr heta1) _
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hg hretain) hpool)
    (mul_nonneg (by norm_num) hfail)) (mul_nonneg hg (add_nonneg hvalidate hex))

theorem prunedFinalError_tendsto : Tendsto prunedFinalError atTop (𝓝 0) := by
  have hr := (trainingRetentionError_tendsto Constants.eta Constants.rho
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
    (by norm_num [Constants.eta,Constants.rho])).const_mul Constants.g
  have hp := prunedGoodPoolError_tendsto 10 trainingRankWidth trainingRankWidth_tendsto
  have hc := (trainingFailure_tendsto 10 Constants.t1).const_mul 11
  have hv := trainingValidationFailure_tendsto Constants.rho (by norm_num [Constants.rho])
  have he := exceptionalFailure_tendsto Constants.eta
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
  change Tendsto (fun k => Constants.g*trainingRetentionError Constants.eta Constants.rho k +
    prunedGoodPoolError 10 (trainingRankWidth k) k + 11*trainingFailure 10 Constants.t1 k +
    Constants.g*(trainingValidationFailure Constants.rho k +
      (1-Constants.eta)^⌊Real.sqrt (k : ℝ)⌋₊)) atTop (𝓝 0)
  simpa only [mul_zero,add_zero] using ((hr.add hp).add hc).add ((hv.add he).const_mul Constants.g)

/-- All scalar prerequisites for the actual pruned policy hold past a single
instance-independent budget threshold. -/
theorem eventually_pruned_final_parameters : ∀ᶠ k : ℕ in atTop,
    2 ≤ k ∧ 0 < validationRank k ∧ 0 < validationFraction k ∧
      validationFraction k < 1 ∧ trainingRankWidth k ≤ 1 ∧
      prunedLambda k ≤ Real.log (3/2) ∧
      (Constants.rho+trainingRankWidth k)*Constants.t1 +
        Constants.sigma*(Constants.t2-Constants.t1) + trainingDeviation k/(k : ℝ) +
        2*(epochWidth k : ℝ)/(k : ℝ) + 1/(k : ℝ) < 1 := by
  have hq := validationFraction_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hw := trainingRankWidth_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hl := prunedLambda_tendsto.eventually
    (ge_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 3/2)))
  have hb := eventually_pruned_budget_margin trainingRankWidth trainingRelativeDeviation
    trainingRankWidth_tendsto trainingRelativeDeviation_tendsto
  filter_upwards [eventually_ge_atTop 2,eventually_validationRank_positive,hq,hw,hl,hb]
    with k hk hm hq hw hl hb
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hq0 : 0 < validationFraction k := by unfold validationFraction; positivity
  exact ⟨hk,hm,hq0,hq,hw,hl,hb⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingPoolBridge -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem rankedValidationKeys_nodup {n : ℕ} (keys : List (PrunedKey n)) (hd : keys.Nodup)
    (b : Fin keys.length → Bool) : (rankedValidationKeys keys b).Nodup := by
  apply List.Nodup.map _ (nodup_toList _)
  intro i j he
  exact Fin.ext (hd.eq_of_getElem_eq i.isLt j.isLt he)

/-- A convenient execution invariant: no duplicate validation keys and the
correct membership characterization suffice to recover the sorted-rank law.
No assertion about the order of validation arrivals is required. -/
theorem trainingValidationKeys_perm {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (actual : List (PrunedKey n)) (hd : actual.Nodup)
    (hmem : ∀ a, a ∈ actual ↔ a.2 ∉ trainingSample sample ∧ validation a.2 = true ∧
      0 < a.1 ∧ a.1 = f (insert a.2 (trainingBase f k sample))-f (trainingBase f k sample)) :
    actual.Perm (rankedValidationKeys
      (trainingRanking f (trainingSample sample) (trainingBase f k sample))
      (validation ∘ trainingRankLabel f (trainingSample sample) (trainingBase f k sample))) := by
  apply (List.perm_ext_iff_of_nodup hd (rankedValidationKeys_nodup _ (trainingRanking_nodup f _ _) _)).mpr
  intro a
  rw [hmem]
  constructor
  · rintro ⟨haS,hav,ha0,hascore⟩
    have hm : a ∈ trainingRanking f (trainingSample sample) (trainingBase f k sample) :=
      (mem_trainingRanking f _ _ a).mpr ⟨haS,ha0,hascore⟩
    obtain ⟨j,hj,hkey⟩ := List.mem_iff_getElem.mp hm
    let i : Fin (trainingRanking f (trainingSample sample) (trainingBase f k sample)).length := ⟨j,hj⟩
    apply List.mem_map.mpr
    refine ⟨i,?_,hkey⟩
    have hie : trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i = a.2 :=
      congrArg Prod.snd hkey
    simp [validationSet,Function.comp_def,hie,hav]
  · intro ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have hip := trainingRankLabel_properties f (trainingSample sample) (trainingBase f k sample) i
    have hv : validation (trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i) = true := by
      simpa [validationSet,Function.comp_def] using hi
    exact ⟨hip.1,hv,hip.2⟩

theorem trainingRankedPool_index {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (actual : List (PrunedKey n))
    (hp : actual.Perm (rankedValidationKeys
      (trainingRanking f (trainingSample sample) (trainingBase f k sample))
      (validation ∘ trainingRankLabel f (trainingSample sample) (trainingBase f k sample))))
    (hm : 0 < validationRank k)
    (i : Fin (trainingRanking f (trainingSample sample) (trainingBase f k sample)).length) :
    trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i ∈
      trainingRankedPool f k (validationRank k) sample validation ↔
    validation (trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i) = false ∧
      match validationThreshold k actual with
      | none => True
      | some threshold => keyLess threshold
          (f (insert (trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i)
            (trainingBase f k sample))-f (trainingBase f k sample),
            trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i) := by
  have h := rankedValidation_pool_iff _ (trainingRanking_sorted f _ _)
    (trainingRanking_nodup f _ _) _ k hm actual hp i
  have hi := trainingRankLabel_properties f (trainingSample sample) (trainingBase f k sample) i
  have hkey : (trainingRanking f (trainingSample sample) (trainingBase f k sample))[i.val] =
      (f (insert (trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i)
        (trainingBase f k sample))-f (trainingBase f k sample),
        trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i) :=
    Prod.ext hi.2.2 rfl
  have himage : trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i ∈
      trainingRankedPool f k (validationRank k) sample validation ↔
      i ∈ validationPool (validationRank k)
        (validation ∘ trainingRankLabel f (trainingSample sample) (trainingBase f k sample)) := by
    constructor
    · intro he
      obtain ⟨j,hj,hji⟩ := mem_image.mp he
      have heq := trainingRankLabel_injective f (trainingSample sample) (trainingBase f k sample) hji
      simpa only [heq] using hj
    · intro he
      exact mem_image.mpr ⟨i,he,rfl⟩
  apply himage.trans
  cases ht : validationThreshold k actual <;> simpa [ht,hkey,Function.comp_apply] using h.symm

/-- The finite ranked pool is exactly the actual positive-key threshold test
on elements outside both training and validation, whenever the recorded
validation list has the proved execution membership invariant. -/
theorem trainingRankedPool_actual_iff {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (actual : List (PrunedKey n)) (hd : actual.Nodup)
    (hmem : ∀ a, a ∈ actual ↔ a.2 ∉ trainingSample sample ∧ validation a.2 = true ∧
      0 < a.1 ∧ a.1 = f (insert a.2 (trainingBase f k sample))-f (trainingBase f k sample))
    (hm : 0 < validationRank k) (e : Fin n) :
    e ∈ trainingRankedPool f k (validationRank k) sample validation ↔
      e ∉ trainingSample sample ∧ validation e = false ∧
      0 < f (insert e (trainingBase f k sample))-f (trainingBase f k sample) ∧
      match validationThreshold k actual with
      | none => True
      | some threshold => keyLess threshold
          (f (insert e (trainingBase f k sample))-f (trainingBase f k sample),e) := by
  have hp := trainingValidationKeys_perm f sample validation actual hd hmem
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hprops := trainingRankLabel_properties f (trainingSample sample) (trainingBase f k sample) i
    have hkey := (trainingRankedPool_index f sample validation actual hp hm i).mp
      (mem_image.mpr ⟨i,hi,rfl⟩)
    exact ⟨hprops.1,hkey.1,by simpa only [← hprops.2.2] using hprops.2.1,hkey.2⟩
  · rintro ⟨heS,hev,hepos,hekey⟩
    have hpositive : (f (insert e (trainingBase f k sample))-f (trainingBase f k sample),e) ∈
        trainingRanking f (trainingSample sample) (trainingBase f k sample) :=
      (mem_trainingRanking f _ _ _).mpr ⟨heS,hepos,rfl⟩
    obtain ⟨j,hj,hjkey⟩ := List.mem_iff_getElem.mp hpositive
    let i : Fin (trainingRanking f (trainingSample sample) (trainingBase f k sample)).length := ⟨j,hj⟩
    have hie : trainingRankLabel f (trainingSample sample) (trainingBase f k sample) i = e :=
      congrArg Prod.snd hjkey
    have h := trainingRankedPool_index f sample validation actual hp hm i
    rw [hie] at h
    exact h.mpr ⟨hev,hekey⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedValidationExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedValidationKeys {n : ℕ} (f : Objective n) (B : Finset (Fin n)) :
    List (PrunedKey n) → List (Fin n) → List (PrunedKey n)
  | keys, [] => keys
  | keys, e::l => prunedValidationKeys f B
      (if 0 < f (insert e B)-f B then (f (insert e B)-f B,e)::keys else keys) l

/-- In the validation phase, the implemented oracle queries only add a
positive frozen marginal key. All live-state fields remain unchanged. -/
theorem prunedObserve_validation {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hv : raw < validationEnd k) (hb : s.memory.base ⊆ s.seen)
    (hc : s.memory.baseValue = f s.memory.base) :
    prunedUncappedObserveAt k f raw s e =
      {s with memory := {s.memory with validation := (if 0 < f (insert e s.memory.base)-f s.memory.base then (f (insert e s.memory.base)-f s.memory.base,e)::s.memory.validation else s.memory.validation)}, seen := insert e s.seen} := by
  have hs : insert e s.memory.base ∩ insert e s.seen = insert e s.memory.base :=
    inter_eq_left.mpr (insert_subset_insert e hb)
  simp only [prunedUncappedObserveAt, prunedObserveProgram, QueryProgram.eval,
    hv, ↓reduceIte, Bool.false_eq_true, hc, hs]

/-- Exact validation-list construction by the actual observation program;
the full state equality includes the frozen base, empty queue and cached value. -/
theorem pruned_validation_fold {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : ∀ item ∈ l, item.1 < validationEnd k)
    (hb : s.memory.base ⊆ s.seen) (hc : s.memory.baseValue = f s.memory.base) :
    prunedObserveRunList k f s l =
      {s with memory := {s.memory with validation := (prunedValidationKeys f s.memory.base s.memory.validation (l.map Prod.snd))}, seen := s.seen ∪ (l.map Prod.snd).toFinset} := by
  induction l generalizing s with
  | nil =>
    simp only [prunedObserveRunList, List.foldl_nil, List.map_nil, List.toFinset_nil, union_empty, prunedValidationKeys]
    cases s; rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    change prunedObserveRunList k f (prunedUncappedObserveAt k f raw s e) l = _
    let next : ExecutionState (prunedQueryPolicy n k).toPolicy :=
      {s with memory := {s.memory with validation := (if 0 < f (insert e s.memory.base)-f s.memory.base then (f (insert e s.memory.base)-f s.memory.base,e)::s.memory.validation else s.memory.validation)}, seen := insert e s.seen}
    have heq : prunedUncappedObserveAt k f raw s e = next :=
      prunedObserve_validation k f raw s e (ht (raw,e) (by simp)) hb hc
    rw [heq, ih next (fun item hi => ht item (List.mem_cons_of_mem _ hi))
      (show next.memory.base ⊆ next.seen from hb.trans (subset_insert _ _))
      (show next.memory.baseValue = f next.memory.base from hc)]
    simp only [next, List.map_cons, prunedValidationKeys, List.toFinset_cons, insert_union, union_insert]

theorem prunedValidationKeys_eq {n : ℕ} (f : Objective n) (B : Finset (Fin n))
    (keys : List (PrunedKey n)) (l : List (Fin n)) :
    prunedValidationKeys f B keys l =
      ((l.filter (fun e => decide (0 < f (insert e B)-f B))).reverse.map
        (fun e => (f (insert e B)-f B,e))) ++ keys := by
  induction l generalizing keys with
  | nil => rfl
  | cons e l ih =>
    by_cases he : 0 < f (insert e B)-f B <;>
      simp only [prunedValidationKeys, List.filter_cons, he, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.singleton_append, List.append_assoc]

theorem prunedValidationKeys_nodup {n : ℕ} (f : Objective n) (B : Finset (Fin n))
    (l : List (Fin n)) (hl : l.Nodup) : (prunedValidationKeys f B [] l).Nodup := by
  rw [prunedValidationKeys_eq, List.append_nil]
  apply List.Nodup.map _ (List.nodup_reverse.mpr (hl.filter _))
  intro a b hab
  exact congrArg Prod.snd hab

theorem mem_prunedValidationKeys {n : ℕ} (f : Objective n) (B : Finset (Fin n))
    (l : List (Fin n)) (key : PrunedKey n) :
    key ∈ prunedValidationKeys f B [] l ↔
      key.2 ∈ l ∧ 0 < f (insert key.2 B)-f B ∧ key.1 = f (insert key.2 B)-f B := by
  rw [prunedValidationKeys_eq, List.append_nil]
  simp only [List.mem_map, List.mem_reverse, List.mem_filter, decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i,⟨hi,hpos⟩,rfl⟩
    exact ⟨hi,hpos,rfl⟩
  · rintro ⟨hi,hpos,hscore⟩
    refine ⟨key.2,⟨hi,hpos⟩,?_⟩
    exact Prod.ext hscore.symm rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingPolicyPool -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

def trainingLiveSet {n : ℕ} (sample validation : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun e => sample e = false ∧ validation e = false)

/-- The finite-law pool is exactly the actual memory's frozen pool restricted
to the live labels, given the training cache and validation-list invariants. -/
theorem trainingRankedPool_eq_frozen {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (memory : PrunedMemory n)
    (hb : memory.base = trainingBase f k sample)
    (hc : memory.baseValue = f (trainingBase f k sample))
    (hd : memory.validation.Nodup)
    (hmem : ∀ a, a ∈ memory.validation ↔ a.2 ∉ trainingSample sample ∧ validation a.2 = true ∧
      0 < a.1 ∧ a.1 = f (insert a.2 (trainingBase f k sample))-f (trainingBase f k sample))
    (hm : 0 < validationRank k) :
    trainingRankedPool f k (validationRank k) sample validation =
      trainingLiveSet sample validation ∩ prunedFrozenPool k f memory := by
  ext e
  rw [trainingRankedPool_actual_iff f sample validation memory.validation hd hmem hm]
  cases ht : validationThreshold k memory.validation <;> cases hs : sample e <;>
    simp [trainingLiveSet,trainingSample,prunedFrozenPool,hb,hc,ht,hs,and_assoc]

/-- The actual validation accumulator satisfies the required membership
invariant as soon as the validation label list is identified. -/
theorem training_validation_list_membership {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (l : List (Fin n))
    (hlabels : ∀ e, e ∈ l ↔ e ∉ trainingSample sample ∧ validation e = true)
    (a : PrunedKey n) :
    a ∈ prunedValidationKeys f (trainingBase f k sample) [] l ↔
      a.2 ∉ trainingSample sample ∧ validation a.2 = true ∧ 0 < a.1 ∧
      a.1 = f (insert a.2 (trainingBase f k sample))-f (trainingBase f k sample) := by
  rw [mem_prunedValidationKeys,hlabels]
  constructor
  · rintro ⟨⟨haS,hav⟩,hpos,hscore⟩
    exact ⟨haS,hav,by simpa only [hscore] using hpos,hscore⟩
  · rintro ⟨haS,hav,hpos,hscore⟩
    exact ⟨⟨haS,hav⟩,by simpa only [← hscore] using hpos,hscore⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedTrainingExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- Exact policy state after processing only training arrivals. -/
noncomputable def prunedTrainingState {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (S : Finset (Fin n)) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  ⟨⟨clocks, f ∅, S, sampleScale f S, false, ∅, f ∅, [], f ∅, 0, Constants.t1⟩, S, ∅⟩

theorem prunedTrainingState_initial (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    prunedTrainingState k f (((List.finRange n).map seed.1).mergeSort (· ≤ ·)) ∅ =
      ⟨prunedInitial seed (f ∅), ∅, ∅⟩ := by
  simp only [prunedTrainingState, sampleScale_empty, prunedInitial]

theorem prunedAdvance_training {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (raw : ℝ) (hr : raw < Constants.eta) (clocks : List ℝ) (S : Finset (Fin n)) (e : Fin n) :
    advance (prunedQueryPolicy n k).toPolicy k f (prunedTrainingState k f (raw::clocks) S) e =
      prunedTrainingState k f clocks (insert e S) := by
  have hsingle : ({e} : Finset (Fin n)) ∩ insert e S = {e} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
  simp only [advance, QueryPolicy.toPolicy, prunedQueryPolicy, prunedTrainingState,
    prunedStepProgram, List.headD_cons, List.tail_cons, card_empty, not_le.mpr hk,
    hr, ↓reduceIte, QueryProgram.eval_pad, QueryProgram.eval, hsingle,
    Bool.false_eq_true, false_and, sampleScale_insert]

/-- The full query runner computes the strict training sample and its exact
maximum singleton scale, independent of the order of the training arrivals. -/
theorem pruned_training_fold {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (l : List (ℝ × Fin n)) (rest : List ℝ) (S : Finset (Fin n))
    (ht : ∀ item ∈ l, item.1 < Constants.eta) :
    (l.map Prod.snd).foldl (advance (prunedQueryPolicy n k).toPolicy k f)
      (prunedTrainingState k f (l.map Prod.fst ++ rest) S) =
        prunedTrainingState k f rest (S ∪ (l.map Prod.snd).toFinset) := by
  induction l generalizing S with
  | nil => simp
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    simp only [List.map_cons, List.cons_append, List.foldl_cons]
    rw [prunedAdvance_training k hk f raw (ht (raw,e) (by simp)), ih _
      (fun item hi => ht item (List.mem_cons_of_mem _ hi))]
    simp only [List.toFinset_cons, insert_union, union_insert]

/-- Canonical state immediately after training the auxiliary greedy base and
before processing the first validation or live arrival. -/
noncomputable def prunedTrainedState {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (coins : Fin n → Bool) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  ⟨⟨clocks, f ∅, trainingSample coins, sampleScale f (trainingSample coins), true,
    trainingBase f k coins, f (trainingBase f k coins), [], f ∅, 0, Constants.t1⟩,
    trainingSample coins, ∅⟩

theorem trainingProgram_eval_base {n : ℕ} (k : ℕ) (f : Objective n)
    (coins : Fin n → Bool) (seen : Finset (Fin n)) (hs : trainingSample coins ⊆ seen) :
    (trainingProgram seen (trainingSample coins) ∅ (f ∅) k).eval (fun T => f T.val) =
      (trainingBase f k coins, f (trainingBase f k coins)) := by
  rw [trainingProgram_seen_irrelevant f seen (trainingSample coins) (trainingSample coins)
    hs (Subset.refl _) k ∅ (empty_subset _)]
  apply Prod.ext
  · rfl
  · exact (trainingProgram_invariants f (trainingSample coins) (trainingSample coins)
      (Subset.refl _) k ∅ (empty_subset _)).2.2.2

/-- The actual first post-training step constructs the same greedy base used
in the independent revealed-coin analysis, including the exact value cache. -/
theorem prunedAdvance_first_posttraining {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (raw : ℝ) (hr : Constants.eta ≤ raw) (clocks : List ℝ)
    (coins : Fin n → Bool) (e : Fin n) :
    advance (prunedQueryPolicy n k).toPolicy k f
      (prunedTrainingState k f (raw::clocks) (trainingSample coins)) e =
        prunedUncappedObserveAt k f raw (prunedTrainedState k f clocks coins) e := by
  simp only [advance, QueryPolicy.toPolicy, prunedQueryPolicy, prunedTrainingState,
    prunedStepProgram, List.headD_cons, List.tail_cons, card_empty, not_le.mpr hk,
    not_lt.mpr hr, ↓reduceIte, Bool.false_eq_true, QueryProgram.eval_bind]
  rw [trainingProgram_eval_base k f coins (insert e (trainingSample coins)) (subset_insert _ _)]
  simp only [prunedUncappedObserveAt, prunedTrainedState, card_empty, hk, and_true]
  congr 1

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingFrozenState -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

/-- The live initial state determined by a training mask and the actual
ordered validation label list. The clock list is retained as an explicit
irrelevant argument because the timestamp observation runner does not read it. -/
noncomputable def trainingFrozenState {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (sample : Fin n → Bool) (validationLabels : List (Fin n)) :
    ExecutionState (prunedQueryPolicy n k).toPolicy :=
  ⟨⟨clocks, f ∅, trainingSample sample, sampleScale f (trainingSample sample), true,
      trainingBase f k sample, f (trainingBase f k sample),
      prunedValidationKeys f (trainingBase f k sample) [] validationLabels,
      f ∅,0,Constants.t1⟩,
    trainingSample sample ∪ validationLabels.toFinset,∅⟩

/-- The actual validation observation fold reaches this frozen initial state,
including its exact cache, scale, empty accepted set, queue, and seen labels. -/
theorem trainingFrozenState_eq_validation_fold {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (sample : Fin n → Bool) (l : List (ℝ × Fin n))
    (ht : ∀ item ∈ l, item.1 < validationEnd k) :
    prunedObserveRunList k f (prunedTrainedState k f clocks sample) l =
      trainingFrozenState k f clocks sample (l.map Prod.snd) := by
  rw [pruned_validation_fold k f l _ ht (trainingBase_subset f k sample) rfl]
  rfl

theorem trainingFrozenState_invariant {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (sample : Fin n → Bool) (l : List (Fin n)) :
    PrunedStateInvariant f (trainingFrozenState k f clocks sample l) := by
  refine ⟨sampleScale_nonnegative f _,le_refl 0,rfl,empty_subset _⟩

theorem trainingFrozenState_base_observed {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (sample : Fin n → Bool) (l : List (Fin n)) :
    (trainingFrozenState k f clocks sample l).memory.base ⊆
      (trainingFrozenState k f clocks sample l).seen :=
  (trainingBase_subset f k sample).trans subset_union_left

theorem trainingFrozenState_initial_fields {n : ℕ} (k : ℕ) (f : Objective n)
    (clocks : List ℝ) (sample : Fin n → Bool) (l : List (Fin n)) :
    (trainingFrozenState k f clocks sample l).accepted = ∅ ∧
    (trainingFrozenState k f clocks sample l).memory.queue = 0 ∧
    (trainingFrozenState k f clocks sample l).memory.lastTime = Constants.t1 ∧
    (trainingFrozenState k f clocks sample l).memory.scale = sampleScale f (trainingSample sample) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Exact identification of the effective live pool of the frozen execution
state with the pool in the independent-mask retention theorem. -/
theorem trainingFrozenState_pool {n k : ℕ} (f : Objective n) (clocks : List ℝ)
    (sample validation : Fin n → Bool) (l : List (Fin n)) (hl : l.Nodup)
    (hlabels : ∀ e, e ∈ l ↔ e ∉ trainingSample sample ∧ validation e = true)
    (hm : 0 < validationRank k) :
    prunedFrozenPool k f (trainingFrozenState k f clocks sample l).memory ∩
      trainingLiveSet sample validation = trainingRankedPool f k (validationRank k) sample validation := by
  have h := trainingRankedPool_eq_frozen f sample validation
    (trainingFrozenState k f clocks sample l).memory rfl rfl
    (prunedValidationKeys_nodup f _ l hl)
    (training_validation_list_membership f sample validation l hlabels) hm
  rw [inter_comm] at h
  exact h.symm

theorem trainingFrozenState_seen_live_partition {n k : ℕ} (f : Objective n) (clocks : List ℝ)
    (sample validation : Fin n → Bool) (l : List (Fin n))
    (hlabels : ∀ e, e ∈ l ↔ e ∉ trainingSample sample ∧ validation e = true) :
    (trainingFrozenState k f clocks sample l).seen = univ \ trainingLiveSet sample validation := by
  ext e
  simp only [trainingFrozenState,mem_union,List.mem_toFinset,hlabels,mem_sdiff,mem_univ,
    true_and,trainingLiveSet,mem_filter,trainingSample]
  cases hs : sample e <;> cases hv : validation e <;> simp [hs,hv]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCanonicalState -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem validationThreshold_perm {n : ℕ} (k : ℕ) {a b : List (PrunedKey n)}
    (hp : a.Perm b) : validationThreshold k a = validationThreshold k b := by
  have hs : a.mergeSort (fun x y => !decide (keyLess x y)) =
      b.mergeSort (fun x y => !decide (keyLess x y)) := by
    apply List.Perm.eq_of_pairwise (fun x y _ _ hxy hyx => keyNotLess_antisymm hxy hyx)
      (validationKeys_sorted a) (validationKeys_sorted b)
    exact ((List.mergeSort_perm _ _).trans hp).trans (List.mergeSort_perm _ _).symm
  simp only [validationThreshold,hp.length_eq,hs]

noncomputable def trainingReplaceLists {n k : ℕ}
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (clocks : List ℝ)
    (keys : List (PrunedKey n)) : ExecutionState (prunedQueryPolicy n k).toPolicy :=
  {s with memory := {s.memory with clocks := clocks, validation := keys}}

/-- The live program only reads the validation threshold, and never reads
the stored clock list. Replacing those lists preserves every actual decision
and queue/value update when the threshold is unchanged. -/
theorem trainingReplaceLists_observe {n : ℕ} (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (clocks : List ℝ) (keys : List (PrunedKey n)) (hv : validationEnd k ≤ raw)
    (hkeys : validationThreshold k keys = validationThreshold k s.memory.validation) :
    prunedUncappedObserveAt k f raw (trainingReplaceLists s clocks keys) e =
      trainingReplaceLists (prunedUncappedObserveAt k f raw s e) clocks keys := by
  rcases s with ⟨q,seen,A⟩
  change PrunedMemory n at q
  simp only [prunedUncappedObserveAt,trainingReplaceLists,
    prunedObserveProgram,QueryProgram.eval,not_lt.mpr hv,↓reduceIte,hkeys,
    decide_eq_true_eq]
  split_ifs <;> simp_all
  rename_i h
  simp_all [not_le.mpr h.1]

theorem trainingReplaceLists_run {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (clocks : List ℝ) (keys : List (PrunedKey n))
    (hv : ∀ x ∈ l, validationEnd k ≤ x.1)
    (hkeys : validationThreshold k keys = validationThreshold k s.memory.validation) :
    prunedObserveRunList k f (trainingReplaceLists s clocks keys) l =
      trainingReplaceLists (prunedObserveRunList k f s l) clocks keys := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    change prunedObserveRunList k f
      (prunedUncappedObserveAt k f raw (trainingReplaceLists s clocks keys) e) l = _
    rw [trainingReplaceLists_observe k f raw s e clocks keys (hv (raw,e) (by simp)) hkeys]
    apply ih _ (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    rw [(prunedUncappedObserve_pool_data k f raw s e (hv (raw,e) (by simp))).2.2]
    exact hkeys

def trainingValidationSet {n : ℕ} (sample validation : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun e => sample e = false ∧ validation e = true)

theorem mem_trainingValidationSet {n : ℕ} (sample validation : Fin n → Bool) (e : Fin n) :
    e ∈ trainingValidationSet sample validation ↔ e ∉ trainingSample sample ∧ validation e = true := by
  cases hs : sample e <;> simp [trainingValidationSet,trainingSample,hs]

/-- Canonical live initial state depends only on independent sample and
validation masks, not on their within-phase arrival order or fresh live clocks. -/
noncomputable def trainingCanonicalState {n : ℕ} (k : ℕ) (f : Objective n)
    (sample validation : Fin n → Bool) : ExecutionState (prunedQueryPolicy n k).toPolicy :=
  trainingFrozenState k f [] sample (trainingValidationSet sample validation).toList

theorem trainingCanonicalState_certificate {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (hm : 0 < validationRank k) :
    let s := trainingCanonicalState k f sample validation
    PrunedStateInvariant f s ∧ s.memory.base ⊆ s.seen ∧ s.accepted = ∅ ∧
      s.memory.queue = 0 ∧ s.memory.lastTime = Constants.t1 ∧
      prunedFrozenPool k f s.memory ∩ trainingLiveSet sample validation =
        trainingRankedPool f k (validationRank k) sample validation := by
  refine ⟨trainingFrozenState_invariant k f [] sample _,
    trainingFrozenState_base_observed k f [] sample _,rfl,rfl,rfl,?_⟩
  apply trainingFrozenState_pool f [] sample validation _ (nodup_toList _) _ hm
  intro e
  simp only [mem_toList,mem_trainingValidationSet]

theorem trainingCanonicalState_seen {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) :
    (trainingCanonicalState k f sample validation).seen = univ \ trainingLiveSet sample validation := by
  apply trainingFrozenState_seen_live_partition
  intro e
  simp only [mem_toList,mem_trainingValidationSet]

theorem trainingValidationKeys_order_perm {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (l : List (Fin n)) (hl : l.Nodup)
    (hlabels : ∀ e, e ∈ l ↔ e ∉ trainingSample sample ∧ validation e = true) :
    (prunedValidationKeys f (trainingBase f k sample) [] l).Perm
      (trainingCanonicalState k f sample validation).memory.validation := by
  have hp : l.Perm (trainingValidationSet sample validation).toList := by
    apply (List.perm_ext_iff_of_nodup hl (nodup_toList _)).mpr
    intro e
    simp only [mem_toList,mem_trainingValidationSet,hlabels]
  change (prunedValidationKeys f (trainingBase f k sample) [] l).Perm
    (prunedValidationKeys f (trainingBase f k sample) [] (trainingValidationSet sample validation).toList)
  simp only [prunedValidationKeys_eq,List.append_nil]
  exact (((List.reverse_perm _).trans (hp.filter _)).trans (List.reverse_perm _).symm).map _

/-- Normalization removes the validation arrival order from every later live
decision. Both executions have exactly the same accepted set for every live
timestamp list; no probabilistic or no-tie premise is needed here. -/
theorem trainingCanonicalState_live_output {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (clocks : List ℝ) (l : List (Fin n)) (hl : l.Nodup)
    (hlabels : ∀ e, e ∈ l ↔ e ∉ trainingSample sample ∧ validation e = true)
    (live : List (ℝ × Fin n)) (hv : ∀ x ∈ live, validationEnd k ≤ x.1) :
    (prunedObserveRunList k f (trainingFrozenState k f clocks sample l) live).accepted =
      (prunedObserveRunList k f (trainingCanonicalState k f sample validation) live).accepted := by
  let actual := trainingFrozenState k f clocks sample l
  let canonical := trainingCanonicalState k f sample validation
  have hseen : l.toFinset = trainingValidationSet sample validation := by
    ext e
    simp only [List.mem_toFinset,hlabels,mem_trainingValidationSet]
  have hstate : trainingReplaceLists actual [] canonical.memory.validation = canonical := by
    dsimp [actual,canonical,trainingReplaceLists,trainingCanonicalState,trainingFrozenState]
    simp only [hseen,toList_toFinset]
  have hkeys : validationThreshold k canonical.memory.validation =
      validationThreshold k actual.memory.validation :=
    (validationThreshold_perm k (trainingValidationKeys_order_perm f sample validation l hl hlabels)).symm
  have h := trainingReplaceLists_run k f live actual [] canonical.memory.validation hv hkeys
  rw [hstate] at h
  exact (congrArg ExecutionState.accepted h).symm

/-- Direct interface from the actual validation fold to the deterministic
mask-only initial state used in conditional live-clock analysis. -/
theorem trainingCanonicalState_after_validation {n k : ℕ} (f : Objective n)
    (sample validation : Fin n → Bool) (clocks : List ℝ) (phase live : List (ℝ × Fin n))
    (hphase : ∀ x ∈ phase, x.1 < validationEnd k) (hl : (phase.map Prod.snd).Nodup)
    (hlabels : ∀ e, e ∈ phase.map Prod.snd ↔ e ∉ trainingSample sample ∧ validation e = true)
    (hv : ∀ x ∈ live, validationEnd k ≤ x.1) :
    (prunedObserveRunList k f
      (prunedObserveRunList k f (prunedTrainedState k f clocks sample) phase) live).accepted =
      (prunedObserveRunList k f (trainingCanonicalState k f sample validation) live).accepted := by
  rw [trainingFrozenState_eq_validation_fold k f clocks sample phase hphase]
  exact trainingCanonicalState_live_output f sample validation clocks _ hl hlabels live hv

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingPoolSize -/
section
namespace SubmodularSecretary.BeyondMain
open Finset Filter

theorem labeledValidationPool_card_failure {n N : ℕ} (labels : Fin N → Fin n)
    (hl : Function.Injective labels) (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (m R : ℕ) (a : ℝ) (ha : 0 < a) (hgap : a ≤ q*R-m) :
    markProbability q n (fun coins => R < (labeledValidationPool labels m coins).card) ≤
      q*R/a^2 := by
  have hb := labeledValidationPool_upper_failure labels hl q hq hq1 m R a ha hgap
  refine (markProbability_mono q hq hq1 n _ _ ?_).trans hb
  intro coins hcard hsub
  have hc := (card_le_card hsub).trans
    (show (labeledRankSet labels R).card ≤ R by
      rw [labeledRankSet_card labels hl]; exact Nat.min_le_right _ _)
  omega

/-- The actual finite-law pool has at most `(rho+k^(-1/8))*k` labels except
with explicit probability O(k^(-1/2)), uniformly even after conditioning on
any fixed training sample and its greedy outcome. -/
theorem training_pool_size_uniform (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n) (sample : Fin n → Bool),
      markProbability (validationFraction k) n (fun validation =>
        (ρ+trainingRankWidth k)*(k : ℝ) <
          (trainingRankedPool f k ⌊validationFraction k*ρ*(k : ℝ)⌋₊ sample validation).card) ≤
        trainingValidationFailure ρ k := by
  have hq1 := validationFraction_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hq1,eventually_trainingValidation_rank_gaps ρ hρ] with k hq1 hgap
  intro n f sample
  have hq : 0 ≤ validationFraction k := by unfold validationFraction; positivity
  have ht := labeledValidationPool_card_failure
    (trainingRankLabel f (trainingSample sample) (trainingBase f k sample))
    (trainingRankLabel_injective f _ _) (validationFraction k) hq hq1
    ⌊validationFraction k*ρ*(k : ℝ)⌋₊ (trainingRankPlus ρ k)
    (trainingValidationDeviation k) hgap.1 hgap.2.2
  refine (markProbability_mono (validationFraction k) hq hq1 n _ _ ?_).trans ht
  intro validation hbad
  have hs : 0 ≤ trainingRankWidth k := by unfold trainingRankWidth; positivity
  have hR : (trainingRankPlus ρ k : ℝ) ≤ (ρ+trainingRankWidth k)*(k : ℝ) :=
    Nat.floor_le (mul_nonneg (add_nonneg hρ.le hs) (Nat.cast_nonneg k))
  have hcard := hR.trans_lt hbad
  exact_mod_cast hcard

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingClockLaw -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter

/-- Exact independent-mask law for both continuous sample phases. Any finite
functional of the two masks is allowed; all Bernoulli independence is proved
from the underlying independent uniform coordinate measures. -/
theorem training_two_phase_average (η q : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    (∫ sample, ∫ validation, F (privateMarks η sample) (privateMarks q validation)
      ∂uniformClocks n ∂uniformClocks n) =
        markAverage η n (fun sample => markAverage q n (F sample)) := by
  simp_rw [uniform_marks_average q hq hq1 n]
  exact uniform_marks_average η hη hη1 n (fun sample => markAverage q n (F sample))

/-- The certified retention inequality in the independent uniform-clock
coordinates used by the nested-splice timestamp transport. -/
theorem training_clock_retention :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n), Submodular f → Nonnegative f →
      ∀ O : Finset (Fin n), IsOptimum k f O →
      (1-2*Constants.eta-(1+Constants.K)*excess k f-
        trainingRetentionError Constants.eta Constants.rho k)*optimum k f ≤
      ∫ sample, ∫ validation,
        f (O ∩ trainingRankedPool f k (validationRank k)
          (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation))
        ∂uniformClocks n ∂uniformClocks n := by
  have hq1 := validationFraction_tendsto.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [certified_training_retention,hq1] with k hk hq1
  intro n f hf hn O hO
  rw [training_two_phase_average Constants.eta (validationFraction k)
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
    (by unfold validationFraction; positivity) hq1 n
    (fun sample validation => f (O ∩ trainingRankedPool f k (validationRank k) sample validation))]
  exact hk n f hf hn O hO

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCanonicalRetention -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter

/-- The retention estimate for the effective pool of the deterministic
canonical live initial state, in the independent uniform sample coordinates. -/
theorem training_canonical_retention :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n), Submodular f → Nonnegative f →
      ∀ O : Finset (Fin n), IsOptimum k f O →
      (1-2*Constants.eta-(1+Constants.K)*excess k f-
        trainingRetentionError Constants.eta Constants.rho k)*optimum k f ≤
      ∫ sample, ∫ validation,
        let sampleMask := privateMarks Constants.eta sample
        let validationMask := privateMarks (validationFraction k) validation
        let s := trainingCanonicalState k f sampleMask validationMask
        f (O ∩ (prunedFrozenPool k f s.memory ∩ trainingLiveSet sampleMask validationMask))
        ∂uniformClocks n ∂uniformClocks n := by
  filter_upwards [training_clock_retention,eventually_validationRank_positive] with k hk hm
  intro n f hf hn O hO
  have he (sample validation : Fin n → ℝ) :=
    (trainingCanonicalState_certificate f (privateMarks Constants.eta sample)
      (privateMarks (validationFraction k) validation) hm).2.2.2.2.2
  dsimp only
  simp_rw [he]
  exact hk n f hf hn O hO

/-- Conditional pool-size control for the very same canonical live state;
the fresh validation law is independent of the fixed sample mask. -/
theorem training_canonical_pool_size :
    ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n) (sample : Fin n → Bool),
      markProbability (validationFraction k) n (fun validation =>
        (Constants.rho+trainingRankWidth k)*(k : ℝ) <
          (prunedFrozenPool k f (trainingCanonicalState k f sample validation).memory ∩
            trainingLiveSet sample validation).card) ≤
        trainingValidationFailure Constants.rho k := by
  filter_upwards [training_pool_size_uniform Constants.rho (by norm_num [Constants.rho]),
    eventually_validationRank_positive] with k hk hm
  intro n f sample
  have he (validation : Fin n → Bool) :=
    (trainingCanonicalState_certificate f sample validation hm).2.2.2.2.2
  simp_rw [he]
  simpa only [validationRank] using hk n f sample

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedAdmissibility -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- The actual chronological policy fold preserves a finite measurable
partition of its discrete data and measurable queue coordinates. -/
theorem pruned_fold_regular {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (l : List (Fin n))
    (s : Ω → ExecutionState (prunedQueryPolicy n k).toPolicy)
    (hs : PrunedRegular s)
    (hclocks : ∀ ω, (s ω).memory.clocks = l.map (times ω)) :
    PrunedRegular (fun ω => (l.foldl (advance (prunedQueryPolicy n k).toPolicy k f) (s ω))) := by
  classical
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih =>
    let next := fun ω => advance (prunedQueryPolicy n k).toPolicy k f (s ω) i
    have hnext : PrunedRegular next := by
      have h := prunedAdvanceAt_regular k f i (fun ω => l.map (times ω))
        (fun ω => times ω i) (ht i) hs
      convert h using 1
      funext ω
      unfold next prunedAdvanceAt
      congr 1
      have hc := hclocks ω
      simp only [List.map_cons] at hc
      rw [← hc]
      rfl
    have hnextclocks : ∀ ω, (next ω).memory.clocks = l.map (times ω) := by
      intro ω
      change ((prunedStepProgram k (s ω).memory (insert i (s ω).seen)
        (s ω).accepted i).eval (fun S => f S.val)).1.clocks = _
      calc
        _ = (s ω).memory.clocks.tail := prunedStepProgram_eval_clocks k f (s ω).memory
          (insert i (s ω).seen) (s ω).accepted i
        _ = _ := by rw [hclocks ω]; rfl
    exact ih next hnext hnextclocks

/-- Measurability for every finite objective and every fixed permutation,
including tied timestamps and all budgets. No submodularity is needed. -/
theorem measurable_prunedQueryPolicy_output (n k : ℕ) (f : Objective n)
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun seed => output (prunedQueryPolicy n k).toPolicy k f seed π) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => assignedTimes seed.1 π i) :=
    (measurable_assignedTimes π).eval.comp measurable_fst
  let s : PricingSeed n → ExecutionState (prunedQueryPolicy n k).toPolicy :=
    fun seed => ⟨prunedInitial seed (f ∅), ∅, ∅⟩
  have hs : PrunedRegular s := by
    let q : PrunedMemory n := ⟨[], f ∅, ∅, 0, false, ∅, f ∅, [], f ∅, 0, Constants.t1⟩
    exact .basic q ∅ ∅ (fun seed : PricingSeed n => ((List.finRange n).map seed.1).mergeSort (· ≤ ·))
      (fun _ => 0) (fun _ => Constants.t1) measurable_const measurable_const
  have hc (seed : PricingSeed n) :
      (s seed).memory.clocks = ((List.finRange n).map π).map (assignedTimes seed.1 π) :=
    assignedTimes_clock_match seed.1 π
  exact (pruned_fold_regular k f (fun seed : PricingSeed n => assignedTimes seed.1 π)
    ht ((List.finRange n).map π) s hs hc).accepted

/-- Unconditional admissibility of the concrete polynomial-query PrunedGreedy
policy. Integrability is proved for every objective on the finite ground set. -/
theorem prunedQueryPolicy_admissible (n k : ℕ) :
    Admissible (pricingLaw n) (prunedQueryPolicy n k).toPolicy k := by
  haveI := pricingLaw_probability n
  intro f π
  let out := fun seed => output (prunedQueryPolicy n k).toPolicy k f seed π
  have hm : Measurable out := measurable_prunedQueryPolicy_output n k f π
  have hg : Integrable f ((pricingLaw n).map out) := by
    have h : IntegrableOn f Set.univ ((pricingLaw n).map out) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

/-- The actual PrunedGreedy family with all model and query obligations
discharged. This packages no expected-value or asymptotic claim. -/
noncomputable def prunedQueryFamily : QueryFamily where
  Seed := fun n _ => PricingSeed n
  ms := fun _ _ => inferInstance
  law := fun n _ => pricingLaw n
  policy := prunedQueryPolicy
  probability := fun n _ => pricingLaw_probability n
  admissible := prunedQueryPolicy_admissible
  initial_le := fun n k => (prunedQueryPolicy_bounds n k).1
  step_le := fun n k => (prunedQueryPolicy_bounds n k).2

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedTimestampBridge -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- The concrete capped query policy executed in chronological timestamp order. -/
noncomputable def prunedTimestampOutput (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) : Finset (Fin n) :=
  output (prunedQueryPolicy n k).toPolicy k f seed (arrivalEquiv seed.1)

noncomputable def prunedTimestampExpectedValue (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, f (prunedTimestampOutput n k f seed) ∂pricingLaw n

theorem prunedTimestampOutput_eq_runList (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) :
    prunedTimestampOutput n k f seed =
      (runList (prunedQueryPolicy n k).toPolicy k f seed
        (timedArrivals univ seed.1)).accepted := by
  unfold prunedTimestampOutput output
  rw [← List.ofFn_eq_map, arrivalEquiv_ofFn]

theorem sorted_private_clocks_reindex {n : ℕ} (times : Fin n → ℝ)
    (ρ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map (times ∘ ρ)).mergeSort (· ≤ ·) =
      ((List.finRange n).map times).mergeSort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _)
    (List.pairwise_mergeSort' _ _)
  have hp : ((List.finRange n).map (times ∘ ρ)).Perm ((List.finRange n).map times) := by
    simpa only [List.ofFn_eq_map] using ρ.ofFn_comp_perm times
  exact (List.mergeSort_perm _ _).trans (hp.trans (List.mergeSort_perm _ _).symm)

theorem prunedInitial_reindex {n : ℕ} (seed : PricingSeed n)
    (ρ : Equiv.Perm (Fin n)) (v : ℝ) :
    prunedInitial (seed.1 ∘ ρ, seed.2) v = prunedInitial seed v := by
  simp only [prunedInitial, sorted_private_clocks_reindex]

theorem arrivalEquiv_assignedTimes {n : ℕ} (times : Fin n → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin n)) :
    arrivalEquiv (assignedTimes times π) = π := by
  apply Equiv.ext
  have h : List.ofFn (arrivalEquiv (assignedTimes times π)) = List.ofFn π := by
    rw [arrivalEquiv_ofFn, assignedTimes_arrivals times ht, List.ofFn_eq_map]
  exact congrFun (List.ofFn_injective h)

theorem pruned_policy_output_eq_assigned {n : ℕ} (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (ht : Function.Injective seed.1) (π : Equiv.Perm (Fin n)) :
    output (prunedQueryPolicy n k).toPolicy k f seed π =
      prunedTimestampOutput n k f (assignedTimes seed.1 π, seed.2) := by
  unfold prunedTimestampOutput
  rw [arrivalEquiv_assignedTimes seed.1 ht]
  have hi : prunedInitial (assignedTimes seed.1 π, seed.2) (f ∅) =
      prunedInitial seed (f ∅) :=
    prunedInitial_reindex seed (π.symm.trans (arrivalEquiv seed.1)) (f ∅)
  unfold output runList
  change _ = (List.foldl (advance (prunedQueryPolicy n k).toPolicy k f)
    (⟨prunedInitial (assignedTimes seed.1 π, seed.2) (f ∅), ∅, ∅⟩ :
      ExecutionState (prunedQueryPolicy n k).toPolicy) ((List.finRange n).map π)).accepted
  rw [hi]
  rfl

theorem measurable_prunedTimestampOutput (n k : ℕ) (f : Objective n) :
    Measurable (prunedTimestampOutput n k f) := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hm : Measurable (fun times : Fin n → ℝ => arrivalEquiv times) := by
    apply measurable_to_countable'
    intro π
    have he : (fun times : Fin n → ℝ => arrivalEquiv times) ⁻¹' {π} =
        ⋂ i : Fin n, {times | arrivalEquiv times i = π i} := by
      ext times
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact Equiv.ext_iff
    rw [he]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_eq_fun (measurable_arrivalEquiv_apply i) measurable_const)
  have hout : Measurable (fun x : PricingSeed n × Equiv.Perm (Fin n) =>
      output (prunedQueryPolicy n k).toPolicy k f x.1 x.2) :=
    measurable_from_prod_countable_left (fun π => measurable_prunedQueryPolicy_output n k f π)
  exact hout.comp (measurable_id.prodMk (hm.comp measurable_fst))

theorem prunedTimestamp_integrable (n k : ℕ) (f : Objective n) :
    Integrable (fun seed => f (prunedTimestampOutput n k f seed)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_prunedTimestampOutput n k f) f

/-- Exact transport to independent uniform timestamps for the actual capped,
polynomial-query policy, for every objective and budget. -/
theorem prunedQueryPolicy_expectedValue (n k : ℕ) (f : Objective n) :
    expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f =
      prunedTimestampExpectedValue n k f := by
  classical
  haveI := pricingLaw_probability n
  have had := prunedQueryPolicy_admissible n k f
  have hdist : ∀ᵐ seed ∂pricingLaw n, Function.Injective seed.1 :=
    (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
      (uniform_timestamps_distinct n)
  have hs : (∫ seed, ∑ π : Equiv.Perm (Fin n),
      f (output (prunedQueryPolicy n k).toPolicy k f seed π) ∂pricingLaw n) =
      ∫ seed, ∑ ρ : Equiv.Perm (Fin n),
        f (prunedTimestampOutput n k f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [hdist] with seed ht
    simp_rw [pruned_policy_output_eq_assigned k f seed ht]
    exact assignedTimes_sum seed.1 (fun times => f (prunedTimestampOutput n k f (times, seed.2)))
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ seed, f (prunedTimestampOutput n k f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n) =
        prunedTimestampExpectedValue n k f :=
    preserving_integral (pricing_reindex_preserving ρ) _ (prunedTimestamp_integrable n k f).aestronglyMeasurable
  have hri (ρ : Equiv.Perm (Fin n)) :
      Integrable (fun seed => f (prunedTimestampOutput n k f (seed.1 ∘ ρ, seed.2))) (pricingLaw n) :=
    (pricing_reindex_preserving ρ).integrable_comp_of_integrable (prunedTimestamp_integrable n k f)
  rw [integral_finset_sum _ (fun π _ => had π), integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [hre] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedSpliceLaw -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- Independent training and validation marks, followed by independent live
uniform clocks. The nested affine splices recover the actual raw timestamps. -/
noncomputable def prunedPhaseSeed {n : ℕ} (k : ℕ) (sample validation : Fin n → ℝ)
    (seed : PricingSeed n) : PricingSeed n :=
  spliceSeed Constants.eta sample (spliceSeed (validationFraction k) validation seed)

theorem prunedPhaseSeed_preserving (n k : ℕ)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1) :
    MeasurePreserving (fun x : (Fin n → ℝ) × ((Fin n → ℝ) × PricingSeed n) =>
      prunedPhaseSeed k x.1 x.2.1 x.2.2)
      ((uniformClocks n).prod ((uniformClocks n).prod (pricingLaw n))) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have hinner := spliceSeed_preserving n (validationFraction k) hq0 hq1
  have houter := spliceSeed_preserving n Constants.eta
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
  exact houter.comp ((MeasurePreserving.id (uniformClocks n)).prod hinner)

/-- Exact expectation transport for the actual capped policy across both
sample phases. No conditional-independence assumption is introduced. -/
theorem pruned_phase_expectation (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1) :
    (∫ x : (Fin n → ℝ) × ((Fin n → ℝ) × PricingSeed n),
      f (prunedTimestampOutput n k f (prunedPhaseSeed k x.1 x.2.1 x.2.2))
      ∂(uniformClocks n).prod ((uniformClocks n).prod (pricingLaw n))) =
        expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f := by
  rw [prunedQueryPolicy_expectedValue]
  exact preserving_integral (prunedPhaseSeed_preserving n k hq0 hq1) _
    (prunedTimestamp_integrable n k f).aestronglyMeasurable

theorem uniformSplice_interior (p s t : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ uniformSplice p (s,t) ∧ uniformSplice p (s,t) < 1 := by
  unfold uniformSplice
  split_ifs <;> constructor <;> nlinarith

theorem prunedPhaseSeed_training_iff {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) (i : Fin n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht0 : 0 ≤ seed.1 i) (ht1 : seed.1 i < 1) :
    (prunedPhaseSeed k sample validation seed).1 i < Constants.eta ↔
      sample i ≤ Constants.eta := by
  let u := uniformSplice (validationFraction k) (validation i,seed.1 i)
  have hr : 0 ≤ u ∧ u < 1 := uniformSplice_interior (validationFraction k)
    (validation i) (seed.1 i) hq0 hq1 ht0 ht1
  change (if sample i ≤ Constants.eta then Constants.eta*u else
    Constants.eta+(1-Constants.eta)*u) < Constants.eta ↔ _
  by_cases hs : sample i ≤ Constants.eta
  · simp only [hs, ↓reduceIte, iff_true]
    norm_num [Constants.eta] at ⊢
    nlinarith [hr.2]
  · simp only [hs, ↓reduceIte, iff_false, not_lt]
    norm_num [Constants.eta] at ⊢
    nlinarith [hr.1]

/-- Among nonsample items the next independent mark is exactly the strict
validation-window test; the boundary cases use interior live clocks. -/
theorem prunedPhaseSeed_validation_iff {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) (i : Fin n)
    (hs : Constants.eta < sample i)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht0 : 0 ≤ seed.1 i) (ht1 : seed.1 i < 1) :
    (prunedPhaseSeed k sample validation seed).1 i < validationEnd k ↔
      validation i ≤ validationFraction k := by
  simp only [prunedPhaseSeed, spliceSeed, spliceTimes, uniformSplice,
    not_le.mpr hs, ↓reduceIte]
  by_cases hv : validation i ≤ validationFraction k
  · simp only [hv, ↓reduceIte, iff_true]
    unfold validationEnd
    norm_num [Constants.eta] at ⊢
    nlinarith
  · simp only [hv, ↓reduceIte, iff_false, not_lt]
    unfold validationEnd
    norm_num [Constants.eta] at ⊢
    nlinarith

/-- In the live phase the implementation's rescaling recovers the fresh
uniform coordinate exactly. -/
theorem prunedPhaseSeed_liveTime {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) (i : Fin n)
    (hs : Constants.eta < sample i) (hv : validationFraction k < validation i)
    (hq1 : validationFraction k < 1) :
    prunedLiveTime k ((prunedPhaseSeed k sample validation seed).1 i) = seed.1 i := by
  have hden : 1-validationEnd k ≠ 0 := by
    unfold validationEnd
    norm_num [Constants.eta] at ⊢
    nlinarith
  simp only [prunedLiveTime, prunedPhaseSeed, spliceSeed, spliceTimes, uniformSplice,
    not_le.mpr hs, not_le.mpr hv, ↓reduceIte]
  apply (div_eq_iff hden).mpr
  unfold validationEnd
  ring

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCanonicalMeasurability -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- The canonical live output is jointly measurable in both finite masks and
all fresh live clocks. Thus conditioning on training masks introduces no new
regularity assumption. -/
theorem trainingCanonicalOutput_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (k : ℕ) (f : Objective n)
    (sample validation : Ω → Fin n → Bool) (times : Ω → Fin n → ℝ)
    (hs : Measurable sample) (hv : Measurable validation) (ht : Measurable times) :
    Measurable (fun ω => (prunedObserveRunList k f
      (trainingCanonicalState k f (sample ω) (validation ω))
      (prunedCanonicalList k (trainingLiveSet (sample ω) (validation ω))
        (times ω) Constants.t2)).accepted) := by
  have hkernel : Measurable (fun x : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → ℝ) =>
      (prunedObserveRunList k f (trainingCanonicalState k f x.1.1 x.1.2)
        (prunedCanonicalList k (trainingLiveSet x.1.1 x.1.2) x.2 Constants.t2)).accepted) := by
    apply measurable_from_prod_countable_right
    intro masks
    exact (prunedCanonicalRun_regular k f (trainingCanonicalState k f masks.1 masks.2)
      (trainingLiveSet masks.1 masks.2) id (fun i => measurable_pi_apply i)
      (fun _ => Constants.t2) measurable_const).accepted
  exact hkernel.comp ((hs.prodMk hv).prodMk ht)

theorem trainingCanonicalValue_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {n : ℕ} (k : ℕ) (f : Objective n)
    (sample validation : Ω → Fin n → Bool) (times : Ω → Fin n → ℝ)
    (hs : Measurable sample) (hv : Measurable validation) (ht : Measurable times) :
    Integrable (fun ω => f (prunedObserveRunList k f
      (trainingCanonicalState k f (sample ω) (validation ω))
      (prunedCanonicalList k (trainingLiveSet (sample ω) (validation ω))
        (times ω) Constants.t2)).accepted) ν :=
  finite_value_integrable ν _ (trainingCanonicalOutput_measurable k f sample validation times hs hv ht) f

/-- Any real function of the two finite masks is integrable, including retained
optimum value, pool-size indicators, and exceptional-training indicators. -/
theorem trainingMaskFunction_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {n : ℕ}
    (sample validation : Ω → Fin n → Bool)
    (hs : Measurable sample) (hv : Measurable validation)
    (F : (Fin n → Bool) → (Fin n → Bool) → ℝ) :
    Integrable (fun ω => F (sample ω) (validation ω)) ν :=
  finite_value_integrable ν _ (hs.prodMk hv) (fun masks => F masks.1 masks.2)

/-- Every section in fixed training and validation coordinates is integrable
for the actual capped policy, before using the pathwise uncapped comparison. -/
theorem prunedPhaseValue_section_integrable (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1)
    (sample validation : Fin n → ℝ) :
    Integrable (fun seed =>
      f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed))) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  apply finite_value_integrable (pricingLaw n) _ _ f
  apply (measurable_prunedTimestampOutput n k f).comp
  exact (prunedPhaseSeed_preserving n k hq0 hq1).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

theorem prunedPhaseValue_joint_integrable (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1) :
    Integrable (fun x : (Fin n → ℝ) × ((Fin n → ℝ) × PricingSeed n) =>
      f (prunedTimestampOutput n k f (prunedPhaseSeed k x.1 x.2.1 x.2.2)))
      ((uniformClocks n).prod ((uniformClocks n).prod (pricingLaw n))) := by
  haveI := pricingLaw_probability n
  exact (prunedPhaseSeed_preserving n k hq0 hq1).integrable_comp_of_integrable
    (prunedTimestamp_integrable n k f)

theorem prunedPhaseValue_validation_integrable (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1)
    (sample : Fin n → ℝ) :
    Integrable (fun validation => ∫ seed,
      f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed))
      ∂pricingLaw n) (uniformClocks n) := by
  haveI := pricingLaw_probability n
  have hi : Integrable (fun x : (Fin n → ℝ) × PricingSeed n =>
      f (prunedTimestampOutput n k f (prunedPhaseSeed k sample x.1 x.2)))
      ((uniformClocks n).prod (pricingLaw n)) := by
    apply finite_value_integrable _ _ _ f
    apply (measurable_prunedTimestampOutput n k f).comp
    exact (prunedPhaseSeed_preserving n k hq0 hq1).measurable.comp
      (measurable_const.prodMk measurable_id)
  exact hi.integral_prod_left

theorem prunedPhaseValue_sample_integrable (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1) :
    Integrable (fun sample => ∫ validation, ∫ seed,
      f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed))
      ∂pricingLaw n ∂uniformClocks n) (uniformClocks n) := by
  haveI := pricingLaw_probability n
  have hj := prunedPhaseValue_joint_integrable n k f hq0 hq1
  apply hj.integral_prod_left.congr
  filter_upwards [hj.prod_right_ae] with sample hs
  exact integral_prod _ hs

/-- Fubini form of the exact two-phase transport, with actual capped-policy
expectation and independent training, validation, and residual private seed. -/
theorem pruned_phase_iterated_expectation (n k : ℕ) (f : Objective n)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1) :
    (∫ sample, ∫ validation, ∫ seed,
      f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed))
      ∂pricingLaw n ∂uniformClocks n ∂uniformClocks n) =
        expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f := by
  haveI := pricingLaw_probability n
  have hj := prunedPhaseValue_joint_integrable n k f hq0 hq1
  rw [← pruned_phase_expectation n k f hq0 hq1, integral_prod _ hj]
  apply integral_congr_ae
  filter_upwards [hj.prod_right_ae] with sample hs
  exact (integral_prod _ hs).symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedMaskAveraging -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
attribute [local instance] Classical.propDecidable

theorem markAverage_sub (q : ℝ) (n : ℕ) (F G : (Fin n → Bool) → ℝ) :
    markAverage q n (fun b => F b-G b) = markAverage q n F-markAverage q n G := by
  simp only [markAverage,mul_sub,sum_sub_distrib]

theorem markAverage_indicator (q : ℝ) (n : ℕ) (P : (Fin n → Bool) → Prop) :
    markAverage q n (fun b => if P b then (1:ℝ) else 0) = markProbability q n P := by
  simp only [markAverage,markProbability,mul_ite,mul_one,mul_zero]

/-- Averaging the conditional actual-policy guarantee discards bad training
and validation masks at a cost bounded by their proved probabilities. The
finite masks may be adaptive; only the original independent mask law is used. -/
theorem pruned_mask_averaging {n : ℕ} (k : ℕ) (f : Objective n) (hn : Nonnegative f)
    (hq0 : 0 ≤ validationFraction k) (hq1 : validationFraction k ≤ 1)
    (R : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (P : (Fin n → Bool) → (Fin n → Bool) → Prop) (E : (Fin n → Bool) → Prop)
    (g W Z r p e : ℝ) (hg : 0 ≤ g) (hW : 0 ≤ W) (hZ : 0 ≤ Z)
    (hR : ∀ s v, R s v ≤ W)
    (hret : r ≤ markAverage Constants.eta n (fun s => markAverage (validationFraction k) n (R s)))
    (hpool : ∀ s, markProbability (validationFraction k) n (P s) ≤ p)
    (hexc : markProbability Constants.eta n E ≤ e)
    (hgood : ∀ sample validation : Fin n → ℝ,
      ¬P (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation) →
      ¬E (privateMarks Constants.eta sample) →
      g*R (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)-Z ≤
        ∫ seed, f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n) :
    g*r-Z-g*W*(p+e) ≤ expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f := by
  let L := fun s v => g*R s v-Z-g*W*((if P s v then (1:ℝ) else 0)+(if E s then (1:ℝ) else 0))
  let V := fun sample validation => ∫ seed,
    f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n
  have hη0 : 0 ≤ Constants.eta := by norm_num [Constants.eta]
  have hη1 : Constants.eta ≤ 1 := by norm_num [Constants.eta]
  have hgw : 0 ≤ g*W := mul_nonneg hg hW
  have hpoint (sample validation : Fin n → ℝ) :
      L (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation) ≤ V sample validation := by
    have hV : 0 ≤ V sample validation := integral_nonneg (fun seed => hn _)
    have hR' := mul_le_mul_of_nonneg_left
      (hR (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)) hg
    by_cases hp : P (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)
    · dsimp only [L]
      rw [if_pos hp]
      split_ifs <;> nlinarith
    · by_cases he : E (privateMarks Constants.eta sample)
      · dsimp only [L]
        rw [if_neg hp,if_pos he]
        nlinarith
      · simpa only [L,hp,he,↓reduceIte,add_zero,mul_zero,sub_zero] using hgood sample validation hp he
  have hLi (sample : Fin n → ℝ) : Integrable
      (fun validation => L (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation))
      (uniformClocks n) := finite_value_integrable (uniformClocks n) (privateMarks (validationFraction k))
        (measurable_privateMarks n _) (fun mask => L (privateMarks Constants.eta sample) mask)
  have houter : Integrable (fun sample => ∫ validation,
      L (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)
        ∂uniformClocks n) (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) (privateMarks Constants.eta)
      (measurable_privateMarks n _) (fun mask => ∫ validation,
        L mask (privateMarks (validationFraction k) validation) ∂uniformClocks n)
  have havg := integral_mono houter (prunedPhaseValue_sample_integrable n k f hq0 hq1)
    (fun sample => integral_mono (hLi sample)
      (prunedPhaseValue_validation_integrable n k f hq0 hq1 sample) (hpoint sample))
  rw [training_two_phase_average Constants.eta (validationFraction k) hη0 hη1 hq0 hq1 n L,
    pruned_phase_iterated_expectation n k f hq0 hq1] at havg
  have heq : markAverage Constants.eta n (fun s => markAverage (validationFraction k) n (L s)) =
      g*markAverage Constants.eta n (fun s => markAverage (validationFraction k) n (R s))-Z-
        g*W*(markAverage Constants.eta n (fun s => markProbability (validationFraction k) n (P s))+
          markProbability Constants.eta n E) := by
    simp only [L,markAverage_sub,markAverage_mul_left,markAverage_add,markAverage_const,markAverage_indicator]
  rw [heq] at havg
  have hpavg := markAverage_mono Constants.eta hη0 hη1 n
    (fun s => markProbability (validationFraction k) n (P s)) (fun _ => p) hpool
  rw [markAverage_const] at hpavg
  have hloss := mul_le_mul_of_nonneg_left (add_le_add hpavg hexc) hgw
  have hr := mul_le_mul_of_nonneg_left hret hg
  linarith

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.TrainingGoodPoolState -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Fixed-good-pool performance with every initial-state hypothesis discharged
for the deterministic sample/validation-mask state. The remaining assumptions
are only scalar large-budget bounds and the proved pool-size good event. -/
theorem training_canonical_good_pool_value {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hW : 0 < optimum k f)
    (sample validation : Fin n → Bool) (hm : 0 < validationRank k)
    (hwidth : trainingRankWidth k ≤ 1)
    (hpool : ((trainingRankedPool f k (validationRank k) sample validation).card : ℝ) ≤
      (Constants.rho+trainingRankWidth k)*(k : ℝ))
    (hlam : prunedLambda k ≤ Real.log (3/2)) :
    Constants.g*f (O ∩ trainingRankedPool f k (validationRank k) sample validation) -
      max 1 (Constants.rho*(Constants.c-Constants.t1))*excess k f*optimum k f -
      prunedGoodPoolError 10 (trainingRankWidth k) k*optimum k f ≤
      ∫ times, f (prunedObserveRunList k f (trainingCanonicalState k f sample validation)
        (prunedCanonicalList k (trainingLiveSet sample validation) times Constants.t2)).accepted
        ∂uniformClocks n := by
  obtain ⟨hs,hbase,hA,hQ,hT,hP⟩ := trainingCanonicalState_certificate f sample validation hm
  let D := O ∩ trainingRankedPool f k (validationRank k) sample validation
  have hcard : D.card ≤ k := (card_le_card inter_subset_left).trans hO.1
  have hD : D ⊆ prunedFrozenPool k f (trainingCanonicalState k f sample validation).memory ∩
      trainingLiveSet sample validation := by rw [hP]; exact inter_subset_right
  have hcover : (prunedFrozenPool k f (trainingCanonicalState k f sample validation).memory ∩
      trainingLiveSet sample validation) ∩ O ⊆ D := by
    rw [hP,inter_comm]
  have hscale : (trainingCanonicalState k f sample validation).memory.scale ≤ optimum k f :=
    sampleScale_le_optimum k (by omega) f hn (trainingSample sample)
  have hQm : (prunedFrozenPool k f (trainingCanonicalState k f sample validation).memory ∩
      trainingLiveSet sample validation).card ≤ 10*k := by
    rw [hP]
    have hrho : Constants.rho+trainingRankWidth k ≤ 10 := by
      norm_num [Constants.rho] at ⊢
      linarith
    have h := hpool.trans (mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg k))
    exact_mod_cast h
  exact pruned_good_pool_value k hk f hf hn O hO hW (trainingLiveSet sample validation) D hcard
    (trainingCanonicalState k f sample validation) hs hbase hA hQ hT.le hD hcover hscale
    10 hQm (trainingRankWidth k) (by unfold trainingRankWidth; positivity)
    (by simpa only [hP] using hpool) hlam

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCapCount -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- On the early-pool concentration event, the actual final uncapped count
is strictly below the budget. The singleton term is bounded at the fixed
training scale before averaging fresh live clocks. -/
theorem pruned_canonical_below_cap {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht0 : ∀ i ∈ S, 0 ≤ times i)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (L : ℝ) (hpool : ((prunedFrozenPool k f s.memory ∩ S).card : ℝ) ≤ L*k)
    (hexc : (S.filter (fun e => s.memory.scale < f {e})).card ≤ epochWidth k)
    (hmargin : L*Constants.t1 + Constants.sigma*(Constants.t2-Constants.t1) +
      trainingDeviation k/k + 2*(epochWidth k : ℝ)/k + 1/(k:ℝ) < 1)
    (hgood : PoolCountGood (prunedFrozenPool k f s.memory ∩ S) Constants.t1
      (trainingDeviation k) times) :
    (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted.card < k := by
  have hcount := pruned_canonical_total_count k hk f hf hn S times hinj ht0 s hs hb hA hQ hT
  have hgood' := (abs_le.mp hgood).2
  have hset : (prunedFrozenPool k f s.memory ∩ S).filter (fun i => times i ≤ Constants.t1) =
      (prunedFrozenPool k f s.memory ∩ S) ∩ sampleSet Constants.t1 times := by
    ext i
    simp only [mem_filter,mem_inter,sampleSet,mem_univ,true_and]
  rw [hset] at hgood'
  have hexcR : ((S.filter (fun e => s.memory.scale < f {e})).card : ℝ) ≤ epochWidth k := by
    exact_mod_cast hexc
  have ht1 : (0:ℝ) ≤ Constants.t1 := by norm_num [Constants.t1]
  have hpool' := mul_le_mul_of_nonneg_left hpool ht1
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmargin' := (mul_lt_mul_iff_left₀ hkR).mpr hmargin
  have hk0 : (k:ℝ) ≠ 0 := ne_of_gt hkR
  field_simp [hk0] at hmargin'
  have hfinal : ((prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted.card : ℝ) < k := by
    nlinarith
  exact_mod_cast hfinal

/-- Fresh live-clock probability of reaching the hard cap, conditional on a
fixed good pool and fixed good training scale. -/
theorem pruned_canonical_cap_failure {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (L : ℝ) (hpool : ((prunedFrozenPool k f s.memory ∩ S).card : ℝ) ≤ L*k)
    (m : ℕ) (hpoolm : (prunedFrozenPool k f s.memory ∩ S).card ≤ m*k)
    (hexc : (S.filter (fun e => s.memory.scale < f {e})).card ≤ epochWidth k)
    (hmargin : L*Constants.t1 + Constants.sigma*(Constants.t2-Constants.t1) +
      trainingDeviation k/k + 2*(epochWidth k : ℝ)/k + 1/(k:ℝ) < 1) :
    (∫ times, if k ≤ (prunedObserveRunList k f s
      (prunedCanonicalList k S times Constants.t2)).accepted.card then (1:ℝ) else 0
        ∂uniformClocks n) ≤ trainingFailure m Constants.t1 k := by
  have hI := finite_value_integrable (uniformClocks n) _
    (prunedCanonicalRun_regular k f s S id (fun i => measurable_pi_apply i)
      (fun _ => Constants.t2) measurable_const).accepted
    (fun A => if k ≤ A.card then (1:ℝ) else 0)
  have hle : (∫ times, if k ≤ (prunedObserveRunList k f s
      (prunedCanonicalList k S times Constants.t2)).accepted.card then (1:ℝ) else 0
        ∂uniformClocks n) ≤
      ∫ times, if ¬PoolCountGood (prunedFrozenPool k f s.memory ∩ S) Constants.t1
        (trainingDeviation k) times then (1:ℝ) else 0 ∂uniformClocks n := by
    apply integral_mono_ae hI (poolCountGood_integrable _ _ _)
    filter_upwards [uniform_timestamps_interior n,uniform_timestamps_distinct n] with times ht hi
    by_cases hg : PoolCountGood (prunedFrozenPool k f s.memory ∩ S) Constants.t1
      (trainingDeviation k) times
    · have hcap := pruned_canonical_below_cap k hk f hf hn S times hi (fun i _ => (ht i).1)
        s hs hb hA hQ hT L hpool hexc hmargin hg
      simp only [id_eq,not_le.mpr hcap,hg,not_true_eq_false,↓reduceIte,le_refl]
    · simp only [hg,not_false_eq_true,↓reduceIte]
      split_ifs <;> norm_num
  apply hle.trans
  apply uniform_pool_count_failure_rate _ Constants.t1 m
    (by norm_num [Constants.t1]) (by norm_num [Constants.t1])
  have hm : ((prunedFrozenPool k f s.memory ∩ S).card : ℝ) ≤ (m:ℝ)*k := by
    exact_mod_cast hpoolm
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCapValue -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Conditional hard-cap loss for any actual output coupled to the canonical
live execution below the cap. The coupling premise is pointwise almost surely;
the bounded uncapped value and cap-event probability are proved here from the
fixed pool, training scale, and actual queue-count invariants. -/
theorem pruned_canonical_cap_value_loss {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (S : Finset (Fin n))
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (hs : PrunedStateInvariant f s)
    (hb : s.memory.base ⊆ s.seen) (hA : s.accepted = ∅)
    (hQ : s.memory.queue = 0) (hT : s.memory.lastTime ≤ Constants.t1)
    (L : ℝ) (hpool : ((prunedFrozenPool k f s.memory ∩ S).card : ℝ) ≤ L*k)
    (m : ℕ) (hpoolm : (prunedFrozenPool k f s.memory ∩ S).card ≤ m*k)
    (hexc : (S.filter (fun e => s.memory.scale < f {e})).card ≤ epochWidth k)
    (hmargin : L*Constants.t1 + Constants.sigma*(Constants.t2-Constants.t1) +
      trainingDeviation k/k + 2*(epochWidth k : ℝ)/k + 1/(k:ℝ) < 1)
    (actual : (Fin n → ℝ) → ℝ) (hactual : Integrable actual (uniformClocks n))
    (hnactual : ∀ᵐ times ∂uniformClocks n, 0 ≤ actual times)
    (hcouple : ∀ᵐ times ∂uniformClocks n,
      (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted.card < k →
      actual times = f (prunedObserveRunList k f s
        (prunedCanonicalList k S times Constants.t2)).accepted) :
    (∫ times, f (prunedObserveRunList k f s
      (prunedCanonicalList k S times Constants.t2)).accepted ∂uniformClocks n) -
        ((m:ℝ)+1)*optimum k f*trainingFailure m Constants.t1 k ≤
      ∫ times, actual times ∂uniformClocks n := by
  let Bad := fun times => if k ≤ (prunedObserveRunList k f s
    (prunedCanonicalList k S times Constants.t2)).accepted.card then (1:ℝ) else 0
  let B := ((m:ℝ)+1)*optimum k f
  have hB : 0 ≤ B := mul_nonneg (by positivity) (optimum_nonnegative k f hn)
  have hI : Integrable Bad (uniformClocks n) := finite_value_integrable (uniformClocks n) _
    (prunedCanonicalRun_regular k f s S id (fun i => measurable_pi_apply i)
      (fun _ => Constants.t2) measurable_const).accepted
    (fun A => if k ≤ A.card then (1:ℝ) else 0)
  have hpoint : ∀ᵐ times ∂uniformClocks n,
      f (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted ≤
        actual times+B*Bad times := by
    filter_upwards [uniform_timestamps_interior n,hnactual,hcouple] with times ht hnA hc
    by_cases hcap : k ≤ (prunedObserveRunList k f s
      (prunedCanonicalList k S times Constants.t2)).accepted.card
    · have hv := pruned_canonical_value_bound k hk f hf hn S times Constants.t2
        (fun i _ => (ht i).1) s hs hb hA m hpoolm
      simp only [Bad,hcap,↓reduceIte,mul_one]
      exact hv.trans (le_add_of_nonneg_left hnA)
    · rw [hc (not_le.mp hcap)]
      simp only [Bad,hcap,↓reduceIte,mul_zero,add_zero,le_refl]
  have havg := integral_mono_ae (prunedCanonicalValue_integrable k f s S Constants.t2)
    (hactual.add (hI.const_mul B)) hpoint
  simp only [Pi.add_apply] at havg
  rw [integral_add hactual (hI.const_mul B),integral_const_mul] at havg
  have hfail := pruned_canonical_cap_failure k hk f hf hn S s hs hb hA hQ hT L hpool
    m hpoolm hexc hmargin
  change (∫ times, Bad times ∂uniformClocks n) ≤ _ at hfail
  have hloss := mul_le_mul_of_nonneg_left hfail hB
  dsimp only [B] at havg hloss
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCapCoupling -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Change only the private clock-list bookkeeping. -/
def prunedSetClocks {n k : ℕ} (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (clocks : List ℝ) : ExecutionState (prunedQueryPolicy n k).toPolicy :=
  {s with memory := {s.memory with clocks := clocks}}

@[simp] theorem prunedSetClocks_twice {n k : ℕ}
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (a b : List ℝ) :
    prunedSetClocks (prunedSetClocks s a) b = prunedSetClocks s b := rfl

theorem prunedSetClocks_same {n k : ℕ}
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) :
    prunedSetClocks s s.memory.clocks = s := by
  cases s; rfl

theorem prunedObserve_setClocks {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) (clocks : List ℝ) :
    prunedUncappedObserveAt k f raw (prunedSetClocks s clocks) e =
      prunedSetClocks (prunedUncappedObserveAt k f raw s e) clocks := by
  simp only [prunedUncappedObserveAt, prunedSetClocks, prunedObserveProgram, QueryProgram.eval]
  split <;> rfl

theorem prunedObserve_trained {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n) :
    (prunedUncappedObserveAt k f raw s e).memory.trained = s.memory.trained := by
  simp only [prunedUncappedObserveAt, prunedObserveProgram, QueryProgram.eval]
  split <;> rfl

theorem prunedObserveRun_setClocks {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (clocks : List ℝ) :
    prunedObserveRunList k f (prunedSetClocks s clocks) l =
      prunedSetClocks (prunedObserveRunList k f s l) clocks := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    change prunedObserveRunList k f
      (prunedUncappedObserveAt k f item.1 (prunedSetClocks s clocks) item.2) l = _
    rw [prunedObserve_setClocks, ih]
    rfl

/-- Exact refinement of the trained policy continuation when the uncapped
accepted count remains strictly below the budget. The hypothesis is on the
final count only; monotonicity supplies every intermediate cap check. -/
theorem pruned_fold_eq_uncapped_below_cap {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (rest : List ℝ) (ht : s.memory.trained = true)
    (hclocks : s.memory.clocks = l.map Prod.fst ++ rest)
    (htimes : ∀ item ∈ l, Constants.eta ≤ item.1)
    (hcap : (prunedObserveRunList k f s l).accepted.card < k) :
    (l.map Prod.snd).foldl (advance (prunedQueryPolicy n k).toPolicy k f) s =
      prunedSetClocks (prunedObserveRunList k f s l) rest := by
  induction l generalizing s with
  | nil =>
    simp only [List.map_nil, List.nil_append] at hclocks
    change s = prunedSetClocks s rest
    rw [← hclocks, prunedSetClocks_same]
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    have hc : s.accepted.card < k :=
      (card_le_card (prunedObserveRunList_accepted_mono k f ((raw,e)::l) s)).trans_lt hcap
    have hhead : s.memory.clocks.headD 0 = raw := by
      rw [hclocks]; rfl
    have htail : s.memory.clocks.tail = l.map Prod.fst ++ rest := by
      rw [hclocks]; rfl
    have hstep := prunedAdvance_eq_uncappedObserveAt k f s e ht
      (by rw [hhead]; exact htimes (raw,e) (by simp)) hc
    change advance (prunedQueryPolicy n k).toPolicy k f s e =
      prunedUncappedObserveAt k f (s.memory.clocks.headD 0)
        (prunedSetClocks s s.memory.clocks.tail) e at hstep
    rw [hhead, htail, prunedObserve_setClocks] at hstep
    let next := prunedUncappedObserveAt k f raw s e
    have hn : (prunedSetClocks next (l.map Prod.fst ++ rest)).memory.trained = true := by
      exact (prunedObserve_trained k f raw s e).trans ht
    have hnc : (prunedObserveRunList k f
        (prunedSetClocks next (l.map Prod.fst ++ rest)) l).accepted.card < k := by
      rw [prunedObserveRun_setClocks]
      exact hcap
    simp only [List.map_cons, List.foldl_cons]
    rw [hstep, ih _ hn rfl (fun item hi => htimes item (List.mem_cons_of_mem _ hi)) hnc,
      prunedObserveRun_setClocks, prunedSetClocks_twice]
    rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPhaseExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Training is initialized lazily at the first post-training arrival. Even
when there is no such arrival, the accepted set agrees with the canonical
trained observation run. -/
theorem pruned_posttraining_fold {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (coins : Fin n → Bool) (l : List (ℝ × Fin n)) (rest : List ℝ)
    (ht : ∀ item ∈ l, Constants.eta ≤ item.1)
    (hcap : (prunedObserveRunList k f (prunedTrainedState k f [] coins) l).accepted.card < k) :
    ((l.map Prod.snd).foldl (advance (prunedQueryPolicy n k).toPolicy k f)
      (prunedTrainingState k f (l.map Prod.fst ++ rest) (trainingSample coins))).accepted =
        (prunedObserveRunList k f (prunedTrainedState k f [] coins) l).accepted := by
  cases l with
  | nil => rfl
  | cons item l =>
    obtain ⟨raw,e⟩ := item
    simp only [List.map_cons, List.cons_append, List.foldl_cons]
    rw [prunedAdvance_first_posttraining k hk f raw (ht (raw,e) (by simp))]
    have hs : prunedTrainedState k f (l.map Prod.fst ++ rest) coins =
        prunedSetClocks (prunedTrainedState k f [] coins) (l.map Prod.fst ++ rest) := rfl
    rw [hs, prunedObserve_setClocks]
    let next := prunedUncappedObserveAt k f raw (prunedTrainedState k f [] coins) e
    have htrained : (prunedSetClocks next (l.map Prod.fst ++ rest)).memory.trained = true := by
      exact prunedObserve_trained k f raw (prunedTrainedState k f [] coins) e
    have hcount : (prunedObserveRunList k f
        (prunedSetClocks next (l.map Prod.fst ++ rest)) l).accepted.card < k := by
      rw [prunedObserveRun_setClocks]
      exact hcap
    rw [pruned_fold_eq_uncapped_below_cap k f l _ rest htrained rfl
      (fun item hi => ht item (List.mem_cons_of_mem _ hi)) hcount,
      prunedObserveRun_setClocks]
    rfl

/-- The complete actual policy fold, including its training phase and lazy
initialization, agrees with the canonical trained observation run whenever
the latter's final count is below the cap. -/
theorem pruned_full_fold_below_cap {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (coins : Fin n → Bool) (pre post : List (ℝ × Fin n))
    (hpre : ∀ item ∈ pre, item.1 < Constants.eta)
    (hpost : ∀ item ∈ post, Constants.eta ≤ item.1)
    (hS : (pre.map Prod.snd).toFinset = trainingSample coins)
    (hcap : (prunedObserveRunList k f (prunedTrainedState k f [] coins) post).accepted.card < k) :
    (((pre++post).map Prod.snd).foldl (advance (prunedQueryPolicy n k).toPolicy k f)
      (prunedTrainingState k f ((pre++post).map Prod.fst) ∅)).accepted =
        (prunedObserveRunList k f (prunedTrainedState k f [] coins) post).accepted := by
  rw [List.map_append, List.map_append, List.foldl_append,
    pruned_training_fold k hk f pre (post.map Prod.fst) ∅ hpre, empty_union, hS]
  have h := pruned_posttraining_fold k hk f coins post [] hpost hcap
  simpa only [List.append_nil] using h

/-- Exact full timestamp-policy coupling, with an arbitrary chronological
partition into the strict training prefix and the subsequent phases. -/
theorem prunedTimestamp_below_cap {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (seed : PricingSeed n) (coins : Fin n → Bool) (pre post : List (ℝ × Fin n))
    (hlabels : (pre++post).map Prod.snd = timedArrivals univ seed.1)
    (hclocks : (pre++post).map Prod.fst =
      ((List.finRange n).map seed.1).mergeSort (· ≤ ·))
    (hpre : ∀ item ∈ pre, item.1 < Constants.eta)
    (hpost : ∀ item ∈ post, Constants.eta ≤ item.1)
    (hS : (pre.map Prod.snd).toFinset = trainingSample coins)
    (hcap : (prunedObserveRunList k f (prunedTrainedState k f [] coins) post).accepted.card < k) :
    prunedTimestampOutput n k f seed =
      (prunedObserveRunList k f (prunedTrainedState k f [] coins) post).accepted := by
  rw [prunedTimestampOutput_eq_runList]
  unfold runList
  change (List.foldl (advance (prunedQueryPolicy n k).toPolicy k f)
    ⟨prunedInitial seed (f ∅), ∅, ∅⟩ (timedArrivals univ seed.1)).accepted = _
  rw [← prunedTrainingState_initial n k f seed, ← hclocks, ← hlabels]
  exact pruned_full_fold_below_cap k hk f coins pre post hpre hpost hS hcap

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedCanonicalTraining -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedSampleMask {n : ℕ} (times : Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (times i < Constants.eta)

noncomputable def prunedPostArrivals {n : ℕ} (times : Fin n → ℝ) : List (ℝ × Fin n) :=
  ((timedArrivals univ times).filter (fun i => decide (Constants.eta ≤ times i))).map
    (fun i => (times i,i))

theorem sorted_private_clocks_chronological {n : ℕ} (times : Fin n → ℝ) :
    ((List.finRange n).map times).mergeSort (· ≤ ·) =
      (timedArrivals univ times).map times := by
  rw [sorted_clocks_eq_rank, ← arrivalEquiv_ofFn, List.map_ofFn]

/-- Fully instantiated policy coupling for the actual strict training
sample. There are no assumed chronology or initialization certificates. -/
theorem prunedTimestamp_training_decomposition {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : Objective n) (seed : PricingSeed n)
    (hcap : (prunedObserveRunList k f
      (prunedTrainedState k f [] (prunedSampleMask seed.1))
      (prunedPostArrivals seed.1)).accepted.card < k) :
    prunedTimestampOutput n k f seed =
      (prunedObserveRunList k f (prunedTrainedState k f [] (prunedSampleMask seed.1))
        (prunedPostArrivals seed.1)).accepted := by
  let l := timedArrivals univ seed.1
  let pre := l.filter (fun i => decide (seed.1 i < Constants.eta))
  let post := l.filter (fun i => decide (Constants.eta ≤ seed.1 i))
  have hpart : pre++post = l :=
    sorted_filter_partition_lt seed.1 l (timedArrivals_sorted univ seed.1) Constants.eta
  let events := fun i => (seed.1 i,i)
  apply prunedTimestamp_below_cap k hk f seed (prunedSampleMask seed.1)
    (pre.map events) (post.map events)
  · simpa only [List.map_append, List.map_map, events, Function.comp_def, List.map_id']
      using hpart
  · rw [← List.map_append, List.map_map, hpart, sorted_private_clocks_chronological]
    rfl
  · intro item hi
    obtain ⟨i,hiLabel,rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hiLabel).2
  · intro item hi
    obtain ⟨i,hiLabel,rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true (List.mem_filter.mp hiLabel).2
  · ext i
    simp [pre,l,events,trainingSample,prunedSampleMask]
  · exact hcap

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPhaseOrdering -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem spliceTimes_injective_of_interior {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (flags times : Fin n → ℝ) (ht : ∀ i, 0 ≤ times i ∧ times i < 1)
    (hinj : Function.Injective times) : Function.Injective (spliceTimes p flags times) := by
  have hsplit (i : Fin n) : spliceTimes p flags times i < p ↔ flags i ≤ p := by
    unfold spliceTimes uniformSplice
    by_cases h : flags i ≤ p
    · simp only [h, ↓reduceIte, iff_true]; nlinarith [(ht i).2]
    · simp only [h, ↓reduceIte, iff_false, not_lt]; nlinarith [(ht i).1]
  intro i j hij
  have hm : flags i ≤ p ↔ flags j ≤ p := by rw [← hsplit i, ← hsplit j, hij]
  unfold spliceTimes uniformSplice at hij
  by_cases hi : flags i ≤ p
  · rw [if_pos hi, if_pos (hm.mp hi)] at hij
    exact hinj (mul_left_cancel₀ hp0.ne' hij)
  · rw [if_neg hi, if_neg (fun hj => hi (hm.mpr hj))] at hij
    apply hinj
    nlinarith

theorem prunedPhaseSeed_injective {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) (hinj : Function.Injective seed.1) :
    Function.Injective (prunedPhaseSeed k sample validation seed).1 := by
  apply spliceTimes_injective_of_interior Constants.eta
    (by norm_num [Constants.eta]) (by norm_num [Constants.eta])
  · intro i
    exact uniformSplice_interior _ _ _ hq0 hq1 (ht i).1 (ht i).2
  · exact spliceTimes_injective_of_interior _ hq0 hq1 validation seed.1 ht hinj

theorem prunedPhaseSeed_sampleMask {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) :
    prunedSampleMask (prunedPhaseSeed k sample validation seed).1 = privateMarks Constants.eta sample := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [prunedSampleMask, privateMarks, decide_eq_true_eq]
  exact prunedPhaseSeed_training_iff k sample validation seed i hq0 hq1 (ht i).1 (ht i).2

theorem prunedPhaseSeed_live_raw {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) (i : Fin n)
    (hs : Constants.eta < sample i) (hv : validationFraction k < validation i) :
    (prunedPhaseSeed k sample validation seed).1 i = prunedLiveRawTime k (seed.1 i) := by
  simp only [prunedPhaseSeed, spliceSeed, spliceTimes, uniformSplice,
    not_le.mpr hs, not_le.mpr hv, ↓reduceIte, prunedLiveRawTime, validationEnd]
  ring

/-- Sorting depends only on the relative order of the timestamps of the
active labels. This permits the affine live-phase rescaling. -/
theorem timedArrivals_order_iff {n : ℕ} (S : Finset (Fin n)) (t u : Fin n → ℝ)
    (ht : Function.Injective t)
    (hord : ∀ a ∈ S, ∀ b ∈ S, t a ≤ t b ↔ u a ≤ u b) :
    timedArrivals S t = timedArrivals S u := by
  letI : Std.Antisymm (fun a b : Fin n => t a ≤ t b) :=
    ⟨fun _ _ hab hba => ht (le_antisymm hab hba)⟩
  have hu : (timedArrivals S u).Pairwise (fun a b => t a ≤ t b) := by
    apply (timedArrivals_sorted S u).imp_of_mem
    intro a b ha hb hab
    exact (hord a ((mem_timedArrivals S u a).mp ha) b ((mem_timedArrivals S u b).mp hb)).mpr hab
  apply List.Perm.eq_of_pairwise' (timedArrivals_sorted _ _) hu
  apply (List.perm_ext_iff_of_nodup (timedArrivals_nodup _ _) (timedArrivals_nodup _ _)).mpr
  intro e
  simp

theorem prunedPhaseSeed_live_order {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq1 : validationFraction k < 1) (hinj : Function.Injective seed.1) :
    let S := trainingLiveSet (privateMarks Constants.eta sample)
      (privateMarks (validationFraction k) validation)
    timedArrivals S (prunedPhaseSeed k sample validation seed).1 = timedArrivals S seed.1 := by
  intro S
  symm
  apply timedArrivals_order_iff S seed.1 _ hinj
  intro a ha b hb
  have ha' : Constants.eta < sample a ∧ validationFraction k < validation a := by
    simpa [S,trainingLiveSet,privateMarks,not_le] using ha
  have hb' : Constants.eta < sample b ∧ validationFraction k < validation b := by
    simpa [S,trainingLiveSet,privateMarks,not_le] using hb
  rw [prunedPhaseSeed_live_raw k sample validation seed a ha'.1 ha'.2,
    prunedPhaseSeed_live_raw k sample validation seed b hb'.1 hb'.2]
  have hpos : 0 < 1-validationEnd k := by
    unfold validationEnd
    norm_num [Constants.eta] at ⊢
    nlinarith
  unfold prunedLiveRawTime
  exact ((add_le_add_iff_left _).trans (mul_le_mul_iff_right₀ hpos)).symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedPhasePartition -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def prunedPhaseValidationLabels {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) : List (Fin n) :=
  timedArrivals (trainingValidationSet (privateMarks Constants.eta sample)
    (privateMarks (validationFraction k) validation)) (prunedPhaseSeed k sample validation seed).1

/-- The actual post-training list splits into the validation labels and the
fresh chronological live list. The live affine clocks are exactly those used
by the fixed-state pruned analysis. -/
theorem prunedPhaseSeed_post_partition {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) (hinj : Function.Injective seed.1) :
    prunedPostArrivals (prunedPhaseSeed k sample validation seed).1 =
      (prunedPhaseValidationLabels k sample validation seed).map
        (fun i => ((prunedPhaseSeed k sample validation seed).1 i,i)) ++
      (timedArrivals (trainingLiveSet (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation)) seed.1).map
          (fun i => (prunedLiveRawTime k (seed.1 i),i)) := by
  let raw := (prunedPhaseSeed k sample validation seed).1
  let s := privateMarks Constants.eta sample
  let v := privateMarks (validationFraction k) validation
  let P := univ.filter (fun i => Constants.eta ≤ raw i)
  have hrinj : Function.Injective raw :=
    prunedPhaseSeed_injective k sample validation seed hq0 hq1 ht hinj
  have hV : P.filter (fun i => raw i < validationEnd k) = trainingValidationSet s v := by
    ext i
    have htrain := prunedPhaseSeed_training_iff k sample validation seed i hq0 hq1 (ht i).1 (ht i).2
    change raw i < Constants.eta ↔ sample i ≤ Constants.eta at htrain
    by_cases hsi : sample i ≤ Constants.eta
    · have hr := htrain.mpr hsi
      simp [P,trainingValidationSet,s,v,privateMarks,hsi,not_le.mpr hr]
    · have hr : Constants.eta ≤ raw i := le_of_not_gt (fun h => hsi (htrain.mp h))
      have hv := prunedPhaseSeed_validation_iff k sample validation seed i
        (lt_of_not_ge hsi) hq0 hq1 (ht i).1 (ht i).2
      change raw i < validationEnd k ↔ validation i ≤ validationFraction k at hv
      simp [P,trainingValidationSet,s,v,privateMarks,hsi,hr,hv,not_le.mp hsi]
  have hL : P.filter (fun i => validationEnd k ≤ raw i) = trainingLiveSet s v := by
    ext i
    have htrain := prunedPhaseSeed_training_iff k sample validation seed i hq0 hq1 (ht i).1 (ht i).2
    change raw i < Constants.eta ↔ sample i ≤ Constants.eta at htrain
    by_cases hsi : sample i ≤ Constants.eta
    · have hr := htrain.mpr hsi
      simp [P,trainingLiveSet,s,v,privateMarks,hsi,not_le.mpr hr]
    · have hr : Constants.eta ≤ raw i := le_of_not_gt (fun h => hsi (htrain.mp h))
      have hv := prunedPhaseSeed_validation_iff k sample validation seed i
        (lt_of_not_ge hsi) hq0 hq1 (ht i).1 (ht i).2
      change raw i < validationEnd k ↔ validation i ≤ validationFraction k at hv
      have hnv : validationEnd k ≤ raw i ↔ validationFraction k < validation i := by
        simpa only [not_lt, not_le] using not_congr hv
      simp [P,trainingLiveSet,s,v,privateMarks,hsi,hr,hnv,not_le.mp hsi]
  have hpart := sorted_filter_partition_lt raw (timedArrivals P raw)
    (timedArrivals_sorted P raw) (validationEnd k)
  rw [← timedArrivals_filter P raw hrinj, ← timedArrivals_filter P raw hrinj, hV, hL] at hpart
  have hpost : prunedPostArrivals raw = (timedArrivals P raw).map (fun i => (raw i,i)) := by
    unfold prunedPostArrivals
    rw [← timedArrivals_filter univ raw hrinj]
  rw [hpost, ← hpart, List.map_append]
  change (timedArrivals (trainingValidationSet s v) raw).map _ ++
      (timedArrivals (trainingLiveSet s v) raw).map _ = _
  congr 1
  rw [prunedPhaseSeed_live_order k sample validation seed hq1 hinj]
  apply List.map_congr_left
  intro i hi
  have hiS := (mem_timedArrivals (trainingLiveSet s v) seed.1 i).mp hi
  have hi' : Constants.eta < sample i ∧ validationFraction k < validation i := by
    simpa [s,v,trainingLiveSet,privateMarks,not_le] using hiS
  exact congrArg (fun t => (t,i)) (prunedPhaseSeed_live_raw k sample validation seed i hi'.1 hi'.2)

theorem prunedPhaseValidationLabels_mem {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n) (i : Fin n) :
    i ∈ prunedPhaseValidationLabels k sample validation seed ↔
      i ∉ trainingSample (privateMarks Constants.eta sample) ∧
        privateMarks (validationFraction k) validation i = true := by
  rw [prunedPhaseValidationLabels, mem_timedArrivals, mem_trainingValidationSet]

theorem prunedPhaseValidationLabels_before {n : ℕ} (k : ℕ)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) (i : Fin n)
    (hi : i ∈ prunedPhaseValidationLabels k sample validation seed) :
    (prunedPhaseSeed k sample validation seed).1 i < validationEnd k := by
  have him := (prunedPhaseValidationLabels_mem k sample validation seed i).mp hi
  have hs : Constants.eta < sample i := by
    simpa [trainingSample,privateMarks,not_le] using him.1
  exact (prunedPhaseSeed_validation_iff k sample validation seed i hs hq0 hq1
    (ht i).1 (ht i).2).mpr (by simpa [privateMarks] using him.2)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedHorizonExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem prunedObserve_after_horizon {n : ℕ} (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (e : Fin n)
    (hv : validationEnd k ≤ raw) (ht : Constants.t2 < prunedLiveTime k raw) :
    (prunedUncappedObserveAt k f raw s e).accepted = s.accepted := by
  have hd : ((prunedObserveProgram k raw s.memory (insert e s.seen) s.accepted e).eval
      (fun S => f S.val)).2 = false := by
    rw [prunedObserveProgram_decision k f raw s.memory (insert e s.seen) s.accepted e]
    simp only [not_lt.mpr hv, ↓reduceIte,
      prunedLiveTest, not_le.mpr ht, false_and, and_false, decide_false]
  simp only [prunedUncappedObserveAt, hd, Bool.false_eq_true, ↓reduceIte]

/-- Subsequent arrivals after the stopping horizon cannot change the accepted
set, even though the implementation continues consuming clocks and queries. -/
theorem prunedObserveRun_after_horizon {n : ℕ} (k : ℕ) (f : Objective n)
    (l : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : ∀ item ∈ l, validationEnd k ≤ item.1 ∧ Constants.t2 < prunedLiveTime k item.1) :
    (prunedObserveRunList k f s l).accepted = s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons item l ih =>
    obtain ⟨raw,e⟩ := item
    change (prunedObserveRunList k f (prunedUncappedObserveAt k f raw s e) l).accepted = _
    rw [ih _ (fun item hi => ht item (List.mem_cons_of_mem _ hi))]
    exact prunedObserve_after_horizon k f raw s e (ht (raw,e) (by simp)).1 (ht (raw,e) (by simp)).2

theorem prunedObserveRun_append_after_horizon {n : ℕ} (k : ℕ) (f : Objective n)
    (pre post : List (ℝ × Fin n)) (s : ExecutionState (prunedQueryPolicy n k).toPolicy)
    (ht : ∀ item ∈ post, validationEnd k ≤ item.1 ∧ Constants.t2 < prunedLiveTime k item.1) :
    (prunedObserveRunList k f s (pre++post)).accepted =
      (prunedObserveRunList k f s pre).accepted := by
  unfold prunedObserveRunList
  rw [List.foldl_append]
  exact prunedObserveRun_after_horizon k f post _ ht

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedSplicedExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
attribute [local instance] Classical.propDecidable

theorem pruned_live_stop {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (s : ExecutionState (prunedQueryPolicy n k).toPolicy) (S : Finset (Fin n))
    (times : Fin n → ℝ) (hinj : Function.Injective times)
    (ht : ∀ i ∈ S, 0 ≤ times i ∧ times i ≤ 1) :
    (prunedObserveRunList k f s ((timedArrivals S times).map
      (fun i => (prunedLiveRawTime k (times i),i)))).accepted =
        (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted := by
  have hset : S.filter (fun i => times i ≤ 1) = S := by
    exact filter_eq_self.mpr (fun i hi => (ht i hi).2)
  have hfull : prunedCanonicalList k S times 1 =
      (timedArrivals S times).map (fun i => (prunedLiveRawTime k (times i),i)) := by
    simp only [prunedCanonicalList, hset]
  rw [← hfull, ← prunedCanonicalList_partition k S times hinj Constants.t2 1
    (by norm_num [Constants.t2])]
  apply prunedObserveRun_append_after_horizon
  intro item hi
  obtain ⟨i,hiLabel,rfl⟩ := List.mem_map.mp hi
  have hiS := (mem_timedArrivals _ times i).mp hiLabel
  obtain ⟨hiS,hiTime⟩ := mem_filter.mp hiS
  exact ⟨prunedLiveRawTime_ge_validation k hk _ (ht i hiS).1,
    by rw [prunedLiveTime_rawTime k hk]; exact hiTime.1⟩

/-- Full pathwise phase identification. The independently sampled masks
determine the canonical live state; all validation-order dependence is
removed by the proved live-state equivalence. -/
theorem pruned_spliced_uncapped {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) (hinj : Function.Injective seed.1) :
    let s := privateMarks Constants.eta sample
    let v := privateMarks (validationFraction k) validation
    (prunedObserveRunList k f (prunedTrainedState k f []
      (prunedSampleMask (prunedPhaseSeed k sample validation seed).1))
      (prunedPostArrivals (prunedPhaseSeed k sample validation seed).1)).accepted =
        (prunedObserveRunList k f (trainingCanonicalState k f s v)
          (prunedCanonicalList k (trainingLiveSet s v) seed.1 Constants.t2)).accepted := by
  intro s v
  let labels := prunedPhaseValidationLabels k sample validation seed
  let phase := labels.map (fun i => ((prunedPhaseSeed k sample validation seed).1 i,i))
  let live := (timedArrivals (trainingLiveSet s v) seed.1).map
    (fun i => (prunedLiveRawTime k (seed.1 i),i))
  have hp : ∀ x ∈ phase, x.1 < validationEnd k := by
    intro x hx
    obtain ⟨i,hiLabel,rfl⟩ := List.mem_map.mp hx
    exact prunedPhaseValidationLabels_before k sample validation seed hq0 hq1 ht i hiLabel
  have hl : phase.map Prod.snd = labels := by
    simp only [phase, List.map_map, Function.comp_def, List.map_id']
  have hnodup : (phase.map Prod.snd).Nodup := by
    rw [hl]
    exact timedArrivals_nodup _ _
  have hlabels : ∀ e, e ∈ phase.map Prod.snd ↔ e ∉ trainingSample s ∧ v e = true := by
    rw [hl]
    exact prunedPhaseValidationLabels_mem k sample validation seed
  have hv : ∀ x ∈ live, validationEnd k ≤ x.1 := by
    intro x hx
    obtain ⟨i,hiLabel,rfl⟩ := List.mem_map.mp hx
    exact prunedLiveRawTime_ge_validation k hk _ (ht i).1
  rw [prunedPhaseSeed_sampleMask k sample validation seed hq0 hq1 ht,
    prunedPhaseSeed_post_partition k sample validation seed hq0 hq1 ht hinj]
  change (prunedObserveRunList k f (prunedTrainedState k f [] s) (phase++live)).accepted = _
  have hfold : prunedObserveRunList k f (prunedTrainedState k f [] s) (phase++live) =
      prunedObserveRunList k f (prunedObserveRunList k f (prunedTrainedState k f [] s) phase) live := by
    simp only [prunedObserveRunList, List.foldl_append]
  rw [hfold, trainingCanonicalState_after_validation f s v [] phase live hp hnodup hlabels hv]
  exact pruned_live_stop k hk f _ _ seed.1 hinj (fun i _ => ⟨(ht i).1,(ht i).2.le⟩)

/-- The actual capped polynomial-query policy agrees with the canonical
independent-mask live execution on the good final-count event. All training,
validation, sorting, threshold and stopping-horizon refinements are proved. -/
theorem pruned_spliced_capped {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (sample validation : Fin n → ℝ) (seed : PricingSeed n)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1) (hinj : Function.Injective seed.1)
    (hcap : (prunedObserveRunList k f
      (trainingCanonicalState k f (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation))
      (prunedCanonicalList k (trainingLiveSet (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation)) seed.1 Constants.t2)).accepted.card < k) :
    prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed) =
      (prunedObserveRunList k f
        (trainingCanonicalState k f (privateMarks Constants.eta sample)
          (privateMarks (validationFraction k) validation))
        (prunedCanonicalList k (trainingLiveSet (privateMarks Constants.eta sample)
          (privateMarks (validationFraction k) validation)) seed.1 Constants.t2)).accepted := by
  have huncapped := pruned_spliced_uncapped k hk f sample validation seed hq0 hq1 ht hinj
  rw [prunedTimestamp_training_decomposition k (by omega) f _ (by rw [huncapped]; exact hcap)]
  exact huncapped

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.ExceptionalTail -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Exact no-heads probability on any fixed subset of independent Bernoulli
coordinates. Independence is supplied by the proved product factorization. -/
theorem markProbability_all_false (q : ℝ) (n : ℕ) (I : Finset (Fin n)) :
    markProbability q n (fun b => ∀ i ∈ I, b i = false) = (1 - q)^I.card := by
  classical
  let F : Fin n → Bool → ℝ := fun i b => if i ∈ I then if b then 0 else 1 else 1
  have hp (b : Fin n → Bool) :
      (∏ i, F i (b i)) = if (∀ i ∈ I, b i = false) then 1 else 0 := by
    simp only [F, Fintype.prod_ite_mem]
    by_cases he : ∀ i ∈ I, b i = false
    · rw [if_pos he]
      apply prod_eq_one
      intro i hi
      simp [he i hi]
    · rw [if_neg he]
      push_neg at he
      obtain ⟨i, hi, hb⟩ := he
      have ht : b i = true := by cases h : b i <;> simp_all
      exact prod_eq_zero hi (by simp [ht])
  have havg : markProbability q n (fun b => ∀ i ∈ I, b i = false) =
      markAverage q n (fun b => ∏ i, F i (b i)) := by
    unfold markProbability markAverage
    apply sum_congr rfl
    intro b _
    simp only [hp]
    split_ifs <;> ring
  rw [havg, markAverage_product]
  have hf (i : Fin n) : q * F i true + (1 - q) * F i false =
      if i ∈ I then 1 - q else 1 := by
    by_cases hi : i ∈ I <;> simp [F, hi] <;> ring
  simp only [hf, Fintype.prod_ite_mem, prod_const]

/-- Every element of `E` precedes every sampled element in the fixed order.
If there are at least `ℓ` such elements, none of the first `ℓ` ranks was sampled.
This deterministic implication applies even if `E` depends on all sample coins. -/
theorem exceptional_implies_prefix_unsampled {n ℓ : ℕ} (coins : Fin n → Bool)
    (E : Finset (Fin n))
    (hbefore : ∀ i ∈ E, ∀ j, coins j = true → i.val < j.val)
    (hsize : ℓ ≤ E.card) : ∀ j ∈ rankPrefix n ℓ, coins j = false := by
  intro j hj
  have hjℓ : j.val < ℓ := (mem_rankPrefix j).mp hj
  by_contra h
  have ht : coins j = true := by cases hb : coins j <;> simp_all
  have hsub : E ⊆ rankPrefix n j.val := by
    intro i hi
    exact (mem_rankPrefix i).mpr (hbefore i hi j ht)
  have hc := card_le_card hsub
  rw [rankPrefix_card] at hc
  have hm := Nat.min_le_right n j.val
  omega

/-- Uniform exceptional-count tail in `lem:retention`: any random set lying
strictly before all sampled ranks has at least `ℓ` elements with probability at
most `(1-q)^ℓ`, under the actual independent Bernoulli training law. There is no
assumption of independence between that set and the sample. -/
theorem exceptional_count_tail (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n ℓ : ℕ) (E : (Fin n → Bool) → Finset (Fin n))
    (hbefore : ∀ coins i, i ∈ E coins → ∀ j, coins j = true → i.val < j.val) :
    markProbability q n (fun coins => ℓ ≤ (E coins).card) ≤ (1 - q)^ℓ := by
  classical
  by_cases hℓ : ℓ ≤ n
  · have hbound := markProbability_mono q hq hq1 n
      (fun coins => ℓ ≤ (E coins).card)
      (fun coins => ∀ j ∈ rankPrefix n ℓ, coins j = false)
      (fun coins hsize => exceptional_implies_prefix_unsampled coins (E coins) (hbefore coins) hsize)
    rw [markProbability_all_false, rankPrefix_card, Nat.min_eq_right hℓ] at hbound
    exact hbound
  · have hcard (coins : Fin n → Bool) : ¬ ℓ ≤ (E coins).card := by
      have hc := card_le_card (subset_univ (E coins))
      simp only [card_univ, Fintype.card_fin] at hc
      omega
    simp only [markProbability, hcard, ite_false, sum_const_zero]
    exact pow_nonneg (sub_nonneg.mpr hq1) ℓ

/-- The exact set of singleton-exceptional elements for nonnegative values:
unsampled elements whose singleton exceeds every sampled singleton and zero.
The fixed ranking may break equal-value ties arbitrarily. -/
noncomputable def rankedExceptional {n : ℕ} (value : Fin n → ℝ)
    (coins : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => coins i = false ∧ 0 < value i ∧
    ∀ j, coins j = true → value j < value i)

/-- The singleton-exceptional tail of `lem:retention`, for any nonincreasing
ranking of singleton values and independent training memberships. This includes
an empty training set with sample maximum zero. -/
theorem singleton_exceptional_tail (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (n ℓ : ℕ) (value : Fin n → ℝ) (hvalue : Antitone value) :
    markProbability q n (fun coins => ℓ ≤ (rankedExceptional value coins).card) ≤
      (1 - q)^ℓ := by
  apply exceptional_count_tail q hq hq1 n ℓ (rankedExceptional value)
  intro coins i hi j hj
  have hv := (mem_filter.mp hi).2.2.2 j hj
  by_contra h
  have hji : j ≤ i := by exact Nat.le_of_not_gt h
  have hm := hvalue hji
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.ExceptionalExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Reindexing singleton ranks preserves the exceptional set exactly, even
when singleton values tie. -/
theorem rankedExceptional_reindex {n : ℕ} (value : Fin n → ℝ)
    (coins : Fin n → Bool) (e : Equiv.Perm (Fin n)) :
    rankedExceptional (value ∘ e) (coins ∘ e) =
      (rankedExceptional value coins).preimage e e.injective.injOn := by
  classical
  ext i
  simp only [rankedExceptional, mem_filter, mem_univ, true_and, mem_preimage,
    Function.comp_apply]
  constructor
  · rintro ⟨hi,hp,ha⟩
    refine ⟨hi,hp,?_⟩
    intro j hj
    simpa using ha (e.symm j) (by simpa using hj)
  · rintro ⟨hi,hp,ha⟩
    exact ⟨hi,hp,fun j hj => ha (e j) hj⟩

/-- Singleton-exceptional tail for arbitrary singleton values under actual
independent uniform clocks. The ranking is constructed, not assumed. -/
theorem singleton_exceptional_uniform {n : ℕ} (value : Fin n → ℝ)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ℓ : ℕ) :
    (∫ times, if ℓ ≤ (rankedExceptional value (privateMarks q times)).card
      then (1:ℝ) else 0 ∂uniformClocks n) ≤ (1-q)^ℓ := by
  classical
  obtain ⟨e,he⟩ := exists_value_ranking value
  have hcard (times : Fin n → ℝ) :
      (rankedExceptional (value ∘ e) (privateMarks q (times ∘ e))).card =
        (rankedExceptional value (privateMarks q times)).card := by
    change (rankedExceptional (value ∘ e) ((privateMarks q times) ∘ e)).card = _
    rw [rankedExceptional_reindex]
    simp [card_preimage, e.surjective.range_eq]
  have hr := uniform_integral_reindex e (fun times =>
    if ℓ ≤ (rankedExceptional (value ∘ e) (privateMarks q times)).card then (1:ℝ) else 0)
  simp only [hcard] at hr
  rw [hr, uniform_marks_average q hq hq1 n
    (fun b => if ℓ ≤ (rankedExceptional (value ∘ e) b).card then (1:ℝ) else 0)]
  convert singleton_exceptional_tail q hq hq1 n ℓ (value ∘ e) he using 1
  simp only [markAverage, markProbability, mul_ite, mul_one, mul_zero]
  apply sum_congr rfl
  intro b _
  by_cases hb : ℓ ≤ (rankedExceptional (value ∘ e) b).card
  · simp only [hb, ite_true]
  · simp only [hb, ite_false]

/-- Actual exceptional labels for a training sample and its singleton scale.
The scale includes zero, matching the concrete policy's empty-sample behavior. -/
noncomputable def singletonExceptional {n : ℕ} (f : Objective n)
    (q : ℝ) (times : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter (fun i => sampleScale f (sampleSet q times) < f {i})

theorem singletonExceptional_eq_ranked {n : ℕ} (f : Objective n)
    (q : ℝ) (times : Fin n → ℝ) :
    singletonExceptional f q times = rankedExceptional (fun i => f {i}) (privateMarks q times) := by
  classical
  ext i
  simp only [singletonExceptional, rankedExceptional, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    have hiS : i ∉ sampleSet q times := fun h =>
      (not_lt_of_ge (singleton_le_sampleScale f _ i h)) hi
    refine ⟨?_, (sampleScale_nonnegative f _).trans_lt hi, ?_⟩
    · simpa [sampleSet, privateMarks] using hiS
    · intro j hj
      have hjS : j ∈ sampleSet q times := by simpa [sampleSet, privateMarks] using hj
      exact (singleton_le_sampleScale f _ j hjS).trans_lt hi
  · rintro ⟨_,hp,ha⟩
    unfold sampleScale
    apply (max'_lt_iff _ _).mpr
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact ha j (by simpa [sampleSet, privateMarks] using hj)

/-- Unconditional execution-scale exceptional-count tail. This bounds all
labels above the actual training maximum, hence also any later validation pool. -/
theorem singletonExceptional_tail {n : ℕ} (f : Objective n)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ℓ : ℕ) :
    (∫ times, if ℓ ≤ (singletonExceptional f q times).card then (1:ℝ) else 0
      ∂uniformClocks n) ≤ (1-q)^ℓ := by
  simp only [singletonExceptional_eq_ranked]
  exact singleton_exceptional_uniform (fun i => f {i}) q hq hq1 ℓ

/-- The concrete policy uses a strict training cutoff. Its exceptional-count
law is unchanged, because independent uniform clocks avoid that cutoff a.s. -/
theorem singletonExceptional_strict_tail {n : ℕ} (f : Objective n)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (ℓ : ℕ) :
    (∫ times : Fin n → ℝ, if ℓ ≤
      (univ.filter (fun i => sampleScale f (univ.filter (fun j => times j < q)) < f {i})).card
      then (1:ℝ) else 0 ∂uniformClocks n) ≤ (1-q)^ℓ := by
  classical
  have hne : ∀ᵐ times ∂uniformClocks n, ∀ i, times i ≠ q :=
    Filter.eventually_all.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
        (unitLaw.ae_ne q))
  have heq : (∫ times : Fin n → ℝ, if ℓ ≤
      (univ.filter (fun i => sampleScale f (univ.filter (fun j => times j < q)) < f {i})).card
      then (1:ℝ) else 0 ∂uniformClocks n) =
      ∫ times, if ℓ ≤ (singletonExceptional f q times).card then (1:ℝ) else 0
        ∂uniformClocks n := by
    apply integral_congr_ae
    filter_upwards [hne] with times ht
    have hs : (univ.filter (fun j => times j < q)) = sampleSet q times := by
      ext i
      simp only [mem_filter, mem_univ, true_and, sampleSet]
      exact lt_iff_le_and_ne.trans (and_iff_left (ht i))
    rw [hs]
    rfl
  rw [heq]
  exact singletonExceptional_tail f q hq hq1 ℓ

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingExceptionalLaw -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Singleton exception count of the actual mask-only training state. It
is independent of the validation mask, and all later pool exceptions form a
subset of this set. -/
noncomputable def trainingExceptional {n : ℕ} (f : Objective n)
    (sample : Fin n → Bool) : Finset (Fin n) :=
  univ.filter (fun i => sampleScale f (trainingSample sample) < f {i})

theorem trainingExceptional_privateMarks {n : ℕ} (f : Objective n)
    (q : ℝ) (flags : Fin n → ℝ) :
    trainingExceptional f (privateMarks q flags) = singletonExceptional f q flags := by
  have he : trainingSample (privateMarks q flags) = sampleSet q flags := by
    ext i
    simp only [trainingSample,privateMarks,sampleSet,mem_filter,decide_eq_true_eq]
  simp only [trainingExceptional,he,singletonExceptional]

/-- Uniform independent training-mask probability of too many exceptional
singletons, with the same exact vanishing rate used in the queue analysis. -/
theorem trainingExceptional_failure {n : ℕ} (f : Objective n) (k : ℕ) :
    (∫ flags, if epochWidth k < (trainingExceptional f
      (privateMarks Constants.eta flags)).card then (1:ℝ) else 0 ∂uniformClocks n) ≤
        (1-Constants.eta)^⌊Real.sqrt (k:ℝ)⌋₊ := by
  have hI : Integrable (fun flags => if epochWidth k < (trainingExceptional f
      (privateMarks Constants.eta flags)).card then (1:ℝ) else 0) (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _ (measurable_privateMarks n Constants.eta)
      (fun sample => if epochWidth k < (trainingExceptional f sample).card then (1:ℝ) else 0)
  have hJ : Integrable (fun flags => if ⌊Real.sqrt (k:ℝ)⌋₊ ≤ (trainingExceptional f
      (privateMarks Constants.eta flags)).card then (1:ℝ) else 0) (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _ (measurable_privateMarks n Constants.eta)
      (fun sample => if ⌊Real.sqrt (k:ℝ)⌋₊ ≤ (trainingExceptional f sample).card then (1:ℝ) else 0)
  calc
    _ ≤ ∫ flags, if ⌊Real.sqrt (k:ℝ)⌋₊ ≤ (trainingExceptional f
        (privateMarks Constants.eta flags)).card then (1:ℝ) else 0 ∂uniformClocks n := by
      apply integral_mono hI hJ
      intro flags
      have hfloor : ⌊Real.sqrt (k:ℝ)⌋₊ ≤ epochWidth k := Nat.floor_le_ceil _
      dsimp only
      split_ifs <;> norm_num at * <;> omega
    _ ≤ _ := by
      simp only [trainingExceptional_privateMarks]
      exact singletonExceptional_tail f Constants.eta (by norm_num [Constants.eta])
        (by norm_num [Constants.eta]) _

/-- Finite-product version used to combine the two independent mask laws. -/
theorem trainingExceptional_mask_failure {n : ℕ} (f : Objective n) (k : ℕ) :
    markProbability Constants.eta n (fun sample =>
      epochWidth k < (trainingExceptional f sample).card) ≤
        (1-Constants.eta)^⌊Real.sqrt (k:ℝ)⌋₊ := by
  have h := trainingExceptional_failure f k
  rw [uniform_marks_average Constants.eta (by norm_num [Constants.eta])
    (by norm_num [Constants.eta]) n
      (fun sample => if epochWidth k < (trainingExceptional f sample).card then (1:ℝ) else 0)] at h
  have he : markProbability Constants.eta n (fun sample =>
      epochWidth k < (trainingExceptional f sample).card) =
      markAverage Constants.eta n (fun sample =>
        if epochWidth k < (trainingExceptional f sample).card then (1:ℝ) else 0) := by
    unfold markProbability markAverage
    apply sum_congr rfl
    intro sample _
    dsimp only
    by_cases hb : epochWidth k < (trainingExceptional f sample).card <;> simp [hb]
  rw [he]
  exact h

/-- A good training sample controls the exceptional labels in every live set,
including the validation-selected effective pool. -/
theorem trainingCanonicalState_exceptional_count {n : ℕ} (k : ℕ) (f : Objective n)
    (sample validation : Fin n → Bool) (S : Finset (Fin n))
    (hgood : (trainingExceptional f sample).card ≤ epochWidth k) :
    (S.filter (fun i => (trainingCanonicalState k f sample validation).memory.scale < f {i})).card ≤
      epochWidth k := by
  apply (card_le_card ?_).trans hgood
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedSplicedCapLoss -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Hard-cap loss for the actual double-spliced PrunedGreedy query policy,
conditioned on both independent training masks. The only good-event assumptions
are the fixed pool-size and training-exception bounds and the explicit scalar
budget margin. All execution, coupling, and measurability obligations are
supplied by the concrete algorithm. -/
theorem pruned_spliced_cap_loss {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (sample validation : Fin n → ℝ)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (hm : 0 < validationRank k)
    (L : ℝ) (m : ℕ)
    (hpool : ((prunedFrozenPool k f (trainingCanonicalState k f
        (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)).memory ∩
      trainingLiveSet (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation)).card : ℝ) ≤ L*k)
    (hpoolm : (prunedFrozenPool k f (trainingCanonicalState k f
        (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)).memory ∩
      trainingLiveSet (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation)).card ≤ m*k)
    (hexc : (trainingExceptional f (privateMarks Constants.eta sample)).card ≤ epochWidth k)
    (hmargin : L*Constants.t1 + Constants.sigma*(Constants.t2-Constants.t1) +
      trainingDeviation k/k + 2*(epochWidth k : ℝ)/k + 1/(k:ℝ) < 1) :
    (∫ times, f (prunedObserveRunList k f (trainingCanonicalState k f
      (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation))
      (prunedCanonicalList k (trainingLiveSet (privateMarks Constants.eta sample)
        (privateMarks (validationFraction k) validation)) times Constants.t2)).accepted ∂uniformClocks n) -
      ((m:ℝ)+1)*optimum k f*trainingFailure m Constants.t1 k ≤
    ∫ seed, f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n := by
  let sm := privateMarks Constants.eta sample
  let vm := privateMarks (validationFraction k) validation
  let s := trainingCanonicalState k f sm vm
  let S := trainingLiveSet sm vm
  let actual := fun times : Fin n → ℝ => ∫ coins : Fin n → ℝ,
    f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation (times,coins))) ∂uniformClocks n
  have hi := prunedPhaseValue_section_integrable n k f hq0.le hq1.le sample validation
  have hactual : Integrable actual (uniformClocks n) := hi.integral_prod_left
  have hna : ∀ᵐ times ∂uniformClocks n, 0 ≤ actual times :=
    Filter.Eventually.of_forall (fun _ => integral_nonneg (fun _ => hn _))
  have hc : ∀ᵐ times ∂uniformClocks n,
      (prunedObserveRunList k f s (prunedCanonicalList k S times Constants.t2)).accepted.card < k →
      actual times = f (prunedObserveRunList k f s
        (prunedCanonicalList k S times Constants.t2)).accepted := by
    filter_upwards [uniform_timestamps_interior n,uniform_timestamps_distinct n] with times ht hinj
    intro hcap
    have he (coins : Fin n → ℝ) := pruned_spliced_capped k hk f sample validation
      (times,coins) hq0 hq1 ht hinj hcap
    change (∫ coins, f (prunedTimestampOutput n k f
      (prunedPhaseSeed k sample validation (times,coins))) ∂uniformClocks n) = _
    simp only [he,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    rfl
  obtain ⟨hs,hb,hA,hQ,hT,_⟩ := trainingCanonicalState_certificate f sm vm hm
  have h := pruned_canonical_cap_value_loss k hk f hf hn S s hs hb hA hQ hT.le
    L hpool m hpoolm (trainingCanonicalState_exceptional_count k f sm vm S hexc)
    hmargin actual hactual hna hc
  have hprod : (∫ times, actual times ∂uniformClocks n) =
      ∫ seed, f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n :=
    (integral_prod _ hi).symm
  rw [hprod] at h
  exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.TrainingCappedGoodPool -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- Conditional performance of the actual capped PrunedGreedy policy on good
training and validation events, with every live-state and execution premise
discharged. Its two explicit error terms are uniform in the ground set and
objective. -/
theorem training_canonical_capped_good_pool_value {n : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hW : 0 < optimum k f)
    (sample validation : Fin n → ℝ)
    (hq0 : 0 < validationFraction k) (hq1 : validationFraction k < 1)
    (hm : 0 < validationRank k) (hwidth : trainingRankWidth k ≤ 1)
    (hpool : ((trainingRankedPool f k (validationRank k) (privateMarks Constants.eta sample)
      (privateMarks (validationFraction k) validation)).card : ℝ) ≤
        (Constants.rho+trainingRankWidth k)*(k : ℝ))
    (hexc : (trainingExceptional f (privateMarks Constants.eta sample)).card ≤ epochWidth k)
    (hlam : prunedLambda k ≤ Real.log (3/2))
    (hmargin : (Constants.rho+trainingRankWidth k)*Constants.t1 +
      Constants.sigma*(Constants.t2-Constants.t1) + trainingDeviation k/k +
        2*(epochWidth k : ℝ)/k + 1/(k:ℝ) < 1) :
    Constants.g*f (O ∩ trainingRankedPool f k (validationRank k)
      (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)) -
      max 1 (Constants.rho*(Constants.c-Constants.t1))*excess k f*optimum k f -
      (prunedGoodPoolError 10 (trainingRankWidth k) k +
        11*trainingFailure 10 Constants.t1 k)*optimum k f ≤
        ∫ seed, f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n := by
  let sm := privateMarks Constants.eta sample
  let vm := privateMarks (validationFraction k) validation
  have hP := (trainingCanonicalState_certificate f sm vm hm).2.2.2.2.2
  have hpoolm : (prunedFrozenPool k f (trainingCanonicalState k f sm vm).memory ∩
      trainingLiveSet sm vm).card ≤ 10*k := by
    rw [hP]
    have hrho : Constants.rho+trainingRankWidth k ≤ 10 := by
      norm_num [Constants.rho] at ⊢
      linarith
    have h := hpool.trans (mul_le_mul_of_nonneg_right hrho (Nat.cast_nonneg k))
    exact_mod_cast h
  dsimp only [sm,vm] at hP
  have hcap := pruned_spliced_cap_loss k hk f hf hn sample validation hq0 hq1 hm
    (Constants.rho+trainingRankWidth k) 10 (by simpa only [hP] using hpool)
    hpoolm hexc hmargin
  have hlive := training_canonical_good_pool_value k hk f hf hn O hO hW sm vm hm hwidth hpool hlam
  norm_num only [Nat.cast_ofNat] at hcap
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.BranchEventual -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- A uniform eventual guarantee for an actual query family extends to all
positive budgets by changing only a finite prefix of its error sequence.
The finite-prefix estimate uses nonnegativity and the exact excess range. -/
theorem uniformBranchBound_of_eventual (Q : QueryFamily) (a b : ℝ)
    (err : ℕ → ℝ) (herr : ∀ k, 0 ≤ err k) (ht : Tendsto err atTop (𝓝 0))
    (hvalue : ∀ᶠ k : ℕ in atTop, ∀ n, 1 ≤ k → k ≤ n → ∀ f : Objective n,
      Nonnegative f → Submodular f → 0 < optimum k f →
      (a+b*excess k f-err k)*optimum k f ≤
        @expectedValue (Q.Seed n k) (Q.ms n k) n (Q.law n k) (Q.policy n k).toPolicy k f) :
    UniformBranchBound Q a b := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hvalue
  let patched := fun k => if k₀ ≤ k then err k else max 0 a+max 0 b
  refine ⟨patched,?_,?_,?_⟩
  · intro k
    dsimp only [patched]
    split_ifs
    · exact herr k
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · apply ht.congr'
    filter_upwards [eventually_ge_atTop k₀] with k hk
    simp only [patched,hk,↓reduceIte]
  · intro k n hk hkn f hn hf hW
    by_cases hlarge : k₀ ≤ k
    · simpa only [patched,hlarge,↓reduceIte] using hk₀ k hlarge n hk hkn f hn hf hW
    · have hd := excess_bounds f hn hW
      have hbd : b*excess k f ≤ max 0 b :=
        (mul_le_mul_of_nonneg_right (le_max_right 0 b) hd.1).trans
          ((mul_le_mul_of_nonneg_left hd.2 (le_max_left 0 b)).trans_eq (mul_one _))
      have ha : a ≤ max 0 a := le_max_right _ _
      have hcoef : a+b*excess k f-(max 0 a+max 0 b) ≤ 0 := by linarith
      letI := Q.ms n k
      have hv := expectedValue_nonnegative (k := k) (Q.law n k) (Q.policy n k).toPolicy f hn
      have hleft := mul_nonpos_of_nonpos_of_nonneg hcoef hW.le
      simpa only [patched,hlarge,↓reduceIte] using hleft.trans hv

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.PrunedBranchTheorem -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
attribute [local instance] Classical.propDecidable

/-- Actual capped PrunedGreedy value bound beyond a common budget threshold.
The error is independent of the universe and objective. All training, live
execution, capacity and probability premises have been discharged. -/
theorem pruned_eventual_value : ∀ᶠ k : ℕ in atTop, ∀ (n : ℕ) (f : Objective n),
    Nonnegative f → Submodular f → 0 < optimum k f →
    (Constants.g*(1-2*Constants.eta)-Constants.C*excess k f-prunedFinalError k)*optimum k f ≤
      expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f := by
  filter_upwards [eventually_pruned_final_parameters,certified_training_retention,
    training_pool_size_uniform Constants.rho (by norm_num [Constants.rho])]
    with k hk hretain hpool
  obtain ⟨hk,hm,hq0,hq1,hw,hlam,hmargin⟩ := hk
  intro n f hn hf hW
  obtain ⟨O,hO,hOW⟩ := exists_optimum k f
  let R := fun sample validation => f (O ∩ trainingRankedPool f k (validationRank k) sample validation)
  let P := fun sample validation => (Constants.rho+trainingRankWidth k)*(k:ℝ) <
    ((trainingRankedPool f k (validationRank k) sample validation).card : ℝ)
  let E := fun sample => epochWidth k < (trainingExceptional f sample).card
  let Z := max 1 (Constants.rho*(Constants.c-Constants.t1))*excess k f*optimum k f +
    (prunedGoodPoolError 10 (trainingRankWidth k) k+11*trainingFailure 10 Constants.t1 k)*optimum k f
  have hg : 0 ≤ Constants.g := by
    have hc := Constants.c_bounds.2
    unfold Constants.g
    norm_num [Constants.t2] at ⊢
    linarith
  have hfail : 0 ≤ trainingFailure 10 Constants.t1 k := by
    unfold trainingFailure
    norm_num [Constants.t1]
    positivity
  have hZ : 0 ≤ Z := by
    have hd := (excess_bounds f hn hW).1
    have hp := prunedGoodPoolError_nonnegative 10 k (trainingRankWidth k)
      (by unfold trainingRankWidth; positivity)
    have hmax : 0 ≤ max 1 (Constants.rho*(Constants.c-Constants.t1)) :=
      le_trans (by norm_num) (le_max_left _ _)
    exact add_nonneg (mul_nonneg (mul_nonneg hmax hd) hW.le)
      (mul_nonneg (add_nonneg hp (mul_nonneg (by norm_num) hfail)) hW.le)
  have hR : ∀ sample validation, R sample validation ≤ optimum k f := by
    intro sample validation
    exact le_optimum k f _ ((card_le_card inter_subset_left).trans hO.1)
  have hret := hretain n f hf hn O hO
  have hp : ∀ sample, markProbability (validationFraction k) n (P sample) ≤
      trainingValidationFailure Constants.rho k := by
    intro sample
    simpa only [P,validationRank] using hpool n f sample
  have he : markProbability Constants.eta n E ≤ (1-Constants.eta)^⌊Real.sqrt (k:ℝ)⌋₊ := by
    exact trainingExceptional_mask_failure f k
  have hgood (sample validation : Fin n → ℝ)
      (hp : ¬P (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation))
      (he : ¬E (privateMarks Constants.eta sample)) :
      Constants.g*R (privateMarks Constants.eta sample) (privateMarks (validationFraction k) validation)-Z ≤
        ∫ seed, f (prunedTimestampOutput n k f (prunedPhaseSeed k sample validation seed)) ∂pricingLaw n := by
    have h := training_canonical_capped_good_pool_value k hk f hf hn O hO hW sample validation
      hq0 hq1 hm hw (le_of_not_gt hp) (le_of_not_gt he) hlam hmargin
    dsimp only [R,Z]
    linarith
  have havg := pruned_mask_averaging k f hn hq0.le hq1.le R P E Constants.g (optimum k f) Z
    ((1-2*Constants.eta-(1+Constants.K)*excess k f-
      trainingRetentionError Constants.eta Constants.rho k)*optimum k f)
    (trainingValidationFailure Constants.rho k) ((1-Constants.eta)^⌊Real.sqrt (k:ℝ)⌋₊)
    hg hW.le hZ hR hret hp he hgood
  dsimp only [Z] at havg
  convert havg using 1 <;> unfold prunedFinalError Constants.C <;> ring

/-- Fully proved pruned branch for the actual objective-independent,
polynomial-query, hard-cap online family. -/
theorem certified_pruned_branch :
    UniformBranchBound prunedQueryFamily (Constants.g*(1-2*Constants.eta)) (-Constants.C) := by
  apply uniformBranchBound_of_eventual _ _ _ prunedFinalError
    prunedFinalError_nonnegative prunedFinalError_tendsto
  filter_upwards [pruned_eventual_value] with k hk
  intro n hk1 hkn f hn hf hW
  change (Constants.g*(1-2*Constants.eta)+(-Constants.C)*excess k f-prunedFinalError k)*optimum k f ≤
    expectedValue (pricingLaw n) (prunedQueryPolicy n k).toPolicy k f
  simpa only [neg_mul,sub_eq_add_neg] using hk n f hn hf hW

end SubmodularSecretary.BeyondMain
end
