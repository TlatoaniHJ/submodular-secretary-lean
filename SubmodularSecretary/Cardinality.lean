import Mathlib
import SubmodularSecretary.Model

/-! ## Algorithms -/
section
/-! AttenuatedPricing, as specified in the revised PAPER_ALGORITHM.md.
Historical oracle queries contain only the current item and past accepted sets.
The algorithm has no monotonicity parameter and receives no optimum advice. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def logBudget (k : ℕ) : ℝ := Real.log (k + 1)
noncomputable def sampleCutoff (k : ℕ) : ℝ := 1 / k
noncomputable def epochWidth (k : ℕ) : ℕ := ⌈Real.sqrt k⌉₊
noncomputable def priceLambda (k : ℕ) : ℝ := 4 * logBudget k / epochWidth k
noncomputable def resetAllowance (k : ℕ) : ℕ := ⌈200 * logBudget k⌉₊
noncomputable def priceNu (k : ℕ) : ℝ := (Real.exp (priceLambda k) - 1) / priceLambda k
noncomputable def priceKappa (k : ℕ) : ℝ := k * (Real.exp (priceLambda k) - 1)
noncomputable def pricingStop (k : ℕ) : ℝ :=
  ((k : ℝ) - ((resetAllowance k : ℝ) + 1) * (epochWidth k + 1) - resetAllowance k) /
    (priceNu k * k)
noncomputable def priceWeight (k : ℕ) (t : ℝ) : ℝ := Real.exp (t - pricingStop k)

abbrev PricingSeed (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)
noncomputable def uniformClocks (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))
noncomputable def pricingLaw (n : ℕ) : Measure (PricingSeed n) :=
  (uniformClocks n).prod (uniformClocks n)

structure PriceSnapshot (n : ℕ) where
  accepted : Finset (Fin n)
  value : ℝ
  scale : ℝ
  epochStart : ℝ
  normalCount : ℕ

noncomputable def PriceSnapshot.price {n : ℕ} (q : PriceSnapshot n) (k : ℕ) (t : ℝ) : ℝ :=
  q.scale * Real.exp (priceLambda k * ((q.normalCount : ℝ) - epochWidth k) -
    priceKappa k * (t-q.epochStart)) / priceWeight k t

structure PricingMemory (n : ℕ) where
  clocks : List ℝ
  coins : Fin n → ℝ
  current : PriceSnapshot n
  /-- Newest first, and includes the initial epoch at rescaled time zero. -/
  history : List (ℝ × PriceSnapshot n)
  resets : ℕ

noncomputable def pricingInitial {n : ℕ} (seed : PricingSeed n) (emptyValue : ℝ) :
    PricingMemory n :=
  let q : PriceSnapshot n := ⟨∅, emptyValue, 0, 0, 0⟩
  ⟨((List.finRange n).map seed.1).mergeSort (· ≤ ·), seed.2, q, [(0,q)], 0⟩

noncomputable def snapshotAt {n : ℕ} (q : PricingMemory n) (u : ℝ) : PriceSnapshot n :=
  ((q.history.find? (fun event => event.1 ≤ u)).getD (0,q.current)).2

noncomputable def eligible {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PriceSnapshot n) (u : ℝ) : Prop :=
  let w := o.value (insert o.current q.accepted) - q.value
  if q.scale < o.value {o.current} then 0 < w else q.price k u < w

noncomputable def exposure {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) : ℝ := by
  classical
  exact ∫ u in 0..t, if eligible k o (snapshotAt q u) u then (1 : ℝ) else 0

/-- A transition receives only the current clock and current item's coin.
Future private clocks and coins are not arguments of this function. -/
noncomputable def pricingStepAt (n k : ℕ) (rawTime coin : ℝ)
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
      if pricingStop k < t then ((current,history,resets), false)
      else
        let nextValue := o.value (insert o.current current.accepted)
        let w := nextValue-current.value
        let exceptional := current.scale < singleton
        let past : PricingMemory n := ⟨[], fun _ => 0, current, history, resets⟩
        let accept := decide (eligible k o current t ∧ coin ≤ Real.exp (-exposure k o past t))
        let reset := exceptional ∧ (accept = true ∨ w ≤ 0)
        let snap := if accept then
            { current with
              accepted := insert o.current current.accepted
              value := nextValue
              normalCount := current.normalCount + 1 }
          else current
        let snap := if reset then
            { snap with scale := singleton, epochStart := t, normalCount := 0 }
          else snap
        if accept = true ∨ reset then
          ((snap, (t,snap)::history, resets + if reset then 1 else 0), accept)
        else ((current,history,resets), false)

/-- The same transition is used in capped and uncapped runs. The wrapper
consumes one clock, preserving the private seed for subsequent arrivals. -/
noncomputable def pricingStep (n k : ℕ) (q : PricingMemory n) (o : Observation n) :
    PricingMemory n × Bool :=
  let out := pricingStepAt n k (q.clocks.headD 0) (q.coins o.current)
    q.current q.history q.resets o
  (⟨q.clocks.tail, q.coins, out.1.1, out.1.2.1, out.1.2.2⟩, out.2)

noncomputable def attenuatedPricing (n k : ℕ) : Policy (PricingSeed n) n where
  State := PricingMemory n
  initial := pricingInitial
  step := pricingStep n k

/-- With n arrivals, a cap of n never removes an acceptance. Parameters still
use the original budget k. Thus this is the paper's uncapped execution. -/
noncomputable def uncappedResets (n k : ℕ) (f : Objective n) (seed : PricingSeed n)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (runList (attenuatedPricing n k) n f seed ((List.finRange n).map π)).memory.resets

noncomputable def averageRun {n : ℕ}
    (X : PricingSeed n → Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π, ∫ seed, X seed π ∂pricingLaw n

noncomputable def expectedResets (n k : ℕ) (f : Objective n) : ℝ :=
  averageRun (fun seed π => uncappedResets n k f seed π)
noncomputable def expectedResetExcess (n k : ℕ) (f : Objective n) : ℝ :=
  averageRun (fun seed π => max ((uncappedResets n k f seed π : ℝ) - resetAllowance k) 0)
noncomputable def resetTail (n k j : ℕ) (f : Objective n) : ℝ :=
  averageRun (fun seed π => if j ≤ uncappedResets n k f seed π then 1 else 0)

/-- Regularity is part of the final theorem, so its expectations cannot be
satisfied by the default value of a nonintegrable Bochner integral. -/
def ResetStatisticsIntegrable (n k : ℕ) (f : Objective n) : Prop :=
  (∀ π, Integrable (fun seed => (uncappedResets n k f seed π : ℝ)) (pricingLaw n)) ∧
  (∀ π, Integrable (fun seed => max ((uncappedResets n k f seed π : ℝ)-resetAllowance k) 0)
    (pricingLaw n)) ∧
  (∀ j π, Integrable (fun seed => if j ≤ uncappedResets n k f seed π then (1 : ℝ) else 0)
    (pricingLaw n))

noncomputable def attenuationBound (n k : ℕ) (f : Objective n) (μ : ℝ) : ℝ :=
  (1-sampleCutoff k) * (μ*(1-Real.exp (-pricingStop k)) +
    (1-μ)*pricingStop k*Real.exp (-pricingStop k)) -
  (expectedResets n k f+1)*Real.exp (-priceLambda k*epochWidth k) /
    (Real.exp (priceLambda k)-1) -
  (epochWidth k+2)*expectedResetExcess n k f

theorem pricingLaw_probability (n : ℕ) : IsProbabilityMeasure (pricingLaw n) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold pricingLaw uniformClocks
  infer_instance

theorem attenuatedPricing_feasible (n k : ℕ) (f : Objective n) (seed : PricingSeed n)
    (π : Equiv.Perm (Fin n)) :
    (output (attenuatedPricing n k) k f seed π).card ≤ k :=
  output_cap _ _ _ _ _

end SubmodularSecretary
end

/-! ## TimestampModel -/
section
/-! Fixed-element timestamps. Time belongs to the current observation, while
initialization receives only private randomness. Deleting an active element
therefore keeps every other timestamp and every parameter fixed. -/
namespace SubmodularSecretary
open Finset MeasureTheory

/-- An online policy that can inspect the timestamp of the current arrival.
Its initializer cannot inspect the vector of timestamps. -/
structure TimedPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  step : State → ℝ → Observation n → State × Bool

structure TimedState {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) where
  memory : P.State
  seen : Finset (Fin n)
  accepted : Finset (Fin n)

/-- Once the hard cap is reached, the retained policy state is frozen. -/
noncomputable def timedAdvance {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P) (e : Fin n) : TimedState P :=
  let seen := insert e s.seen
  if s.accepted.card < cap then
    let o : Observation n := ⟨seen, s.accepted, e, fun S => f S.val⟩
    let out := P.step s.memory (times e) o
    ⟨out.1, seen, if out.2 then insert e s.accepted else s.accepted⟩
  else ⟨s.memory, seen, s.accepted⟩

/-- Sorting an arbitrary active set retains its fixed timestamp coordinates.
The finite-set enumeration breaks ties deterministically; almost-sure statements
will separately discard the measure-zero event of timestamp ties. -/
noncomputable def timedArrivals {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ) : List (Fin n) :=
  S.toList.mergeSort (fun a b => times a ≤ times b)

noncomputable def timedRunList {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (privateSeed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) : TimedState P :=
  l.foldl (timedAdvance P cap f times) ⟨P.initial privateSeed (f ∅), ∅, ∅⟩

noncomputable def timedRun {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (privateSeed : Ω) (times : Fin n → ℝ) (S : Finset (Fin n)) : TimedState P :=
  timedRunList P cap f privateSeed times (timedArrivals S times)

noncomputable def timedOutput {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (privateSeed : Ω) (times : Fin n → ℝ) : Finset (Fin n) :=
  (timedRun P cap f privateSeed times univ).accepted

theorem timedAdvance_cap {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P) (e : Fin n)
    (h : s.accepted.card ≤ cap) : (timedAdvance P cap f times s e).accepted.card ≤ cap := by
  simp only [timedAdvance]
  split
  · split
    · exact (card_insert_le _ _).trans (by omega)
    · exact h
  · exact h

theorem timedRunList_cap {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) :
    (timedRunList P cap f seed times l).accepted.card ≤ cap := by
  have aux : ∀ (l : List (Fin n)) (s : TimedState P), s.accepted.card ≤ cap →
      (l.foldl (timedAdvance P cap f times) s).accepted.card ≤ cap := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => intro s h; exact ih _ (timedAdvance_cap P cap f times s e h)
  exact aux l _ (by simp)

theorem timedOutput_cap {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (timedOutput P cap f seed times).card ≤ cap := timedRunList_cap _ _ _ _ _ _

theorem timedAdvance_irrevocable {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P) (e : Fin n) :
    s.accepted ⊆ (timedAdvance P cap f times s e).accepted := by
  simp only [timedAdvance]
  split
  · split <;> simp
  · exact Subset.rfl

theorem timedAdvance_no_recall {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P) (e : Fin n) :
    (timedAdvance P cap f times s e).accepted ⊆ insert e s.accepted := by
  simp only [timedAdvance]
  split
  · split <;> simp
  · exact subset_insert _ _

/-- Time and oracle locality are enforced by the interface, not assumed as a
probabilistic independence property. -/
theorem timedAdvance_congr {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f g : Objective n) (t u : Fin n → ℝ) (s : TimedState P) (e : Fin n)
    (ht : t e = u e) (hf : ∀ S, S ⊆ insert e s.seen → f S = g S) :
    timedAdvance P cap f t s e = timedAdvance P cap g u s e := by
  have ho : (fun S : {S : Finset (Fin n) // S ⊆ insert e s.seen} => f S.val) =
      (fun S => g S.val) := funext fun S => hf S.val S.property
  simp only [timedAdvance, ht, ho]

end SubmodularSecretary
end

/-! ## TimedPricing -/
section
/-! AttenuatedPricing on the official fixed-element timestamp probability space.
The older sorted-clocks/permutation implementation remains available as an
auxiliary representation; no equivalence with it is assumed in the targets. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def timedPricingInitial {n : ℕ} (M : ℝ) (coins : Fin n → ℝ) (emptyValue : ℝ) :
    PricingMemory n :=
  let q : PriceSnapshot n := ⟨∅, emptyValue, M, 0, 0⟩
  ⟨[], coins, q, [(0,q)], 0⟩

noncomputable def timedPricingStep (n k : ℕ) (q : PricingMemory n) (rawTime : ℝ)
    (o : Observation n) : PricingMemory n × Bool :=
  let out := pricingStepAt n k rawTime (q.coins o.current) q.current q.history q.resets o
  (⟨[], q.coins, out.1.1, out.1.2.1, out.1.2.2⟩, out.2)

/-- The initial scale is exposed for the post-sample deletion analysis. The
actual algorithm uses zero and processes its sampled items first. -/
noncomputable def timedAttenuatedPricing (n k : ℕ) (M : ℝ := 0) : TimedPolicy (Fin n → ℝ) n where
  State := PricingMemory n
  initial := timedPricingInitial M
  step := timedPricingStep n k

noncomputable def pricingOutput (n k : ℕ) (f : Objective n) (seed : PricingSeed n) : Finset (Fin n) :=
  timedOutput (timedAttenuatedPricing n k) k f seed.2 seed.1

/-- Analysis on an arbitrary active set. Deletion is literally `S.erase i`,
using the same vectors of fixed-element timestamps and coins. -/
noncomputable def activePricingRun (n k : ℕ) (M : ℝ) (f : Objective n)
    (seed : PricingSeed n) (S : Finset (Fin n)) : TimedState (timedAttenuatedPricing n k M) :=
  timedRun (timedAttenuatedPricing n k M) n f seed.2 seed.1 S

noncomputable def pricingResetCount (n k : ℕ) (f : Objective n) (seed : PricingSeed n) : ℕ :=
  (activePricingRun n k 0 f seed Finset.univ).memory.resets

noncomputable def pricingExpectedValue (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, f (pricingOutput n k f seed) ∂pricingLaw n

/-- Measurability is an obligation, never supplied by a totalized integral. -/
def PricingAdmissible (n k : ℕ) : Prop :=
  ∀ f : Objective n, Integrable (fun seed => f (pricingOutput n k f seed)) (pricingLaw n)

noncomputable def pricingExpectedResets (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, (pricingResetCount n k f seed : ℝ) ∂pricingLaw n
noncomputable def pricingExpectedResetExcess (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, max ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0 ∂pricingLaw n
noncomputable def pricingResetTail (n k j : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, if j ≤ pricingResetCount n k f seed then (1 : ℝ) else 0 ∂pricingLaw n

def PricingResetIntegrable (n k : ℕ) (f : Objective n) : Prop :=
  Integrable (fun seed => (pricingResetCount n k f seed : ℝ)) (pricingLaw n) ∧
  Integrable (fun seed => max ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0) (pricingLaw n) ∧
  ∀ j, Integrable (fun seed => if j ≤ pricingResetCount n k f seed then (1 : ℝ) else 0) (pricingLaw n)

noncomputable def pricingAttenuationBound (n k : ℕ) (f : Objective n) (μ : ℝ) : ℝ :=
  (1-sampleCutoff k) * (μ*(1-Real.exp (-pricingStop k)) +
    (1-μ)*pricingStop k*Real.exp (-pricingStop k)) -
  (pricingExpectedResets n k f+1)*Real.exp (-priceLambda k*epochWidth k) /
    (Real.exp (priceLambda k)-1) -
  (epochWidth k+2)*pricingExpectedResetExcess n k f

theorem pricingOutput_cap (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    (pricingOutput n k f seed).card ≤ k := timedOutput_cap _ _ _ _ _

/-- The actual fixed-timestamp transition cannot read unused private coins. -/
theorem timedPricingStep_other_coins_irrelevant (n k : ℕ) (q : PricingMemory n) (rawTime : ℝ)
    (o : Observation n) (coins : Fin n → ℝ) (h : coins o.current = q.coins o.current) :
    let a := timedPricingStep n k q rawTime o
    let b := timedPricingStep n k {q with coins := coins} rawTime o
    (a.1.current, a.1.history, a.1.resets, a.2) = (b.1.current, b.1.history, b.1.resets, b.2) := by
  simp only [timedPricingStep, h]

end SubmodularSecretary
end

/-! ## Statements -/
section
/-! Top-level cardinality statements: the main theorem uses fixed-element
independent timestamps, hardness uses the universal revealed-item policy model,
and μ is an assumption on the objective rather than an input to the algorithm. -/
namespace SubmodularSecretary
open MeasureTheory

def MonotonicityRatio {n : ℕ} (μ : ℝ) (f : Objective n) : Prop :=
  ∀ A B, A ⊆ B → μ * f A ≤ f B

/-- Intermediate reset-dependent bound and Lemma 4.5 of `paper/main.tex`. -/
def AttenuatedPricingResetGuarantee : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → 0 < pricingStop k →
  ∀ (f : Objective n), Nonnegative f → Submodular f →
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
    PricingAdmissible n k ∧
    PricingResetIntegrable n k f ∧
    (∀ seed, (pricingOutput n k f seed).card ≤ k) ∧
    optimum k f * pricingAttenuationBound n k f μ ≤
      pricingExpectedValue n k f ∧
    (∀ j : ℕ, pricingResetTail n k j f ≤
      Real.exp (-(j : ℝ)/(8*Real.exp 1)) +
      k * Real.rpow 2 (-(j : ℝ)/(2*Real.exp 1)))

/-- Theorem 3.1 (Finite guarantee) of `paper/main.tex`, for every μ. -/
def AttenuatedPricingGuarantee : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → k ≤ n → 0 < pricingStop k →
  ∀ (f : Objective n), Nonnegative f → Submodular f →
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
    PricingAdmissible n k ∧
    (∀ seed, (pricingOutput n k f seed).card ≤ k) ∧
    optimum k f * ((1-sampleCutoff k) *
      (μ*(1-Real.exp (-pricingStop k)) +
       (1-μ)*pricingStop k*Real.exp (-pricingStop k)) - 200/(k+1 : ℝ)^3) ≤
      pricingExpectedValue n k f

/-- Uniform O(log²(k+1)/k), including nonnormalized objectives. -/
def NonmonotoneAsymptoticGuarantee : Prop :=
  ∃ (c : ℝ) (k₀ : ℕ), 0 ≤ c ∧ 1 ≤ k₀ ∧
    ∀ (k n : ℕ), k₀ ≤ k → k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f →
      optimum k f * (Real.exp (-1) - c*(logBudget k)^2/k) ≤
        pricingExpectedValue n k f

def MonotoneAsymptoticGuarantee : Prop :=
  ∃ (c : ℝ) (k₀ : ℕ), 0 ≤ c ∧ 1 ≤ k₀ ∧
    ∀ (k n : ℕ), k₀ ≤ k → k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
      optimum k f * (1-Real.exp (-1) - c*logBudget k/Real.sqrt k) ≤
        pricingExpectedValue n k f

/-- Quantifies over an algorithm for every input size: n is chosen by the
adversary after the algorithm family is fixed. Ω allows arbitrary random tapes. -/
def FixedBudgetHardness : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (P : (n : ℕ) → Policy Ω n), (∀ n, Admissible μ (P n) k) →
    ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ Coverage f ∧ optimum k f = 1 ∧
      competitiveRatio μ (P n) k f ≤ 1 - (1 - 1 / (k : ℝ))^k + ε

def ExplicitBudgetHardness : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (P : Policy Ω (k^(3*k+1))), Admissible μ P k →
    ∃ f : Objective (k^(3*k+1)), Coverage f ∧ optimum k f = 1 ∧
      competitiveRatio μ P k f ≤ 1 - (1 - 1 / (k : ℝ))^k + 2 / (k : ℝ)^2

def LargestSparseParameter (k r : ℕ) : Prop :=
  2 ≤ r ∧ r^(3*r) ≤ k ∧ ∀ s : ℕ, 2 ≤ s → s^(3*s) ≤ k → s ≤ r

def PolynomialSizeHardness : Prop :=
  ∀ (k r : ℕ), 64 ≤ k → LargestSparseParameter k r →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ →
  ∀ (P : (n : ℕ) → Policy Ω n), (∀ n, Admissible μ (P n) k) →
    ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧ 0 < optimum k f ∧
      competitiveRatio μ (P n) k f ≤
        1 - (1 - 1 / (r : ℝ))^r + 2 / (r : ℝ)^2 + 4 * r / k

/-- The o(1) hardness form, uniformly over algorithm families, with n ≤ k². -/
def SparseAsymptoticHardness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 64 ≤ k₀ ∧
    ∀ k : ℕ, k₀ ≤ k →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ (P : (n : ℕ) → Policy Ω n), (∀ n, Admissible law (P n) k) →
      ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧ 0 < optimum k f ∧
        competitiveRatio law (P n) k f ≤ 1-Real.exp (-1)+ε

end SubmodularSecretary
end

/-! ## Beyond.Oracle -/
section
/-! An oracle program has one explicit node per actual value query. Continuations
receive only the answer to that query. The type of a request enforces locality.
There is no uncharged access to an objective or to an Observation oracle. -/
namespace SubmodularSecretary.Beyond

/-- A finite, adaptively branching oracle computation on the observed prefix. -/
inductive OracleProgram (n : ℕ) (seen : Finset (Fin n)) (α : Type) : Type
  | done : α → OracleProgram n seen α
  | query : (S : {S : Finset (Fin n) // S ⊆ seen}) →
      (ℝ → OracleProgram n seen α) → OracleProgram n seen α

namespace OracleProgram
variable {n : ℕ} {seen : Finset (Fin n)} {α β : Type}

/-- The trace records exactly the calls executed, in execution order. -/
def run (f : Objective n) : OracleProgram n seen α → α × List (Finset (Fin n))
  | .done a => (a, [])
  | .query S next =>
      let out := run f (next (f S.val))
      (out.1, S.val :: out.2)

def eval (answer : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    OracleProgram n seen α → α
  | .done a => a
  | .query S next => eval answer (next (answer S))

theorem run_value (f : Objective n) (p : OracleProgram n seen α) :
    (p.run f).1 = p.eval (fun S => f S.val) := by
  induction p with
  | done a => rfl
  | query S next ih => exact ih (f S.val)

theorem run_local (f : Objective n) (p : OracleProgram n seen α) :
    ∀ S ∈ (p.run f).2, S ⊆ seen := by
  induction p with
  | done a => simp [run]
  | query S next ih =>
      intro T hT
      simp only [run, List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact S.property
      · exact ih (f S.val) T hT

/-- This is a bound on every answer branch, not an asserted accounting field. -/
def Bounded : ℕ → OracleProgram n seen α → Prop
  | _, .done _ => True
  | 0, .query _ _ => False
  | b + 1, .query _ next => ∀ r, Bounded b (next r)

theorem run_length_le (f : Objective n) (p : OracleProgram n seen α)
    (b : ℕ) (h : Bounded b p) : (p.run f).2.length ≤ b := by
  induction p generalizing b with
  | done a => simp [run]
  | query S next ih =>
      cases b with
      | zero => exact False.elim h
      | succ b =>
          simpa [run] using Nat.succ_le_succ (ih (f S.val) b (h (f S.val)))

/-- Identical answers on arrived sets give identical outputs and call traces. -/
theorem run_congr (f g : Objective n) (p : OracleProgram n seen α)
    (h : ∀ S, S ⊆ seen → f S = g S) : p.run f = p.run g := by
  induction p with
  | done a => rfl
  | query S next ih => simp only [run, h S.val S.property, ih]

def bind (p : OracleProgram n seen α) (next : α → OracleProgram n seen β) :
    OracleProgram n seen β :=
  match p with
  | .done a => next a
  | .query S cont => .query S (fun r => bind (cont r) next)

theorem run_bind (f : Objective n) (p : OracleProgram n seen α)
    (next : α → OracleProgram n seen β) :
    (p.bind next).run f =
      let first := p.run f
      let second := (next first.1).run f
      (second.1, first.2 ++ second.2) := by
  induction p with
  | done a => simp [bind, run]
  | query S cont ih => simp [bind, run, ih]

end OracleProgram

/-- Initialization makes the single explicit empty-set call of the shared model.
The step receives public arrival data, but no oracle function. -/
structure QueryPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  step : State → (seen accepted : Finset (Fin n)) → Fin n →
    OracleProgram n seen (State × Bool)

/-- Erasure interprets explicit oracle nodes using the existing restricted oracle. -/
def QueryPolicy.toPolicy {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) : Policy Ω n where
  State := P.State
  initial := P.initial
  step := fun s o => (P.step s o.seen o.accepted o.current).eval o.oracle

end SubmodularSecretary.Beyond
end

/-! ## Beyond.QueryExecution -/
section
namespace SubmodularSecretary.Beyond
open Finset

/-- Counted execution retains the exact original state and an oracle-call trace. -/
structure QueryState {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) where
  core : ExecutionState P.toPolicy
  calls : List (Finset (Fin n))

noncomputable def queryAdvance {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (s : QueryState P) (e : Fin n) : QueryState P :=
  let seen := insert e s.core.seen
  let out := (P.step s.core.memory seen s.core.accepted e).run f
  ⟨⟨out.1.1, seen, if out.1.2 = true ∧ s.core.accepted.card < k then
    insert e s.core.accepted else s.core.accepted⟩, s.calls ++ out.2⟩

noncomputable def queryRunList {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) : QueryState P :=
  l.foldl (queryAdvance P k f) ⟨⟨P.initial seed (f ∅), ∅, ∅⟩, [∅]⟩

noncomputable def queryCount {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (π : Equiv.Perm (Fin n)) : ℕ :=
  (queryRunList P k f seed ((List.finRange n).map π)).calls.length

theorem queryAdvance_core {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (s : QueryState P) (e : Fin n) :
    (queryAdvance P k f s e).core = advance P.toPolicy k f s.core e := by
  simp only [queryAdvance, advance, QueryPolicy.toPolicy, OracleProgram.run_value]
  rfl

theorem queryFold_core {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (l : List (Fin n)) (s : QueryState P) :
    (l.foldl (queryAdvance P k f) s).core =
      l.foldl (advance P.toPolicy k f) s.core := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => simp only [List.foldl_cons, ih, queryAdvance_core]

/-- Exact refinement, including policy memory, for every objective and execution. -/
theorem queryRunList_core {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) :
    (queryRunList P k f seed l).core = runList P.toPolicy k f seed l :=
  queryFold_core P k f l _

theorem queryRunList_cap {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) :
    (queryRunList P k f seed l).core.accepted.card ≤ k := by
  rw [queryRunList_core]
  exact runList_cap _ _ _ _ _

/-- Every new call is local at the moment it is made, not merely at termination. -/
theorem queryAdvance_local {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n)
    (f : Objective n) (s : QueryState P) (e : Fin n) :
    ∀ S ∈ ((P.step s.core.memory (insert e s.core.seen) s.core.accepted e).run f).2,
      S ⊆ insert e s.core.seen := OracleProgram.run_local _ _

/-- A uniform per-arrival program bound yields a bound on actual calls. -/
theorem queryFold_count {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k b : ℕ)
    (hb : ∀ s seen accepted e, OracleProgram.Bounded b (P.step s seen accepted e))
    (f : Objective n) (l : List (Fin n)) (s : QueryState P) :
    (l.foldl (queryAdvance P k f) s).calls.length ≤ s.calls.length + l.length * b := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      have h := ih (queryAdvance P k f s e)
      have hp := OracleProgram.run_length_le f
        (P.step s.core.memory (insert e s.core.seen) s.core.accepted e) b (hb _ _ _ _)
      simp only [List.foldl_cons, queryAdvance, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at *
      omega

theorem queryCount_le {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k b : ℕ)
    (hb : ∀ s seen accepted e, OracleProgram.Bounded b (P.step s seen accepted e))
    (f : Objective n) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    queryCount P k f seed π ≤ 1 + n * b := by
  have h := queryFold_count P k b hb f ((List.finRange n).map π)
    ⟨⟨P.initial seed (f ∅), ∅, ∅⟩, [∅]⟩
  simpa [queryCount, queryRunList] using h

/-- Shared budgets are accounted for by a potential on the program memory. -/
theorem queryFold_amortized {Ω : Type} {n : ℕ} (P : QueryPolicy Ω n) (k b : ℕ)
    (potential : P.State → ℕ) (f : Objective n)
    (hb : ∀ s seen accepted e,
      let out := (P.step s seen accepted e).run f
      out.2.length + potential out.1.1 ≤ b + potential s)
    (l : List (Fin n)) (s : QueryState P) :
    (l.foldl (queryAdvance P k f) s).calls.length +
      potential (l.foldl (queryAdvance P k f) s).core.memory ≤
      s.calls.length + potential s.core.memory + l.length * b := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      have h := ih (queryAdvance P k f s e)
      have hp := hb s.core.memory (insert e s.core.seen) s.core.accepted e
      simp only [List.foldl_cons, queryAdvance, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul] at *
      omega

end SubmodularSecretary.Beyond
end

/-! ## BeyondMain.QueryModel -/
section
/-! Finite oracle programs. The query budget is part of the program type, and
queries carry proofs that their arguments are subsets of the observed prefix.
No operation receives the underlying objective or an unrestricted oracle. -/
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

/-- A computation using at most `b` adaptive value queries, all within `seen`.
Arbitrary exact real arithmetic between queries is allowed, as in the paper's
value-oracle model. -/
inductive QueryProgram {n : ℕ} (seen : Finset (Fin n)) (α : Type) : ℕ → Type
  | done {b : ℕ} : α → QueryProgram seen α b
  | ask {b : ℕ} : (S : {S : Finset (Fin n) // S ⊆ seen}) →
      (ℝ → QueryProgram seen α b) → QueryProgram seen α (b + 1)

namespace QueryProgram

def eval {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    QueryProgram seen α b → α
  | .done x => x
  | .ask S next => eval oracle (next (oracle S))

def count {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    QueryProgram seen α b → ℕ
  | .done _ => 0
  | .ask S next => 1 + count oracle (next (oracle S))

theorem count_le {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (p : QueryProgram seen α b) : p.count oracle ≤ b := by
  induction p with
  | done => simp [count]
  | ask S next ih => simp only [count]; have := ih (oracle S); omega

/-- The actual adaptive transcript, including repeated queries. -/
def requests {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) :
    QueryProgram seen α b → List (Finset (Fin n))
  | .done _ => []
  | .ask S next => S.val :: requests oracle (next (oracle S))

theorem requests_local {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (p : QueryProgram seen α b) : ∀ S ∈ p.requests oracle, S ⊆ seen := by
  induction p with
  | done => simp [requests]
  | ask S next ih =>
    intro T hT
    simp only [requests, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact S.property
    · exact ih (oracle S) T hT

theorem requests_length {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (p : QueryProgram seen α b) : (p.requests oracle).length = p.count oracle := by
  induction p with
  | done => rfl
  | ask S next ih => simp [requests, count, ih, Nat.add_comm]

end QueryProgram

/-- An online policy with explicit, uniform bounds on initialization and each
arrival's oracle queries. Its state and transitions are fixed before `f` and
before the random arrival order. -/
structure QueryPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initialBound : ℕ
  stepBound : ℕ
  initial : Ω → QueryProgram (∅ : Finset (Fin n)) State initialBound
  step : State → (seen : Finset (Fin n)) → Finset (Fin n) → Fin n →
    QueryProgram seen (State × Bool) stepBound

/-- Compile into the audited Policy model, preserving the sure cap and online
information constraint. Only the empty-set oracle is needed for initialization. -/
def QueryPolicy.toPolicy {Ω : Type} {n : ℕ} (Q : QueryPolicy Ω n) : Policy Ω n where
  State := Q.State
  initial seed v := (Q.initial seed).eval (fun _ => v)
  step state o := (Q.step state o.seen o.accepted o.current).eval o.oracle

def QueryPolicy.queryBound {Ω : Type} {n : ℕ} (Q : QueryPolicy Ω n) : ℕ :=
  Q.initialBound + n * Q.stepBound

/-- Actual query count on a list, evaluated along the very same state trajectory
as the compiled audited policy. -/
noncomputable def QueryPolicy.continuationCount {Ω : Type} {n : ℕ}
    (Q : QueryPolicy Ω n) (k : ℕ) (f : Objective n) :
    ExecutionState Q.toPolicy → List (Fin n) → ℕ
  | _, [] => 0
  | s, e :: rest =>
      (Q.step s.memory (insert e s.seen) s.accepted e).count (fun S => f S.val) +
        Q.continuationCount k f (advance Q.toPolicy k f s e) rest

noncomputable def QueryPolicy.queryCount {Ω : Type} {n : ℕ}
    (Q : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Q.initial seed).count (fun S => f S.val) +
    Q.continuationCount k f ⟨Q.toPolicy.initial seed (f ∅), ∅, ∅⟩
      ((List.finRange n).map π)

theorem QueryPolicy.continuationCount_le {Ω : Type} {n : ℕ}
    (Q : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (s : ExecutionState Q.toPolicy) (l : List (Fin n)) :
    Q.continuationCount k f s l ≤ l.length * Q.stepBound := by
  induction l generalizing s with
  | nil => simp [continuationCount]
  | cons e l ih =>
    have h := (Q.step s.memory (insert e s.seen) s.accepted e).count_le
      (fun S => f S.val)
    have hi := ih (advance Q.toPolicy k f s e)
    simp only [continuationCount, List.length_cons]
    nlinarith

theorem QueryPolicy.queryCount_le {Ω : Type} {n : ℕ}
    (Q : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (π : Equiv.Perm (Fin n)) :
    Q.queryCount k f seed π ≤ Q.queryBound := by
  have hi := (Q.initial seed).count_le (fun S => f S.val)
  have hs := Q.continuationCount_le k f
    ⟨Q.toPolicy.initial seed (f ∅), ∅, ∅⟩ ((List.finRange n).map π)
  simp only [List.length_map, List.length_finRange] at hs
  exact Nat.add_le_add hi hs

theorem QueryPolicy.output_cap {Ω : Type} {n : ℕ}
    (Q : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (π : Equiv.Perm (Fin n)) :
    (output Q.toPolicy k f seed π).card ≤ k :=
  SubmodularSecretary.output_cap Q.toPolicy k f seed π

end SubmodularSecretary.BeyondMain
end
