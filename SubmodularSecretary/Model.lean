import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! The shared revealed-item oracle model. Policies receive no objective function:
only its restriction to subsets of the observed prefix. Random seeds are sampled
independently of a uniform permutation. Hard-cap enforcement is part of execution. -/
namespace SubmodularSecretary
open Finset MeasureTheory

abbrev Objective (n : ℕ) := Finset (Fin n) → ℝ

def Normalized {n : ℕ} (f : Objective n) : Prop := f ∅ = 0

def Nonnegative {n : ℕ} (f : Objective n) : Prop := ∀ S, 0 ≤ f S

def Submodular {n : ℕ} (f : Objective n) : Prop :=
  ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

def MonotoneObjective {n : ℕ} (f : Objective n) : Prop :=
  ∀ A B, A ⊆ B → f A ≤ f B

def IsOptimum {n : ℕ} (k : ℕ) (f : Objective n) (O : Finset (Fin n)) : Prop :=
  O.card ≤ k ∧ ∀ S, S.card ≤ k → f S ≤ f O

/-- An explicit optimum value, avoiding any choice of a maximizing set. -/
noncomputable def optimum {n : ℕ} (k : ℕ) (f : Objective n) : ℝ :=
  ((univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)).sup' (by
    exact ⟨∅, by simp⟩) f

/-- Finite weighted coverage, with arbitrary finite universe size. -/
def Coverage {n : ℕ} (f : Objective n) : Prop :=
  ∃ (m : ℕ) (weight : Fin m → ℝ) (covers : Fin n → Finset (Fin m)),
    (∀ u, 0 ≤ weight u) ∧ ∀ S, f S = ∑ u ∈ S.biUnion covers, weight u

structure Observation (n : ℕ) where
  seen : Finset (Fin n)
  accepted : Finset (Fin n)
  current : Fin n
  oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ

/-- Requests are intersected with the observed set, so even malformed policies
cannot query unseen elements. There is no access to the underlying objective. -/
def Observation.value {n : ℕ} (o : Observation n) (S : Finset (Fin n)) : ℝ :=
  o.oracle ⟨S ∩ o.seen, inter_subset_right⟩

/-- The state type and both functions must be fixed independently of the input
objective and arrival permutation. Initialization may query the empty set. -/
structure Policy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  step : State → Observation n → State × Bool

structure ExecutionState {Ω : Type} {n : ℕ} (P : Policy Ω n) where
  memory : P.State
  seen : Finset (Fin n)
  accepted : Finset (Fin n)

noncomputable def advance {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (s : ExecutionState P) (e : Fin n) : ExecutionState P :=
  let seen := insert e s.seen
  let o : Observation n := ⟨seen, s.accepted, e, fun S => f S.val⟩
  let out := P.step s.memory o
  ⟨out.1, seen, if out.2 = true ∧ s.accepted.card < k then
    insert e s.accepted else s.accepted⟩

noncomputable def runList {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (arrivals : List (Fin n)) : ExecutionState P :=
  arrivals.foldl (advance P k f) ⟨P.initial seed (f ∅), ∅, ∅⟩

noncomputable def output {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (runList P k f seed ((List.finRange n).map π)).accepted

/-- The seed law does not depend on the input or its permutation. All policies
with arbitrary private random tapes can be expressed using a suitable Ω. -/
noncomputable def expectedValue {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (P : Policy Ω n) (k : ℕ) (f : Objective n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin n), ∫ seed, f (output P k f seed π) ∂μ

/-- Measurability/integrability is explicit, rather than exploiting the value
zero assigned by the totalized Bochner integral to nonintegrable functions. -/
def Admissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (P : Policy Ω n) (k : ℕ) : Prop :=
  ∀ (f : Objective n) (π : Equiv.Perm (Fin n)),
    Integrable (fun seed => f (output P k f seed π)) μ

noncomputable def competitiveRatio {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) (P : Policy Ω n) (k : ℕ) (f : Objective n) : ℝ :=
  expectedValue μ P k f / optimum k f

theorem advance_cap {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (s : ExecutionState P) (e : Fin n)
    (h : s.accepted.card ≤ k) : (advance P k f s e).accepted.card ≤ k := by
  simp only [advance]
  split
  next h' => exact (card_insert_le _ _).trans (by omega)
  next => exact h

theorem runList_cap {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) :
    (runList P k f seed l).accepted.card ≤ k := by
  have aux : ∀ (l : List (Fin n)) (s : ExecutionState P), s.accepted.card ≤ k →
      (l.foldl (advance P k f) s).accepted.card ≤ k := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => intro s h; exact ih _ (advance_cap P k f s e h)
  exact aux _ _ (by simp)

theorem output_cap {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    (output P k f seed π).card ≤ k := runList_cap P k f seed _

/-- Irrevocability holds at every step, including on malformed arrival lists. -/
theorem advance_irrevocable {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (s : ExecutionState P) (e : Fin n) :
    s.accepted ⊆ (advance P k f s e).accepted := by
  simp only [advance]
  split <;> simp

/-- Two objectives agreeing on the observed prefix give exactly the same next
state. This is the information constraint, not just an informal annotation. -/
theorem advance_congr {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f g : Objective n) (s : ExecutionState P) (e : Fin n)
    (h : ∀ S, S ⊆ insert e s.seen → f S = g S) :
    advance P k f s e = advance P k g s e := by
  have ho : (fun S : {S : Finset (Fin n) // S ⊆ insert e s.seen} => f S.val) =
      (fun S => g S.val) := funext fun S => h S.val S.property
  simp only [advance, ho]

/-- Only the current arrival can be newly accepted. -/
theorem advance_no_recall {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (s : ExecutionState P) (e : Fin n) :
    (advance P k f s e).accepted ⊆ insert e s.accepted := by
  simp only [advance]
  split
  · exact Subset.rfl
  · exact subset_insert _ _

theorem runList_observed {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (l : List (Fin n)) :
    (runList P k f seed l).accepted ⊆ (runList P k f seed l).seen := by
  have step (s : ExecutionState P) (e : Fin n) (h : s.accepted ⊆ s.seen) :
      (advance P k f s e).accepted ⊆ (advance P k f s e).seen := by
    exact (advance_no_recall P k f s e).trans (insert_subset_insert _ h)
  have aux : ∀ (l : List (Fin n)) (s : ExecutionState P), s.accepted ⊆ s.seen →
      (l.foldl (advance P k f) s).accepted ⊆ (l.foldl (advance P k f) s).seen := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => intro s h; exact ih _ (step s e h)
  exact aux l _ (by simp)

theorem le_optimum {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n))
    (hS : S.card ≤ k) : f S ≤ optimum k f := by
  unfold optimum
  exact Finset.le_sup' f (by simp [hS])

theorem optimum_nonnegative {n : ℕ} (k : ℕ) (f : Objective n) (hf : Nonnegative f) :
    0 ≤ optimum k f := (hf ∅).trans (le_optimum k f ∅ (by simp))

theorem feasible_value_bound {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    f (output P k f seed π) ≤ optimum k f :=
  le_optimum k f _ (output_cap P k f seed π)

end SubmodularSecretary
