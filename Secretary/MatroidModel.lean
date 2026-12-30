import SubmodularSecretary.Model

/-! The cardinality model (including unrestricted prefix policies for hardness)
is in SubmodularSecretary/Model.lean. Here we give the two-oracle matroid model.
The ground set is labelled by Fin n. Both oracles are private to the interpreter. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary
noncomputable section

abbrev Items (n : ℕ) := Finset (Fin n)

structure Constraint (n : ℕ) where
  indep : Items n → Bool
  empty : indep ∅ = true
  hereditary : ∀ {S T}, S ⊆ T → indep T = true → indep S = true
  exchange : ∀ {S T}, indep S = true → indep T = true → S.card < T.card →
    ∃ x ∈ T \ S, indep (insert x S) = true

variable {n : ℕ} {α : Type}

/-- A finite adaptive independence program. Each continuation receives one bit. -/
inductive Test (n : ℕ) (α : Type)
  | done (x : α)
  | ask (S : Items n) (next : Bool → Test n α)

def Test.run (M : Constraint n) (seen : Items n) : Test n α → α × ℕ
  | .done x => (x, 0)
  | .ask S next =>
    let r := run M seen (next (M.indep (S ∩ seen)))
    (r.1, r.2 + 1)

/-- One batch of value requests indexed by an arbitrary subset of the arrivals,
then adaptive independence queries. A batch answer outside its index set is zero.
This protocol suffices for the matroid lower bound. -/
structure Batch (n : ℕ) (α : Type) where
  indices : Items n
  request : Fin n → Items n
  next : (Fin n → ℝ) → Test n α

def Batch.answers (b : Batch n α) (seen : Items n) (f : Objective n) (i : Fin n) : ℝ :=
  if i ∈ b.indices ∩ seen then f (b.request i ∩ seen) else 0

structure Rule (n : ℕ) where
  Seed : Type
  ms : MeasurableSpace Seed
  law : @Measure Seed ms
  probability : @IsProbabilityMeasure Seed ms law
  Memory : Type
  initial : Seed → ℝ → Memory
  step : Memory → Items n → Items n → Fin n → Batch n (Memory × Bool)

structure State (R : Rule n) where
  memory : R.Memory
  seen : Items n
  accepted : Items n
  values : ℕ
  tests : ℕ

namespace Rule
variable (R : Rule n) (M : Constraint n) (f : Objective n)

/-- The final independence guard is always queried and charged. The sole
possible new member is the current item. -/
def advance (s : State R) (e : Fin n) : State R :=
  let seen := insert e s.seen
  let b := R.step s.memory seen s.accepted e
  let out := (b.next (b.answers seen f)).run M seen
  let candidate := insert e s.accepted
  ⟨out.1.1, seen, if out.1.2 && M.indep (candidate ∩ seen) then candidate else s.accepted,
    s.values + (b.indices ∩ seen).card, s.tests + out.2 + 1⟩

def run (ω : R.Seed) (l : List (Fin n)) : State R :=
  l.foldl (R.advance M f) ⟨R.initial ω (f ∅), ∅, ∅, 1, 0⟩

def finish (ω : R.Seed) (π : Equiv.Perm (Fin n)) : State R :=
  R.run M f ω ((List.finRange n).map π)

def payoff (π : Equiv.Perm (Fin n)) (ω : R.Seed) : ℝ :=
  f (R.finish M f ω π).accepted

def expected : ℝ :=
  letI := R.ms
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π, ∫ ω, R.payoff M f π ω ∂R.law

def OnlineFeasible : Prop :=
  ∀ M f ω l, M.indep (R.run M f ω l).accepted = true ∧
    ∀ e, (R.run M f ω l).accepted ⊆ (R.run M f ω (l ++ [e])).accepted ∧
      (R.run M f ω (l ++ [e])).accepted ⊆ insert e (R.run M f ω l).accepted

/-- Comparison against every independent set includes an optimal one.
Integrability rules out using the default zero of a totalized integral. -/
def CompetitiveRatio (r : ℝ) : Prop :=
  letI := R.ms
  ∀ (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
    MonotoneObjective f → (∀ π, Integrable (R.payoff M f π) R.law) ∧
    ∀ O, M.indep O = true → r * f O ≤ R.expected M f

def QueryBounds (v i : ℕ) : Prop :=
  ∀ M f ω π, (R.finish M f ω π).values ≤ v ∧ (R.finish M f ω π).tests ≤ i
end Rule

def MonotoneMatroidGuarantee : Prop :=
  ∃ A : ∀ n, Rule n, ∀ n, (A n).OnlineFeasible ∧
    (A n).CompetitiveRatio (1 / Real.exp 1) ∧
    (A n).QueryBounds (1 + n * (n+1) / 2) (6 * n^3)

end
end Secretary
