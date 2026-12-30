import Secretary.MatroidModel
import SubmodularSecretary.Cardinality

/-! Public models for the introduction.

* `Secretary.MatroidModel` defines the two-oracle matroid program, its
  interpreter, feasibility, private law and expected competitive ratio.
* `SubmodularSecretary.Model` supplies objectives, permutation policies,
  prefix-restricted observations, pathwise capacity and uniform expectation.
* `SubmodularSecretary.Cardinality` adds the timestamp runner and the
  query-program interpreters in namespaces Beyond and BeyondMain.

The definitions below give the private AP law, the counted mixture interface,
timed expectation, and the two optimal ratios. No proof modules are imported.
-/

open MeasureTheory

namespace SubmodularSecretary.Beyond

/-- A realization of private sorted clocks and finite rate-one probe processes.
The probability law and its correctness are separate proof obligations. -/
abbrev ProbeSeed (n : ℕ) :=
  (Fin n → ℝ) × ((Fin n → ℕ) × (Fin n → ℕ → ℝ))

end SubmodularSecretary.Beyond

namespace SubmodularSecretary.Beyond
local instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- Each element gets an independent Poisson(1) count and independent uniform
locations. Its first count-many locations form the rate-one process on [0,1].
Sorted private clocks implement uniform random arrival timestamps. -/
noncomputable def poissonProbeLaw (n : ℕ) : Measure (ProbeSeed n) :=
  (uniformClocks n).prod
    ((Measure.pi (fun _ : Fin n => ProbabilityTheory.poissonMeasure 1)).prod
      (Measure.pi (fun _ : Fin n =>
        Measure.infinitePi (fun _ : ℕ => volume.restrict (Set.Icc (0 : ℝ) 1)))))

end SubmodularSecretary.Beyond

namespace SubmodularSecretary.BeyondMain

/-- An objective-independent algorithm family with common explicit per-arrival
query bounds. This packages an implementation and its model obligations; it
contains no value guarantee. -/
structure QueryFamily where
  Seed : ℕ → ℕ → Type
  ms : ∀ n k, MeasurableSpace (Seed n k)
  law : ∀ n k, @Measure (Seed n k) (ms n k)
  policy : ∀ n k, QueryPolicy (Seed n k) n
  probability : ∀ n k, @IsProbabilityMeasure (Seed n k) (ms n k) (law n k)
  admissible : ∀ n k, @Admissible (Seed n k) (ms n k) n (law n k) (policy n k).toPolicy k
  initial_le : ∀ n k, (policy n k).initialBound ≤ 1
  step_le : ∀ n k, (policy n k).stepBound ≤ n*k+k+10

end SubmodularSecretary.BeyondMain

namespace SubmodularSecretary.BeyondMain

/-- Ratios achievable by an objective-independent policy family, uniformly in
all ground-set sizes n ≥ k. Policies may use any independent private seed law.
The value inequality also covers zero-optimum and unnormalized objectives. -/
def AchievableRatio (k : ℕ) (r : ℝ) : Prop :=
  ∃ (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
    (law : ∀ n, @Measure (Ω n) (ms n)) (P : ∀ n, Policy (Ω n) n),
    (∀ n, @IsProbabilityMeasure (Ω n) (ms n) (law n)) ∧
    (∀ n, @Admissible (Ω n) (ms n) n (law n) (P n) k) ∧
    ∀ n, k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
      r * optimum k f ≤ @expectedValue (Ω n) (ms n) n (law n) (P n) k f

/-- Optimal ratio for budget k in the audited Policy model. -/
noncomputable def optimalRatio (k : ℕ) : ℝ := sSup {r : ℝ | AchievableRatio k r}

end SubmodularSecretary.BeyondMain

namespace SubmodularSecretary.FanBound

/-- Independent private law and independent uniform item timestamps, using
  the audited timestamp runner (no oracle access to unseen sets). -/
noncomputable def timedValue {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : TimedPolicy Ω n) (k : ℕ) (f : Objective n) : ℝ :=
  ∫ z : Ω × (Fin n → ℝ), f (timedOutput P k f z.1 z.2) ∂(law.prod (uniformClocks n))
def TimedAdmissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : TimedPolicy Ω n) (k : ℕ) : Prop :=
  ∀ f : Objective n, Integrable
    (fun z : Ω × (Fin n → ℝ) => f (timedOutput P k f z.1 z.2))
    (law.prod (uniformClocks n))

end SubmodularSecretary.FanBound

namespace SubmodularSecretary.MonotoneSettled

/-- A randomized algorithm at a fixed size, with independent private randomness
and the integrability required by the audited model. -/
structure Strategy (k n : ℕ) where
  Seed : Type
  measurableSpace : MeasurableSpace Seed
  law : @Measure Seed measurableSpace
  probability : @IsProbabilityMeasure Seed measurableSpace law
  policy : Policy Seed n
  admissible : @Admissible Seed measurableSpace n law policy k

noncomputable def Strategy.value {k n : ℕ} (A : Strategy k n) (f : Objective n) : ℝ :=
  @expectedValue A.Seed A.measurableSpace n A.law A.policy k f

/-- A coefficient achieved uniformly over n and all nonnegative monotone
submodular objectives, including nonnormalized and zero-optimum objectives. -/
def Achievable (k : ℕ) (r : ℝ) : Prop :=
  ∃ A : (n : ℕ) → Strategy k n, ∀ n, k ≤ n → ∀ f : Objective n,
    Nonnegative f → Submodular f → MonotoneObjective f →
    r * optimum k f ≤ (A n).value f

/-- The optimal worst-case ratio over all randomized algorithms with unlimited
computation and revealed-subset queries; the supremum need not be attained. -/
noncomputable def rhoMon (k : ℕ) : ℝ := sSup {r : ℝ | Achievable k r}

end SubmodularSecretary.MonotoneSettled

namespace Secretary
open Finset SubmodularSecretary
noncomputable section

/-- No monotonicity or normalization hypothesis in the general problem. -/
def Rule.GeneralCompetitiveRatio {n : ℕ} (R : Rule n) (r : ℝ) : Prop :=
  letI := R.ms
  ∀ (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
    (∀ π, Integrable (R.payoff M f π) R.law) ∧
    ∀ O, M.indep O = true → r * f O ≤ R.expected M f

/-- Target of thm:matroid-general-intro (a). -/
def GeneralMatroidGuarantee : Prop :=
  ∃ A : ∀ n, Rule n, ∀ n, (A n).OnlineFeasible ∧
    (A n).GeneralCompetitiveRatio 0.28121 ∧
    (A n).QueryBounds ((n+1)*(n+2)/2) (7*n^3)

/-- Target of thm:every-k. The policy and its seed distribution may depend
only on n and k. All the tests below use this same policy. -/
def EveryKGuarantee : Prop :=
  ∃ (Ω : ℕ → ℕ → Type) (ms : ∀ n k, MeasurableSpace (Ω n k))
    (law : ∀ n k, @Measure (Ω n k) (ms n k))
    (A : ∀ n k, Beyond.QueryPolicy (Ω n k) n),
    (∀ n k, @IsProbabilityMeasure (Ω n k) (ms n k) (law n k) ∧
      @Admissible (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k ∧
      ∀ f seed π, (output (A n k).toPolicy k f seed π).card ≤ k) ∧
    (∀ k n, 1 ≤ k → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
      0.32337 * optimum k f ≤
        @expectedValue (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k f) ∧
    ∀ n k f seed π, Beyond.queryCount (A n k) k f seed π ≤
      if k < 100 then (k+1)*n+1 else 5*n+1

namespace Partition
variable {n : ℕ}

/-- A public unit-capacity partition is specified by giving the part
of each label. Unused part names have no effect. -/
abbrev Parts (n : ℕ) := Fin n → Fin n

def Feasible (c : Parts n) (S : Items n) : Prop := Set.InjOn c ↑S

/-- The cap n in timedOutput allows every arrival to be processed.
The policy sees timestamps and can use the entire public partition.
The interpreter only exposes values on revealed subsets. -/
def Legal {Ω : Type} (c : Parts n) (P : TimedPolicy Ω n) : Prop :=
  ∀ f seed times, Feasible c (timedOutput P n f seed times)

def CutSum (f : Objective n) : Prop :=
  ∃ (a : Fin n → ℝ) (b : Fin n → Fin n → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ i j, 0 ≤ b i j) ∧
    ∀ S, f S = ∑ i ∈ S, (a i + ∑ j ∈ univ \ S, b i j)

def Best (c : Parts n) (f : Objective n) (O : Items n) : Prop :=
  Feasible c O ∧ ∀ S, Feasible c S → f S ≤ f O

def bound : ℝ := 1 / Real.exp 1 - 1 / (2 * Real.exp 1 ^ 2)

/-- Target of thm:matroid-general-intro (b). The hard family and partition
are fixed before the algorithm, and randomization is independent of clocks. -/
def UpperBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (c : Parts n) (F : Finset (Objective n)),
    (∀ f ∈ F, Normalized f ∧ Nonnegative f ∧ Submodular f ∧ CutSum f) ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : TimedPolicy Ω n, FanBound.TimedAdmissible law P n → Legal c P →
        ∃ f ∈ F, ∃ O, Best c f O ∧ 0 < f O ∧
          FanBound.timedValue law P n f ≤ (bound + ε) * f O

def Achievable (r : ℝ) : Prop :=
  ∀ n (c : Parts n), ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω)
    (P : TimedPolicy Ω n), IsProbabilityMeasure law ∧ FanBound.TimedAdmissible law P n ∧
      Legal c P ∧ ∀ f : Objective n, Nonnegative f → Submodular f →
        ∀ O, Feasible c O → r * f O ≤ FanBound.timedValue law P n f

def optimalRatio : ℝ := sSup {r | Achievable r}

end Partition
end
end Secretary
