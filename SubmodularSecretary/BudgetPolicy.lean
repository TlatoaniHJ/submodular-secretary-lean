import SubmodularSecretary.Cardinality

/-! ## PoissonPrices.Policy -/
section
/-! The ideal PoissonPrice policy of `ek:poisson`. Only the current timestamp,
current private coin and observed-set oracle enter a transition. The sample
maximum is never updated after sampling. No query-complexity claim is made for
the exact retrospective integral. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical NNReal

inductive Variant where
  | uniform | exempt
  deriving DecidableEq, Repr

structure Parameters where
  p : ℝ
  T : ℝ
  m : ℕ
  variant : Variant

def Parameters.Valid (q : Parameters) (k : ℕ) : Prop :=
  0 < q.p ∧ q.p < 1 ∧ 0 < q.T ∧ q.T ≤ 1 ∧ 1 ≤ q.m ∧ q.m < k

/-- Poisson upper tail, using Mathlib's probability measure. Truncation of the
rate at zero only totalizes parameters outside the theorem's domain. -/
noncomputable def poissonTail (μ : ℝ) (d : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure ⟨max μ 0, le_max_right _ _⟩).real {z | d ≤ z}

noncomputable def tailPrice (q : Parameters) (k : ℕ) (M t : ℝ) (j : ℕ) : ℝ :=
  M * poissonTail (k * (q.T - t)) (k - q.m - j) / Real.exp (t - q.T)

structure Snapshot (n : ℕ) where
  accepted : Finset (Fin n)
  scale : ℝ
  count : ℕ

structure Memory (n : ℕ) where
  coins : Fin n → ℝ
  current : Snapshot n
  history : List (ℝ × Snapshot n)

variable {n : ℕ}

noncomputable def snapshot (r : Memory n) (u : ℝ) : Snapshot n :=
  ((r.history.find? (fun event => event.1 ≤ u)).getD (0, r.current)).2

noncomputable def isExempt (q : Parameters) (o : Observation n) (s : Snapshot n) : Prop :=
  q.variant = .exempt ∧ s.scale < o.value {o.current}

noncomputable def eligible (q : Parameters) (k : ℕ) (o : Observation n)
    (s : Snapshot n) (u : ℝ) : Prop :=
  s.accepted.card < k ∧
    (if isExempt q o s then 0 else tailPrice q k s.scale u s.count) <
      o.value (insert o.current s.accepted) - o.value s.accepted

noncomputable def exposure (q : Parameters) (k : ℕ) (o : Observation n)
    (r : Memory n) (t : ℝ) : ℝ := by
  classical
  exact ∫ u in 0..t, if eligible q k o (snapshot r u) u then (1 : ℝ) else 0

noncomputable def initial (coins : Fin n → ℝ) (_emptyValue : ℝ) : Memory n :=
  let s : Snapshot n := ⟨∅, 0, 0⟩
  ⟨coins, s, [(0,s)]⟩

noncomputable def stepAt (q : Parameters) (k : ℕ) (rawTime coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n) :
    (Snapshot n × List (ℝ × Snapshot n)) × Bool := by
  classical
  exact if rawTime < q.p then
    let s' := {s with scale := max s.scale (o.value {o.current})}
    ((s', [(0,s')]), false)
  else
    let t := (rawTime - q.p) / (1 - q.p)
    if q.T < t then ((s, history), false)
    else
      let r : Memory n := ⟨fun _ => 0, s, history⟩
      if eligible q k o s t ∧ coin ≤ Real.exp (-exposure q k o r t) then
        let s' := {s with
          accepted := insert o.current s.accepted
          count := s.count + (if isExempt q o s then 0 else 1)}
        ((s', (t,s') :: history), true)
      else ((s, history), false)

noncomputable def step (q : Parameters) (k : ℕ) (r : Memory n) (rawTime : ℝ)
    (o : Observation n) : Memory n × Bool :=
  let out := stepAt q k rawTime (r.coins o.current) r.current r.history o
  (⟨r.coins, out.1.1, out.1.2⟩, out.2)

noncomputable def policy (q : Parameters) (n k : ℕ) : TimedPolicy (Fin n → ℝ) n where
  State := Memory n
  initial := initial
  step := step q k

noncomputable def output (q : Parameters) (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) : Finset (Fin n) :=
  timedOutput (policy q n k) k f seed.2 seed.1

noncomputable def value (q : Parameters) (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, f (output q n k f seed) ∂pricingLaw n

/-- Integrability is explicit; totalized integrals do not imply admissibility. -/
def Admissible (q : Parameters) (n k : ℕ) : Prop :=
  ∀ f : Objective n, Integrable (fun seed => f (output q n k f seed)) (pricingLaw n)

theorem output_cap (q : Parameters) (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    (output q n k f seed).card ≤ k := timedOutput_cap _ _ _ _ _

theorem step_other_coins_irrelevant (q : Parameters) (k : ℕ) (r : Memory n)
    (rawTime : ℝ) (o : Observation n) (coins : Fin n → ℝ)
    (h : coins o.current = r.coins o.current) :
    let a := step q k r rawTime o
    let b := step q k {r with coins := coins} rawTime o
    (a.1.current, a.1.history, a.2) = (b.1.current, b.1.history, b.2) := by
  simp only [step, h]

theorem advance_local (q : Parameters) (n k : ℕ) (f g : Objective n)
    (t u : Fin n → ℝ) (s : TimedState (policy q n k)) (e : Fin n)
    (ht : t e = u e) (hf : ∀ S, S ⊆ insert e s.seen → f S = g S) :
    timedAdvance (policy q n k) k f t s e = timedAdvance (policy q n k) k g u s e :=
  timedAdvance_congr _ _ _ _ _ _ _ _ ht hf

theorem poissonTail_nonnegative (μ : ℝ) (d : ℕ) : 0 ≤ poissonTail μ d := by
  exact measureReal_nonneg

theorem poissonTail_le_one (μ : ℝ) (d : ℕ) : poissonTail μ d ≤ 1 := by
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure
    (⟨max μ 0, le_max_right _ _⟩ : ℝ≥0)
  exact measureReal_le_one

theorem poissonTail_zero (μ : ℝ) : poissonTail μ 0 = 1 := by
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure
    (⟨max μ 0, le_max_right _ _⟩ : ℝ≥0)
  simpa only [poissonTail, Nat.zero_le, Set.ofPred_true] using
    (probReal_univ (μ := ProbabilityTheory.poissonMeasure ⟨max μ 0, le_max_right _ _⟩))

theorem tailPrice_nonnegative (q : Parameters) (k : ℕ) (M t : ℝ) (j : ℕ)
    (hM : 0 ≤ M) : 0 ≤ tailPrice q k M t j := by
  exact div_nonneg (mul_nonneg hM (poissonTail_nonnegative _ _)) (Real.exp_pos _).le

theorem tailPrice_barrier (q : Parameters) (k : ℕ) (M t : ℝ) (j : ℕ)
    (hM : 0 ≤ M) (ht : t ≤ q.T) (hj : k - q.m ≤ j) : M ≤ tailPrice q k M t j := by
  have hd : k - q.m - j = 0 := Nat.sub_eq_zero_of_le hj
  simp only [tailPrice, hd, poissonTail_zero, mul_one]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  exact mul_le_of_le_one_right hM (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.QueryModel -/
section
/-! A query-counting refinement of the existing timestamp interface. Every
oracle invocation is represented by an `ask` constructor and counted. Requests
are intersected with the observed prefix, as in `Observation.value`. No arbitrary
oracle callback is provided to a policy between queries. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

inductive QueryProgram (n : ℕ) (α : Type) where
  | pure : α → QueryProgram n α
  | ask : Finset (Fin n) → (ℝ → QueryProgram n α) → QueryProgram n α

variable {n : ℕ} {α Ω : Type}

noncomputable def QueryProgram.run (o : Observation n) : QueryProgram n α → α × ℕ
  | .pure a => (a, 0)
  | .ask S next =>
    let result := (next (o.value S)).run o
    (result.1, result.2 + 1)

structure QueryPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  step : State → ℝ → Finset (Fin n) → Finset (Fin n) → Fin n →
    QueryProgram n (State × Bool)

/-- One query to the empty set at initialization; every subsequent query is
counted by interpreting the decision tree. The hard cap is the existing runner. -/
noncomputable def QueryPolicy.compile (P : QueryPolicy Ω n) : TimedPolicy Ω n where
  State := P.State × ℕ
  initial := fun seed emptyValue => (P.initial seed emptyValue, 1)
  step := fun s t o =>
    let out := (P.step s.1 t o.seen o.accepted o.current).run o
    ((out.1.1, s.2 + out.2), out.1.2)

noncomputable def QueryPolicy.output (P : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (times : Fin n → ℝ) : Finset (Fin n) :=
  timedOutput P.compile k f seed times

noncomputable def QueryPolicy.queries (P : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (times : Fin n → ℝ) : ℕ :=
  (timedRun P.compile k f seed times univ).memory.2

noncomputable def QueryPolicy.value [MeasurableSpace Ω] (P : QueryPolicy Ω n)
    (law : Measure Ω) (k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, f (P.output k f seed.2 seed.1) ∂((uniformClocks n).prod law)

def QueryPolicy.Admissible [MeasurableSpace Ω] (P : QueryPolicy Ω n)
    (law : Measure Ω) (k : ℕ) : Prop :=
  ∀ f : Objective n, Integrable (fun seed => f (P.output k f seed.2 seed.1))
    ((uniformClocks n).prod law)

def QueryPolicy.QueryBound (P : QueryPolicy Ω n) (k Q : ℕ) : Prop :=
  ∀ (f : Objective n) seed times, P.queries k f seed times ≤ Q

theorem queryPolicy_cap (P : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (times : Fin n → ℝ) : (P.output k f seed times).card ≤ k :=
  timedOutput_cap _ _ _ _ _

/-- A real randomized online algorithm with a uniform query bound. The policy
and its probability space are chosen before the objective. -/
def Achievable (n k Q : ℕ) (g : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
    IsProbabilityMeasure law ∧ ∃ P : QueryPolicy Ω n,
      P.Admissible law k ∧ P.QueryBound k Q ∧
      ∀ f : Objective n, Nonnegative f → Submodular f →
        optimum k f * g ≤ P.value law k f

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Rows -/
section
/-! Generated by `generate_rows.py` from the author's exact-rational input data.
These are parameters, not certified lower bounds. -/
namespace SubmodularSecretary.PoissonPrices

structure CertificateRow where
  K : ℕ
  g : ℚ
  p : ℚ
  T : ℚ
  m : ℕ
  variant : Variant
  deriving Repr

def CertificateRow.parameters (r : CertificateRow) : Parameters :=
  ⟨r.p, r.T, r.m, r.variant⟩

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.AnalysisDefinitions -/
section
/-! Mathematical quantities in `ek:poisson`, independently of their proofs. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def overshoot (μ : ℝ) (c : ℕ) : ℝ :=
  ∫ z : ℕ, max ((z : ℝ) - c) 0
    ∂(ProbabilityTheory.poissonMeasure ⟨max μ 0, le_max_right _ _⟩)

noncomputable def cost (q : Parameters) (k : ℕ) : ℝ :=
  overshoot (k * q.T) (k - q.m)

/-- The positive release root, specified by its first crossing of one.
Existence, continuity and uniqueness remain proof obligations. -/
noncomputable def release (k d : ℕ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ 1 ≤ Real.exp u * poissonTail (k * u) d}

noncomputable def window (q : Parameters) (k d : ℕ) (t : ℝ) : ℝ :=
  if d = 0 then 0 else if d ≤ k - q.m then
    min t (max (t - q.T + release k d) 0) else t

def barrier (q : Parameters) (k d : ℕ) : ℕ :=
  if d ≤ k - q.m then q.m + d - 1 else k

/-- The finite negative-binomial recursion of `ek:lem-cox`. -/
noncomputable def retainedMass (q : Parameters) (k : ℕ) (t : ℝ) : ℕ → ℕ → ℝ
  | 0, y => if y = 0 then 1 else 0
  | d+1, y => if y < barrier q k (d+1) then
      ∑ x ∈ range (y+1), retainedMass q k t d x * (y.choose x : ℝ) *
        ((q.p / (1-q.p) + window q k d t) /
          (q.p / (1-q.p) + window q k (d+1) t)) ^ (x+1) *
        ((window q k (d+1) t - window q k d t) /
          (q.p / (1-q.p) + window q k (d+1) t)) ^ (y-x)
    else 0

noncomputable def crossing (q : Parameters) (k : ℕ) (t : ℝ) : ℝ :=
  1 - ∑ y ∈ range k, retainedMass q k t (k - q.m + 1) y

noncomputable def exemptTail (q : Parameters) (t : ℝ) : ℝ :=
  ((1-q.p) * (1-Real.exp (-t)) /
    (q.p + (1-q.p) * (1-Real.exp (-t)))) ^ q.m

noncomputable def crossingIntegral (q : Parameters) (k : ℕ) : ℝ :=
  ∫ t in 0..q.T, Real.exp (t-q.T) *
    (if q.variant = .uniform then crossing q k t else exemptTail q t)

noncomputable def costFactor (q : Parameters) (K i : ℕ) : ℝ :=
  if i ≤ q.m then q.T else K * q.T / ((K : ℝ) - q.m + i)

noncomputable def costPartialSum (q : Parameters) (K L : ℕ) : ℝ :=
  ∑ l ∈ range L, ∏ i ∈ range (l+1), costFactor q K (i+1)

/-- The first sufficient condition in `ek:lem-cost`, with explicit positivity. -/
def CostCondition (q : Parameters) (K : ℕ) : Prop :=
  ∃ (L : ℕ) (ξ : ℝ), 1 ≤ L ∧ 0 < ξ ∧
    1 / costPartialSum q K L ≤ ξ ∧ ξ * q.T ≤ Real.log (1+ξ)

noncomputable def singletonMaximum {n : ℕ} (f : Objective n) : ℝ :=
  (insert 0 ((univ : Finset (Fin n)).image (fun i => f {i}))).sup'
    (by simp) id

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Statements -/
section
/-! W11 statement layer. Definitions are specifications, not proofs.
`PoissonProbeImplementation` and `SingletonImplementation` are explicitly named
cross-workstream dependencies. All policy choices precede the objective. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

noncomputable def mainTerm (q : Parameters) : ℝ := (1-q.p) * q.T * Real.exp (-q.T)
noncomputable def probeLoss (n : ℕ) : ℝ := (Real.exp 3 / 256) ^ n
noncomputable def mixedRatio (q : Parameters) (K : ℕ) (s C J : ℝ) : ℝ :=
  s / (s+C) * (mainTerm q - J - (2/25 : ℝ)^K)

def queryLimit (v : Variant) (n : ℕ) : ℕ :=
  if v = .uniform then 5*n+1 else 6*n+1

/-- External dependency on `prop:queries`: a finite oracle decision-tree
implementation of the ideal PoissonPrice policy, losing at most delta_n OPT,
with the paper's sure query cap. This does NOT assume the price-policy ledger,
its crossing bound, or any certified ratio. -/
def PoissonProbeImplementation : Prop :=
  ∀ (q : Parameters) (n k : ℕ), q.Valid k → k ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law ∧ ∃ P : QueryPolicy Ω n,
        P.Admissible law k ∧ P.QueryBound k (queryLimit q.variant n) ∧
        ∀ f : Objective n, Nonnegative f → Submodular f →
          value q n k f - probeLoss n * optimum k f ≤ P.value law k f

/-- External singleton lemma `ek:lem-singleton`, owned by GeneralEveryK.
The guarantee concerns the maximum singleton, not the cardinality optimum. -/
def SingletonImplementation : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law ∧ ∃ P : QueryPolicy Ω n,
        P.Admissible law 1 ∧ P.QueryBound 1 (n+1) ∧
        ∀ f : Objective n, Nonnegative f → Submodular f →
          Real.exp (-1) * singletonMaximum f ≤ P.value law 1 f

/-- The exact mixture lower bound in `ek:thm-poisson`, before substituting
actual probe/singleton implementations. The price branch includes its probe-cap
loss; the singleton branch uses its 1/e guarantee. Unlike an existential ratio,
this specifies both the policy being mixed and the exact mixing probability. -/
def PoissonMixtureBound : Prop :=
  ∀ (q : Parameters) (K : ℕ) (s C J : ℝ), q.Valid K →
    0 < s → s ≤ Real.exp (-1) → cost q K ≤ C → crossingIntegral q K ≤ J →
    CostCondition q K → ∀ n k : ℕ, K ≤ k → k ≤ n →
      Admissible q n k ∧ ∀ f : Objective n, Nonnegative f → Submodular f →
        mixedRatio q K s C J * optimum k f ≤
          s/(s+C) * (value q n k f - probeLoss n * optimum k f) +
          (1-s/(s+C)) * (Real.exp (-1) * singletonMaximum f)

/-- `ek:thm-poisson`: "For every n ≥ k ≥ K, the algorithm that runs
PoissonPrice(p,T,m) with probability s/(s+Cbar) and the singleton rule otherwise"
has the displayed ratio. The first conjunct identifies the exact mixture lower bound and the ideal
policy. The second records the resulting query-bounded online guarantee,
conditional only on the two named external implementations. -/
def PoissonPriceGuarantee : Prop :=
  PoissonMixtureBound ∧ (PoissonProbeImplementation → SingletonImplementation →
  ∀ (q : Parameters) (K : ℕ) (s C J : ℝ), q.Valid K →
    0 < s → s ≤ Real.exp (-1) → cost q K ≤ C → crossingIntegral q K ≤ J →
    CostCondition q K → ∀ n k : ℕ, K ≤ k → k ≤ n →
      Achievable n k (queryLimit q.variant n) (mixedRatio q K s C J))

end SubmodularSecretary.PoissonPrices
end
