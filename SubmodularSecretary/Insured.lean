import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.Pricing

/-! ## InsuredPrice.FiniteDynamicProgramming -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

theorem sum_fin_snoc {α : Type*} [Fintype α] (n : ℕ) (F : (Fin (n+1) → α) → ℝ) :
    (∑ path : Fin (n+1) → α, F path) = ∑ a : α, ∑ path : Fin n → α, F (Fin.snoc path a) := by
  have he := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n+1) => α))
    (fun z => F (Fin.snoc z.2 z.1)) F (fun z => rfl)
  rw [Fintype.sum_prod_type] at he
  exact he.symm

/-- Forward finite-state recursion; transitions may already include the cap
at their destination. No probabilistic independence is presumed here. -/
noncomputable def forwardMass {α : Type*} [Fintype α]
    (initial : α → ℝ) (W : ℕ → α → α → ℝ) : ℕ → α → ℝ
  | 0 => initial
  | n+1 => fun j => ∑ i : α, forwardMass initial W n i*W n i j

noncomputable def finitePathWeight {α : Type*} (initial : α → ℝ)
    (W : ℕ → α → α → ℝ) (n : ℕ) (path : Fin (n+1) → α) : ℝ :=
  initial (path 0)*∏ i : Fin n, W i.val (path i.castSucc) (path i.succ)

theorem finitePathWeight_snoc {α : Type*} (initial : α → ℝ)
    (W : ℕ → α → α → ℝ) (n : ℕ) (path : Fin (n+1) → α) (a : α) :
    finitePathWeight initial W (n+1) (Fin.snoc path a) =
      finitePathWeight initial W n path * W n (path (Fin.last n)) a := by
  unfold finitePathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero,Fin.val_castSucc,Fin.snoc_castSucc,← Fin.castSucc_succ,
    Fin.val_last,Fin.succ_last,Fin.snoc_last]
  ring

/-- Grouping a weighted sum by the value of a finite observation. -/
theorem sum_group_observation {α β : Type*} [Fintype α] [Fintype β]
    (F : α → ℝ) (obs : α → β) (G : β → ℝ) :
    (∑ a : α, F a*G (obs a)) =
      ∑ b : β, (∑ a : α, if obs a = b then F a else 0)*G b := by
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp [ite_mul]

/-- The finite recursion exactly evaluates the sum of transition products over
all paths ending at the given state. -/
theorem forwardMass_path_sum {α : Type*} [Fintype α]
    (initial : α → ℝ) (W : ℕ → α → α → ℝ) (n : ℕ) (j : α) :
    forwardMass initial W n j = ∑ path : Fin (n+1) → α,
      if path (Fin.last n) = j then finitePathWeight initial W n path else 0 := by
  induction n generalizing j with
  | zero =>
    rw [sum_fin_snoc]
    have hz (a : α) (path : Fin 0 → α) : Fin.snoc (α := fun _ : Fin 1 => α) path a 0 = a :=
      by simp [Fin.snoc]
    simp [forwardMass,finitePathWeight,hz]
  | succ n ih =>
    rw [sum_fin_snoc]
    simp only [Fin.snoc_last,finitePathWeight_snoc]
    have hsum : (∑ a : α, ∑ path : Fin (n+1) → α,
        if a = j then finitePathWeight initial W n path*W n (path (Fin.last n)) a else 0) =
        ∑ path : Fin (n+1) → α, finitePathWeight initial W n path*W n (path (Fin.last n)) j := by
      rw [sum_comm]
      simp
    rw [hsum,sum_group_observation _ (fun path : Fin (n+1) → α => path (Fin.last n)) (fun i => W n i j)]
    unfold forwardMass
    apply sum_congr rfl
    intro i hi
    rw [ih]

/-- Total survival mass is the sum of all admissible transition products. -/
theorem forwardMass_total_path_sum {α : Type*} [Fintype α]
    (initial : α → ℝ) (W : ℕ → α → α → ℝ) (n : ℕ) :
    (∑ j : α, forwardMass initial W n j) =
      ∑ path : Fin (n+1) → α, finitePathWeight initial W n path := by
  simp_rw [forwardMass_path_sum]
  rw [sum_comm]
  simp

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.QueryModel -/
section
/-! An explicit one-request-per-arrival interface. Unlike an unrestricted
`Observation`, the continuation cannot issue further oracle requests. -/
namespace SubmodularSecretary.InsuredPrice
open Finset

structure View (n : ℕ) where
  seen : Finset (Fin n)
  accepted : Finset (Fin n)
  current : Fin n

def view {n : ℕ} (o : Observation n) : View n :=
  ⟨o.seen, o.accepted, o.current⟩

structure QueryPlan (σ : Type) (n : ℕ) where
  query : Option (Finset (Fin n))
  resume : Option ℝ → σ × Bool

structure SingleQueryPolicy (Ω : Type) (n : ℕ) where
  State : Type
  initial : Ω → ℝ → State
  plan : State → ℝ → View n → QueryPlan State n

/-- `initial` receives the result of one empty-set query. Every subsequent
step issues zero or one query, restricted to the already observed elements.
The second state component counts exactly these requests. -/
def SingleQueryPolicy.toTimed {Ω : Type} {n : ℕ}
    (P : SingleQueryPolicy Ω n) : TimedPolicy Ω n where
  State := P.State × ℕ
  initial seed f0 := (P.initial seed f0, 1)
  step state t o :=
    let q := P.plan state.1 t (view o)
    let out := q.resume (q.query.map o.value)
    ((out.1, state.2 + if q.query.isSome then 1 else 0), out.2)

theorem query_step_bound {Ω : Type} {n : ℕ} (P : SingleQueryPolicy Ω n)
    (s : P.toTimed.State) (t : ℝ) (o : Observation n) :
    (P.toTimed.step s t o).1.2 ≤ s.2 + 1 := by
  simp only [SingleQueryPolicy.toTimed]
  split <;> omega

theorem query_advance_bound {Ω : Type} {n : ℕ} (P : SingleQueryPolicy Ω n)
    (cap : ℕ) (f : Objective n) (times : Fin n → ℝ)
    (s : TimedState P.toTimed) (e : Fin n) :
    (timedAdvance P.toTimed cap f times s e).memory.2 ≤ s.memory.2 + 1 := by
  classical
  simp only [timedAdvance]
  split
  · exact query_step_bound P _ _ _
  · exact Nat.le_add_right _ _

theorem query_fold_bound {Ω : Type} {n : ℕ} (P : SingleQueryPolicy Ω n)
    (cap : ℕ) (f : Objective n) (times : Fin n → ℝ)
    (l : List (Fin n)) (s : TimedState P.toTimed) :
    (l.foldl (timedAdvance P.toTimed cap f times) s).memory.2 ≤
      s.memory.2 + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    have h := ih (timedAdvance P.toTimed cap f times s e)
    have hstep := query_advance_bound P cap f times s e
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem query_runList_bound {Ω : Type} {n : ℕ} (P : SingleQueryPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (l : List (Fin n)) :
    (timedRunList P.toTimed cap f seed times l).memory.2 ≤ l.length + 1 := by
  exact (query_fold_bound P cap f times l _).trans (by
    simp [SingleQueryPolicy.toTimed, Nat.add_comm])

theorem query_run_bound {Ω : Type} {n : ℕ} (P : SingleQueryPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (timedRun P.toTimed cap f seed times univ).memory.2 ≤ n + 1 := by
  simpa [timedRun, timedArrivals] using
    query_runList_bound P cap f seed times (timedArrivals univ times)

/-- The request actually sent to the oracle is always on arrived elements. -/
theorem query_local {n : ℕ} (v : View n) (S : Finset (Fin n)) :
    S ∩ v.seen ⊆ v.seen := inter_subset_right

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Policy -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory ProbabilityTheory

structure Parameters where
  k : ℕ
  p : ℝ
  T : ℝ
  m : ℕ
  s : ℕ
  Cbar : ℝ

def Parameters.Valid (a : Parameters) : Prop :=
  2 ≤ a.k ∧ 0 < a.p ∧ a.p < 1 ∧ 0 < a.T ∧ a.T ≤ 1 ∧
    1 ≤ a.m ∧ a.m < a.k ∧ a.s < a.k

def Parameters.c (a : Parameters) : ℕ := a.k - a.m
def Parameters.b (a : Parameters) : ℕ := a.k - a.s
noncomputable def Parameters.alpha (a : Parameters) : ℝ :=
  (1 - a.p) / (1 - a.p + a.Cbar)

/-- Actual Poisson tail probability; the nonnegative-part conversion only
extends the definition outside the valid time interval. -/
noncomputable def poissonTail (mu : ℝ) (d : ℕ) : ℝ :=
  (poissonMeasure mu.toNNReal).real (Set.Ici d)

noncomputable def potential (a : Parameters) (t : ℝ) (j : ℕ) : ℝ :=
  ∫ z : ℕ, max ((j : ℝ) + z - a.c) 0
    ∂poissonMeasure (((a.b : ℝ) * (a.T - t)).toNNReal)

noncomputable def delta (a : Parameters) (t : ℝ) (j : ℕ) : ℝ :=
  poissonTail ((a.b : ℝ) * (a.T - t)) (a.c - j)

noncomputable def price (a : Parameters) (M t : ℝ) (j : ℕ) : ℝ :=
  M * Real.exp (a.T - t) * delta a t j

/-- One private branch coin, with independent uniform tie-breaking marks as
specified in the paper. The marks are additional randomness; see ISSUES. -/
abbrev Seed (n : ℕ) := Bool × (Fin n → ℝ)

structure Memory (n : ℕ) where
  priceBranch : Bool
  marks : Fin n → ℝ
  f0 : ℝ
  value : ℝ
  sampleMax : ℝ
  best : Option (ℝ × ℝ × ℕ)
  stopped : Bool

/-- Lexicographic singleton/mark/label priority. Labels only settle null-probability
mark ties, making the rule defined on every input. -/
def higher (x y : ℝ × ℝ × ℕ) : Prop :=
  y.1 < x.1 ∨ (x.1 = y.1 ∧
    (y.2.1 < x.2.1 ∨ (x.2.1 = y.2.1 ∧ y.2.2 < x.2.2)))

noncomputable def pricePlan {n : ℕ} (a : Parameters) (q : Memory n)
    (raw : ℝ) (v : View n) : QueryPlan (Memory n) n := by
  classical
  exact if raw < a.p then
    ⟨some {v.current}, fun answer =>
      ({q with sampleMax := max q.sampleMax (answer.getD 0 - q.f0)}, false)⟩
  else
    let t := (raw - a.p) / (1 - a.p)
    if a.T < t ∨ a.k ≤ v.accepted.card then ⟨none, fun _ => (q, false)⟩
    else ⟨some (insert v.current v.accepted), fun answer =>
      let next := answer.getD 0
      if price a q.sampleMax t v.accepted.card < next - q.value then
        ({q with value := next}, true)
      else (q, false)⟩

noncomputable def recordPlan {n : ℕ} (a : Parameters) (q : Memory n)
    (raw : ℝ) (v : View n) : QueryPlan (Memory n) n := by
  classical
  exact if q.stopped then ⟨none, fun _ => (q, false)⟩
  else ⟨some {v.current}, fun answer =>
    let key := (answer.getD 0, q.marks v.current, v.current.val)
    let isRecord := match q.best with
      | none => True
      | some old => higher key old
    let take := decide (a.p ≤ raw ∧ isRecord)
    let qnew : Memory n := { q with
      best := (if isRecord then some key else q.best)
      stopped := take }
    (qnew, take)⟩

/-- The paper's two branches, with no access to future clocks or unseen oracle
values. The mixture probability is supplied by `seedLaw`. -/
noncomputable def insuredPolicy (n : ℕ) (a : Parameters) :
    SingleQueryPolicy (Seed n) n where
  State := Memory n
  initial seed f0 := ⟨seed.1, seed.2, f0, f0, 0, none, false⟩
  plan q raw v := if q.priceBranch then pricePlan a q raw v else recordPlan a q raw v

noncomputable def seedLaw (n : ℕ) (a : Parameters) : Measure (Seed n) :=
  ((ENNReal.ofReal a.alpha • Measure.dirac true) +
    (ENNReal.ofReal (1 - a.alpha) • Measure.dirac false)).prod (uniformClocks n)

noncomputable def output (n : ℕ) (a : Parameters) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) : Finset (Fin n) :=
  timedOutput (insuredPolicy n a).toTimed a.k f seed times

noncomputable def expectation (n : ℕ) (a : Parameters) (f : Objective n) : ℝ :=
  ∫ z, f (output n a f z.2 z.1) ∂(uniformClocks n).prod (seedLaw n a)

def Admissible (n : ℕ) (a : Parameters) : Prop :=
  ∀ f : Objective n, Integrable (fun z => f (output n a f z.2 z.1))
    ((uniformClocks n).prod (seedLaw n a))

theorem insured_queries (n : ℕ) (a : Parameters) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) :
    (timedRun (insuredPolicy n a).toTimed a.k f seed times univ).memory.2 ≤ n + 1 :=
  query_run_bound _ _ _ _ _

theorem insured_cap (n : ℕ) (a : Parameters) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) :
    (output n a f seed times).card ≤ a.k := timedOutput_cap _ _ _ _ _

theorem poissonTail_nonneg (mu : ℝ) (d : ℕ) : 0 ≤ poissonTail mu d :=
  measureReal_nonneg

theorem poissonTail_le_one (mu : ℝ) (d : ℕ) : poissonTail mu d ≤ 1 :=
  measureReal_le_one

@[simp] theorem poissonTail_zero (mu : ℝ) : poissonTail mu 0 = 1 := by
  have h : Set.Ici (0 : ℕ) = Set.univ := by ext x; simp
  simp [poissonTail, h]

theorem poissonTail_antitone (mu : ℝ) : Antitone (poissonTail mu) := by
  intro d e hde
  exact measureReal_mono (Set.Ici_subset_Ici.mpr hde)

theorem delta_eq_one (a : Parameters) (t : ℝ) (j : ℕ) (hj : a.c ≤ j) :
    delta a t j = 1 := by simp [delta, Nat.sub_eq_zero_of_le hj]

theorem price_nonneg (a : Parameters) (M t : ℝ) (j : ℕ) (hM : 0 ≤ M) :
    0 ≤ price a M t j :=
  mul_nonneg (mul_nonneg hM (Real.exp_pos _).le) (poissonTail_nonneg _ _)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Poisson -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory ProbabilityTheory

/-- Finite analytic expression for the Poisson tail, extended to all real means. -/
noncomputable def tailExpr (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ j ∈ range d, x^j / (j.factorial : ℝ)

theorem poissonTail_eq (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    poissonTail x d = tailExpr d x := by
  have hset : Set.Ici d = (↑(range d) : Set ℕ)ᶜ := by ext j; simp
  rw [poissonTail, hset, measureReal_compl (by measurability), probReal_univ,
    ← sum_measureReal_singleton]
  simp only [poissonMeasure_real_singleton, Real.coe_toNNReal x hx]
  simp [tailExpr, mul_sum, mul_div_assoc]

@[simp] theorem tailExpr_zero (x : ℝ) : tailExpr 0 x = 1 := by simp [tailExpr]

theorem tailExpr_succ (d : ℕ) (x : ℝ) :
    tailExpr (d+1) x = tailExpr d x - Real.exp (-x) * x^d / (d.factorial : ℝ) := by
  simp [tailExpr, sum_range_succ]
  ring

@[simp] theorem tailExpr_at_zero (d : ℕ) : tailExpr (d+1) 0 = 0 := by
  induction d with
  | zero => simp [tailExpr_succ]
  | succ d ih => rw [tailExpr_succ, ih]; simp

/-- The derivative of the finite Poisson tail is its boundary mass. -/
theorem hasDerivAt_tailExpr (d : ℕ) (x : ℝ) :
    HasDerivAt (tailExpr (d+1)) (Real.exp (-x) * x^d / (d.factorial : ℝ)) x := by
  induction d with
  | zero =>
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h.const_sub 1 using 1
    · ext y; simp [tailExpr]
    · simp
  | succ d ih =>
    have he := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hp := hasDerivAt_pow (d+1) x
    have h := ih.sub ((he.mul hp).div_const ((d+1).factorial : ℝ))
    convert h using 1
    · ext y; exact tailExpr_succ (d+1) y
    · simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel, mul_neg_one, Function.comp_apply]
      have hf : (d.factorial : ℝ) ≠ 0 := by positivity
      have hd : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

theorem continuous_tailExpr (d : ℕ) : Continuous (tailExpr d) := by
  cases d with
  | zero =>
    convert (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))) using 1
    ext y; simp
  | succ d => exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tailExpr d x).continuousAt

theorem tailExpr_monotone (d : ℕ) : MonotoneOn (tailExpr d) (Set.Ici 0) := by
  cases d with
  | zero => intro x hx y hy hxy; simp
  | succ d =>
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_tailExpr _).continuousOn
    · intro x hx; exact (hasDerivAt_tailExpr d x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hasDerivAt_tailExpr d x).deriv]
      have hx0 : 0 ≤ x := by simpa using (interior_subset hx : x ∈ Set.Ici (0 : ℝ))
      positivity

theorem poissonTail_mono_mean (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    poissonTail x d ≤ poissonTail y d := by
  rw [poissonTail_eq x hx, poissonTail_eq y (hx.trans hxy)]
  exact tailExpr_monotone d hx (hx.trans hxy) hxy

theorem poissonTail_pos {x : ℝ} (hx : 0 < x) (d : ℕ) : 0 < poissonTail x d := by
  have h := poissonMeasure_real_singleton_pos d (r := x.toNNReal) (by
    exact Real.toNNReal_pos.mpr hx)
  exact h.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (le_refl d)))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Quantities -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Release time `u_d(b)` from `mon:sec:price`. Existence, positivity,
and the root characterization are separate proof obligations. -/
noncomputable def release (b d : ℕ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ 1 ≤ Real.exp u * poissonTail ((b : ℝ) * u) d}

/-- Thinned-benchmark coefficient `pi_k(s,p)` in `mon:sec:price`. -/
noncomputable def pi (k s : ℕ) (p : ℝ) : ℝ :=
  1 - p - (∑ j ∈ range s,
    ((s - j : ℕ) : ℝ) * (Nat.choose k j : ℝ) * p ^ j * (1-p) ^ (k-j)) / k

/-- Number of the `ell` exceptional clocks in `(left,t]`. -/
noncomputable def windowCount {ell : ℕ} (clocks : Fin ell → ℝ)
    (left t : ℝ) : ℕ := by
  classical
  exact (univ.filter (fun i => left < clocks i ∧ clocks i ≤ t)).card

/-- The union of all `c+1` bursts, not a union bound. A release bound at least T
already gives the full window, so finite bounds encode infinite windows too. -/
def Burst (a : Parameters) (t : ℝ) (u : ℕ → ℝ)
    {ell : ℕ} (clocks : Fin ell → ℝ) : Prop :=
  (∃ d ∈ Icc 1 a.c,
    a.m + d - 1 ≤ windowCount clocks (max 0 (a.T - u d)) t) ∨
    a.k ≤ windowCount clocks 0 t

/-- Independent uniform clocks mixed against the exact geometric law
`Pr(Y'=ell)=p(1-p)^ell`. -/
noncomputable def burstProbability (a : Parameters) (t : ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑' ell : ℕ, a.p * (1-a.p)^ell *
    (uniformClocks ell).real {clocks | Burst a t u clocks}

noncomputable def burstLoss (a : Parameters) (u : ℕ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a.T, Real.exp (t-a.T) * burstProbability a t u

noncomputable def coefficient (a : Parameters) (u : ℕ → ℝ) : ℝ :=
  a.alpha * (pi a.k a.s a.p * (1 - Real.exp (-a.T)) - burstLoss a u)

/-- The exact sample maximum of singleton gains over f(empty), with value zero
for an empty sample. The sample uses the paper's strict timestamp cutoff. -/
noncomputable def sampleMaximum {n : ℕ} (a : Parameters) (f : Objective n)
    (times : Fin n → ℝ) : ℝ := by
  classical
  exact (insert 0 ((univ.filter (fun i => times i < a.p)).image
    (fun i => f {i} - f ∅))).max' (by simp)

noncomputable def meanSampleMaximum (n : ℕ) (a : Parameters) (f : Objective n) : ℝ :=
  ∫ times, sampleMaximum a f times ∂uniformClocks n

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Rows -/
section
namespace SubmodularSecretary.InsuredPrice

structure Row where
  K : ℕ
  g : ℚ
  p : ℚ
  T : ℚ
  m : ℕ
  s : ℕ
  grid : ℕ
  deriving DecidableEq, Repr

/-- The threshold-22 row alone certifies the required bound on every k ≥ 22. -/
def rows : List Row := [
  ⟨22, (1853 / 5000 : ℚ), (273 / 2000 : ℚ), (3487 / 5000 : ℚ), 2, 3, 300⟩]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Randomization -/
section
namespace SubmodularSecretary.InsuredPrice
open MeasureTheory Finset

/-- The single Bernoulli branch coin. Its parameter is a deterministic function
of the public row, independent of the input objective and arrival clocks. -/
noncomputable def coinLaw (a : Parameters) : Measure Bool :=
  ENNReal.ofReal a.alpha • Measure.dirac true +
    ENNReal.ofReal (1-a.alpha) • Measure.dirac false

/-- One-coin variant: singleton ties are settled by the fixed public label order.
This differs from the paper's independent random tie marks; the insurance
argument must be established for this variant too. There are no private marks. -/
noncomputable def coinPolicy (n : ℕ) (a : Parameters) : SingleQueryPolicy Bool n where
  State := Memory n
  initial coin f0 := (insuredPolicy n a).initial (coin, fun _ => 0) f0
  plan := (insuredPolicy n a).plan

noncomputable def coinOutput (n : ℕ) (a : Parameters) (f : Objective n)
    (coin : Bool) (times : Fin n → ℝ) : Finset (Fin n) :=
  timedOutput (coinPolicy n a).toTimed a.k f coin times

noncomputable def coinExpectation (n : ℕ) (a : Parameters) (f : Objective n) : ℝ :=
  ∫ z, f (coinOutput n a f z.2 z.1) ∂(uniformClocks n).prod (coinLaw a)

noncomputable def branchExpectation (n : ℕ) (a : Parameters) (f : Objective n)
    (coin : Bool) : ℝ := ∫ times, f (coinOutput n a f coin times) ∂uniformClocks n

def CoinAdmissible (n : ℕ) (a : Parameters) : Prop :=
  ∀ f : Objective n, Integrable (fun z => f (coinOutput n a f z.2 z.1))
    ((uniformClocks n).prod (coinLaw a))

theorem alpha_bounds (a : Parameters) (hp : a.p < 1) (hC : 0 ≤ a.Cbar) :
    0 < a.alpha ∧ a.alpha ≤ 1 := by
  have hd : 0 < 1 - a.p + a.Cbar := by linarith
  constructor
  · exact div_pos (sub_pos.mpr hp) hd
  · exact (div_le_one hd).mpr (by linarith)

theorem coinLaw_probability (a : Parameters) (hp : a.p < 1) (hC : 0 ≤ a.Cbar) :
    IsProbabilityMeasure (coinLaw a) := by
  have ha := alpha_bounds a hp hC
  constructor
  simp only [coinLaw, Measure.add_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ha.1.le (sub_nonneg.mpr ha.2)]
  simp

theorem clocks_probability (n : ℕ) : IsProbabilityMeasure (uniformClocks n) := by
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold uniformClocks
  infer_instance

theorem seedLaw_probability (n : ℕ) (a : Parameters) (hp : a.p < 1)
    (hC : 0 ≤ a.Cbar) : IsProbabilityMeasure (seedLaw n a) := by
  letI := coinLaw_probability a hp hC
  letI := clocks_probability n
  change IsProbabilityMeasure ((coinLaw a).prod (uniformClocks n))
  infer_instance

theorem coin_queries (n : ℕ) (a : Parameters) (f : Objective n)
    (coin : Bool) (times : Fin n → ℝ) :
    (timedRun (coinPolicy n a).toTimed a.k f coin times univ).memory.2 ≤ n + 1 :=
  query_run_bound _ _ _ _ _

theorem coin_cap (n : ℕ) (a : Parameters) (f : Objective n)
    (coin : Bool) (times : Fin n → ℝ) :
    (coinOutput n a f coin times).card ≤ a.k := timedOutput_cap _ _ _ _ _

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Statements -/
section
/-! Target propositions. None of these definitions asserts a proof. -/
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- `mon:sec:price`: "The price policy uses at most n+1 queries."
This covers both branches and counts the initialization query as well. -/
def QueryGuarantee : Prop :=
  ∀ (n : ℕ) (a : Parameters) (f : Objective n) (seed : Seed n) (times : Fin n → ℝ),
    (timedRun (insuredPolicy n a).toTimed a.k f seed times univ).memory.2 ≤ n + 1

/-- `mon:sec:price`: "fewer than k elements have been accepted";
the runner enforces this cap for every input, including invalid parameters. -/
def Feasibility : Prop :=
  ∀ (n : ℕ) (a : Parameters) (f : Objective n) (seed : Seed n) (times : Fin n → ℝ),
    (output n a f seed times).card ≤ a.k

/-- `mon:sec:price`: the release function is "continuous and strictly increasing
from 0 to infinity" and its root is monotone in d and antitone in b. The
characterization here states its unique crossing on the nonnegative half-line. -/
def ReleaseRoots : Prop :=
  (∀ b d : ℕ, 1 ≤ b → 1 ≤ d →
    0 < release b d ∧ Real.exp (release b d) *
      poissonTail ((b : ℝ) * release b d) d = 1 ∧
    ∀ u : ℝ, 0 ≤ u →
      (Real.exp u * poissonTail ((b : ℝ) * u) d < 1 ↔ u < release b d)) ∧
  (∀ b : ℕ, 1 ≤ b → Monotone (fun d : ℕ => release b (d+1))) ∧
  (∀ d : ℕ, 1 ≤ d → Antitone (fun b : ℕ => release (b+1) d))

/-- `mon:eq:release`: a normal accepted element must satisfy "t > T-u_d(b)".
The marginal is explicitly the actual submodular marginal, and `j` is the
current accepted cardinality. -/
def NormalRelease : Prop :=
  ∀ (n : ℕ) (a : Parameters) (f : Objective n), a.Valid →
    Submodular f → MonotoneObjective f →
    ∀ (A : Finset (Fin n)) (i : Fin n) (M t : ℝ),
    i ∉ A → 0 ≤ M → 0 ≤ t → t ≤ a.T →
    f {i} - f ∅ ≤ M → price a M t A.card < f (insert i A) - f A →
    0 < M ∧ ∃ d ∈ Icc 1 a.c, A.card = a.c - d ∧ a.T - release a.b d < t

/-- `mon:thm:insured`: "E f(A) ≥ f0 + alpha (a-Lambda*) (OPT-f0)".
Includes integrability rather than relying on the default value of an undefined
integral. Enlarged windows use `min T u_d`, which also represents infinite
release bounds by the equivalent bound T. -/
def InsuredGuarantee : Prop :=
  ∀ (a : Parameters), a.Valid → potential a 0 0 ≤ a.Cbar →
    ∀ n : ℕ, a.k ≤ n → Admissible n a ∧
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
    ∀ u : ℕ → ℝ, (∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) →
      f ∅ + coefficient a u * (optimum a.k f - f ∅) ≤ expectation n a f

def Row.parameters (r : Row) (k : ℕ) (Cbar : ℚ) : Parameters :=
  ⟨k, r.p, r.T, r.m, r.s, Cbar⟩

/-- `mon:cor:rows`: "for every k ≥ K ... has ratio greater than g".
The strict quotient version requires positive OPT; the zero objective is a
counterexample without that qualification (ISSUES_INSUREDPRICE.md). -/
def CertifiedRows : Prop :=
  ∀ r ∈ rows, ∃ Cbar : ℚ, 0 ≤ Cbar ∧
    ∀ k : ℕ, r.K ≤ k → ∀ n : ℕ, k ≤ n →
      Admissible n (r.parameters k Cbar) ∧
      ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
        (r.g : ℝ) * optimum k f ≤ expectation n (r.parameters k Cbar) f ∧
        (0 < optimum k f → (r.g : ℝ) <
          expectation n (r.parameters k Cbar) f / optimum k f)

/-- The final target: the row "with the largest K ≤ k" covers every
22 ≤ k < 10^6, and "every row has g ≥ 0.3706". The value formulation is
uniform over all nonnegative objectives, including the zero objective.
This target uses the explicit one-coin variant with fixed label tie-breaking;
the rational insurance constants are chosen once per row before all budgets, n, and f;
this implementation difference from the paper is recorded in ISSUES. -/
def LargestRowGuarantee : Prop :=
  (∀ r ∈ rows, (3706 / 10000 : ℚ) ≤ r.g) ∧
  ∃ insurance : Row → ℚ, (∀ r ∈ rows, 0 ≤ insurance r) ∧
    ∀ k : ℕ, 22 ≤ k → k < 10^6 → ∃ r ∈ rows,
      r.K ≤ k ∧ (∀ r' ∈ rows, r'.K ≤ k → r'.K ≤ r.K) ∧
      ∀ n : ℕ, k ≤ n →
        CoinAdmissible n (r.parameters k (insurance r)) ∧
        ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
          (r.g : ℝ) * optimum k f ≤ coinExpectation n (r.parameters k (insurance r)) f

/-- `mon:sec:price`, the requested one-coin implementation: at most n+1
queries. The only seed is a Bool, and all tie-breaking is deterministic. -/
def OneCoinQueryGuarantee : Prop :=
  ∀ (n : ℕ) (a : Parameters) (f : Objective n) (coin : Bool) (times : Fin n → ℝ),
    (timedRun (coinPolicy n a).toTimed a.k f coin times univ).memory.2 ≤ n + 1

/-- Fixed-priority variant of `mon:thm:insured`, needed to obtain the literal
one-coin resource claim. This is a separate, explicitly stated obligation. -/
def CoinInsuredGuarantee : Prop :=
  ∀ (a : Parameters), a.Valid → potential a 0 0 ≤ a.Cbar →
    ∀ n : ℕ, a.k ≤ n → CoinAdmissible n a ∧
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
    ∀ u : ℕ → ℝ, (∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) →
      f ∅ + coefficient a u * (optimum a.k f - f ∅) ≤ coinExpectation n a f

/-- Outstanding component `mon:eq:affine`: the actual price-branch expectation
with the true sampled singleton maximum. This is a proposition, not an axiom. -/
def PriceAffineBound : Prop :=
  ∀ a : Parameters, a.Valid → ∀ n : ℕ, a.k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
    ∀ u : ℕ → ℝ, (∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) →
      f ∅ + (pi a.k a.s a.p * (1-Real.exp (-a.T)) - burstLoss a u) *
        (optimum a.k f - f ∅) - potential a 0 0 * meanSampleMaximum n a f ≤
          branchExpectation n a f true

/-- Outstanding insurance step in `mon:thm:insured`, for the fixed-priority
Record variant. The sample statistic is the same one as in PriceAffineBound. -/
def RecordInsurance : Prop :=
  ∀ a : Parameters, a.Valid → ∀ n : ℕ, a.k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
      f ∅ + (1-a.p) * meanSampleMaximum n a f ≤ branchExpectation n a f false

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Release -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def releaseFunction (b d : ℕ) (u : ℝ) : ℝ :=
  Real.exp u * poissonTail ((b : ℝ) * u) d

theorem releaseFunction_continuous (b d : ℕ) :
    ContinuousOn (releaseFunction b d) (Set.Ici 0) := by
  have h : Continuous (fun u : ℝ => Real.exp u * tailExpr d ((b : ℝ) * u)) :=
    Real.continuous_exp.mul ((continuous_tailExpr d).comp (continuous_const.mul continuous_id))
  apply h.continuousOn.congr
  intro u hu
  simp only [releaseFunction]
  rw [poissonTail_eq _ (mul_nonneg (Nat.cast_nonneg _) hu)]

theorem releaseFunction_strictMono (b d : ℕ) (hb : 1 ≤ b) :
    StrictMonoOn (releaseFunction b d) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hm := poissonTail_mono_mean d (mul_nonneg hb0.le hx)
    (mul_le_mul_of_nonneg_left hxy.le hb0.le)
  have hp := poissonTail_pos (mul_pos hb0 (lt_of_le_of_lt hx hxy)) d
  exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos x).le).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr hxy) hp)

theorem releaseFunction_zero (b d : ℕ) (hd : 1 ≤ d) :
    releaseFunction b d 0 = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [releaseFunction, poissonTail_eq _ (le_refl 0)]

theorem releaseFunction_crosses (b d : ℕ) (hb : 1 ≤ b) :
    ∃ U : ℝ, 0 ≤ U ∧ 1 ≤ releaseFunction b d U := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  let q := poissonTail (b : ℝ) d
  have hq : 0 < q := poissonTail_pos hb0 d
  let U := 1 / q + 1
  have hU : 1 ≤ U := by
    have : 0 ≤ 1 / q := by positivity
    dsimp [U]; linarith
  have hm : q ≤ poissonTail ((b : ℝ) * U) d :=
    poissonTail_mono_mean d hb0.le (by nlinarith)
  have he : U + 1 ≤ Real.exp U := Real.add_one_le_exp U
  have hcancel : (1 / q) * q = 1 := div_mul_cancel₀ 1 (ne_of_gt hq)
  refine ⟨U, le_trans zero_le_one hU, ?_⟩
  unfold releaseFunction
  calc
    1 ≤ (U + 1) * q := by dsimp [U]; nlinarith
    _ ≤ Real.exp U * q := mul_le_mul_of_nonneg_right he hq.le
    _ ≤ Real.exp U * poissonTail ((b : ℝ) * U) d :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos U).le

theorem release_spec (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    0 < release b d ∧ releaseFunction b d (release b d) = 1 ∧
      ∀ u : ℝ, 0 ≤ u →
        (releaseFunction b d u < 1 ↔ u < release b d) := by
  obtain ⟨U, hU, hcross⟩ := releaseFunction_crosses b d hb
  have hcont : ContinuousOn (releaseFunction b d) (Set.Icc 0 U) :=
    (releaseFunction_continuous b d).mono Set.Icc_subset_Ici_self
  have hivt := intermediate_value_Icc hU hcont
  obtain ⟨r, hr, heq⟩ := hivt ⟨by rw [releaseFunction_zero b d hd]; norm_num, hcross⟩
  have hrpos : 0 < r := by
    by_contra hn
    have hz : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [hz, releaseFunction_zero b d hd] at heq
    norm_num at heq
  have hmono := releaseFunction_strictMono b d hb
  have hset : {u : ℝ | 0 ≤ u ∧ 1 ≤ releaseFunction b d u} = Set.Ici r := by
    ext u
    constructor
    · rintro ⟨hu, hfu⟩
      by_contra hru
      have hlt := hmono hu hr.1 (lt_of_not_ge hru)
      linarith
    · intro hru
      have hu : 0 ≤ u := hr.1.trans hru
      exact ⟨hu, heq ▸ hmono.monotoneOn hr.1 hu hru⟩
  have hrelease : release b d = r := by
    change sInf {u : ℝ | 0 ≤ u ∧ 1 ≤ releaseFunction b d u} = r
    rw [hset, csInf_Ici]
  rw [hrelease]
  refine ⟨hrpos, heq, fun u hu => ?_⟩
  constructor
  · intro h
    by_contra hn
    have hle := hmono.monotoneOn hr.1 hu (le_of_not_gt hn)
    linarith
  · intro h
    simpa [heq] using hmono hu hr.1 h

theorem release_le_iff (b d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (u : ℝ) (hu : 0 ≤ u) :
    release b d ≤ u ↔ 1 ≤ releaseFunction b d u := by
  have h := (release_spec b d hb hd).2.2 u hu
  exact not_lt.symm.trans (h.not.symm.trans not_lt)

theorem release_mono_d (b : ℕ) (hb : 1 ≤ b) {d e : ℕ} (hd : 1 ≤ d)
    (hde : d ≤ e) : release b d ≤ release b e := by
  have he := release_spec b e hb (hd.trans hde)
  apply (release_le_iff b d hb hd _ he.1.le).mpr
  rw [← he.2.1]
  exact mul_le_mul_of_nonneg_left (poissonTail_antitone _ hde)
    (Real.exp_pos _).le

theorem release_antitone_b {b c : ℕ} (hb : 1 ≤ b) (hbc : b ≤ c)
    (d : ℕ) (hd : 1 ≤ d) : release c d ≤ release b d := by
  have he := release_spec b d hb hd
  apply (release_le_iff c d (hb.trans hbc) hd _ he.1.le).mpr
  rw [← he.2.1]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply poissonTail_mono_mean d (mul_nonneg (Nat.cast_nonneg _) he.1.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbc) he.1.le

theorem releaseRoots : ReleaseRoots := by
  refine ⟨?_, ?_, ?_⟩
  · intro b d hb hd; exact release_spec b d hb hd
  · intro b hb d e hde; exact release_mono_d b hb (by omega) (by omega)
  · intro d hd b c hbc; exact release_antitone_b (by omega) (by omega) d hd

/-- The normal-element release condition, with no stochastic premises. -/
theorem normalRelease : NormalRelease := by
  intro n a f ha hf hm A i M t hi hM ht htT hnormal haccept
  have hw : f (insert i A) - f A ≤ f {i} - f ∅ := by
    simpa using diminishing_returns hf (empty_subset A) hi
  have hprice := price_nonneg a M t A.card hM
  have hMpos : 0 < M := by linarith
  have hcount : A.card < a.c := by
    by_contra h
    have hd := delta_eq_one a t A.card (by omega)
    have he : 1 ≤ Real.exp (a.T - t) := Real.one_le_exp (by linarith)
    have hp : M ≤ price a M t A.card := by
      simp only [price, hd, mul_one]
      nlinarith
    linarith
  let d := a.c - A.card
  have hd : d ∈ Icc 1 a.c := by simp only [mem_Icc]; dsimp [d]; omega
  have hfun : releaseFunction a.b d (a.T - t) < 1 := by
    have hlt : price a M t A.card < M := lt_of_lt_of_le haccept (hw.trans hnormal)
    change M * Real.exp (a.T - t) *
      poissonTail ((a.b : ℝ) * (a.T - t)) (a.c - A.card) < M at hlt
    change Real.exp (a.T - t) *
      poissonTail ((a.b : ℝ) * (a.T - t)) (a.c - A.card) < 1
    nlinarith
  have hb : 1 ≤ a.b := by dsimp [Parameters.b]; have := ha.2.2.2.2.2.2.2; omega
  have hr := (release_spec a.b d hb (mem_Icc.mp hd).1).2.2 (a.T - t) (by linarith)
  refine ⟨hMpos, d, hd, ?_, ?_⟩
  · dsimp [d]; omega
  · have := hr.mp hfun; linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Bursts -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

theorem windowCount_mono {ell : ℕ} (clocks : Fin ell → ℝ)
    {left right t v : ℝ} (hl : left ≤ right) (ht : t ≤ v) :
    windowCount clocks right t ≤ windowCount clocks left v := by
  classical
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_le_of_lt hl hi.1, hi.2.trans ht⟩

theorem burst_mono_release (a : Parameters) (t : ℝ) (u v : ℕ → ℝ)
    (huv : ∀ d ∈ Icc 1 a.c, u d ≤ v d) {ell : ℕ} (clocks : Fin ell → ℝ) :
    Burst a t u clocks → Burst a t v clocks := by
  rintro (⟨d, hd, hcount⟩ | hcount)
  · exact Or.inl ⟨d, hd, hcount.trans (windowCount_mono clocks
      (max_le_max le_rfl (sub_le_sub_left (huv d hd) _)) le_rfl)⟩
  · exact Or.inr hcount

theorem burst_mono_time (a : Parameters) (u : ℕ → ℝ)
    {t v : ℝ} (htv : t ≤ v) {ell : ℕ} (clocks : Fin ell → ℝ) :
    Burst a t u clocks → Burst a v u clocks := by
  rintro (⟨d, hd, hcount⟩ | hcount)
  · exact Or.inl ⟨d, hd, hcount.trans (windowCount_mono clocks le_rfl htv)⟩
  · exact Or.inr (hcount.trans (windowCount_mono clocks le_rfl htv))

/-- Counting injection: distinct accepted timestamps in a window give at least
as many exceptional arrivals in that window. -/
theorem windowCount_of_injection {k ell : ℕ} (clocks : Fin ell → ℝ)
    (times : Fin k → ℝ) (htimes : Function.Injective times)
    (J : Finset (Fin k)) (left t : ℝ)
    (hw : ∀ j ∈ J, left < times j ∧ times j ≤ t)
    (he : ∀ j ∈ J, ∃ i : Fin ell, clocks i = times j) :
    J.card ≤ windowCount clocks left t := by
  classical
  choose pick hpick using fun j : {j // j ∈ J} => he j.val j.property
  let emb : {j // j ∈ J} ↪ Fin ell := ⟨pick, by
    intro i j hij
    apply Subtype.ext
    apply htimes
    rw [← hpick i, ← hpick j, hij]⟩
  have hs : J.attach.map emb ⊆ univ.filter (fun i => left < clocks i ∧ clocks i ≤ t) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    simp only [mem_filter, mem_univ, true_and]
    change left < clocks (pick j) ∧ clocks (pick j) ≤ t
    rw [hpick j]
    exact hw j.val j.property
  simpa [windowCount] using card_le_card hs

/-- Deterministic cap-to-burst reduction from the paper's "last normal"
argument. `E` records which accepted indices were exceptional. Every exceptional
acceptance must match an actual exceptional arrival clock. -/
theorem cap_trace_burst (a : Parameters) (ha : a.Valid) (t : ℝ) (u : ℕ → ℝ)
    (times : Fin a.k → ℝ) (htimes : StrictMono times)
    (hpositive : ∀ j, 0 < times j) (hbefore : ∀ j, times j ≤ t)
    (E : Finset (Fin a.k))
    (hrelease : ∀ j, j ∉ E → ∃ d ∈ Icc 1 a.c,
      j.val = a.c - d ∧ a.T - u d < times j)
    {ell : ℕ} (clocks : Fin ell → ℝ)
    (hexceptional : ∀ j ∈ E, ∃ i : Fin ell, clocks i = times j) :
    Burst a t u clocks := by
  classical
  let N := univ \ E
  by_cases hN : N.Nonempty
  · let j := N.max' hN
    have hjN : j ∈ N := max'_mem _ _
    have hjE : j ∉ E := (mem_sdiff.mp hjN).2
    obtain ⟨d, hd, hj, hr⟩ := hrelease j hjE
    have hafter : ∀ l ∈ Ioi j, l ∈ E := by
      intro l hl
      by_contra hlE
      have hlN : l ∈ N := mem_sdiff.mpr ⟨mem_univ _, hlE⟩
      have hle : l ≤ j := le_max' N l hlN
      exact (not_le_of_gt (mem_Ioi.mp hl)) hle
    have hc := windowCount_of_injection clocks times htimes.injective (Ioi j)
      (max 0 (a.T - u d)) t (by
        intro l hl
        have hlt : times j < times l := htimes (mem_Ioi.mp hl)
        exact ⟨max_lt (hpositive l) (hr.trans hlt), hbefore l⟩)
      (fun l hl => hexceptional l (hafter l hl))
    apply Or.inl
    refine ⟨d, hd, ?_⟩
    have hk := ha.2.2.2.2.2.2.1
    have hd' := mem_Icc.mp hd
    have hcard : (Ioi j).card = a.m + d - 1 := by
      rw [Fin.card_Ioi]
      dsimp [Parameters.c] at hj hd'
      omega
    rwa [hcard] at hc
  · apply Or.inr
    have hE : ∀ j : Fin a.k, j ∈ E := by
      intro j
      by_contra hj
      exact hN ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
    have hc := windowCount_of_injection clocks times htimes.injective univ 0 t
      (fun j _ => ⟨hpositive j, hbefore j⟩) (fun j _ => hexceptional j (hE j))
    simpa using hc

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BurstProbability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem geometric_weights (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    HasSum (fun ell : ℕ => p * (1-p)^ell) 1 := by
  have h := (hasSum_geometric_of_lt_one (by linarith : 0 ≤ 1-p)
    (by linarith : 1-p < 1)).mul_left p
  simpa [sub_sub_cancel, mul_inv_cancel₀ (ne_of_gt hp)] using h

theorem burstProbability_summable (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (t : ℝ) (u : ℕ → ℝ) :
    Summable (fun ell : ℕ => a.p * (1-a.p)^ell *
      (uniformClocks ell).real {clocks | Burst a t u clocks}) := by
  apply Summable.of_nonneg_of_le _ _ (geometric_weights a.p hp hp1).summable
  · intro ell
    exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (by linarith) _)) measureReal_nonneg
  · intro ell
    letI := clocks_probability ell
    exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (by linarith) _))
      measureReal_le_one

theorem burstProbability_nonneg (a : Parameters) (hp : 0 ≤ a.p) (hp1 : a.p ≤ 1)
    (t : ℝ) (u : ℕ → ℝ) : 0 ≤ burstProbability a t u := by
  apply tsum_nonneg
  intro ell
  exact mul_nonneg (mul_nonneg hp (pow_nonneg (by linarith) _)) measureReal_nonneg

theorem burstProbability_le_one (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (t : ℝ) (u : ℕ → ℝ) : burstProbability a t u ≤ 1 := by
  rw [← (geometric_weights a.p hp hp1).tsum_eq]
  apply (burstProbability_summable a hp hp1 t u).tsum_le_tsum _
    (geometric_weights a.p hp hp1).summable
  intro ell
  letI := clocks_probability ell
  exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (by linarith) _))
    measureReal_le_one

theorem burstProbability_mono_release (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (t : ℝ) (u v : ℕ → ℝ) (huv : ∀ d ∈ Icc 1 a.c, u d ≤ v d) :
    burstProbability a t u ≤ burstProbability a t v := by
  apply (burstProbability_summable a hp hp1 t u).tsum_le_tsum _
    (burstProbability_summable a hp hp1 t v)
  intro ell
  letI := clocks_probability ell
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le (pow_nonneg (by linarith) _))
  exact measureReal_mono (fun clocks h => burst_mono_release a t u v huv clocks h)

theorem burstProbability_monotone (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (u : ℕ → ℝ) : Monotone (fun t => burstProbability a t u) := by
  intro t v htv
  apply (burstProbability_summable a hp hp1 t u).tsum_le_tsum _
    (burstProbability_summable a hp hp1 v u)
  intro ell
  letI := clocks_probability ell
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp.le (pow_nonneg (by linarith) _))
  exact measureReal_mono (fun clocks h => burst_mono_time a u htv clocks h)

/-- The nondecreasing integrand justifies upper right-endpoint Riemann sums. -/
theorem burst_integrand_monotone (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (u : ℕ → ℝ) : Monotone (fun t => Real.exp (t-a.T) * burstProbability a t u) := by
  intro t v htv
  exact mul_le_mul (Real.exp_le_exp.mpr (sub_le_sub_right htv _))
    (burstProbability_monotone a hp hp1 u htv)
    (burstProbability_nonneg a hp.le hp1.le t u) (Real.exp_pos _).le

theorem burstLoss_integrable (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (u : ℕ → ℝ) :
    IntervalIntegrable (fun t => Real.exp (t-a.T) * burstProbability a t u) volume 0 a.T :=
  (burst_integrand_monotone a hp hp1 u).intervalIntegrable

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.HistogramLaw -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

instance optionFinMeasurableSpace (r : ℕ) : MeasurableSpace (Option (Fin r)) := ⊤
instance optionFinMeasurableSingleton (r : ℕ) : MeasurableSingletonClass (Option (Fin r)) :=
  ⟨fun _ => trivial⟩

/-- Counts in finitely many disjoint categories. `none` is the outside category. -/
noncomputable def histogram {r ell : ℕ} (cat : ℝ → Option (Fin r)) (times : Fin ell → ℝ) : Fin r → ℕ :=
  fun j => ∑ i : Fin ell, if cat (times i) = some j then 1 else 0

def incrementCount {r : ℕ} (j : Fin r) (n : Fin r → ℕ) : Fin r → ℕ :=
  Function.update n j (n j+1)

def decrementCount {r : ℕ} (j : Fin r) (n : Fin r → ℕ) : Fin r → ℕ :=
  Function.update n j (n j-1)

theorem incrementCount_eq_iff {r : ℕ} (j : Fin r) (m n : Fin r → ℕ) :
    incrementCount j m = n ↔ 0 < n j ∧ m = decrementCount j n := by
  constructor
  · intro h
    have hj := congrFun h j
    simp only [incrementCount,Function.update_self] at hj
    refine ⟨by omega,?_⟩
    funext i
    by_cases hi : i = j
    · subst i
      simp only [decrementCount,Function.update_self]
      omega
    · have hh := congrFun h i
      simpa only [incrementCount,decrementCount,Function.update_of_ne hi] using hh
  · rintro ⟨hj,rfl⟩
    funext i
    by_cases hi : i = j
    · subst i
      simp only [incrementCount,decrementCount,Function.update_self]
      omega
    · simp only [incrementCount,decrementCount,Function.update_of_ne hi]

theorem histogram_cons_none {r ell : ℕ} (cat : ℝ → Option (Fin r)) (t : ℝ)
    (times : Fin ell → ℝ) (hc : cat t = none) :
    histogram cat (Fin.cons t times) = histogram cat times := by
  funext j
  simp only [histogram,Fin.sum_univ_succ]
  simp [hc]

theorem histogram_cons_some {r ell : ℕ} (cat : ℝ → Option (Fin r)) (t : ℝ)
    (times : Fin ell → ℝ) (j : Fin r) (hc : cat t = some j) :
    histogram cat (Fin.cons t times) = incrementCount j (histogram cat times) := by
  funext i
  by_cases hi : i = j
  · subst i
    simp only [histogram,Fin.sum_univ_succ]
    simp [hc,incrementCount,add_comm,histogram]
  · simp only [histogram,Fin.sum_univ_succ]
    simp [hc,incrementCount,hi,Ne.symm hi,histogram]

theorem measurable_histogram {r ell : ℕ} (cat : ℝ → Option (Fin r)) (hc : Measurable cat) :
    Measurable (histogram (ell := ell) cat) := by
  apply measurable_pi_lambda
  intro j
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite ((hc.comp (measurable_pi_apply i)) (measurableSet_singleton (some j)))
    measurable_const measurable_const

noncomputable def histogramIndicator {r ell : ℕ} (cat : ℝ → Option (Fin r)) (n : Fin r → ℕ)
    (times : Fin ell → ℝ) : ℝ := if histogram cat times = n then 1 else 0

theorem histogramIndicator_integrable {r ell : ℕ} (cat : ℝ → Option (Fin r))
    (hc : Measurable cat) (n : Fin r → ℕ) :
    Integrable (histogramIndicator (ell := ell) cat n) (uniformClocks ell) := by
  apply Integrable.of_bound (Measurable.ite
    ((measurable_histogram cat hc) (measurableSet_singleton n))
    measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with times
  split_ifs <;> norm_num

noncomputable def histogramProbability {r : ℕ} (cat : ℝ → Option (Fin r))
    (ell : ℕ) (n : Fin r → ℕ) : ℝ :=
  ∫ times, histogramIndicator cat n times ∂uniformClocks ell

theorem histogramProbability_bounds {r : ℕ} (cat : ℝ → Option (Fin r))
    (hc : Measurable cat) (ell : ℕ) (n : Fin r → ℕ) :
    0 ≤ histogramProbability cat ell n ∧ histogramProbability cat ell n ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => by unfold histogramIndicator; split_ifs <;> norm_num),?_⟩
  have h := integral_mono (histogramIndicator_integrable (ell := ell) cat hc n) (integrable_const (1 : ℝ))
    (fun _ => by unfold histogramIndicator; split_ifs <;> norm_num)
  simpa only [histogramProbability,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

noncomputable def categoryIndicator {r : ℕ} (cat : ℝ → Option (Fin r))
    (j : Option (Fin r)) (t : ℝ) : ℝ := if cat t = j then 1 else 0

noncomputable def categoryProbability {r : ℕ} (cat : ℝ → Option (Fin r)) (j : Option (Fin r)) : ℝ :=
  ∫ t, categoryIndicator cat j t ∂unitLaw

theorem categoryIndicator_integrable {r : ℕ} (cat : ℝ → Option (Fin r))
    (hc : Measurable cat) (j : Option (Fin r)) : Integrable (categoryIndicator cat j) unitLaw := by
  apply Integrable.of_bound (Measurable.ite (hc (measurableSet_singleton j))
    measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with t
  split_ifs <;> norm_num

theorem histogramIndicator_cons {r ell : ℕ} (cat : ℝ → Option (Fin r))
    (n : Fin r → ℕ) (t : ℝ) (times : Fin ell → ℝ) :
    histogramIndicator cat n (Fin.cons t times) =
      categoryIndicator cat none t*histogramIndicator cat n times +
      ∑ j : Fin r, categoryIndicator cat (some j) t*
        (if 0 < n j then histogramIndicator cat (decrementCount j n) times else 0) := by
  cases hj : cat t with
  | none => simp [histogramIndicator,histogram_cons_none cat t times hj,categoryIndicator,hj]
  | some j =>
    rw [show (∑ i : Fin r, categoryIndicator cat (some i) t*
      (if 0 < n i then histogramIndicator cat (decrementCount i n) times else 0)) =
      if 0 < n j then histogramIndicator cat (decrementCount j n) times else 0 by
      rw [sum_eq_single j]
      · simp [categoryIndicator,hj]
      · intro i hi hij
        simp [categoryIndicator,hj,Ne.symm hij]
      · simp]
    simp only [histogramIndicator,histogram_cons_some cat t times j hj,
      categoryIndicator,hj,Option.some_ne_none,↓reduceIte,zero_mul,zero_add,incrementCount_eq_iff]
    split_ifs <;> simp_all

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.HistogramRecurrence -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem categoryProbability_bounds {r : ℕ} (cat : ℝ → Option (Fin r)) (hc : Measurable cat)
    (j : Option (Fin r)) : 0 ≤ categoryProbability cat j ∧ categoryProbability cat j ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => by unfold categoryIndicator; split_ifs <;> norm_num),?_⟩
  have h := integral_mono (categoryIndicator_integrable cat hc j) (integrable_const (1 : ℝ))
    (fun _ => by unfold categoryIndicator; split_ifs <;> norm_num)
  simpa only [categoryProbability,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

theorem categoryProbability_sum {r : ℕ} (cat : ℝ → Option (Fin r)) (hc : Measurable cat) :
    ∑ j : Option (Fin r), categoryProbability cat j = 1 := by
  unfold categoryProbability
  rw [← integral_finsetSum univ (fun j _ => categoryIndicator_integrable cat hc j)]
  have he (t : ℝ) : (∑ j : Option (Fin r), categoryIndicator cat j t) = 1 := by
    simp [categoryIndicator]
  simp_rw [he]
  simp

theorem histogramProbability_zero {r : ℕ} (cat : ℝ → Option (Fin r)) (n : Fin r → ℕ) :
    histogramProbability cat 0 n = if n = (fun _ => 0) then 1 else 0 := by
  have hz (times : Fin 0 → ℝ) : histogram cat times = (fun _ => 0) := by
    funext j
    simp [histogram]
  unfold histogramProbability histogramIndicator
  simp_rw [hz]
  simp [eq_comm]

/-- Exact first-clock recursion for finite histogram probabilities. -/
theorem histogramProbability_succ {r : ℕ} (cat : ℝ → Option (Fin r)) (hc : Measurable cat)
    (ell : ℕ) (n : Fin r → ℕ) :
    histogramProbability cat (ell+1) n = categoryProbability cat none*histogramProbability cat ell n +
      ∑ j : Fin r, categoryProbability cat (some j)*
        (if 0 < n j then histogramProbability cat ell (decrementCount j n) else 0) := by
  let R := fun (j : Fin r) (times : Fin ell → ℝ) =>
    if 0 < n j then histogramIndicator cat (decrementCount j n) times else 0
  have hR (j : Fin r) : Integrable (R j) (uniformClocks ell) := by
    dsimp [R]
    split_ifs
    · exact histogramIndicator_integrable cat hc _
    · exact integrable_const _
  have hRi (j : Fin r) : (∫ times, R j times ∂uniformClocks ell) =
      if 0 < n j then histogramProbability cat ell (decrementCount j n) else 0 := by
    dsimp [R]
    split_ifs <;> simp [histogramProbability]
  rw [histogramProbability,uniform_integral_cons ell _ (histogramIndicator_integrable cat hc n)]
  have hinner (t : ℝ) :
      (∫ times, histogramIndicator cat n (Fin.cons t times) ∂uniformClocks ell) =
        categoryIndicator cat none t*histogramProbability cat ell n +
        ∑ j : Fin r, categoryIndicator cat (some j) t*
          (if 0 < n j then histogramProbability cat ell (decrementCount j n) else 0) := by
    simp_rw [histogramIndicator_cons]
    change (∫ times, categoryIndicator cat none t*histogramIndicator cat n times +
      ∑ j : Fin r, categoryIndicator cat (some j) t*R j times ∂uniformClocks ell) = _
    rw [integral_add ((histogramIndicator_integrable cat hc n).const_mul _)
      (integrable_finsetSum _ (fun j _ => (hR j).const_mul _))]
    rw [integral_const_mul,integral_finsetSum univ (fun j _ => (hR j).const_mul _)]
    simp_rw [integral_const_mul,hRi]
    rfl
  simp_rw [hinner]
  have hterm (j : Fin r) : Integrable (fun t => categoryIndicator cat (some j) t*
      (if 0 < n j then histogramProbability cat ell (decrementCount j n) else 0)) unitLaw :=
    (categoryIndicator_integrable cat hc (some j)).mul_const _
  rw [integral_add ((categoryIndicator_integrable cat hc none).mul_const _)
    (integrable_finsetSum _ (fun j _ => hterm j)),integral_mul_const,
    integral_finsetSum univ (fun j _ => hterm j)]
  simp_rw [integral_mul_const]
  rfl

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.GeometricHistogram -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def geometricHistogram {r : ℕ} (p : ℝ) (cat : ℝ → Option (Fin r))
    (n : Fin r → ℕ) : ℝ := ∑' ell, p*(1-p)^ell*histogramProbability cat ell n

theorem geometricHistogram_summable {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (cat : ℝ → Option (Fin r)) (hc : Measurable cat) (n : Fin r → ℕ) :
    Summable (fun ell => p*(1-p)^ell*histogramProbability cat ell n) := by
  apply Summable.of_nonneg_of_le _ _ (geometric_weights p hp hp1).summable
  · intro ell
    exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (by linarith) _))
      (histogramProbability_bounds cat hc ell n).1
  · intro ell
    exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (by linarith) _))
      (histogramProbability_bounds cat hc ell n).2

noncomputable def histogramDenominator {r : ℕ} (p : ℝ) (cat : ℝ → Option (Fin r)) : ℝ :=
  1-(1-p)*categoryProbability cat none

theorem histogramDenominator_pos {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (cat : ℝ → Option (Fin r)) (hc : Measurable cat) : 0 < histogramDenominator p cat := by
  have h := mul_le_of_le_one_right (by linarith : 0 ≤ 1-p) (categoryProbability_bounds cat hc none).2
  unfold histogramDenominator
  linarith

/-- Memorylessness of the geometric number of independent clocks yields an
exact finite recurrence in the requested histogram. This is the probabilistic
basis of the product formula, derived from the actual product-clock laws. -/
theorem geometricHistogram_recurrence {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (cat : ℝ → Option (Fin r)) (hc : Measurable cat) (n : Fin r → ℕ) :
    histogramDenominator p cat*geometricHistogram p cat n =
      p*(if n = (fun _ => 0) then 1 else 0) +
      (1-p)*∑ j : Fin r, categoryProbability cat (some j)*
        (if 0 < n j then geometricHistogram p cat (decrementCount j n) else 0) := by
  let F := fun ell => p*(1-p)^ell*histogramProbability cat ell n
  let S := categoryProbability cat none*geometricHistogram p cat n +
    ∑ j : Fin r, categoryProbability cat (some j)*
      (if 0 < n j then geometricHistogram p cat (decrementCount j n) else 0)
  have hterm (j : Fin r) : HasSum (fun ell => categoryProbability cat (some j)*
      (if 0 < n j then p*(1-p)^ell*histogramProbability cat ell (decrementCount j n) else 0))
      (categoryProbability cat (some j)*
        (if 0 < n j then geometricHistogram p cat (decrementCount j n) else 0)) := by
    split_ifs
    · exact (geometricHistogram_summable p hp hp1 cat hc _).hasSum.mul_left _
    · simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0)
  have hG : HasSum (fun ell => p*(1-p)^ell*histogramProbability cat (ell+1) n) S := by
    have hh := ((geometricHistogram_summable p hp hp1 cat hc n).hasSum.mul_left
      (categoryProbability cat none)).add (hasSum_sum (fun j (_ : j ∈ univ) => hterm j))
    convert hh using 1
    · funext ell
      rw [histogramProbability_succ cat hc ell n,mul_add,mul_sum]
      congr 1
      · ring
      · apply sum_congr rfl
        intro j hj
        split_ifs <;> ring
    · rfl
  have hshift : HasSum (fun ell => F (ell+1)) ((1-p)*S) := by
    convert hG.mul_left (1-p) using 1
    funext ell
    simp only [F,pow_succ]
    ring
  have hwhole := (hasSum_nat_add_iff 1).mp hshift
  have hh := hwhole.unique (geometricHistogram_summable p hp hp1 cat hc n).hasSum
  simp only [sum_range_one,F,pow_zero,mul_one,histogramProbability_zero] at hh
  change (1-p)*S + p*(if n = (fun _ => 0) then 1 else 0) = geometricHistogram p cat n at hh
  dsimp [S] at hh
  dsimp [histogramDenominator]
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.HistogramAlgebra -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

def countTotal {r : ℕ} (n : Fin r → ℕ) : ℕ := ∑ j, n j

theorem countTotal_eq_zero {r : ℕ} (n : Fin r → ℕ) : countTotal n = 0 ↔ n = (fun _ => 0) := by
  simp only [countTotal,sum_eq_zero_iff,mem_univ,forall_const,funext_iff]

theorem countTotal_decrement {r : ℕ} (n : Fin r → ℕ) (j : Fin r) (hj : 0 < n j) :
    countTotal (decrementCount j n)+1 = countTotal n := by
  unfold countTotal decrementCount
  rw [sum_update_of_mem (mem_univ j)]
  rw [sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ j) n]
  omega

noncomputable def factorialWeight {r : ℕ} (n : Fin r → ℕ) (x : Fin r → ℝ) : ℝ :=
  ((countTotal n).factorial : ℝ) * ∏ j, x j^(n j)/(n j).factorial

theorem factorialWeight_zero {r : ℕ} (x : Fin r → ℝ) :
    factorialWeight (fun _ : Fin r => 0) x = 1 := by
  simp [factorialWeight,countTotal]

theorem factorialWeight_decrement {r : ℕ} (n : Fin r → ℕ) (x : Fin r → ℝ)
    (j : Fin r) (hj : 0 < n j) :
    (countTotal n : ℝ)*x j*factorialWeight (decrementCount j n) x =
      (n j : ℝ)*factorialWeight n x := by
  have hN := countTotal_decrement n j hj
  have hn : n j = (n j-1)+1 := by omega
  have hprod : (∏ i : Fin r, x i^(decrementCount j n i)/(decrementCount j n i).factorial) =
      (x j^(n j-1)/(n j-1).factorial)*∏ i ∈ univ \ {j}, x i^(n i)/(n i).factorial := by
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j)]
    simp only [decrementCount,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hij : i ≠ j := by simpa only [mem_singleton] using (mem_sdiff.mp hi).2
    rw [Function.update_of_ne hij]
  unfold factorialWeight
  rw [hprod,prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j) (fun i => x i^(n i)/(n i).factorial)]
  have hfacN : ((countTotal n).factorial : ℝ) =
      (countTotal n : ℝ)*((countTotal (decrementCount j n)).factorial : ℝ) := by
    rw [← hN,Nat.factorial_succ,Nat.cast_mul]
  have hfacj : ((n j).factorial : ℝ) = (n j : ℝ)*((n j-1).factorial : ℝ) := by
    conv_lhs => rw [hn,Nat.factorial_succ,Nat.cast_mul]
    congr 1
    exact_mod_cast hn.symm
  have hpow : x j^(n j) = x j^(n j-1)*x j := by conv_lhs => rw [hn,pow_succ]
  rw [hfacN,hfacj,hpow]
  have hj0 : (n j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  have hf0 : ((n j-1).factorial : ℝ) ≠ 0 := by positivity
  field_simp <;> ring

/-- The multivariate factorial coefficients satisfy the exact predecessor
recursion, including categories of zero probability. -/
theorem factorialWeight_recurrence {r : ℕ} (n : Fin r → ℕ) (x : Fin r → ℝ)
    (hn : 0 < countTotal n) :
    factorialWeight n x = ∑ j : Fin r, x j*(if 0 < n j then factorialWeight (decrementCount j n) x else 0) := by
  have hN : (countTotal n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (mul_left_cancel₀ hN)
  rw [mul_sum]
  have he (j : Fin r) : (countTotal n : ℝ)*
      (x j*(if 0 < n j then factorialWeight (decrementCount j n) x else 0)) =
        (n j : ℝ)*factorialWeight n x := by
    by_cases hj : 0 < n j
    · rw [if_pos hj,← mul_assoc,factorialWeight_decrement n x j hj]
    · have hj0 : n j = 0 := by omega
      simp [hj,hj0]
  simp_rw [he]
  rw [← sum_mul]
  simp [countTotal]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.HistogramFormula -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Negative-multinomial expression for the geometric histogram law. -/
noncomputable def histogramFormula {r : ℕ} (p Ω : ℝ) (x : Fin r → ℝ) (n : Fin r → ℕ) : ℝ :=
  p*factorialWeight n x / Ω^(countTotal n+1)

theorem histogramFormula_recurrence {r : ℕ} (p Ω : ℝ) (hΩ : Ω ≠ 0)
    (x : Fin r → ℝ) (n : Fin r → ℕ) :
    Ω*histogramFormula p Ω x n = p*(if n = (fun _ => 0) then 1 else 0) +
      ∑ j : Fin r, x j*(if 0 < n j then histogramFormula p Ω x (decrementCount j n) else 0) := by
  by_cases hn : n = (fun _ => 0)
  · subst n
    simp only [histogramFormula,factorialWeight_zero,countTotal,sum_const_zero,zero_add,pow_one,mul_one,ite_true,lt_self_iff_false,ite_false,mul_zero,sum_const_zero,add_zero]
    field_simp
  · have hN : 0 < countTotal n := Nat.pos_of_ne_zero (fun hh => hn ((countTotal_eq_zero n).mp hh))
    have hterm (j : Fin r) : x j*(if 0 < n j then histogramFormula p Ω x (decrementCount j n) else 0) =
        (p/Ω^(countTotal n))*(x j*(if 0 < n j then factorialWeight (decrementCount j n) x else 0)) := by
      by_cases hj : 0 < n j
      · rw [if_pos hj,if_pos hj,histogramFormula,countTotal_decrement n j hj]
        ring
      · simp [hj]
    simp_rw [hterm]
    rw [← mul_sum,← factorialWeight_recurrence n x hN,if_neg hn,mul_zero,zero_add]
    unfold histogramFormula
    rw [pow_succ]
    field_simp

/-- Exact law of a finite histogram of independently uniform clocks whose
number has the geometric p law. This discharges the infinite-mixture step in
`mon:lem:prod`, before expressing cumulative interval counts. -/
theorem geometricHistogram_formula {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (cat : ℝ → Option (Fin r)) (hc : Measurable cat) (n : Fin r → ℕ) :
    geometricHistogram p cat n = histogramFormula p (histogramDenominator p cat)
      (fun j => (1-p)*categoryProbability cat (some j)) n := by
  let Ω := histogramDenominator p cat
  let x := fun j => (1-p)*categoryProbability cat (some j)
  have hΩ : Ω ≠ 0 := (histogramDenominator_pos p hp hp1 cat hc).ne'
  have main : ∀ N, ∀ n : Fin r → ℕ, countTotal n = N →
      geometricHistogram p cat n = histogramFormula p Ω x n := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro n hn
      have he (j : Fin r) :
          (if 0 < n j then geometricHistogram p cat (decrementCount j n) else 0) =
          (if 0 < n j then histogramFormula p Ω x (decrementCount j n) else 0) := by
        by_cases hj : 0 < n j
        · simp only [hj,↓reduceIte]
          apply ih (countTotal (decrementCount j n))
          · have ht := countTotal_decrement n j hj
            omega
          · rfl
        · simp [hj]
      apply mul_left_cancel₀ hΩ
      have hh := geometricHistogram_recurrence p hp hp1 cat hc n
      simp_rw [he] at hh
      rw [histogramFormula_recurrence p Ω hΩ x n]
      rw [hh]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      dsimp [x]
      ring
  exact main (countTotal n) n rfl

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.IntervalCategories -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- The disjoint intervals `(w_j,w_{j+1}]`; `none` denotes their complement. -/
noncomputable def intervalCategory {r : ℕ} (w : Fin (r+1) → ℝ) (t : ℝ) : Option (Fin r) :=
  if h : ∃ j : Fin r, w j.castSucc < t ∧ t ≤ w j.succ then some h.choose else none

theorem intervalBin_unique {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (t : ℝ) (i j : Fin r) (hi : w i.castSucc < t ∧ t ≤ w i.succ)
    (hj : w j.castSucc < t ∧ t ≤ w j.succ) : i = j := by
  apply le_antisymm
  · by_contra h
    have he : j.succ ≤ i.castSucc := by simp only [Fin.le_iff_val_le_val,Fin.val_succ,Fin.val_castSucc]; omega
    have := hw he
    linarith [hi.1,hj.2]
  · by_contra h
    have he : i.succ ≤ j.castSucc := by simp only [Fin.le_iff_val_le_val,Fin.val_succ,Fin.val_castSucc]; omega
    have := hw he
    linarith [hj.1,hi.2]

theorem intervalCategory_some {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (t : ℝ) (j : Fin r) : intervalCategory w t = some j ↔ w j.castSucc < t ∧ t ≤ w j.succ := by
  unfold intervalCategory
  split_ifs with h
  · have hs := h.choose_spec
    constructor
    · intro he
      have he' : h.choose = j := Option.some.inj he
      simpa only [he'] using hs
    · intro hj
      exact congrArg some (intervalBin_unique w hw t _ _ hs hj)
  · simp only [reduceCtorEq,false_iff]
    exact fun hj => h ⟨j,hj⟩

theorem intervalCategory_none {r : ℕ} (w : Fin (r+1) → ℝ) (t : ℝ) :
    intervalCategory w t = none ↔ ¬ ∃ j : Fin r, w j.castSucc < t ∧ t ≤ w j.succ := by
  unfold intervalCategory
  split_ifs <;> simp_all

theorem measurable_intervalCategory {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w) :
    Measurable (intervalCategory w) := by
  apply measurable_to_countable'
  intro j
  cases j with
  | none =>
    have he : (intervalCategory w ⁻¹' {none}) =
        (⋃ j : Fin r, Set.Ioc (w j.castSucc) (w j.succ))ᶜ := by
      ext t
      simp only [Set.mem_preimage,Set.mem_singleton_iff,intervalCategory_none,
        Set.mem_compl_iff,Set.mem_iUnion,Set.mem_Ioc]
    rw [he]
    exact (MeasurableSet.iUnion (fun _ => measurableSet_Ioc)).compl
  | some j =>
    have he : (intervalCategory w ⁻¹' {some j}) = Set.Ioc (w j.castSucc) (w j.succ) := by
      ext t
      exact intervalCategory_some w hw t j
    rw [he]
    exact measurableSet_Ioc

theorem intervalCategory_indicator {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (j : Fin r) (t : ℝ) : categoryIndicator (intervalCategory w) (some j) t =
      (if t ≤ w j.succ then (1 : ℝ) else 0) - (if t ≤ w j.castSucc then 1 else 0) := by
  unfold categoryIndicator
  simp only [intervalCategory_some w hw]
  have hle : w j.castSucc ≤ w j.succ := hw (by simp [Fin.le_iff_val_le_val])
  split_ifs <;> simp_all <;> linarith

theorem categoryProbability_interval {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (h0 : 0 ≤ w 0) (h1 : w (Fin.last r) ≤ 1) (j : Fin r) :
    categoryProbability (intervalCategory w) (some j) = w j.succ-w j.castSucc := by
  have hb (i : Fin (r+1)) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨h0.trans (hw (Fin.zero_le i)),(hw (Fin.le_last i)).trans h1⟩
  have hi (x : ℝ) : Integrable (fun t : ℝ => if t ≤ x then (1 : ℝ) else 0) unitLaw := by
    exact Integrable.of_bound (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun t => by split_ifs <;> norm_num))
  unfold categoryProbability
  simp_rw [intervalCategory_indicator w hw]
  rw [integral_sub (hi _) (hi _),uniform_coin_test _ (hb _).1 (hb _).2,
    uniform_coin_test _ (hb _).1 (hb _).2]

/-- Telescoping interval lengths, also used for cumulative event indicators. -/
theorem sum_interval_differences {r : ℕ} (v : Fin (r+1) → ℝ) :
    (∑ j : Fin r, (v j.succ-v j.castSucc)) = v (Fin.last r)-v 0 := by
  rw [sum_sub_distrib]
  have h₁ := Fin.sum_univ_succ v
  have h₂ := Fin.sum_univ_castSucc v
  linarith

theorem categoryProbability_outside {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (h0 : w 0 = 0) (h1 : w (Fin.last r) ≤ 1) :
    categoryProbability (intervalCategory w) none = 1-w (Fin.last r) := by
  have hs := categoryProbability_sum (intervalCategory w) (measurable_intervalCategory w hw)
  rw [Fintype.sum_option] at hs
  simp_rw [categoryProbability_interval w hw (by rw [h0]) h1] at hs
  rw [sum_interval_differences,h0] at hs
  linarith

/-- Actual geometric law of all interval occupancies. -/
theorem geometric_interval_histogram {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (h1 : w (Fin.last r) ≤ 1) (n : Fin r → ℕ) :
    geometricHistogram p (intervalCategory w) n =
      histogramFormula p (p+(1-p)*w (Fin.last r))
        (fun j => (1-p)*(w j.succ-w j.castSucc)) n := by
  rw [geometricHistogram_formula p hp hp1 _ (measurable_intervalCategory w hw)]
  unfold histogramDenominator
  rw [categoryProbability_outside w hw h0 h1]
  simp_rw [categoryProbability_interval w hw (by rw [h0]) h1]
  congr 1
  ring

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.CumulativeCounts -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem interval_histogram_add_prefix {r ell : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (times : Fin ell → ℝ) (j : Fin r) :
    histogram (intervalCategory w) times j + windowCount times (w 0) (w j.castSucc) =
      windowCount times (w 0) (w j.succ) := by
  have h0 : w 0 ≤ w j.castSucc := hw (Fin.zero_le _)
  have hle : w j.castSucc ≤ w j.succ := hw (by simp [Fin.le_iff_val_le_val])
  have he (t : ℝ) :
      (if intervalCategory w t = some j then (1 : ℕ) else 0) +
        (if w 0 < t ∧ t ≤ w j.castSucc then 1 else 0) =
        (if w 0 < t ∧ t ≤ w j.succ then 1 else 0) := by
    simp only [intervalCategory_some w hw]
    split_ifs <;> simp_all <;> linarith
  have hh := congrArg (fun f : Fin ell → ℕ => ∑ i, f i) (funext (fun i => he (times i)))
  simpa [sum_add_distrib,histogram,windowCount] using hh

theorem histogram_eq_increments_iff {r ell : ℕ} (w : Fin (r+1) → ℝ)
    (hw : Monotone w) (h0 : w 0 = 0) (n : Fin (r+1) → ℕ)
    (hn : Monotone n) (hn0 : n 0 = 0) (times : Fin ell → ℝ) :
    histogram (intervalCategory w) times = (fun j => n j.succ-n j.castSucc) ↔
      ∀ i, windowCount times 0 (w i) = n i := by
  constructor
  · intro hh i
    induction i using Fin.induction with
    | zero => simp [h0,hn0,windowCount]
    | succ j ih =>
      have he := interval_histogram_add_prefix w hw times j
      rw [h0,hh,ih] at he
      have hle : n j.castSucc ≤ n j.succ := hn (by simp [Fin.le_iff_val_le_val])
      dsimp at he
      omega
  · intro hh
    funext j
    have he := interval_histogram_add_prefix w hw times j
    rw [h0,hh,hh] at he
    omega

theorem countTotal_increments {r : ℕ} (n : Fin (r+1) → ℕ)
    (hn : Monotone n) (hn0 : n 0 = 0) :
    countTotal (fun j : Fin r => n j.succ-n j.castSucc) = n (Fin.last r) := by
  have he : (∑ j : Fin r, (n j.succ-n j.castSucc)) + (∑ j : Fin r, n j.castSucc) =
      ∑ j : Fin r, n j.succ := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    exact Nat.sub_add_cancel (hn (by simp [Fin.le_iff_val_le_val]))
  have h₁ := Fin.sum_univ_succ n
  have h₂ := Fin.sum_univ_castSucc n
  unfold countTotal
  simp only [hn0,zero_add] at h₁
  dsimp only at he ⊢
  omega

/-- Joint cumulative-count event under the actual geometric mixture of clocks.
The left endpoint is open; this agrees almost surely with counts in `[0,w_i]`. -/
noncomputable def geometricCumulativeProbability {r : ℕ} (p : ℝ)
    (w : Fin (r+1) → ℝ) (n : Fin (r+1) → ℕ) : ℝ :=
  ∑' ell : ℕ, p*(1-p)^ell *
    ∫ times : Fin ell → ℝ, if ∀ i, windowCount times 0 (w i) = n i then (1 : ℝ) else 0
      ∂uniformClocks ell

theorem geometricCumulative_eq_histogram {r : ℕ} (p : ℝ)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (n : Fin (r+1) → ℕ) (hn : Monotone n) (hn0 : n 0 = 0) :
    geometricCumulativeProbability p w n =
      geometricHistogram p (intervalCategory w) (fun j => n j.succ-n j.castSucc) := by
  unfold geometricCumulativeProbability geometricHistogram histogramProbability histogramIndicator
  apply tsum_congr
  intro ell
  congr 1
  apply integral_congr_ae
  filter_upwards with times
  simp only [histogram_eq_increments_iff w hw h0 n hn hn0]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ProductAlgebra -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

theorem prod_successive_ratios {r : ℕ} (a : Fin (r+1) → ℝ) (ha : ∀ i, a i ≠ 0) :
    (∏ j : Fin r, a j.succ/a j.castSucc) = a (Fin.last r)/a 0 := by
  rw [prod_div_distrib]
  apply (div_eq_div_iff (prod_ne_zero_iff.mpr (fun j _ => ha j.castSucc)) (ha 0)).mpr
  calc
    (∏ j : Fin r, a j.succ)*a 0 = ∏ i : Fin (r+1), a i := by rw [Fin.prod_univ_succ]; ring
    _ = a (Fin.last r)*(∏ j : Fin r, a j.castSucc) := by rw [Fin.prod_univ_castSucc]; ring

/-- The factorial/power potential whose ratios telescope in `mon:lem:prod`. -/
noncomputable def countPotential (n : ℕ) (Ω : ℝ) : ℝ := (n.factorial : ℝ)/Ω^(n+1)

theorem countPotential_ne_zero (n : ℕ) (Ω : ℝ) (hΩ : Ω ≠ 0) : countPotential n Ω ≠ 0 := by
  exact div_ne_zero (by exact_mod_cast n.factorial_ne_zero) (pow_ne_zero _ hΩ)

theorem binomial_transition_ratio (N D : ℕ) (a b x : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((N+D).choose D : ℝ)*(x/b)^D*(a/b)^(N+1) =
      (countPotential (N+D) b/countPotential N a)*(x^D/(D.factorial : ℝ)) := by
  rw [Nat.cast_choose ℝ (by omega : D ≤ N+D)]
  have hd : N+D-D = N := by omega
  rw [hd]
  unfold countPotential
  have hN : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
  have hD : (D.factorial : ℝ) ≠ 0 := by exact_mod_cast D.factorial_ne_zero
  have he : N+D+1 = D+(N+1) := by omega
  rw [he,pow_add]
  simp only [div_pow]
  field_simp
  <;> ring

/-- Product of negative-binomial transitions, in terms of increments. -/
theorem negative_binomial_product {r : ℕ} (p : ℝ) (hp : p ≠ 0)
    (w : Fin (r+1) → ℝ) (h0 : w 0 = 0)
    (hΩ : ∀ i, p+(1-p)*w i ≠ 0)
    (n : Fin (r+1) → ℕ) (hn : Monotone n) (hn0 : n 0 = 0) :
    (∏ j : Fin r,
      ((n j.succ).choose (n j.succ-n j.castSucc) : ℝ)*
        (((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.succ-n j.castSucc)*
        (1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.castSucc+1)) =
    p*((n (Fin.last r)).factorial : ℝ)/(p+(1-p)*w (Fin.last r))^(n (Fin.last r)+1)*
      ∏ j : Fin r, ((1-p)*(w j.succ-w j.castSucc))^(n j.succ-n j.castSucc)/
        ((n j.succ-n j.castSucc).factorial : ℝ) := by
  let Ω := fun i => p+(1-p)*w i
  have hterm (j : Fin r) :
      ((n j.succ).choose (n j.succ-n j.castSucc) : ℝ)*
        (((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.succ-n j.castSucc)*
        (1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.castSucc+1) =
      (countPotential (n j.succ) (Ω j.succ)/countPotential (n j.castSucc) (Ω j.castSucc))*
        (((1-p)*(w j.succ-w j.castSucc))^(n j.succ-n j.castSucc)/
          ((n j.succ-n j.castSucc).factorial : ℝ)) := by
    have he : 1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ) =
        Ω j.castSucc/Ω j.succ := by dsimp [Ω]; field_simp [hΩ j.succ]; ring
    rw [he]
    have hle : n j.castSucc ≤ n j.succ := hn (by simp [Fin.le_iff_val_le_val])
    have hsum : n j.castSucc+(n j.succ-n j.castSucc) = n j.succ := Nat.add_sub_of_le hle
    have ht := binomial_transition_ratio (n j.castSucc) (n j.succ-n j.castSucc)
      (Ω j.castSucc) (Ω j.succ) ((1-p)*(w j.succ-w j.castSucc)) (hΩ _) (hΩ _)
    simpa only [hsum] using ht
  simp_rw [hterm]
  rw [prod_mul_distrib,prod_successive_ratios (fun i => countPotential (n i) (Ω i))
    (fun i => countPotential_ne_zero _ _ (hΩ i))]
  simp only [countPotential,hn0,Nat.factorial_zero,Nat.cast_one,zero_add,pow_one]
  dsimp [Ω]
  rw [h0]
  simp only [mul_zero,add_zero]
  rw [div_div_eq_mul_div]
  ring

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ProductFormula -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- `mon:lem:prod`: exact product law of the geometric-mixed cumulative counts.
The proof also permits repeated endpoints. Counts use `(0,w_i]`, equivalent
almost surely to the paper's closed initial segments under uniform clocks. -/
theorem geometric_cumulative_product {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (h1 : w (Fin.last r) ≤ 1)
    (n : Fin (r+1) → ℕ) (hn : Monotone n) (hn0 : n 0 = 0) :
    geometricCumulativeProbability p w n =
    ∏ j : Fin r,
      ((n j.succ).choose (n j.succ-n j.castSucc) : ℝ)*
        (((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.succ-n j.castSucc)*
        (1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.castSucc+1) := by
  have hΩ (i : Fin (r+1)) : p+(1-p)*w i ≠ 0 := by
    have hwi : 0 ≤ w i := by simpa only [h0] using hw (Fin.zero_le i)
    exact (add_pos_of_pos_of_nonneg hp (mul_nonneg (by linarith) hwi)).ne'
  rw [geometricCumulative_eq_histogram p w hw h0 n hn hn0,
    geometric_interval_histogram p hp hp1 w hw h0 h1,
    negative_binomial_product p hp.ne' w h0 hΩ n hn hn0]
  unfold histogramFormula factorialWeight
  rw [countTotal_increments n hn hn0]
  ring

/-- The literal cumulative count used in the paper, including the zero endpoint. -/
noncomputable def closedPrefixCount {ell : ℕ} (times : Fin ell → ℝ) (w : ℝ) : ℕ :=
  (univ.filter (fun i => times i ≤ w)).card

theorem uniform_positive_clocks (ell : ℕ) :
    ∀ᵐ times ∂uniformClocks ell, ∀ i, 0 < times i := by
  have hne : ∀ᵐ times ∂uniformClocks ell, ∀ i, times i ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin ell => unitLaw) i).quasiMeasurePreserving.ae
      (unitLaw.ae_ne 0)
  filter_upwards [uniform_timestamps_interior ell,hne] with times ht hn
  intro i
  exact lt_of_le_of_ne (ht i).1 (Ne.symm (hn i))

theorem prefixCount_ae_eq (ell : ℕ) :
    ∀ᵐ times ∂uniformClocks ell, ∀ w, closedPrefixCount times w = windowCount times 0 w := by
  filter_upwards [uniform_positive_clocks ell] with times ht
  intro w
  simp only [closedPrefixCount,windowCount,ht,true_and]

/-- Joint law using the literal `nu(w)=#{j : V_j ≤ w}` convention. -/
noncomputable def geometricClosedCumulativeProbability {r : ℕ} (p : ℝ)
    (w : Fin (r+1) → ℝ) (n : Fin (r+1) → ℕ) : ℝ :=
  ∑' ell : ℕ, p*(1-p)^ell *
    ∫ times : Fin ell → ℝ, if ∀ i, closedPrefixCount times (w i) = n i then (1 : ℝ) else 0
      ∂uniformClocks ell

theorem geometricClosedCumulative_eq {r : ℕ} (p : ℝ)
    (w : Fin (r+1) → ℝ) (n : Fin (r+1) → ℕ) :
    geometricClosedCumulativeProbability p w n = geometricCumulativeProbability p w n := by
  unfold geometricClosedCumulativeProbability geometricCumulativeProbability
  apply tsum_congr
  intro ell
  congr 1
  apply integral_congr_ae
  filter_upwards [prefixCount_ae_eq ell] with times ht
  simp_rw [ht]

/-- `mon:lem:prod`, with precisely the paper's closed cumulative counts. -/
theorem geometric_closed_cumulative_product {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (h1 : w (Fin.last r) ≤ 1)
    (n : Fin (r+1) → ℕ) (hn : Monotone n) (hn0 : n 0 = 0) :
    geometricClosedCumulativeProbability p w n =
    ∏ j : Fin r,
      ((n j.succ).choose (n j.succ-n j.castSucc) : ℝ)*
        (((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.succ-n j.castSucc)*
        (1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.castSucc+1) := by
  rw [geometricClosedCumulative_eq]
  exact geometric_cumulative_product p hp hp1 w hw h0 h1 n hn hn0

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BurstClocks -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem measurable_windowCount (ell : ℕ) (left t : ℝ) :
    Measurable (fun clocks : Fin ell → ℝ => windowCount clocks left t) := by
  have heq : (fun clocks : Fin ell → ℝ => windowCount clocks left t) =
      (fun clocks => ∑ i : Fin ell, if left < clocks i ∧ clocks i ≤ t then (1 : ℕ) else 0) := by
    funext clocks
    simp [windowCount]
  rw [heq]
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)) measurable_const measurable_const

theorem measurableSet_burst (a : Parameters) (t : ℝ) (u : ℕ → ℝ) (ell : ℕ) :
    MeasurableSet {clocks : Fin ell → ℝ | Burst a t u clocks} := by
  unfold Burst
  apply MeasurableSet.union
  · have h : MeasurableSet (⋃ d : ℕ, ⋃ (_ : d ∈ Icc 1 a.c),
        {clocks : Fin ell → ℝ | a.m+d-1 ≤ windowCount clocks (max 0 (a.T-u d)) t}) :=
      MeasurableSet.iUnion (fun d => MeasurableSet.iUnion (fun _ =>
        measurableSet_le measurable_const (measurable_windowCount ell _ t)))
    have he : (⋃ d : ℕ, ⋃ (_ : d ∈ Icc 1 a.c),
        {clocks : Fin ell → ℝ | a.m+d-1 ≤ windowCount clocks (max 0 (a.T-u d)) t}) =
        {clocks : Fin ell → ℝ | ∃ d ∈ Icc 1 a.c, a.m+d-1 ≤ windowCount clocks (max 0 (a.T-u d)) t} := by
      ext clocks
      simp
    rw [he] at h
    exact h
  · exact measurableSet_le measurable_const (measurable_windowCount ell 0 t)

theorem burst_indicator_integrable (a : Parameters) (t : ℝ) (u : ℕ → ℝ) (ell : ℕ) :
    Integrable (fun clocks : Fin ell → ℝ => if Burst a t u clocks then (1 : ℝ) else 0)
      (uniformClocks ell) := by
  apply Integrable.of_bound
    (Measurable.ite (measurableSet_burst a t u ell) measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards [] with clocks
  split <;> norm_num

theorem burst_indicator_integral (a : Parameters) (t : ℝ) (u : ℕ → ℝ) (ell : ℕ) :
    (∫ clocks : Fin ell → ℝ, if Burst a t u clocks then (1 : ℝ) else 0 ∂uniformClocks ell) =
      (uniformClocks ell).real {clocks | Burst a t u clocks} := by
  change (∫ clocks, ({clocks | Burst a t u clocks} : Set (Fin ell → ℝ)).indicator
    (fun _ => (1 : ℝ)) clocks ∂uniformClocks ell) = _
  simp only [integral_indicator_const (1 : ℝ) (measurableSet_burst a t u ell), smul_eq_mul, mul_one]

theorem windowCount_cons {ell : ℕ} (clocks : Fin ell → ℝ) (r left t : ℝ) :
    windowCount clocks left t ≤ windowCount (Fin.cons r clocks) left t := by
  let J := univ.filter (fun i : Fin ell => left < clocks i ∧ clocks i ≤ t)
  have hs : J.map (Fin.succEmb ell) ⊆
      univ.filter (fun i : Fin (ell+1) => left < (Fin.cons r clocks : Fin (ell+1) → ℝ) i ∧ (Fin.cons r clocks : Fin (ell+1) → ℝ) i ≤ t) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    simpa [J] using hj
  simpa only [card_map, J, windowCount] using card_le_card hs

theorem burst_cons {ell : ℕ} (a : Parameters) (t : ℝ) (u : ℕ → ℝ)
    (clocks : Fin ell → ℝ) (r : ℝ) : Burst a t u clocks → Burst a t u (Fin.cons r clocks) := by
  rintro (⟨d,hd,h⟩ | h)
  · exact Or.inl ⟨d,hd,h.trans (windowCount_cons clocks r _ t)⟩
  · exact Or.inr (h.trans (windowCount_cons clocks r 0 t))

/-- The burst probability increases with the number of independent exceptional
clocks. This is the dimension comparison needed to use geometric domination. -/
theorem burst_probability_monotone_count (a : Parameters) (t : ℝ) (u : ℕ → ℝ) :
    Monotone (fun ell : ℕ => (uniformClocks ell).real {clocks | Burst a t u clocks}) := by
  apply monotone_nat_of_le_succ
  intro ell
  rw [← burst_indicator_integral a t u ell, ← burst_indicator_integral a t u (ell+1)]
  let F := fun clocks : Fin (ell+1) → ℝ => if Burst a t u clocks then (1 : ℝ) else 0
  have hF : Integrable F (uniformClocks (ell+1)) := burst_indicator_integrable a t u _
  have htail : MeasurePreserving (fun clocks : Fin (ell+1) → ℝ => Fin.tail clocks)
      (uniformClocks (ell+1)) (uniformClocks ell) := by
    have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (ell+1) => unitLaw) 0
    have hs := (measurePreserving_snd (μ := unitLaw) (ν := uniformClocks ell)).comp hp
    convert hs using 1
    · funext clocks i
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth, Fin.tail]
    all_goals rfl
  have hg := burst_indicator_integrable a t u ell
  have hpres := preserving_integral htail _ hg.aestronglyMeasurable
  rw [← hpres]
  apply integral_mono (htail.integrable_comp_of_integrable hg) hF
  intro clocks
  have hcons : Fin.cons (clocks 0) (Fin.tail clocks) = clocks := by ext i; cases i using Fin.cases <;> rfl
  by_cases h : Burst a t u (Fin.tail clocks)
  · have hh := burst_cons a t u (Fin.tail clocks) (clocks 0) h
    rw [hcons] at hh
    simp [F, h, hh]
  · simp only [Function.comp_apply, h, ↓reduceIte]
    dsimp [F]
    split <;> norm_num

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BoundedProfiles -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Exact finite partition of a simultaneous count-cap event. -/
theorem bounded_profile_partition {ι : Type*} [Fintype ι] (K : ℕ)
    (a caps : ι → ℕ) (hc : ∀ i, caps i < K) :
    (if ∀ i, a i ≤ caps i then (1 : ℝ) else 0) =
      ∑ n : ι → Fin K, if ∀ i, (n i : ℕ) ≤ caps i then
        (if ∀ i, a i = (n i : ℕ) then 1 else 0) else 0 := by
  by_cases ha : ∀ i, a i < K
  · let q : ι → Fin K := fun i => ⟨a i,ha i⟩
    rw [sum_eq_single q]
    · simp [q]
    · intro n hn hne
      have hneq : ¬ ∀ i, a i = (n i : ℕ) := by
        intro he
        apply hne
        funext i
        apply Fin.ext
        exact (he i).symm
      simp [hneq]
    · simp
  · have hcap : ¬ ∀ i, a i ≤ caps i := by
      intro hh
      exact ha (fun i => (hh i).trans_lt (hc i))
    rw [if_neg hcap]
    symm
    apply sum_eq_zero
    intro n hn
    have hneq : ¬ ∀ i, a i = (n i : ℕ) := by
      intro he
      exact ha (fun i => by rw [he i]; exact (n i).isLt)
    simp [hneq]

noncomputable def cumulativeProfile {r ell : ℕ} (w : Fin (r+1) → ℝ)
    (times : Fin ell → ℝ) : Fin (r+1) → ℕ := fun i => windowCount times 0 (w i)

noncomputable def cumulativeIndicator {r ell : ℕ} (w : Fin (r+1) → ℝ)
    (n : Fin (r+1) → ℕ) (times : Fin ell → ℝ) : ℝ :=
  if ∀ i, cumulativeProfile w times i = n i then 1 else 0

theorem measurable_cumulativeProfile {r ell : ℕ} (w : Fin (r+1) → ℝ) :
    Measurable (cumulativeProfile (ell := ell) w) := by
  apply Measurable.of_eval
  intro i
  exact measurable_windowCount ell 0 (w i)

theorem cumulativeIndicator_integrable {r ell : ℕ} (w : Fin (r+1) → ℝ)
    (n : Fin (r+1) → ℕ) : Integrable (cumulativeIndicator (ell := ell) w n) (uniformClocks ell) := by
  have he : {times : Fin ell → ℝ | ∀ i, cumulativeProfile w times i = n i} =
      cumulativeProfile w ⁻¹' {n} := by ext times; simp [funext_iff]
  have hm : MeasurableSet {times : Fin ell → ℝ | ∀ i, cumulativeProfile w times i = n i} := by
    rw [he]
    exact measurable_cumulativeProfile w (measurableSet_singleton n)
  apply Integrable.of_bound (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with times
  split_ifs <;> norm_num

theorem cumulative_probability_bounds {r : ℕ} (w : Fin (r+1) → ℝ)
    (n : Fin (r+1) → ℕ) (ell : ℕ) :
    0 ≤ (∫ times, cumulativeIndicator w n times ∂uniformClocks ell) ∧
      (∫ times, cumulativeIndicator w n times ∂uniformClocks ell) ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => by unfold cumulativeIndicator; split_ifs <;> norm_num),?_⟩
  have hh := integral_mono (cumulativeIndicator_integrable (ell := ell) w n) (integrable_const (1 : ℝ))
    (fun times => by unfold cumulativeIndicator; split_ifs <;> norm_num)
  simpa using hh

noncomputable def cumulativeCapProbability {r : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (caps : Fin (r+1) → ℕ) : ℝ :=
  ∑' ell : ℕ, p*(1-p)^ell *
    ∫ times : Fin ell → ℝ, if ∀ i, cumulativeProfile w times i ≤ caps i then (1 : ℝ) else 0
      ∂uniformClocks ell

/-- A count-cap probability is an exact finite sum of joint count probabilities.
This is the measure-theoretic basis for the certificate's finite recursion. -/
theorem cumulative_cap_finite_sum {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    cumulativeCapProbability p w caps =
      ∑ n : Fin (r+1) → Fin K, if ∀ i, (n i : ℕ) ≤ caps i then
        geometricCumulativeProbability p w (fun i => (n i : ℕ)) else 0 := by
  let F := fun (n : Fin (r+1) → Fin K) (ell : ℕ) =>
    if ∀ i, (n i : ℕ) ≤ caps i then
      p*(1-p)^ell * ∫ times, cumulativeIndicator w (fun i => (n i : ℕ)) times ∂uniformClocks ell
    else 0
  have hsum (n : Fin (r+1) → Fin K) : Summable (F n) := by
    dsimp [F]
    split_ifs
    · apply Summable.of_nonneg_of_le _ _ (geometric_weights p hp hp1).summable
      · intro ell
        exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (by linarith) _))
          (cumulative_probability_bounds w (fun i => (n i : ℕ)) ell).1
      · intro ell
        exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (by linarith) _))
          (cumulative_probability_bounds w (fun i => (n i : ℕ)) ell).2
    · exact summable_zero
  have hi (ell : ℕ) :
      p*(1-p)^ell*(∫ times : Fin ell → ℝ,
        if ∀ i, cumulativeProfile w times i ≤ caps i then (1 : ℝ) else 0 ∂uniformClocks ell) =
        ∑ n : Fin (r+1) → Fin K, F n ell := by
    have heq : (fun times : Fin ell → ℝ =>
        if ∀ i, cumulativeProfile w times i ≤ caps i then (1 : ℝ) else 0) =
        (fun times => ∑ n : Fin (r+1) → Fin K,
          if ∀ i, (n i : ℕ) ≤ caps i then
            (if ∀ i, cumulativeProfile w times i = (n i : ℕ) then 1 else 0) else 0) :=
      by
      funext times
      convert! bounded_profile_partition K (cumulativeProfile w times) caps hc using 1
      · split_ifs <;> rfl
      · apply sum_congr (by ext n; simp)
        intro n hn
        split_ifs <;> rfl
    rw [heq]
    rw [integral_finsetSum univ (fun n _ => by
      split_ifs
      · exact cumulativeIndicator_integrable w (fun i => (n i : ℕ))
      · exact integrable_const 0),mul_sum]
    apply sum_congr rfl
    intro n hn
    dsimp [F]
    split_ifs <;> simp [cumulativeIndicator]
  unfold cumulativeCapProbability
  simp_rw [hi]
  rw [Summable.tsum_finsetSum (fun n _ => hsum n)]
  apply sum_congr rfl
  intro n hn
  dsimp [F]
  split_ifs
  · rfl
  · simp

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ProfileLaw -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def profileProbability {ι : Type*} [Fintype ι] (p : ℝ)
    (C : ∀ ell : ℕ, (Fin ell → ℝ) → ι → ℕ) (n : ι → ℕ) : ℝ :=
  ∑' ell, p*(1-p)^ell * ∫ times, if C ell times = n then (1 : ℝ) else 0 ∂uniformClocks ell

noncomputable def profileCapProbability {ι : Type*} [Fintype ι] (p : ℝ)
    (C : ∀ ell : ℕ, (Fin ell → ℝ) → ι → ℕ) (caps : ι → ℕ) : ℝ :=
  ∑' ell, p*(1-p)^ell * ∫ times, if ∀ i, C ell times i ≤ caps i then (1 : ℝ) else 0 ∂uniformClocks ell

theorem profileIndicator_integrable {ι : Type*} [Fintype ι]
    (C : ∀ ell : ℕ, (Fin ell → ℝ) → ι → ℕ) (hC : ∀ ell, Measurable (C ell))
    (n : ι → ℕ) (ell : ℕ) :
    Integrable (fun times => if C ell times = n then (1 : ℝ) else 0) (uniformClocks ell) := by
  apply Integrable.of_bound (Measurable.ite (hC ell (measurableSet_singleton n))
    measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with times
  split_ifs <;> norm_num

theorem profile_probability_bounds {ι : Type*} [Fintype ι]
    (C : ∀ ell : ℕ, (Fin ell → ℝ) → ι → ℕ) (hC : ∀ ell, Measurable (C ell))
    (n : ι → ℕ) (ell : ℕ) :
    0 ≤ (∫ times, if C ell times = n then (1 : ℝ) else 0 ∂uniformClocks ell) ∧
      (∫ times, if C ell times = n then (1 : ℝ) else 0 ∂uniformClocks ell) ≤ 1 := by
  refine ⟨integral_nonneg (fun _ => by split_ifs <;> norm_num),?_⟩
  have hh := integral_mono (profileIndicator_integrable C hC n ell) (integrable_const (1 : ℝ))
    (fun times => by split_ifs <;> norm_num)
  simpa using hh

/-- Finite partition for any measurable vector of counts under the geometric
mixture. It applies to initial and trailing windows alike. -/
theorem profile_cap_finite_sum {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (C : ∀ ell : ℕ, (Fin ell → ℝ) → ι → ℕ) (hC : ∀ ell, Measurable (C ell))
    (caps : ι → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    profileCapProbability p C caps = ∑ n : ι → Fin K,
      if ∀ i, (n i : ℕ) ≤ caps i then profileProbability p C (fun i => (n i : ℕ)) else 0 := by
  let F := fun (n : ι → Fin K) (ell : ℕ) =>
    if ∀ i, (n i : ℕ) ≤ caps i then
      p*(1-p)^ell * ∫ times, if C ell times = (fun i => (n i : ℕ)) then (1 : ℝ) else 0 ∂uniformClocks ell
    else 0
  have hsum (n : ι → Fin K) : Summable (F n) := by
    dsimp [F]
    split_ifs
    · apply Summable.of_nonneg_of_le _ _ (geometric_weights p hp hp1).summable
      · intro ell
        exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (by linarith) _))
          (profile_probability_bounds C hC (fun i => (n i : ℕ)) ell).1
      · intro ell
        exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (by linarith) _))
          (profile_probability_bounds C hC (fun i => (n i : ℕ)) ell).2
    · exact summable_zero
  have hi (ell : ℕ) :
      p*(1-p)^ell*(∫ times, if ∀ i, C ell times i ≤ caps i then (1 : ℝ) else 0 ∂uniformClocks ell) =
        ∑ n : ι → Fin K, F n ell := by
    have heq : (fun times : Fin ell → ℝ => if ∀ i, C ell times i ≤ caps i then (1 : ℝ) else 0) =
        (fun times => ∑ n : ι → Fin K, if ∀ i, (n i : ℕ) ≤ caps i then
          (if C ell times = (fun i => (n i : ℕ)) then 1 else 0) else 0) := by
      funext times
      simpa only [funext_iff] using bounded_profile_partition K (C ell times) caps hc
    rw [heq,integral_finsetSum univ (fun n _ => by
      split_ifs
      · exact profileIndicator_integrable C hC (fun i => (n i : ℕ)) ell
      · exact integrable_const 0),mul_sum]
    apply sum_congr rfl
    intro n hn
    dsimp [F]
    split_ifs <;> simp
  unfold profileCapProbability
  simp_rw [hi]
  rw [Summable.tsum_finsetSum (fun n _ => hsum n)]
  apply sum_congr rfl
  intro n hn
  dsimp [F]
  split_ifs
  · rfl
  · simp

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ReflectedCategories -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem uniform_interval_Ioc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ c : ℝ, if a < c ∧ c ≤ b then (1 : ℝ) else 0 ∂unitLaw) = b-a := by
  have he (c : ℝ) : (if a < c ∧ c ≤ b then (1 : ℝ) else 0) =
      (if c ≤ b then 1 else 0)-(if c ≤ a then 1 else 0) := by
    split_ifs <;> simp_all <;> linarith
  have hi (x : ℝ) : Integrable (fun c : ℝ => if c ≤ x then (1 : ℝ) else 0) unitLaw :=
    Integrable.of_bound (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun c => by split_ifs <;> norm_num))
  simp_rw [he]
  rw [integral_sub (hi _) (hi _),uniform_coin_test b (ha.trans hab) hb,
    uniform_coin_test a ha (hab.trans hb)]

noncomputable def reflectedCategory {r : ℕ} (w : Fin (r+1) → ℝ) (t c : ℝ) : Option (Fin r) :=
  intervalCategory w (t-c)

theorem measurable_reflectedCategory {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w) (t : ℝ) :
    Measurable (reflectedCategory w t) :=
  (measurable_intervalCategory w hw).comp (measurable_const.sub measurable_id)

theorem categoryProbability_reflected {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (h0 : w 0 = 0) (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1) (j : Fin r) :
    categoryProbability (reflectedCategory w t) (some j) = w j.succ-w j.castSucc := by
  have hw0 (i : Fin (r+1)) : 0 ≤ w i := by simpa only [h0] using hw (Fin.zero_le i)
  have hwi (i : Fin (r+1)) : w i ≤ t := (hw (Fin.le_last i)).trans hwt
  have he : (∫ c : ℝ, categoryIndicator (reflectedCategory w t) (some j) c ∂unitLaw) =
      ∫ c : ℝ, if t-w j.succ < c ∧ c ≤ t-w j.castSucc then (1 : ℝ) else 0 ∂unitLaw := by
    apply integral_congr_ae
    filter_upwards [unitLaw.ae_ne (t-w j.succ),unitLaw.ae_ne (t-w j.castSucc)] with c hne₁ hne₂
    have hi : (w j.castSucc < t-c ∧ t-c ≤ w j.succ) ↔
        (t-w j.succ < c ∧ c ≤ t-w j.castSucc) := by
      rcases lt_or_gt_of_ne hne₁ with hne₁ | hne₁ <;>
        rcases lt_or_gt_of_ne hne₂ with hne₂ | hne₂ <;>
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [categoryIndicator,reflectedCategory,intervalCategory_some w hw,hi]
  rw [categoryProbability,he,uniform_interval_Ioc]
  · ring
  · linarith [hwi j.succ]
  · have hh := hw (show j.castSucc ≤ j.succ by simp [Fin.le_iff_val_le_val]); linarith
  · linarith [hw0 j.castSucc]

theorem categoryProbability_reflected_outside {r : ℕ} (w : Fin (r+1) → ℝ) (hw : Monotone w)
    (h0 : w 0 = 0) (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1) :
    categoryProbability (reflectedCategory w t) none = 1-w (Fin.last r) := by
  have hs := categoryProbability_sum (reflectedCategory w t) (measurable_reflectedCategory w hw t)
  rw [Fintype.sum_option] at hs
  simp_rw [categoryProbability_reflected w hw h0 t hwt ht] at hs
  rw [sum_interval_differences,h0] at hs
  linarith

/-- Reflection gives the same interval-count law without assuming a global
reflection of the whole unit interval is measure preserving. -/
theorem geometric_reflected_histogram {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1) (n : Fin r → ℕ) :
    geometricHistogram p (reflectedCategory w t) n =
      geometricHistogram p (intervalCategory w) n := by
  rw [geometricHistogram_formula p hp hp1 _ (measurable_reflectedCategory w hw t),
    geometric_interval_histogram p hp hp1 w hw h0 (hwt.trans ht)]
  unfold histogramDenominator
  rw [categoryProbability_reflected_outside w hw h0 t hwt ht]
  simp_rw [categoryProbability_reflected w hw h0 t hwt ht]
  congr 1
  ring

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BoundedProducts -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem cumulativeProfile_monotone {r ell : ℕ} (w : Fin (r+1) → ℝ)
    (hw : Monotone w) (times : Fin ell → ℝ) : Monotone (cumulativeProfile w times) := by
  intro i j hij
  exact windowCount_mono times le_rfl (hw hij)

theorem cumulativeProfile_zero {r ell : ℕ} (w : Fin (r+1) → ℝ) (h0 : w 0 = 0)
    (times : Fin ell → ℝ) : cumulativeProfile w times 0 = 0 := by
  simp [cumulativeProfile,h0,windowCount]

theorem geometricCumulative_invalid {r : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (hw : Monotone w) (h0 : w 0 = 0) (n : Fin (r+1) → ℕ)
    (hn : ¬ (Monotone n ∧ n 0 = 0)) : geometricCumulativeProbability p w n = 0 := by
  have hne (ell : ℕ) (times : Fin ell → ℝ) : ¬ ∀ i, windowCount times 0 (w i) = n i := by
    intro he
    have hfun : cumulativeProfile w times = n := funext he
    apply hn
    rw [← hfun]
    exact ⟨cumulativeProfile_monotone w hw times,cumulativeProfile_zero w h0 times⟩
  unfold geometricCumulativeProbability
  simp only [hne,↓reduceIte,integral_zero,mul_zero,tsum_zero]

/-- A finite joint-count transition product, including the monotonicity and
initial-state restrictions needed for a valid counting path. -/
noncomputable def countPathWeight {r : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (n : Fin (r+1) → ℕ) : ℝ :=
  if Monotone n ∧ n 0 = 0 then
    ∏ j : Fin r,
      ((n j.succ).choose (n j.succ-n j.castSucc) : ℝ)*
        (((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.succ-n j.castSucc)*
        (1-((1-p)*(w j.succ-w j.castSucc))/(p+(1-p)*w j.succ))^(n j.castSucc+1)
  else 0

theorem cumulative_probability_pathWeight {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0) (h1 : w (Fin.last r) ≤ 1)
    (n : Fin (r+1) → ℕ) : geometricCumulativeProbability p w n = countPathWeight p w n := by
  unfold countPathWeight
  split_ifs with hn
  · exact geometric_cumulative_product p hp hp1 w hw h0 h1 n hn.1 hn.2
  · exact geometricCumulative_invalid p w hw h0 n hn

/-- Exact finite expression for survival below every cumulative cap. The next
certificate stage evaluates this sum by dynamic programming. -/
theorem cumulative_cap_product_sum {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0) (h1 : w (Fin.last r) ≤ 1)
    (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    cumulativeCapProbability p w caps =
      ∑ n : Fin (r+1) → Fin K, if ∀ i, (n i : ℕ) ≤ caps i then
        countPathWeight p w (fun i => (n i : ℕ)) else 0 := by
  rw [cumulative_cap_finite_sum p hp hp1 w caps K hc]
  simp_rw [cumulative_probability_pathWeight p hp hp1 w hw h0 h1]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ReflectedCounts -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem uniform_avoids_boundaries {ι : Type*} [Fintype ι] (ell : ℕ) (b : ι → ℝ) :
    ∀ᵐ times ∂uniformClocks ell, ∀ i j, times j ≠ b i := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  exact (measurePreserving_eval (fun _ : Fin ell => unitLaw) j).quasiMeasurePreserving.ae
    (unitLaw.ae_ne (b i))

theorem reflected_counts_ae {r : ℕ} (ell : ℕ) (w : Fin (r+1) → ℝ) (h0 : w 0 = 0) (t : ℝ) :
    ∀ᵐ times ∂uniformClocks ell, ∀ i,
      windowCount (fun j => t-times j) 0 (w i) = windowCount times (t-w i) t := by
  filter_upwards [uniform_avoids_boundaries ell (fun i : Fin (r+1) => t-w i)] with times hb
  intro i
  have hbt (j : Fin ell) : times j ≠ t := by simpa only [h0,sub_zero] using hb 0 j
  unfold windowCount
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and]
  rcases lt_or_gt_of_ne (hb i j) with hj | hj <;>
    rcases lt_or_gt_of_ne (hbt j) with hjt | hjt <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

noncomputable def trailingCumulativeProbability {r : ℕ} (p t : ℝ)
    (w : Fin (r+1) → ℝ) (n : Fin (r+1) → ℕ) : ℝ :=
  ∑' ell : ℕ, p*(1-p)^ell *
    ∫ times : Fin ell → ℝ, if ∀ i, windowCount times (t-w i) t = n i then (1 : ℝ) else 0
      ∂uniformClocks ell

/-- Exact law of the trailing windows appearing in the burst event, including
all endpoint-null-set details. -/
theorem trailingCumulative_eq {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1)
    (n : Fin (r+1) → ℕ) (hn : Monotone n) (hn0 : n 0 = 0) :
    trailingCumulativeProbability p t w n = geometricCumulativeProbability p w n := by
  rw [geometricCumulative_eq_histogram p w hw h0 n hn hn0,
    ← geometric_reflected_histogram p hp hp1 w hw h0 t hwt ht]
  unfold trailingCumulativeProbability geometricHistogram histogramProbability
  apply tsum_congr
  intro ell
  congr 1
  apply integral_congr_ae
  filter_upwards [reflected_counts_ae ell w h0 t] with times he
  have hh : histogram (reflectedCategory w t) times = (fun j => n j.succ-n j.castSucc) ↔
      ∀ i, windowCount times (t-w i) t = n i := by
    change histogram (intervalCategory w) (fun j => t-times j) = _ ↔ _
    rw [histogram_eq_increments_iff w hw h0 n hn hn0]
    simp_rw [he]
  unfold histogramIndicator
  simp only [hh]

theorem trailingCumulative_invalid {r : ℕ} (p t : ℝ) (w : Fin (r+1) → ℝ)
    (hw : Monotone w) (h0 : w 0 = 0) (n : Fin (r+1) → ℕ)
    (hn : ¬ (Monotone n ∧ n 0 = 0)) : trailingCumulativeProbability p t w n = 0 := by
  have hne (ell : ℕ) (times : Fin ell → ℝ) : ¬ ∀ i, windowCount times (t-w i) t = n i := by
    intro he
    apply hn
    constructor
    · intro i j hij
      rw [← he i,← he j]
      exact windowCount_mono times (sub_le_sub_left (hw hij) t) le_rfl
    · rw [← he 0,h0,sub_zero]
      simp [windowCount]
  unfold trailingCumulativeProbability
  simp only [hne,↓reduceIte,integral_zero,mul_zero,tsum_zero]

theorem trailingCumulative_eq_all {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1) (n : Fin (r+1) → ℕ) :
    trailingCumulativeProbability p t w n = geometricCumulativeProbability p w n := by
  by_cases hn : Monotone n ∧ n 0 = 0
  · exact trailingCumulative_eq p hp hp1 w hw h0 t hwt ht n hn.1 hn.2
  · rw [trailingCumulative_invalid p t w hw h0 n hn,geometricCumulative_invalid p w hw h0 n hn]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.TrailingCaps -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def trailingProfile {r ell : ℕ} (w : Fin (r+1) → ℝ) (t : ℝ)
    (times : Fin ell → ℝ) : Fin (r+1) → ℕ := fun i => windowCount times (t-w i) t

theorem measurable_trailingProfile {r ell : ℕ} (w : Fin (r+1) → ℝ) (t : ℝ) :
    Measurable (trailingProfile (ell := ell) w t) := by
  apply Measurable.of_eval
  intro i
  exact measurable_windowCount ell (t-w i) t

theorem profileProbability_trailing {r : ℕ} (p t : ℝ) (w : Fin (r+1) → ℝ)
    (n : Fin (r+1) → ℕ) :
    profileProbability p (fun _ => trailingProfile w t) n = trailingCumulativeProbability p t w n := by
  unfold profileProbability trailingCumulativeProbability
  apply tsum_congr
  intro ell
  congr 1
  apply integral_congr_ae
  filter_upwards with times
  simp only [funext_iff,trailingProfile]

noncomputable def trailingCapProbability {r : ℕ} (p t : ℝ) (w : Fin (r+1) → ℝ)
    (caps : Fin (r+1) → ℕ) : ℝ := profileCapProbability p (fun _ => trailingProfile w t) caps

/-- The exact joint cap probability for trailing windows equals the cap
probability for initial segments of the same lengths. -/
theorem trailingCap_eq_cumulativeCap {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1)
    (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    trailingCapProbability p t w caps = cumulativeCapProbability p w caps := by
  unfold trailingCapProbability
  rw [profile_cap_finite_sum p hp hp1 _ (fun ell => measurable_trailingProfile w t) caps K hc,
    cumulative_cap_finite_sum p hp hp1 w caps K hc]
  apply sum_congr (by ext n; simp)
  intro n hn
  split_ifs
  · rw [profileProbability_trailing,trailingCumulative_eq_all p hp hp1 w hw h0 t hwt ht]
  · rfl

/-- Finite product expression for the actual trailing-window survival event. -/
theorem trailing_cap_product_sum {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1)
    (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    trailingCapProbability p t w caps =
      ∑ n : Fin (r+1) → Fin K, if ∀ i, (n i : ℕ) ≤ caps i then
        countPathWeight p w (fun i => (n i : ℕ)) else 0 := by
  rw [trailingCap_eq_cumulativeCap p hp hp1 w hw h0 t hwt ht caps K hc]
  exact cumulative_cap_product_sum p hp hp1 w hw h0 (hwt.trans ht) caps K hc

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.CapDynamicProgramming -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

noncomputable def windowTransition {r : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ) (j : Fin r) : ℝ :=
  (1-p)*(w j.succ-w j.castSucc)/(p+(1-p)*w j.succ)

noncomputable def negativeBinomialTransition (x : ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j then (j.choose (j-i) : ℝ)*x^(j-i)*(1-x)^(i+1) else 0

noncomputable def zeroInitial (K : ℕ) (i : Fin K) : ℝ := if (i : ℕ) = 0 then 1 else 0

noncomputable def cappedTransition {r K : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (caps : Fin (r+1) → ℕ) (q : ℕ) (i j : Fin K) : ℝ :=
  if hq : q < r then
    if (j : ℕ) ≤ caps (⟨q,hq⟩ : Fin r).succ then
      negativeBinomialTransition (windowTransition p w ⟨q,hq⟩) i.val j.val else 0
  else 0

theorem cappedTransition_fin {r K : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (caps : Fin (r+1) → ℕ) (q : Fin r) (i j : Fin K) :
    cappedTransition p w caps q.val i j =
      if i.val ≤ j.val ∧ j.val ≤ caps q.succ then
        (j.val.choose (j.val-i.val) : ℝ)*(windowTransition p w q)^(j.val-i.val)*
          (1-windowTransition p w q)^(i.val+1) else 0 := by
  simp only [cappedTransition,q.isLt,↓reduceDIte,negativeBinomialTransition]
  split_ifs <;> simp_all

theorem cap_path_weight {r K : ℕ} (p : ℝ) (w : Fin (r+1) → ℝ)
    (caps : Fin (r+1) → ℕ) (path : Fin (r+1) → Fin K) :
    finitePathWeight (zeroInitial K) (cappedTransition p w caps) r path =
      if ∀ i, (path i : ℕ) ≤ caps i then countPathWeight p w (fun i => (path i : ℕ)) else 0 := by
  unfold finitePathWeight zeroInitial
  simp_rw [cappedTransition_fin]
  rw [Fintype.prod_ite_zero]
  by_cases h0 : (path 0 : ℕ) = 0
  · have hc : (∀ j : Fin r, (path j.castSucc : ℕ) ≤ (path j.succ : ℕ) ∧
        (path j.succ : ℕ) ≤ caps j.succ) ↔
        (Monotone (fun i => (path i : ℕ)) ∧ ∀ i, (path i : ℕ) ≤ caps i) := by
      constructor
      · intro hh
        refine ⟨Fin.monotone_iff_le_succ.mpr (fun j => (hh j).1),?_⟩
        intro i
        refine Fin.cases ?_ (fun j => (hh j).2) i
        simpa only [h0] using Nat.zero_le (caps 0)
      · rintro ⟨hm,hcap⟩ j
        exact ⟨hm (Fin.castSucc_le_succ j),hcap j.succ⟩
    simp only [h0,↓reduceIte,one_mul,hc,countPathWeight,windowTransition,and_true]
    split_ifs <;> simp_all
  · simp [h0,countPathWeight]

/-- The actual joint survival law is computed by the finite forward recursion. -/
theorem cumulative_cap_forwardMass {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0) (h1 : w (Fin.last r) ≤ 1)
    (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    cumulativeCapProbability p w caps =
      ∑ j : Fin K, forwardMass (zeroInitial K) (cappedTransition p w caps) r j := by
  rw [forwardMass_total_path_sum,cumulative_cap_product_sum p hp hp1 w hw h0 h1 caps K hc]
  apply sum_congr rfl
  intro path hpath
  exact (cap_path_weight p w caps path).symm

theorem trailing_cap_forwardMass {r : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : Fin (r+1) → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    (t : ℝ) (hwt : w (Fin.last r) ≤ t) (ht : t ≤ 1)
    (caps : Fin (r+1) → ℕ) (K : ℕ) (hc : ∀ i, caps i < K) :
    trailingCapProbability p t w caps =
      ∑ j : Fin K, forwardMass (zeroInitial K) (cappedTransition p w caps) r j := by
  rw [trailingCap_eq_cumulativeCap p hp hp1 w hw h0 t hwt ht caps K hc]
  exact cumulative_cap_forwardMass p hp hp1 w hw h0 (hwt.trans ht) caps K hc

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.FixedPoint -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Nonnegative fixed-point representation. Every bound below states its
rounding direction explicitly and is proved over the reals. -/
noncomputable def scaled (S a : ℕ) : ℝ := (a : ℝ)/(S : ℝ)

def mulDn (S a b : ℕ) : ℕ := a*b/S
def mulUp (S a b : ℕ) : ℕ := (a*b) ⌈/⌉ S
def divDn (S a b : ℕ) : ℕ := a*S/b
def divUp (S a b : ℕ) : ℕ := (a*S) ⌈/⌉ b

theorem cast_div_le (a b : ℕ) : ((a/b : ℕ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  by_cases hb : b = 0
  · simp [hb]
  · apply (le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hb)).mpr
    exact_mod_cast Nat.div_mul_le_self a b

theorem le_cast_ceilDiv (a b : ℕ) (hb : 0 < b) :
    (a : ℝ)/(b : ℝ) ≤ ((a ⌈/⌉ b : ℕ) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
  have h : a ≤ b*(a ⌈/⌉ b) := le_smul_ceilDiv hb
  exact_mod_cast (by simpa only [mul_comm] using h : a ≤ (a ⌈/⌉ b)*b)

theorem scaled_nonneg (S a : ℕ) : 0 ≤ scaled S a := by unfold scaled; positivity

theorem scaled_add (S a b : ℕ) : scaled S (a+b) = scaled S a+scaled S b := by
  simp [scaled,add_div]

theorem scaled_sum {ι : Type*} (S : ℕ) (s : Finset ι) (a : ι → ℕ) :
    scaled S (∑ i ∈ s, a i) = ∑ i ∈ s, scaled S (a i) := by
  simp [scaled,Nat.cast_sum,sum_div]

theorem scaled_self (S : ℕ) (hS : 0 < S) : scaled S S = 1 := by
  unfold scaled
  exact div_self (by exact_mod_cast hS.ne')

theorem scaled_mulDn (S a b : ℕ) : scaled S (mulDn S a b) ≤ scaled S a*scaled S b := by
  have h := div_le_div_of_nonneg_right (cast_div_le (a*b) S) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  simpa only [scaled,mulDn,Nat.cast_mul,div_div,mul_div_mul_comm] using h

theorem scaled_mulUp (S a b : ℕ) (hS : 0 < S) :
    scaled S a*scaled S b ≤ scaled S (mulUp S a b) := by
  have h := div_le_div_of_nonneg_right (le_cast_ceilDiv (a*b) S hS) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  simpa only [scaled,mulUp,Nat.cast_mul,div_div,mul_div_mul_comm] using h

theorem scaled_divDn (S a b : ℕ) (hS : 0 < S) :
    scaled S (divDn S a b) ≤ scaled S a/scaled S b := by
  have h := div_le_div_of_nonneg_right (cast_div_le (a*S) b) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  have he : ((a*S : ℕ) : ℝ)/(b : ℝ)/(S : ℝ) = scaled S a/scaled S b := by
    unfold scaled
    push_cast
    field_simp
  simpa only [scaled,divDn,he] using h

theorem scaled_divUp (S a b : ℕ) (hS : 0 < S) (hb : 0 < b) :
    scaled S a/scaled S b ≤ scaled S (divUp S a b) := by
  have h := div_le_div_of_nonneg_right (le_cast_ceilDiv (a*S) b hb) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  have he : ((a*S : ℕ) : ℝ)/(b : ℝ)/(S : ℝ) = scaled S a/scaled S b := by
    unfold scaled
    push_cast
    field_simp
  simpa only [scaled,divUp,he] using h

theorem scaled_div_natDn (S a b : ℕ) : scaled S (a/b) ≤ scaled S a/(b : ℝ) := by
  have h := div_le_div_of_nonneg_right (cast_div_le a b) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  simpa only [scaled,div_div,mul_comm] using h

theorem scaled_div_natUp (S a b : ℕ) (hb : 0 < b) :
    scaled S a/(b : ℝ) ≤ scaled S (a ⌈/⌉ b) := by
  have h := div_le_div_of_nonneg_right (le_cast_ceilDiv a b hb) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  simpa only [scaled,div_div,mul_comm] using h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.NegativeBinomialArithmetic -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Lower-rounded nonnegative power. -/
def powDn (S X : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => mulDn S (powDn S X n) X

theorem powDn_le (S X n : ℕ) (hS : 0 < S) : scaled S (powDn S X n) ≤ (scaled S X)^n := by
  induction n with
  | zero => simp [powDn,scaled_self S hS]
  | succ n ih =>
    exact (scaled_mulDn _ _ _).trans (by
      simpa only [pow_succ] using mul_le_mul_of_nonneg_right ih (scaled_nonneg S X))

theorem negativeBinomialTransition_nonneg (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i j : ℕ) :
    0 ≤ negativeBinomialTransition x i j := by
  unfold negativeBinomialTransition
  split_ifs
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
      (pow_nonneg (sub_nonneg.mpr hx1) _)
  · exact le_rfl

theorem negativeBinomialTransition_step (x : ℝ) (n r : ℕ) :
    negativeBinomialTransition x n (n+r+1) =
      negativeBinomialTransition x n (n+r)*x*((n+r+1 : ℕ) : ℝ)/((r+1 : ℕ) : ℝ) := by
  have hc : (((n+r+1).choose (r+1) : ℕ) : ℝ) =
      (((n+r).choose r : ℕ) : ℝ)*((n+r+1 : ℕ) : ℝ)/((r+1 : ℕ) : ℝ) := by
    apply (eq_div_iff (by positivity : ((r+1 : ℕ) : ℝ) ≠ 0)).mpr
    exact_mod_cast (Nat.add_one_mul_choose_eq (n+r) r).symm.trans (Nat.mul_comm _ _)
  simp only [negativeBinomialTransition,show n ≤ n+r+1 by omega,show n ≤ n+r by omega,
    ↓reduceIte,show n+r+1-n = r+1 by omega,show n+r-n = r by omega,hc,pow_succ]
  ring

def nbTermNext (S Q n r v : ℕ) : ℕ := v*Q*(n+r+1)/(S*(r+1))

def nbTermDn (S Q R n v : ℕ) : ℕ → ℕ
  | 0 => mulDn S v (powDn S R (n+1))
  | r+1 => nbTermNext S Q n r (nbTermDn S Q R n v r)

theorem nbTermNext_bound (S Q n r v : ℕ) :
    scaled S (nbTermNext S Q n r v) ≤
      scaled S v*scaled S Q*((n+r+1 : ℕ) : ℝ)/((r+1 : ℕ) : ℝ) := by
  have h := div_le_div_of_nonneg_right (cast_div_le (v*Q*(n+r+1)) (S*(r+1)))
    (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  convert h using 1
  · rfl
  · simp only [scaled,Nat.cast_mul]
    ring

/-- Soundness of the certificate's rounded negative-binomial row recurrence,
including its current-state mass. -/
theorem nbTermDn_bound (S Q R n v r : ℕ) (hS : 0 < S) (x V : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hV : scaled S v ≤ V)
    (hQ : scaled S Q ≤ x) (hR : scaled S R ≤ 1-x) :
    scaled S (nbTermDn S Q R n v r) ≤ V*negativeBinomialTransition x n (n+r) := by
  induction r with
  | zero =>
    have hp : scaled S (powDn S R (n+1)) ≤ (1-x)^(n+1) :=
      (powDn_le S R (n+1) hS).trans (pow_le_pow_left₀ (scaled_nonneg S R) hR _)
    have hh := mul_le_mul hV hp (scaled_nonneg _ _) ((scaled_nonneg S v).trans hV)
    simpa only [nbTermDn,negativeBinomialTransition,Nat.add_zero,le_refl,↓reduceIte,
      Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul] using
      (scaled_mulDn S v (powDn S R (n+1))).trans hh
  | succ r ih =>
    have hm := mul_le_mul ih hQ (scaled_nonneg S Q)
      (mul_nonneg ((scaled_nonneg S v).trans hV) (negativeBinomialTransition_nonneg x hx0 hx1 _ _))
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (n+r+1))) (Nat.cast_nonneg (r+1))
    have he : V*negativeBinomialTransition x n (n+(r+1)) =
        (V*negativeBinomialTransition x n (n+r))*x*((n+r+1 : ℕ) : ℝ)/((r+1 : ℕ) : ℝ) := by
      rw [show n+(r+1) = n+r+1 by omega,negativeBinomialTransition_step]
      ring
    rw [he]
    exact (nbTermNext_bound S Q n r (nbTermDn S Q R n v r)).trans hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RoundedRay -/
section
namespace SubmodularSecretary.InsuredPrice

/-- A row recurrence started at an arbitrary offset; this form justifies the
zero-terminated array implementation. -/
def nbRay (S Q n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | r,v,0 => v
  | r,v,d+1 => nbRay S Q n (r+1) (nbTermNext S Q n r v) d

theorem nbRay_zero (S Q n r d : ℕ) : nbRay S Q n r 0 d = 0 := by
  induction d generalizing r with
  | zero => rfl
  | succ d ih => simpa only [nbRay,nbTermNext,zero_mul,Nat.zero_div] using ih (r+1)

theorem nbRay_succ_right (S Q n r v d : ℕ) :
    nbRay S Q n r v (d+1) = nbTermNext S Q n (r+d) (nbRay S Q n r v d) := by
  induction d generalizing r v with
  | zero => simp [nbRay]
  | succ d ih =>
    change nbRay S Q n (r+1) (nbTermNext S Q n r v) (d+1) =
      nbTermNext S Q n (r+(d+1)) (nbRay S Q n (r+1) (nbTermNext S Q n r v) d)
    rw [ih]
    congr 1
    omega

theorem nbRay_eq_nbTermDn (S Q R n v d : ℕ) :
    nbRay S Q n 0 (mulDn S v (powDn S R (n+1))) d = nbTermDn S Q R n v d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [nbRay_succ_right,ih,Nat.zero_add]; rfl

def arrayValue (a : Array ℕ) (i : ℕ) : ℕ := a[i]?.getD 0

theorem arrayValue_modify (a : Array ℕ) (j v i : ℕ) (hi : i < a.size) :
    arrayValue (a.modify j (·+v)) i = arrayValue a i+(if j = i then v else 0) := by
  simp only [arrayValue,Array.getElem?_modify,Array.getElem?_eq_getElem hi]
  split_ifs <;> simp

/-- Add a single rounded transition row to the accumulating array. Once the
term is zero all subsequent terms are zero, so the loop can stop immediately. -/
def addRoundedRay (S Q n : ℕ) : ℕ → ℕ → ℕ → ℕ → Array ℕ → Array ℕ
  | r,j,0,v,a => a
  | r,j,fuel+1,v,a =>
    if v = 0 then a else
      addRoundedRay S Q n (r+1) (j+1) fuel (nbTermNext S Q n r v) (a.modify j (·+v))

theorem addRoundedRay_size (S Q n r j fuel v : ℕ) (a : Array ℕ) :
    (addRoundedRay S Q n r j fuel v a).size = a.size := by
  induction fuel generalizing r j v a with
  | zero => rfl
  | succ fuel ih =>
    simp only [addRoundedRay]
    split_ifs
    · rfl
    · rw [ih,Array.size_modify]

/-- Exact entrywise meaning of the optimized ray loop, including early exit. -/
theorem addRoundedRay_value (S Q n r j fuel v : ℕ) (a : Array ℕ) (i : ℕ) (hi : i < a.size) :
    arrayValue (addRoundedRay S Q n r j fuel v a) i = arrayValue a i+
      (if j ≤ i ∧ i < j+fuel then nbRay S Q n r v (i-j) else 0) := by
  induction fuel generalizing r j v a with
  | zero => simp [addRoundedRay]
  | succ fuel ih =>
    by_cases hv : v = 0
    · subst v
      simp [addRoundedRay,nbRay_zero]
    · rw [addRoundedRay,if_neg hv,ih (r+1) (j+1) (nbTermNext S Q n r v) (a.modify j (·+v))
        (by simpa only [Array.size_modify] using hi),arrayValue_modify a j v i hi]
      rcases lt_trichotomy i j with hij | hij | hij
      · have h₁ : ¬ j ≤ i := by omega
        have h₂ : ¬ j+1 ≤ i := by omega
        simp [h₁,h₂,ne_of_gt hij]
      · subst i
        simp [nbRay]
      · have hne : j ≠ i := by omega
        have hle : j ≤ i := by omega
        have hle' : j+1 ≤ i := by omega
        have hsub : i-j = (i-(j+1))+1 := by omega
        have he : i < j+(fuel+1) ↔ i < (j+1)+fuel := by omega
        simp only [hne,↓reduceIte,Nat.add_zero,hle,hle',true_and,he,hsub,nbRay]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RoundedStep -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Array implementation of one lower-rounded forward step. The power is
carried alongside the array, so each source state requires one new power term. -/
def roundedStepState (S Q R K cap : ℕ) (v : Array ℕ) : ℕ → ℕ × Array ℕ
  | 0 => (S,Array.replicate K 0)
  | n+1 =>
    let z := roundedStepState S Q R K cap v n
    let pw := mulDn S z.1 R
    (pw,addRoundedRay S Q n 0 n (min K (cap+1)-n) (mulDn S (arrayValue v n) pw) z.2)

def roundedStep (S Q R K cap : ℕ) (v : Array ℕ) : Array ℕ :=
  (roundedStepState S Q R K cap v K).2

theorem roundedStepState_power (S Q R K cap n : ℕ) (v : Array ℕ) :
    (roundedStepState S Q R K cap v n).1 = powDn S R n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [roundedStepState,powDn,ih]

theorem roundedStepState_size (S Q R K cap n : ℕ) (v : Array ℕ) :
    (roundedStepState S Q R K cap v n).2.size = K := by
  induction n with
  | zero => simp [roundedStepState]
  | succ n ih => simp only [roundedStepState,addRoundedRay_size,ih]

theorem roundedStep_size (S Q R K cap : ℕ) (v : Array ℕ) :
    (roundedStep S Q R K cap v).size = K := roundedStepState_size _ _ _ _ _ _ _

/-- Exact finite sum represented by the efficient, zero-terminated array step. -/
theorem roundedStepState_value (S Q R K cap N : ℕ) (v : Array ℕ) (j : ℕ) (hj : j < K) :
    arrayValue (roundedStepState S Q R K cap v N).2 j =
      ∑ n ∈ range N, if n ≤ j ∧ j < min K (cap+1) then
        nbTermDn S Q R n (arrayValue v n) (j-n) else 0 := by
  induction N with
  | zero => simp [roundedStepState,arrayValue,hj]
  | succ n ih =>
    simp only [roundedStepState]
    rw [roundedStepState_power]
    change arrayValue (addRoundedRay S Q n 0 n (min K (cap+1)-n)
      (mulDn S (arrayValue v n) (powDn S R (n+1))) (roundedStepState S Q R K cap v n).2) j = _
    rw [addRoundedRay_value _ _ _ _ _ _ _ _ _ (by simpa only [roundedStepState_size] using hj),ih,sum_range_succ]
    have he : n ≤ j ∧ j < n+(min K (cap+1)-n) ↔ n ≤ j ∧ j < min K (cap+1) := by omega
    simp only [he,nbRay_eq_nbTermDn]

theorem roundedStep_bound (S Q R K cap : ℕ) (hS : 0 < S) (v : Array ℕ)
    (V : Fin K → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hv : ∀ i : Fin K, scaled S (arrayValue v i.val) ≤ V i)
    (hQ : scaled S Q ≤ x) (hR : scaled S R ≤ 1-x) (j : Fin K) :
    scaled S (arrayValue (roundedStep S Q R K cap v) j.val) ≤
      if j.val ≤ cap then ∑ i : Fin K, V i*negativeBinomialTransition x i.val j.val else 0 := by
  unfold roundedStep
  rw [roundedStepState_value _ _ _ _ _ _ _ _ j.isLt,scaled_sum]
  by_cases hj : j.val ≤ cap
  · rw [if_pos hj]
    have hj' : j.val < min K (cap+1) := by omega
    simp only [hj',and_true]
    rw [← Fin.sum_univ_eq_sum_range (fun n => scaled S
      (if n ≤ j.val then nbTermDn S Q R n (arrayValue v n) (j.val-n) else 0)) K]
    apply sum_le_sum
    intro i hi
    by_cases hij : i.val ≤ j.val
    · rw [if_pos hij]
      have hh := nbTermDn_bound S Q R i.val (arrayValue v i.val) (j.val-i.val) hS x (V i)
        hx0 hx1 (hv i) hQ hR
      simpa only [Nat.add_sub_of_le hij] using hh
    · simp [hij,negativeBinomialTransition,scaled]
  · have hj' : ¬ j.val < min K (cap+1) := by omega
    simp [hj,hj',scaled]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.TransitionRounding -/
section
namespace SubmodularSecretary.InsuredPrice

def transitionNumerator (S P A B : ℕ) : ℕ := (S-P)*(B-A)
def transitionDenominator (S P B : ℕ) : ℕ := P*S+(S-P)*B

def transitionQ (S P A B : ℕ) : ℕ :=
  transitionNumerator S P A B*S/transitionDenominator S P B

def transitionR (S P A B : ℕ) : ℕ :=
  S-((transitionNumerator S P A B*S) ⌈/⌉ transitionDenominator S P B)

theorem transitionDenominator_pos (S P B : ℕ) (hS : 0 < S) (hP : 0 < P) :
    0 < transitionDenominator S P B := by unfold transitionDenominator; positivity

theorem transitionNumerator_le (S P A B : ℕ) :
    transitionNumerator S P A B ≤ transitionDenominator S P B := by
  have hh := Nat.mul_le_mul_left (S-P) (Nat.sub_le B A)
  unfold transitionNumerator transitionDenominator
  omega

theorem scaled_transitionQ (S P A B : ℕ) (hS : 0 < S) :
    scaled S (transitionQ S P A B) ≤
      (transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) := by
  have hh := scaled_divDn S (transitionNumerator S P A B) (transitionDenominator S P B) hS
  have he : scaled S (transitionNumerator S P A B)/scaled S (transitionDenominator S P B) =
      (transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) := by
    unfold scaled
    field_simp
  rw [he] at hh
  exact hh

theorem scaled_transitionR (S P A B : ℕ) (hS : 0 < S) (hP : 0 < P) :
    scaled S (transitionR S P A B) ≤
      1-(transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) := by
  let N := transitionNumerator S P A B
  let D := transitionDenominator S P B
  have hD : 0 < D := transitionDenominator_pos S P B hS hP
  have hc : (N*S) ⌈/⌉ D ≤ S := by
    apply (ceilDiv_le_iff_le_mul hD).mpr
    simpa only [mul_comm] using Nat.mul_le_mul_right S (transitionNumerator_le S P A B)
  have hh := div_le_div_of_nonneg_right (le_cast_ceilDiv (N*S) D hD) (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
  have he : ((N*S : ℕ) : ℝ)/(D : ℝ)/(S : ℝ) = (N : ℝ)/(D : ℝ) := by
    push_cast
    field_simp
  rw [he] at hh
  change ((S-((N*S) ⌈/⌉ D) : ℕ) : ℝ)/(S : ℝ) ≤ 1-(N : ℝ)/(D : ℝ)
  rw [Nat.cast_sub hc,sub_div,div_self (by exact_mod_cast hS.ne')]
  linarith

/-- The integer numerator/denominator is exactly the real transition
parameter for fixed-point endpoints and sample probability. -/
theorem transition_ratio_scaled (S P A B : ℕ) (hS : 0 < S) (hPS : P ≤ S) (hAB : A ≤ B) :
    (transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) =
      (1-scaled S P)*(scaled S B-scaled S A)/
        (scaled S P+(1-scaled S P)*scaled S B) := by
  unfold transitionNumerator transitionDenominator scaled
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hPS,Nat.cast_sub hAB]
  field_simp
  <;> ring

theorem transition_ratio_bounds (S P A B : ℕ) (hS : 0 < S) (hP : 0 < P) :
    0 ≤ (transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) ∧
      (transitionNumerator S P A B : ℝ)/(transitionDenominator S P B : ℝ) ≤ 1 := by
  refine ⟨by positivity,?_⟩
  apply (div_le_one (by exact_mod_cast transitionDenominator_pos S P B hS hP)).mpr
  exact_mod_cast transitionNumerator_le S P A B

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RoundedForward -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- An array concentrated at count zero. -/
def initialArray (S K : ℕ) : Array ℕ := (Array.replicate K 0).modify 0 (·+S)

def roundedForward (S P K : ℕ) (W caps : ℕ → ℕ) : ℕ → Array ℕ
  | 0 => initialArray S K
  | n+1 => roundedStep S (transitionQ S P (W n) (W (n+1)))
      (transitionR S P (W n) (W (n+1))) K (caps (n+1)) (roundedForward S P K W caps n)

def arrayTotal (a : Array ℕ) : ℕ := ∑ i ∈ range a.size, arrayValue a i

def roundedSurvive (S P K : ℕ) (W caps : ℕ → ℕ) (N : ℕ) : ℕ :=
  arrayTotal (roundedForward S P K W caps N)

noncomputable def integerEndpointKernel (S P K : ℕ) (W caps : ℕ → ℕ)
    (n : ℕ) (i j : Fin K) : ℝ :=
  if j.val ≤ caps (n+1) then negativeBinomialTransition
    ((transitionNumerator S P (W n) (W (n+1)) : ℝ)/(transitionDenominator S P (W (n+1)) : ℝ)) i.val j.val
  else 0

theorem roundedForward_size (S P K N : ℕ) (W caps : ℕ → ℕ) :
    (roundedForward S P K W caps N).size = K := by
  cases N with
  | zero => simp [roundedForward,initialArray]
  | succ n => exact roundedStep_size _ _ _ _ _ _

theorem initialArray_bound (S K : ℕ) (hS : 0 < S) (j : Fin K) :
    scaled S (arrayValue (initialArray S K) j.val) = zeroInitial K j := by
  unfold initialArray
  rw [arrayValue_modify _ _ _ _ (by simpa using j.isLt)]
  simp only [arrayValue,Array.getElem?_replicate,j.isLt,↓reduceIte,Option.getD_some,Nat.zero_add]
  by_cases hj : j.val = 0
  · simp [hj,scaled_self S hS,zeroInitial]
  · simp [hj,Ne.symm hj,scaled,zeroInitial]

/-- Soundness of every intermediate array in the rounded forward recursion. -/
theorem roundedForward_bound (S P K N : ℕ) (W caps : ℕ → ℕ)
    (hS : 0 < S) (hP : 0 < P) (j : Fin K) :
    scaled S (arrayValue (roundedForward S P K W caps N) j.val) ≤
      forwardMass (zeroInitial K) (integerEndpointKernel S P K W caps) N j := by
  induction N generalizing j with
  | zero => rw [roundedForward,initialArray_bound S K hS]; exact le_rfl
  | succ n ih =>
    have hx := transition_ratio_bounds S P (W n) (W (n+1)) hS hP
    have hh := roundedStep_bound S (transitionQ S P (W n) (W (n+1)))
      (transitionR S P (W n) (W (n+1))) K (caps (n+1)) hS
      (roundedForward S P K W caps n)
      (forwardMass (zeroInitial K) (integerEndpointKernel S P K W caps) n)
      ((transitionNumerator S P (W n) (W (n+1)) : ℝ)/(transitionDenominator S P (W (n+1)) : ℝ))
      hx.1 hx.2 ih (scaled_transitionQ _ _ _ _ hS) (scaled_transitionR _ _ _ _ hS hP) j
    by_cases hj : j.val ≤ caps (n+1)
    · simpa only [roundedForward,forwardMass,integerEndpointKernel,hj,↓reduceIte] using hh
    · simpa only [roundedForward,forwardMass,integerEndpointKernel,hj,↓reduceIte,mul_zero,sum_const_zero] using hh

/-- The final array sum is a lower bound for exact survival probability after
interpreting the integer endpoint kernel. -/
theorem roundedSurvive_bound (S P K N : ℕ) (W caps : ℕ → ℕ) (hS : 0 < S) (hP : 0 < P) :
    scaled S (roundedSurvive S P K W caps N) ≤
      ∑ j : Fin K, forwardMass (zeroInitial K) (integerEndpointKernel S P K W caps) N j := by
  unfold roundedSurvive arrayTotal
  rw [roundedForward_size,scaled_sum,
    ← Fin.sum_univ_eq_sum_range (fun j => scaled S (arrayValue (roundedForward S P K W caps N) j)) K]
  exact sum_le_sum (fun j _ => roundedForward_bound S P K N W caps hS hP j)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BurstSurvival -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

/-- All burst windows, including the empty initial segment and the final
full-time count. Repeated or zero lengths are retained. -/
noncomputable def burstWidths (a : Parameters) (t : ℝ) (u : ℕ → ℝ)
    (i : Fin (a.c+2)) : ℝ :=
  if i = 0 then 0 else if i = Fin.last (a.c+1) then t
  else max 0 (t-max 0 (a.T-u i.val))

def burstCaps (a : Parameters) (i : Fin (a.c+2)) : ℕ :=
  if i = 0 then 0 else if i = Fin.last (a.c+1) then a.k-1
  else a.m+i.val-2

theorem burstWidths_zero (a : Parameters) (t : ℝ) (u : ℕ → ℝ) :
    burstWidths a t u 0 = 0 := by simp [burstWidths]

theorem burstWidths_last (a : Parameters) (t : ℝ) (u : ℕ → ℝ) :
    burstWidths a t u (Fin.last (a.c+1)) = t := by
  simp [burstWidths,Fin.ext_iff]

theorem burstCaps_last (a : Parameters) : burstCaps a (Fin.last (a.c+1)) = a.k-1 := by
  simp [burstCaps,Fin.ext_iff]

theorem burstWidths_bounds (a : Parameters) (t : ℝ) (ht : 0 ≤ t) (u : ℕ → ℝ)
    (i : Fin (a.c+2)) : 0 ≤ burstWidths a t u i ∧ burstWidths a t u i ≤ t := by
  unfold burstWidths
  split_ifs
  · exact ⟨le_rfl,ht⟩
  · exact ⟨ht,le_rfl⟩
  · exact ⟨le_max_left _ _,max_le ht (by linarith [le_max_left (0 : ℝ) (a.T-u i.val)])⟩

theorem burstWidths_monotone (a : Parameters) (t : ℝ) (ht : 0 ≤ t) (u : ℕ → ℝ)
    (hu : MonotoneOn u (Set.Icc 1 a.c)) : Monotone (burstWidths a t u) := by
  intro i j hij
  by_cases hi : i = 0
  · rw [hi,burstWidths_zero]
    exact (burstWidths_bounds a t ht u j).1
  by_cases hj : j = Fin.last (a.c+1)
  · rw [hj,burstWidths_last]
    exact (burstWidths_bounds a t ht u i).2
  have hj0 : j ≠ 0 := by intro hh; subst j; exact hi (le_antisymm hij (Fin.zero_le i))
  have hilast : i ≠ Fin.last (a.c+1) := by
    intro hh
    apply hj
    exact le_antisymm (Fin.le_last j) (hh ▸ hij)
  have hi' : i.val ∈ Set.Icc 1 a.c := by
    have hh := i.isLt
    have hn0 : i.val ≠ 0 := by intro he; exact hi (Fin.ext he)
    have hnlast : i.val ≠ a.c+1 := by intro he; exact hilast (Fin.ext he)
    constructor <;> omega
  have hj' : j.val ∈ Set.Icc 1 a.c := by
    have hh := j.isLt
    have hn0 : j.val ≠ 0 := by intro he; exact hj0 (Fin.ext he)
    have hnlast : j.val ≠ a.c+1 := by intro he; exact hj (Fin.ext he)
    constructor <;> omega
  simp only [burstWidths,hi,hj0,hj,hilast,↓reduceIte]
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl (sub_le_sub_left (hu hi' hj' hij) a.T)) t)

theorem burstCaps_lt (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (i : Fin (a.c+2)) : burstCaps a i < a.k := by
  unfold burstCaps
  split_ifs with hi hj
  · omega
  · omega
  · have hh := i.isLt
    have hnlast : i.val ≠ a.c+1 := by intro he; exact hj (Fin.ext he)
    have hc : a.c = a.k-a.m := rfl
    omega

/-- Clamping an inactive window's left endpoint to t leaves its count empty. -/
theorem windowCount_clamp_left {ell : ℕ} (times : Fin ell → ℝ) (left t : ℝ) :
    windowCount times (t-max 0 (t-left)) t = windowCount times left t := by
  have he : t-max 0 (t-left) = min t left := by
    by_cases h : left ≤ t
    · rw [max_eq_right (by linarith),min_eq_right h]; ring
    · rw [max_eq_left (by linarith),min_eq_left (by linarith)]; ring
  rw [he]
  unfold windowCount
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  by_cases h : left ≤ t
  · rw [min_eq_right h]
  · rw [min_eq_left (le_of_not_ge h)]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The burst complement is precisely the simultaneous cap event used in the
finite recursion, for the actual executed-burst window family. -/
theorem not_burst_iff_caps (a : Parameters) (hm : 1 ≤ a.m) (hk : 1 ≤ a.k)
    (t : ℝ) (u : ℕ → ℝ) {ell : ℕ} (times : Fin ell → ℝ) :
    ¬ Burst a t u times ↔
      ∀ i, trailingProfile (burstWidths a t u) t times i ≤ burstCaps a i := by
  constructor
  · intro h i
    by_cases hi : i = 0
    · subst i
      simp [trailingProfile,burstWidths,burstCaps,windowCount]
    by_cases hj : i = Fin.last (a.c+1)
    · subst i
      have hn : ¬ a.k ≤ windowCount times 0 t := fun hh => h (Or.inr hh)
      simp only [trailingProfile,burstWidths_last,sub_self,burstCaps_last]
      omega
    have hd : i.val ∈ Icc 1 a.c := by
      have hlt := i.isLt
      have hne0 : i.val ≠ 0 := by intro he; exact hi (Fin.ext he)
      have hnelast : i.val ≠ a.c+1 := by intro he; exact hj (Fin.ext he)
      simp only [mem_Icc]
      constructor <;> omega
    have hn : ¬ a.m+i.val-1 ≤ windowCount times (max 0 (a.T-u i.val)) t :=
      fun hh => h (Or.inl ⟨i.val,hd,hh⟩)
    simp only [trailingProfile,burstWidths,burstCaps,hi,hj,↓reduceIte,windowCount_clamp_left]
    have hd0 := (mem_Icc.mp hd).1
    omega
  · intro h hb
    rcases hb with ⟨d,hd,hcount⟩ | hcount
    · have hd0 := (mem_Icc.mp hd).1
      have hdc := (mem_Icc.mp hd).2
      let i : Fin (a.c+2) := ⟨d,by omega⟩
      have hi : i ≠ 0 := by intro hh; have hh' := congrArg Fin.val hh; dsimp [i] at hh'; omega
      have hj : i ≠ Fin.last (a.c+1) := by intro hh; have hh' := congrArg Fin.val hh; dsimp [i] at hh'; omega
      have hh := h i
      simp only [trailingProfile,burstWidths,burstCaps,hi,hj,↓reduceIte,windowCount_clamp_left] at hh
      dsimp [i] at hh
      omega
    · have hh := h (Fin.last (a.c+1))
      simp only [trailingProfile,burstWidths_last,sub_self,burstCaps_last] at hh
      omega

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BurstDynamicProgramming -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Exact complementary probability for the actual burst window family. -/
theorem trailingCap_eq_one_sub_burst (a : Parameters) (hm : 1 ≤ a.m) (hk : 1 ≤ a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (t : ℝ) (u : ℕ → ℝ) :
    trailingCapProbability a.p t (burstWidths a t u) (burstCaps a) = 1-burstProbability a t u := by
  have hi (ell : ℕ) :
      (∫ times : Fin ell → ℝ, if ∀ i, trailingProfile (burstWidths a t u) t times i ≤ burstCaps a i
        then (1 : ℝ) else 0 ∂uniformClocks ell) =
        1-(uniformClocks ell).real {times | Burst a t u times} := by
    have he : (fun times : Fin ell → ℝ =>
        if ∀ i, trailingProfile (burstWidths a t u) t times i ≤ burstCaps a i then (1 : ℝ) else 0) =
        (fun times => 1-(if Burst a t u times then (1 : ℝ) else 0)) := by
      funext times
      have hh := not_burst_iff_caps a hm hk t u times
      split_ifs <;> simp_all
    rw [he,integral_sub (integrable_const _) (burst_indicator_integrable a t u ell),burst_indicator_integral]
    simp
  have hsum : trailingCapProbability a.p t (burstWidths a t u) (burstCaps a) =
      ∑' ell : ℕ, a.p*(1-a.p)^ell*(1-(uniformClocks ell).real {times | Burst a t u times}) := by
    unfold trailingCapProbability profileCapProbability
    apply tsum_congr
    intro ell
    congr 1
    convert! hi ell using 1
    apply integral_congr_ae
    filter_upwards with times
    split_ifs <;> rfl
  rw [hsum]
  simp_rw [mul_sub,mul_one]
  rw [Summable.tsum_sub (geometric_weights a.p hp hp1).summable
    (burstProbability_summable a hp hp1 t u),(geometric_weights a.p hp hp1).tsum_eq]
  rfl

/-- Exact finite dynamic-programming evaluation of the geometric burst union.
The numerical implementation must still supply lower-rounded forward masses. -/
theorem burstProbability_forwardMass (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Icc 1 a.c)) :
    burstProbability a t u = 1-
      ∑ j : Fin a.k, forwardMass (zeroInitial a.k)
        (cappedTransition a.p (burstWidths a t u) (burstCaps a)) (a.c+1) j := by
  have hh := trailing_cap_forwardMass a.p hp hp1 (burstWidths a t u)
    (burstWidths_monotone a t ht0 u hu) (burstWidths_zero a t u) t
    (by rw [burstWidths_last]) ht1 (burstCaps a) a.k (burstCaps_lt a hm hmk)
  rw [trailingCap_eq_one_sub_burst a hm (by omega) hp hp1 t u] at hh
  linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.IntegerWindows -/
section
namespace SubmodularSecretary.InsuredPrice

/-- Truncated integer subtraction represents positive-part subtraction exactly. -/
theorem scaled_nat_sub (S a b : ℕ) (hS : 0 < S) :
    scaled S (a-b) = max 0 (scaled S a-scaled S b) := by
  by_cases h : b ≤ a
  · have hh : scaled S b ≤ scaled S a := div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg S)
    rw [max_eq_right (sub_nonneg.mpr hh)]
    simp only [scaled,Nat.cast_sub h,sub_div]
  · have hh : scaled S a ≤ scaled S b := div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge h)) (Nat.cast_nonneg S)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),max_eq_left (sub_nonpos.mpr hh)]
    simp [scaled]

theorem scaled_le_scaled_iff (S a b : ℕ) (hS : 0 < S) : scaled S a ≤ scaled S b ↔ a ≤ b := by
  unfold scaled
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hS)]
  exact Nat.cast_le

def burstWindowUnits (K m T t : ℕ) (U : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = K-m+1 then t else t-(T-U i)

def burstCapUnits (K m i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = K-m+1 then K-1 else m+i-2

theorem burstWindowUnits_cast (a : Parameters) (S T t : ℕ) (hS : 0 < S)
    (U : ℕ → ℕ) (u : ℕ → ℝ) (hT : scaled S T = a.T)
    (hU : ∀ d, scaled S (U d) = u d) (i : Fin (a.c+2)) :
    scaled S (burstWindowUnits a.k a.m T t U i.val) = burstWidths a (scaled S t) u i := by
  unfold burstWindowUnits burstWidths
  have hi0 : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have hilast : i = Fin.last (a.c+1) ↔ i.val = a.k-a.m+1 := Fin.ext_iff
  simp only [hi0,hilast]
  split_ifs
  · simp [scaled]
  · rfl
  · rw [scaled_nat_sub S _ _ hS,scaled_nat_sub S _ _ hS,hT,hU]

theorem burstCapUnits_eq (a : Parameters) (i : Fin (a.c+2)) :
    burstCapUnits a.k a.m i.val = burstCaps a i := by
  have hi0 : i = 0 ↔ i.val = 0 := Fin.ext_iff
  have hilast : i = Fin.last (a.c+1) ↔ i.val = a.k-a.m+1 := Fin.ext_iff
  simp only [burstCapUnits,burstCaps,hi0,hilast]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RoundedBurst -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- A finite forward computation only depends on its used transition kernels. -/
theorem forwardMass_kernel_congr {α : Type*} [Fintype α] (initial : α → ℝ)
    (W Z : ℕ → α → α → ℝ) (N : ℕ) (h : ∀ n < N, ∀ i j, W n i j = Z n i j) (j : α) :
    forwardMass initial W N j = forwardMass initial Z N j := by
  have main : ∀ N, (∀ n < N, ∀ i j, W n i j = Z n i j) → ∀ j,
      forwardMass initial W N j = forwardMass initial Z N j := by
    intro N
    induction N with
    | zero => intro h j; rfl
    | succ n ih =>
      intro h j
      simp only [forwardMass]
      apply sum_congr rfl
      intro i hi
      rw [ih (fun q hq => h q (by omega)) i,h n (by omega) i j]
  exact main N h j

/-- Soundness of the complete rounded survival computation for the actual
burst union, with explicit integer encodings of all endpoints and caps. -/
theorem burstProbability_rounded (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Icc 1 a.c))
    (S P : ℕ) (hS : 0 < S) (hP : 0 < P) (hPS : P ≤ S) (hpr : scaled S P = a.p)
    (W caps : ℕ → ℕ)
    (hW : ∀ i : Fin (a.c+2), scaled S (W i.val) = burstWidths a t u i)
    (hc : ∀ i : Fin (a.c+2), caps i.val = burstCaps a i) :
    burstProbability a t u ≤ 1-scaled S (roundedSurvive S P a.k W caps (a.c+1)) := by
  have hkernel : ∀ q < a.c+1, ∀ i j : Fin a.k,
      integerEndpointKernel S P a.k W caps q i j =
        cappedTransition a.p (burstWidths a t u) (burstCaps a) q i j := by
    intro q hq i j
    let z : Fin (a.c+1) := ⟨q,hq⟩
    have hA : scaled S (W q) = burstWidths a t u z.castSucc := hW z.castSucc
    have hB : scaled S (W (q+1)) = burstWidths a t u z.succ := hW z.succ
    have hAB : W q ≤ W (q+1) := by
      apply (scaled_le_scaled_iff S _ _ hS).mp
      rw [hA,hB]
      exact burstWidths_monotone a t ht0 u hu (Fin.castSucc_le_succ z)
    have hx : (transitionNumerator S P (W q) (W (q+1)) : ℝ)/
        (transitionDenominator S P (W (q+1)) : ℝ) = windowTransition a.p (burstWidths a t u) z := by
      rw [transition_ratio_scaled _ _ _ _ hS hPS hAB,hpr,hA,hB]
      rfl
    have hcap : caps (q+1) = burstCaps a z.succ := hc z.succ
    simp only [integerEndpointKernel,hx,hcap,cappedTransition,hq,↓reduceDIte]
    rfl
  have hs := roundedSurvive_bound S P a.k (a.c+1) W caps hS hP
  have he (j : Fin a.k) := forwardMass_kernel_congr (zeroInitial a.k)
    (integerEndpointKernel S P a.k W caps)
    (cappedTransition a.p (burstWidths a t u) (burstCaps a)) (a.c+1) hkernel j
  simp_rw [he] at hs
  rw [burstProbability_forwardMass a hm hmk hp hp1 t ht0 ht1 u hu]
  linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Potential -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The exact first moment of the Poisson mass function. -/
theorem poisson_firstMoment_sum (r : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^n /
      (n.factorial : ℝ) * n) (r : ℝ) := by
  let w := fun n : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^n / (n.factorial : ℝ) * n
  have hshift : HasSum (fun n => w (n+1)) (r : ℝ) := by
    convert (hasSum_one_poissonMeasure r).mul_left (r : ℝ) using 1
    · ext n
      dsimp [w]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    · ring
  simpa [w] using hshift.zero_add

theorem poisson_nat_integrable (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  apply integrable_poissonMeasure_iff.mpr
  simpa using (poisson_firstMoment_sum r).summable

theorem poisson_mean (r : ℝ≥0) :
    (∫ n : ℕ, (n : ℝ) ∂poissonMeasure r) = r := by
  rw [integral_poissonMeasure]
  simpa only [smul_eq_mul] using (poisson_firstMoment_sum r).tsum_eq

theorem poisson_positivePart_integrable (r : ℝ≥0) (j c : ℕ) :
    Integrable (fun z : ℕ => max ((j : ℝ) + z - c) 0) (poissonMeasure r) := by
  exact ((integrable_const (j : ℝ)).add (poisson_nat_integrable r) |>.sub
    (integrable_const (c : ℝ))).sup (integrable_const 0)

theorem potential_nonneg (a : Parameters) (t : ℝ) (j : ℕ) :
    0 ≤ potential a t j := integral_nonneg fun z => le_max_right _ _

/-- The discrete derivative of the positive part is the tail indicator. -/
theorem positivePart_jump (j c z : ℕ) :
    max (((j+1 : ℕ) : ℝ) + z - c) 0 - max ((j : ℝ) + z - c) 0 =
      if c-j ≤ z then 1 else 0 := by
  split_ifs with h
  · have hh : c ≤ j + z := by omega
    have hr : (c : ℝ) ≤ (j : ℝ) + z := by exact_mod_cast hh
    push_cast
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have hh : j + 1 + z ≤ c := by omega
    have hr : (j : ℝ) + 1 + z ≤ c := by exact_mod_cast hh
    push_cast
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- `mon:sec:price`: the potential jump is exactly Delta(t,j). -/
theorem potential_jump (a : Parameters) (t : ℝ) (j : ℕ) :
    potential a t (j+1) - potential a t j = delta a t j := by
  let r := (((a.b : ℝ) * (a.T-t)).toNNReal)
  rw [potential, potential, ← integral_sub
    (poisson_positivePart_integrable r (j+1) a.c)
    (poisson_positivePart_integrable r j a.c)]
  calc
    _ = ∫ z : ℕ, (Set.Ici (a.c-j)).indicator (fun _ => (1 : ℝ)) z
        ∂poissonMeasure r := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [positivePart_jump]
      simp [Set.indicator_apply]
    _ = delta a t j := by
      rw [integral_indicator_const _ (by measurability)]
      simp [delta, poissonTail, r]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PotentialDrift -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def tailIndicator (d z : ℕ) : ℝ :=
  (Set.Ici d).indicator (fun _ => 1) z

theorem tailIndicator_integrable (r : ℝ≥0) (d : ℕ) :
    Integrable (tailIndicator d) (poissonMeasure r) :=
  (integrable_const 1).indicator (by measurability)

theorem integral_tailIndicator (r : ℝ≥0) (d : ℕ) :
    (∫ z, tailIndicator d z ∂poissonMeasure r) = poissonTail (r : ℝ) d := by
  simp [tailIndicator, integral_indicator_const, poissonTail]

theorem sum_tailIndicator (d z : ℕ) :
    (∑ q ∈ range d, tailIndicator (q+1) z) = (min d z : ℕ) := by
  have hs : (range d).filter (fun q => q < z) = range (min d z) := by
    ext q
    simp only [mem_filter, mem_range, lt_min_iff]
  simp [tailIndicator, Set.indicator_apply, hs]

theorem positivePart_tail_sum (j c z : ℕ) :
    max ((j : ℝ) + z - c) 0 = (z : ℝ) + ((j-c : ℕ) : ℝ) -
      ∑ q ∈ range (c-j), tailIndicator (q+1) z := by
  rw [sum_tailIndicator]
  by_cases hj : j ≤ c
  · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero]
    by_cases hz : z ≤ c-j
    · rw [min_eq_right hz]
      have h : (j : ℝ) + z ≤ c := by exact_mod_cast (by omega : j+z ≤ c)
      rw [max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by omega : c-j ≤ z), Nat.cast_sub hj]
      have h : (c : ℝ) ≤ (j : ℝ) + z := by exact_mod_cast (by omega : c ≤ j+z)
      rw [max_eq_left (by linarith)]
      ring
  · have hj' : c ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le hj', Nat.zero_min, Nat.cast_zero, Nat.cast_sub hj']
    have h : (c : ℝ) ≤ (j : ℝ) + z := by exact_mod_cast (by omega : c ≤ j+z)
    rw [max_eq_left (by linarith)]
    ring

/-- A finite expression for the expectation of the positive part, obtained by
integrating the exact identity Z-min(Z,d). This avoids differentiating an
infinite series of unbounded random variables. -/
theorem poisson_positivePart_formula (r : ℝ≥0) (j c : ℕ) :
    (∫ z : ℕ, max ((j : ℝ) + z - c) 0 ∂poissonMeasure r) =
      (r : ℝ) + ((j-c : ℕ) : ℝ) - ∑ q ∈ range (c-j), poissonTail (r : ℝ) (q+1) := by
  simp_rw [positivePart_tail_sum]
  have hbase : Integrable (fun z : ℕ => (z : ℝ) + ((j-c : ℕ) : ℝ))
      (poissonMeasure r) := (poisson_nat_integrable r).add (integrable_const _)
  have hsum : Integrable (fun z : ℕ => ∑ q ∈ range (c-j), tailIndicator (q+1) z)
      (poissonMeasure r) := integrable_finsetSum _
        (fun q _ => tailIndicator_integrable r (q+1))
  rw [integral_sub hbase hsum,
    integral_add (poisson_nat_integrable r) (integrable_const ((j-c : ℕ) : ℝ)),
    poisson_mean, integral_const, integral_finsetSum _
      (fun q _ => tailIndicator_integrable r (q+1))]
  simp [integral_tailIndicator]

noncomputable def potentialExpr (j c : ℕ) (x : ℝ) : ℝ :=
  x + ((j-c : ℕ) : ℝ) - ∑ q ∈ range (c-j), tailExpr (q+1) x

theorem potential_eq_expr (a : Parameters) (t : ℝ) (j : ℕ) (ht : t ≤ a.T) :
    potential a t j = potentialExpr j a.c ((a.b : ℝ) * (a.T-t)) := by
  have hmu : 0 ≤ (a.b : ℝ) * (a.T-t) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht)
  rw [potential, poisson_positivePart_formula, Real.coe_toNNReal _ hmu]
  simp_rw [poissonTail_eq _ hmu]
  rfl

/-- The derivative in the mean equals the corresponding Poisson tail. -/
theorem hasDerivAt_potentialExpr (j c : ℕ) (x : ℝ) :
    HasDerivAt (potentialExpr j c) (tailExpr (c-j) x) x := by
  have hs := HasDerivAt.fun_sum (u := range (c-j))
    (fun q _ => hasDerivAt_tailExpr q x)
  have h := ((hasDerivAt_id x).add_const ((j-c : ℕ) : ℝ)).sub hs
  convert h using 1
  · rfl
  · simp only [tailExpr, mul_sum, mul_div_assoc]

/-- `mon:thm:insured`, potential paragraph: d/dt phi(t,j) = -b Delta(t,j).
The within derivative also covers the terminal endpoint T. -/
theorem potential_time_derivative (a : Parameters) (t : ℝ) (j : ℕ) (ht : t ≤ a.T) :
    HasDerivWithinAt (fun v => potential a v j) (-(a.b : ℝ) * delta a t j)
      (Set.Iic a.T) t := by
  have hin := ((hasDerivAt_const t a.T).sub (hasDerivAt_id t)).const_mul (a.b : ℝ)
  have h := (hasDerivAt_potentialExpr j a.c ((a.b : ℝ) * (a.T-t))).comp t hin
  have hmu : 0 ≤ (a.b : ℝ) * (a.T-t) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht)
  have hder : HasDerivAt (fun v => potentialExpr j a.c ((a.b : ℝ) * (a.T-v)))
      (-(a.b : ℝ) * delta a t j) t := by
    convert h using 1
    all_goals first | rfl | (simp only [delta, poissonTail_eq _ hmu]; ring)
  exact hder.hasDerivWithinAt.congr_of_mem
    (fun v hv => potential_eq_expr a v j hv) ht

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.TailFiniteBound -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def poissonMass (d : ℕ) (x : ℝ) : ℝ := Real.exp (-x)*x^d/(d.factorial : ℝ)

theorem poissonMass_nonneg (d : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ poissonMass d x := by
  unfold poissonMass
  positivity

theorem poissonMass_succ (d : ℕ) (x : ℝ) :
    poissonMass (d+1) x = poissonMass d x*x/(d+1) := by
  unfold poissonMass
  rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hd : (d.factorial : ℝ) ≠ 0 := by positivity
  have hd1 : (d : ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

theorem tailExpr_mass_sum (d L : ℕ) (x : ℝ) :
    tailExpr d x = tailExpr (d+L) x + ∑ l ∈ range L, poissonMass (d+l) x := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,show d+(L+1) = (d+L)+1 by omega,tailExpr_succ]
    change tailExpr d x = tailExpr (d+L) x-poissonMass (d+L) x + _
    rw [ih]
    ring

theorem poissonMass_product (d L : ℕ) (x : ℝ) :
    poissonMass (d+L) x = poissonMass d x * ∏ i ∈ range L, x/((d+i+1 : ℕ) : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [show d+(L+1) = (d+L)+1 by omega,poissonMass_succ,prod_range_succ,ih]
    push_cast
    ring

/-- Any finite initial portion of a Poisson tail gives a rigorous lower bound
relative to the preceding point mass. -/
theorem tailExpr_lower_ratio_sum (d L : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    poissonMass d x * (∑ l ∈ range L, ∏ i ∈ range (l+1), x/((d+i+1 : ℕ) : ℝ)) ≤
      tailExpr (d+1) x := by
  have htail : 0 ≤ tailExpr (d+1+L) x := by
    rw [← poissonTail_eq x hx]
    exact poissonTail_nonneg _ _
  rw [tailExpr_mass_sum (d+1) L x]
  have he : (∑ l ∈ range L, poissonMass (d+1+l) x) =
      poissonMass d x * (∑ l ∈ range L, ∏ i ∈ range (l+1), x/((d+i+1 : ℕ) : ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    rw [show d+1+l = d+(l+1) by omega,poissonMass_product]
  rw [he]
  linarith

/-- Finite ratio products certify a uniform logarithmic derivative bound,
without summing an infinite hazard series or assuming its convergence. -/
theorem tail_boundary_le_of_finite_ratios (d L : ℕ) (x η : ℝ) (hx : 0 ≤ x)
    (τ : ℕ → ℝ) (hτ : ∀ i < L, 0 ≤ τ i)
    (hratio : ∀ i < L, τ i ≤ x/((d+i+1 : ℕ) : ℝ))
    (hη : 0 ≤ η) (hSigma : 1 ≤ η*(∑ l ∈ range L, ∏ i ∈ range (l+1), τ i)) :
    poissonMass d x ≤ η*tailExpr (d+1) x := by
  have hs : (∑ l ∈ range L, ∏ i ∈ range (l+1), τ i) ≤
      ∑ l ∈ range L, ∏ i ∈ range (l+1), x/((d+i+1 : ℕ) : ℝ) := by
    apply sum_le_sum
    intro l hl
    apply prod_le_prod₀
    · intro i hi
      exact hτ i (by have := mem_range.mp hl; have := mem_range.mp hi; omega)
    · intro i hi
      exact hratio i (by have := mem_range.mp hl; have := mem_range.mp hi; omega)
  have hm := poissonMass_nonneg d x hx
  have ht := (mul_le_mul_of_nonneg_left hs hm).trans (tailExpr_lower_ratio_sum d L x hx)
  have h₁ := mul_le_mul_of_nonneg_left ht hη
  have h₂ := mul_le_mul_of_nonneg_left hSigma hm
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.TailGrowth -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem hasDerivAt_decay_tail (d : ℕ) (μ η t : ℝ) :
    HasDerivAt (fun u => Real.exp (-(η*u))*tailExpr (d+1) (μ+u))
      (Real.exp (-(η*t))*(poissonMass d (μ+t)-η*tailExpr (d+1) (μ+t))) t := by
  have he := (Real.hasDerivAt_exp (-(η*t))).comp t (((hasDerivAt_id t).const_mul η).neg)
  have ht := (hasDerivAt_tailExpr d (μ+t)).comp t ((hasDerivAt_id t).const_add μ)
  convert he.mul ht using 1
  · funext u
    rfl
  · dsimp [poissonMass]
    ring

/-- An explicit derivative bound gives the exponential growth comparison used
in `mon:lem:mono`; no logarithm of a vanishing tail is taken. -/
theorem tail_growth_bound (d : ℕ) (μ η T : ℝ) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Set.Icc 0 T, poissonMass d (μ+t) ≤ η*tailExpr (d+1) (μ+t))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    tailExpr (d+1) (μ+t) ≤ tailExpr (d+1) μ * Real.exp (η*t) := by
  have hmono : AntitoneOn (fun u => Real.exp (-(η*u))*tailExpr (d+1) (μ+u)) (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)).mul
        ((continuous_tailExpr _).comp (continuous_const.add continuous_id))).continuousOn
    · intro u hu
      exact (hasDerivAt_decay_tail d μ η u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hasDerivAt_decay_tail d μ η u).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hbound u (interior_subset hu)))
  have h := hmono ⟨le_rfl,hT⟩ ht ht.1
  simp only [mul_zero,neg_zero,Real.exp_zero,add_zero,one_mul] at h
  have hh : tailExpr (d+1) (μ+t) ≤ tailExpr (d+1) μ / Real.exp (-(η*t)) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)
  simpa only [Real.exp_neg,div_inv_eq_mul] using hh

theorem potentialExpr_threshold_succ (c : ℕ) (μ : ℝ) :
    potentialExpr 0 (c+1) μ = potentialExpr 0 c μ-tailExpr (c+1) μ := by
  simp only [potentialExpr,Nat.zero_sub,Nat.sub_zero,Nat.cast_zero,add_zero,sum_range_succ]
  ring

/-- Exact adjacent-budget difference before imposing any certificate bounds. -/
theorem overshoot_step_difference (c : ℕ) (μ T : ℝ) :
    potentialExpr 0 (c+1) (μ+T)-potentialExpr 0 c μ =
      (∫ t in 0..T, tailExpr (c+1) (μ+t))-tailExpr (c+1) μ := by
  have hd (t : ℝ) : HasDerivAt (fun t => potentialExpr 0 (c+1) (μ+t))
      (tailExpr (c+1) (μ+t)) t := by
    simpa only [Nat.sub_zero,mul_one,Function.comp_def] using
      (hasDerivAt_potentialExpr 0 (c+1) (μ+t)).comp t ((hasDerivAt_id t).const_add μ)
  have hi : IntervalIntegrable (fun t => tailExpr (c+1) (μ+t)) volume 0 T :=
    ((continuous_tailExpr _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
  rw [add_zero,potentialExpr_threshold_succ c μ]
  ring

/-- Analytic one-step overshoot decrease, certified by a boundary-mass ratio
and `exp(ηT) ≤ 1+η`. The finite ratio certificate is supplied separately. -/
theorem overshoot_step_nonincreasing (c : ℕ) (μ T η : ℝ) (hμ : 0 ≤ μ)
    (hT : 0 ≤ T) (hη : 0 < η) (hexp : Real.exp (η*T) ≤ 1+η)
    (hbound : ∀ t ∈ Set.Icc 0 T, poissonMass c (μ+t) ≤ η*tailExpr (c+1) (μ+t)) :
    potentialExpr 0 (c+1) (μ+T) ≤ potentialExpr 0 c μ := by
  have htail : 0 ≤ tailExpr (c+1) μ := by
    rw [← poissonTail_eq μ hμ]
    exact poissonTail_nonneg _ _
  have hi : IntervalIntegrable (fun t => tailExpr (c+1) (μ+t)) volume 0 T :=
    ((continuous_tailExpr _).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  have hiexp : IntervalIntegrable (fun t => tailExpr (c+1) μ*Real.exp (η*t)) volume 0 T :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hT hi hiexp (tail_growth_bound c μ η T hT hbound)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hη.ne',integral_exp] at h
  simp only [mul_zero,Real.exp_zero,smul_eq_mul] at h
  have hfrac : η⁻¹*(Real.exp (η*T)-1) ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_one hη]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hfrac htail
  have hdiff := overshoot_step_difference c μ T
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.FixedPointExponential -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Taylor terms, rounded down after every multiplication and division. -/
def expTermDn (S X : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => mulDn S (expTermDn S X n) X/(n+1)

/-- Taylor terms, rounded up after every multiplication and division. -/
def expTermUp (S X : ℕ) : ℕ → ℕ
  | 0 => S
  | n+1 => mulUp S (expTermUp S X n) X ⌈/⌉ (n+1)

def expSumDn (S X N : ℕ) : ℕ := ∑ j ∈ range N, expTermDn S X j

def expSumUp (S X N : ℕ) : ℕ := ∑ j ∈ range N, expTermUp S X j

theorem exp_term_step (x : ℝ) (n : ℕ) :
    (x^n/(n.factorial : ℝ))*x/((n+1 : ℕ) : ℝ) = x^(n+1)/((n+1).factorial : ℝ) := by
  simp only [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

theorem expTermDn_le (S X n : ℕ) (hS : 0 < S) :
    scaled S (expTermDn S X n) ≤ (scaled S X)^n/(n.factorial : ℝ) := by
  induction n with
  | zero => simp [expTermDn,scaled_self S hS]
  | succ n ih =>
    calc
      scaled S (expTermDn S X (n+1)) ≤ scaled S (mulDn S (expTermDn S X n) X)/((n+1 : ℕ) : ℝ) :=
        scaled_div_natDn _ _ _
      _ ≤ (scaled S (expTermDn S X n)*scaled S X)/((n+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (scaled_mulDn _ _ _) (Nat.cast_nonneg _)
      _ ≤ ((scaled S X)^n/(n.factorial : ℝ)*scaled S X)/((n+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (scaled_nonneg _ _)) (Nat.cast_nonneg _)
      _ = _ := exp_term_step _ _

theorem le_expTermUp (S X n : ℕ) (hS : 0 < S) :
    (scaled S X)^n/(n.factorial : ℝ) ≤ scaled S (expTermUp S X n) := by
  induction n with
  | zero => simp [expTermUp,scaled_self S hS]
  | succ n ih =>
    rw [← exp_term_step]
    calc
      ((scaled S X)^n/(n.factorial : ℝ)*scaled S X)/((n+1 : ℕ) : ℝ) ≤
          (scaled S (expTermUp S X n)*scaled S X)/((n+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ih (scaled_nonneg _ _)) (Nat.cast_nonneg _)
      _ ≤ scaled S (mulUp S (expTermUp S X n) X)/((n+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (scaled_mulUp _ _ _ hS) (Nat.cast_nonneg _)
      _ ≤ scaled S (expTermUp S X (n+1)) := scaled_div_natUp _ _ _ (Nat.succ_pos _)

/-- Any finite lower Taylor sum is a sound exponential lower bound, for
arbitrary nonnegative arguments; no stopping tolerance is trusted. -/
theorem expSumDn_le_exp (S X N : ℕ) (hS : 0 < S) :
    scaled S (expSumDn S X N) ≤ Real.exp (scaled S X) := by
  unfold expSumDn
  rw [scaled_sum]
  exact (sum_le_sum (fun j _ => expTermDn_le S X j hS)).trans
    (Real.sum_le_exp_of_nonneg (scaled_nonneg S X) N)

theorem sum_le_expSumUp (S X N : ℕ) (hS : 0 < S) :
    (∑ j ∈ range N, (scaled S X)^j/(j.factorial : ℝ)) ≤ scaled S (expSumUp S X N) := by
  unfold expSumUp
  rw [scaled_sum]
  exact sum_le_sum (fun j _ => le_expTermUp S X j hS)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.FinitePoissonBounds -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def weightedExpSum (c : ℕ) (μ : ℝ) : ℝ :=
  ∑ j ∈ range c, ((c-j : ℕ) : ℝ)*μ^j/(j.factorial : ℝ)

theorem weightedExpSum_succ (c : ℕ) (μ : ℝ) :
    weightedExpSum (c+1) μ = weightedExpSum c μ + ∑ j ∈ range (c+1), μ^j/(j.factorial : ℝ) := by
  unfold weightedExpSum
  rw [sum_range_succ,sum_range_succ]
  have he : (∑ j ∈ range c, (((c+1-j : ℕ) : ℝ)*μ^j/(j.factorial : ℝ))) =
      (∑ j ∈ range c, (((c-j : ℕ) : ℝ)*μ^j/(j.factorial : ℝ))) +
        ∑ j ∈ range c, μ^j/(j.factorial : ℝ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hn : c+1-j = (c-j)+1 := by have := mem_range.mp hj; omega
    rw [hn,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  simp only [Nat.add_sub_cancel_left,Nat.cast_one,one_mul]
  ring

/-- A finite lower-tail expression for the Poisson positive part.
This avoids an infinite-tail estimate in the numerical cost certificate. -/
theorem potentialExpr_finite (c : ℕ) (μ : ℝ) :
    potentialExpr 0 c μ = μ-(c : ℝ)+Real.exp (-μ)*weightedExpSum c μ := by
  induction c with
  | zero => simp [potentialExpr,weightedExpSum]
  | succ c ih =>
    rw [potentialExpr_threshold_succ,ih,weightedExpSum_succ]
    unfold tailExpr
    push_cast
    ring

def weightedExpSumUp (S X c : ℕ) : ℕ := ∑ j ∈ range c, (c-j)*expTermUp S X j

theorem weightedExpSum_le_up (S X c : ℕ) (hS : 0 < S) :
    weightedExpSum c (scaled S X) ≤ scaled S (weightedExpSumUp S X c) := by
  unfold weightedExpSum weightedExpSumUp
  rw [scaled_sum]
  apply sum_le_sum
  intro j hj
  have hh := mul_le_mul_of_nonneg_left (le_expTermUp S X j hS) (Nat.cast_nonneg (c-j) : (0 : ℝ) ≤ (c-j : ℕ))
  simpa only [scaled,Nat.cast_mul,mul_div_assoc] using hh

/-- CDF upper certificate using only a finite Taylor lower bound for exp and
upper-rounded polynomial terms. No Stirling approximation is used. -/
theorem poisson_cdf_fixedPoint (S X d N : ℕ) (hS : 0 < S) (hE : 0 < expSumDn S X N) :
    1-tailExpr d (scaled S X) ≤
      scaled S (divUp S (expSumUp S X d) (expSumDn S X N)) := by
  have hden : 0 < scaled S (expSumDn S X N) := by unfold scaled; positivity
  have hpoly : 0 ≤ ∑ j ∈ range d, (scaled S X)^j/(j.factorial : ℝ) :=
    sum_nonneg (fun _ _ => by unfold scaled; positivity)
  calc
    1-tailExpr d (scaled S X) =
        (∑ j ∈ range d, (scaled S X)^j/(j.factorial : ℝ))/Real.exp (scaled S X) := by
      rw [tailExpr,Real.exp_neg]
      ring
    _ ≤ scaled S (expSumUp S X d)/scaled S (expSumDn S X N) :=
      div_le_div₀ (scaled_nonneg _ _) (sum_le_expSumUp S X d hS) hden (expSumDn_le_exp S X N hS)
    _ ≤ _ := scaled_divUp _ _ _ hS hE

/-- H3 base-budget cost bound with a completely finite arithmetic certificate. -/
theorem potential_fixedPoint (S X c N : ℕ) (hS : 0 < S) (hE : 0 < expSumDn S X N) :
    potentialExpr 0 c (scaled S X) ≤ scaled S X-(c : ℝ)+
      scaled S (divUp S (weightedExpSumUp S X c) (expSumDn S X N)) := by
  have hden : 0 < scaled S (expSumDn S X N) := by unfold scaled; positivity
  have hpoly : 0 ≤ weightedExpSum c (scaled S X) := by
    unfold weightedExpSum
    exact sum_nonneg (fun _ _ => by unfold scaled; positivity)
  rw [potentialExpr_finite]
  apply add_le_add_right
  calc
    Real.exp (-scaled S X)*weightedExpSum c (scaled S X) =
        weightedExpSum c (scaled S X)/Real.exp (scaled S X) := by rw [Real.exp_neg]; ring
    _ ≤ scaled S (weightedExpSumUp S X c)/scaled S (expSumDn S X N) :=
      div_le_div₀ (scaled_nonneg _ _) (weightedExpSum_le_up S X c hS) hden (expSumDn_le_exp S X N hS)
    _ ≤ _ := scaled_divUp _ _ _ hS hE

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.FastPoissonArithmetic -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Linear-time implementation of the lower Taylor sum, retaining the current
term and accumulated sum. The equalities below justify the implementation. -/
def expLowerState (S X : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S,0)
  | n+1 => let z := expLowerState S X n
           (mulDn S z.1 X/(n+1), z.2+z.1)

def expLowerFast (S X N : ℕ) : ℕ := (expLowerState S X N).2

theorem expLowerState_correct (S X N : ℕ) :
    (expLowerState S X N).1 = expTermDn S X N ∧
    (expLowerState S X N).2 = expSumDn S X N := by
  induction N with
  | zero => simp [expLowerState,expTermDn,expSumDn]
  | succ n ih =>
    simp only [expLowerState,ih.1,ih.2,expTermDn,expSumDn,sum_range_succ,Prod.fst,Prod.snd]
    simp

theorem expLowerFast_eq (S X N : ℕ) : expLowerFast S X N = expSumDn S X N :=
  (expLowerState_correct S X N).2

/-- Linear-time upper polynomial, with arbitrary nonnegative integer weights. -/
def weightedUpperState (S X : ℕ) (weight : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (S,0)
  | n+1 => let z := weightedUpperState S X weight n
           (mulUp S z.1 X ⌈/⌉ (n+1), z.2+weight n*z.1)

def weightedUpperFast (S X : ℕ) (weight : ℕ → ℕ) (N : ℕ) : ℕ :=
  (weightedUpperState S X weight N).2

theorem weightedUpperState_correct (S X : ℕ) (weight : ℕ → ℕ) (N : ℕ) :
    (weightedUpperState S X weight N).1 = expTermUp S X N ∧
    (weightedUpperState S X weight N).2 = ∑ j ∈ range N, weight j*expTermUp S X j := by
  induction N with
  | zero => simp [weightedUpperState,expTermUp]
  | succ n ih =>
    simp only [weightedUpperState,ih.1,ih.2,expTermUp,sum_range_succ,Prod.fst,Prod.snd]
    simp

theorem weightedUpperFast_cost (S X c : ℕ) :
    weightedUpperFast S X (fun j => c-j) c = weightedExpSumUp S X c :=
  (weightedUpperState_correct S X (fun j => c-j) c).2

theorem weightedUpperFast_cdf (S X d : ℕ) :
    weightedUpperFast S X (fun _ => 1) d = expSumUp S X d := by
  have hh := (weightedUpperState_correct S X (fun _ => 1) d).2
  simpa only [weightedUpperFast,one_mul,expSumUp] using hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ReleaseCertificate -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Upper bound for exp(-u) from an independently checked finite lower sum. -/
theorem exp_neg_fixedPoint (S U N : ℕ) (hS : 0 < S) (hE : 0 < expSumDn S U N) :
    Real.exp (-scaled S U) ≤ scaled S (divUp S S (expSumDn S U N)) := by
  have hden : 0 < scaled S (expSumDn S U N) := by unfold scaled; positivity
  calc
    Real.exp (-scaled S U) = 1/Real.exp (scaled S U) := by rw [Real.exp_neg,one_div]
    _ ≤ scaled S S/scaled S (expSumDn S U N) :=
      div_le_div₀ (scaled_nonneg _ _) (by rw [scaled_self S hS]) hden (expSumDn_le_exp S U N hS)
    _ ≤ _ := scaled_divUp _ _ _ hS hE

/-- Finite H4 certificate: the sum of upper bounds for the lower Poisson tail
and exp(-u) is at most one, so the release root has already been reached. -/
theorem release_fixedPoint (S U b d Nu Nm : ℕ) (hS : 0 < S)
    (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hu : 0 < expSumDn S U Nu) (hm : 0 < expSumDn S (b*U) Nm)
    (hcheck : divUp S (expSumUp S (b*U) d) (expSumDn S (b*U) Nm) +
      divUp S S (expSumDn S U Nu) ≤ S) :
    release b d ≤ scaled S U := by
  apply (release_le_iff b d hb hd _ (scaled_nonneg S U)).mpr
  have hμ : (b : ℝ)*scaled S U = scaled S (b*U) := by simp [scaled,Nat.cast_mul,mul_div_assoc]
  have htail := poisson_cdf_fixedPoint S (b*U) d Nm hS hm
  have hexp := exp_neg_fixedPoint S U Nu hS hu
  have hc : scaled S (divUp S (expSumUp S (b*U) d) (expSumDn S (b*U) Nm)) +
      scaled S (divUp S S (expSumDn S U Nu)) ≤ 1 := by
    rw [← scaled_add,← scaled_self S hS]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcheck) (Nat.cast_nonneg S)
  have he : Real.exp (-scaled S U) ≤ tailExpr d (scaled S (b*U)) := by linarith
  have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (scaled S U)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at hh
  unfold releaseFunction
  rw [poissonTail_eq _ (mul_nonneg (Nat.cast_nonneg _) (scaled_nonneg S U)),hμ]
  exact hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RiemannCertificate -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Soundness of a right-endpoint upper sum on an arbitrary finite grid.
No uniform spacing or limiting numerical argument is assumed. -/
theorem monotone_integral_upper_sum (f : ℝ → ℝ) (hf : Monotone f)
    (x : ℕ → ℝ) (N : ℕ) (hx : ∀ i < N, x i ≤ x (i+1)) :
    (∫ t in x 0..x N, f t) ≤ ∑ i ∈ range N, (x (i+1)-x i)*f (x (i+1)) := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals
    (a := x) (n := N) (fun i hi => hf.intervalIntegrable)]
  apply sum_le_sum
  intro i hi
  have h := intervalIntegral.integral_mono_on (μ := volume) (hx i (mem_range.mp hi))
    hf.intervalIntegrable (intervalIntegrable_const (c := f (x (i+1))))
    (fun t ht => hf ht.2)
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using h

/-- The finite upper-Riemann step (H5) of the insured-price certificate. Each
endpoint bound is explicit; this lemma does not claim it has been checked. -/
theorem burstLoss_le_grid (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (u : ℕ → ℝ) (x Q : ℕ → ℝ) (N : ℕ) (hx0 : x 0 = 0) (hxN : x N = a.T)
    (hx : ∀ i < N, x i ≤ x (i+1))
    (hQ : ∀ i < N, Real.exp (x (i+1)-a.T)*burstProbability a (x (i+1)) u ≤ Q i) :
    burstLoss a u ≤ ∑ i ∈ range N, (x (i+1)-x i)*Q i := by
  have h := monotone_integral_upper_sum _ (burst_integrand_monotone a hp hp1 u) x N hx
  rw [hx0,hxN] at h
  apply h.trans
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hQ i (mem_range.mp hi))
    (sub_nonneg.mpr (hx i (mem_range.mp hi)))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RoundedLoss -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

theorem expSumDn_pos (S X N : ℕ) (hS : 0 < S) (hN : 0 < N) : 0 < expSumDn S X N := by
  have hh : expTermDn S X 0 ≤ expSumDn S X N :=
    single_le_sum (fun j _ => Nat.zero_le _) (mem_range.mpr hN)
  exact hS.trans_le hh

def burstUpperUnits (S P K m T t : ℕ) (U : ℕ → ℕ) : ℕ :=
  S-roundedSurvive S P K (burstWindowUnits K m T t U) (burstCapUnits K m) (K-m+1)

def burstWeightUnits (S P K m T t : ℕ) (U : ℕ → ℕ) : ℕ :=
  mulUp S (divUp S S (expLowerFast S (T-t) 203)) (burstUpperUnits S P K m T t U)

def burstLossUnits (S P K m T G : ℕ) (U grid : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range G, mulUp S (grid (i+1)-grid i) (burstWeightUnits S P K m T (grid (i+1)) U)

theorem burstProbability_fixedPoint (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Icc 1 a.c))
    (S P T t : ℕ) (hS : 0 < S) (hP : 0 < P) (hPS : P ≤ S)
    (hpr : scaled S P = a.p) (hT : scaled S T = a.T) (ht : scaled S t ≤ 1)
    (U : ℕ → ℕ) (hU : ∀ d, scaled S (U d) = u d) :
    burstProbability a (scaled S t) u ≤ scaled S (burstUpperUnits S P a.k a.m T t U) := by
  have hh := burstProbability_rounded a hm hmk hp hp1 (scaled S t) (scaled_nonneg _ _) ht u hu
    S P hS hP hPS hpr (burstWindowUnits a.k a.m T t U) (burstCapUnits a.k a.m)
    (burstWindowUnits_cast a S T t hS U u hT hU) (burstCapUnits_eq a)
  unfold burstUpperUnits
  rw [scaled_nat_sub S _ _ hS,scaled_self S hS]
  exact hh.trans (le_max_right _ _)

theorem burstWeight_fixedPoint (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (hT1 : a.T ≤ 1)
    (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Icc 1 a.c))
    (S P T t : ℕ) (hS : 0 < S) (hP : 0 < P) (hPS : P ≤ S)
    (hpr : scaled S P = a.p) (hT : scaled S T = a.T) (htt : t ≤ T)
    (U : ℕ → ℕ) (hU : ∀ d, scaled S (U d) = u d) :
    Real.exp (scaled S t-a.T)*burstProbability a (scaled S t) u ≤
      scaled S (burstWeightUnits S P a.k a.m T t U) := by
  have hdiff : scaled S (T-t) = a.T-scaled S t := by
    rw [← hT]
    simp only [scaled,Nat.cast_sub htt,sub_div]
  have he := exp_neg_fixedPoint S (T-t) 203 hS (expSumDn_pos S (T-t) 203 hS (by norm_num))
  rw [hdiff,neg_sub] at he
  rw [← expLowerFast_eq] at he
  have ht : scaled S t ≤ 1 := by
    have hh := (scaled_le_scaled_iff S t T hS).mpr htt
    rw [hT] at hh
    exact hh.trans hT1
  have hq := burstProbability_fixedPoint a hm hmk hp hp1 u hu S P T t hS hP hPS hpr hT ht U hU
  have hh := mul_le_mul he hq (burstProbability_nonneg a hp.le hp1.le _ _) (scaled_nonneg _ _)
  exact hh.trans (scaled_mulUp _ _ _ hS)

/-- Full H5 arithmetic soundness, from exact integer endpoints and grid order
to an upper bound on the actual integrated burst loss. -/
theorem burstLoss_fixedPoint (a : Parameters) (hm : 1 ≤ a.m) (hmk : a.m < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (hT1 : a.T ≤ 1)
    (u : ℕ → ℝ) (hu : MonotoneOn u (Set.Icc 1 a.c))
    (S P T G : ℕ) (hS : 0 < S) (hP : 0 < P) (hPS : P ≤ S)
    (hpr : scaled S P = a.p) (hT : scaled S T = a.T)
    (U grid : ℕ → ℕ) (hU : ∀ d, scaled S (U d) = u d)
    (hg0 : grid 0 = 0) (hgG : grid G = T) (hg : Monotone grid) :
    burstLoss a u ≤ scaled S (burstLossUnits S P a.k a.m T G U grid) := by
  have hbound := burstLoss_le_grid a hp hp1 u (fun i => scaled S (grid i))
    (fun i => scaled S (burstWeightUnits S P a.k a.m T (grid (i+1)) U)) G
    (by rw [hg0]; simp [scaled]) (by rw [hgG,hT])
    (fun i hi => (scaled_le_scaled_iff S _ _ hS).mpr (hg (by omega)))
    (fun i hi => burstWeight_fixedPoint a hm hmk hp hp1 hT1 u hu S P T (grid (i+1))
      hS hP hPS hpr hT (by rw [← hgG]; exact hg (by omega)) U hU)
  apply hbound.trans
  unfold burstLossUnits
  rw [scaled_sum]
  apply sum_le_sum
  intro i hi
  have hdiff : scaled S (grid (i+1))-scaled S (grid i) = scaled S (grid (i+1)-grid i) := by
    simp only [scaled,Nat.cast_sub (hg (by omega : i ≤ i+1)),sub_div]
  rw [hdiff]
  exact scaled_mulUp _ _ _ hS

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.InsuranceData -/
section
namespace SubmodularSecretary.InsuredPrice

/-- Proposed rational insurance values, generated with exact arithmetic.
Their finite inequalities and analytic interpretation are proved separately. -/
def rowInsurance (r : Row) : ℚ :=
  match r.K with
  | 22 => 66035940206732469 / 1000000000000000000
  | _ => 0

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowCostCheck -/
section
namespace SubmodularSecretary.InsuredPrice

/-- Fixed-point precision used for finite numerical certificates. -/
def certificateScale : ℕ := 10^50

def rowMeanUnits (r : Row) : ℕ :=
  (((r.K-r.s : ℕ) : ℚ)*r.T*(certificateScale : ℚ)).num.toNat

def rowTaylorLength (r : Row) : ℕ := 200+3*(rowMeanUnits r/certificateScale+1)

def rowExpLower (r : Row) : ℕ := expLowerFast certificateScale (rowMeanUnits r) (rowTaylorLength r)

def rowWeightedUpper (r : Row) : ℕ :=
  weightedUpperFast certificateScale (rowMeanUnits r) (fun j => r.K-r.m-j) (r.K-r.m)

def rowCostBound (r : Row) : ℚ :=
  (rowMeanUnits r : ℚ)/certificateScale-((r.K-r.m : ℕ) : ℚ)+
    (divUp certificateScale (rowWeightedUpper r) (rowExpLower r) : ℚ)/certificateScale

/-- Closed finite arithmetic check; it has no analytic or probabilistic claims. -/
def rowCostCheck (r : Row) : Bool := decide (
  ((r.K-r.s : ℕ) : ℚ)*r.T = (rowMeanUnits r : ℚ)/certificateScale ∧
  0 < rowExpLower r ∧ rowCostBound r ≤ rowInsurance r)

/-- Finite H3 arithmetic for the selected row. This is the sole native computation
in the cost proof; its `Lean.ofReduceBool` dependency is recorded in STATUS. -/
theorem rows_cost_checks : rows.all rowCostCheck = true := by
  native_decide

theorem rowCostCheck_spec (r : Row) (hr : r ∈ rows) :
    ((r.K-r.s : ℕ) : ℚ)*r.T = (rowMeanUnits r : ℚ)/certificateScale ∧
    0 < rowExpLower r ∧ rowCostBound r ≤ rowInsurance r := by
  have h := List.all_eq_true.mp rows_cost_checks r hr
  exact of_decide_eq_true h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ReleaseData -/
section
namespace SubmodularSecretary.InsuredPrice

/-- Proposed release times in units of 10^-12; verified separately in Lean. -/
def releaseUnits (r : Row) : List ℕ :=
  match r.K with
  | 22 => [116280518762, 173418257855, 224698038448, 273261415921, 320200145254, 366039639978, 411078227473, 455503478693, 499441918042, 542983324132, 586193976300, 629124308820, 671813705854, 697400000000, 697400000000, 697400000000, 697400000000, 697400000000, 697400000000, 697400000000]
  | _ => []

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowReleaseCheck -/
section
namespace SubmodularSecretary.InsuredPrice

def releaseScale : ℕ := 10^12

def releaseFullUnits (u : ℕ) : ℕ := u*(certificateScale/releaseScale)

def releaseExpLower (u : ℕ) : ℕ := expLowerFast certificateScale (releaseFullUnits u) 203

def releaseMeanUnits (r : Row) (u : ℕ) : ℕ := (r.K-r.s)*releaseFullUnits u

def releaseMeanLength (r : Row) (u : ℕ) : ℕ := 200+3*(releaseMeanUnits r u/certificateScale+1)

def releaseMeanExpLower (r : Row) (u : ℕ) : ℕ :=
  expLowerFast certificateScale (releaseMeanUnits r u) (releaseMeanLength r u)

def releaseCDFUpper (r : Row) (d u : ℕ) : ℕ :=
  divUp certificateScale (weightedUpperFast certificateScale (releaseMeanUnits r u) (fun _ => 1) d)
    (releaseMeanExpLower r u)

/-- One finite H4 check, accepting the clipped endpoint T or a root witness. -/
def releaseEntryCheck (r : Row) (d u : ℕ) : Bool :=
  decide (r.T ≤ (u : ℚ)/releaseScale) ||
    decide (0 < releaseExpLower u ∧ 0 < releaseMeanExpLower r u ∧
      releaseCDFUpper r d u + divUp certificateScale certificateScale (releaseExpLower u) ≤ certificateScale)

def rowReleaseCheck (r : Row) : Bool :=
  decide ((releaseUnits r).length = r.K-r.m ∧ (releaseUnits r).Pairwise (· ≤ ·)) &&
    (List.range (r.K-r.m)).all (fun j => releaseEntryCheck r (j+1) ((releaseUnits r)[j]?.getD 0))

/-- Closed finite checks of every H4 release entry in the selected row. -/
theorem rows_release_checks : rows.all rowReleaseCheck = true := by
  native_decide

theorem releaseEntryCheck_spec (r : Row) (hr : r ∈ rows) (d : ℕ)
    (hd : 1 ≤ d) (hdc : d ≤ r.K-r.m) :
    r.T ≤ (((releaseUnits r)[d-1]?.getD 0 : ℕ) : ℚ)/releaseScale ∨
      (0 < releaseExpLower ((releaseUnits r)[d-1]?.getD 0) ∧
       0 < releaseMeanExpLower r ((releaseUnits r)[d-1]?.getD 0) ∧
       releaseCDFUpper r d ((releaseUnits r)[d-1]?.getD 0) +
         divUp certificateScale certificateScale (releaseExpLower ((releaseUnits r)[d-1]?.getD 0)) ≤ certificateScale) := by
  have hrcheck := List.all_eq_true.mp rows_release_checks r hr
  have hall : (List.range (r.K-r.m)).all (fun j => releaseEntryCheck r (j+1) ((releaseUnits r)[j]?.getD 0)) = true := by
    have hh := hrcheck
    simp only [rowReleaseCheck,Bool.and_eq_true_iff] at hh
    exact hh.2
  have hentry := List.all_eq_true.mp hall (d-1) (List.mem_range.mpr (by omega))
  have hdn : d-1+1 = d := by omega
  simp only [hdn,releaseEntryCheck,Bool.or_eq_true_iff,decide_eq_true_eq] at hentry
  exact hentry

theorem rowRelease_data (r : Row) (hr : r ∈ rows) :
    (releaseUnits r).length = r.K-r.m ∧ (releaseUnits r).Pairwise (· ≤ ·) := by
  have hh := List.all_eq_true.mp rows_release_checks r hr
  simp only [rowReleaseCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at hh
  exact hh.1

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.CoinRefinement -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- The one-coin policy uses the same runner state and transitions as the paper
policy with its public tie marks fixed to zero. -/
def toCoinState {n : ℕ} (a : Parameters) (s : TimedState (insuredPolicy n a).toTimed) :
    TimedState (coinPolicy n a).toTimed := ⟨s.memory, s.seen, s.accepted⟩

theorem advance_toCoinState {n : ℕ} (a : Parameters) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (insuredPolicy n a).toTimed) (i : Fin n) :
    timedAdvance (coinPolicy n a).toTimed a.k f times (toCoinState a s) i =
      toCoinState a (timedAdvance (insuredPolicy n a).toTimed a.k f times s i) := by
  by_cases hcap : s.accepted.card < a.k
  all_goals simp only [timedAdvance, toCoinState, hcap, ↓reduceIte]
  all_goals rfl

theorem fold_toCoinState {n : ℕ} (a : Parameters) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState (insuredPolicy n a).toTimed) :
    l.foldl (timedAdvance (coinPolicy n a).toTimed a.k f times) (toCoinState a s) =
      toCoinState a (l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f times) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, advance_toCoinState]
    exact ih _

theorem coinOutput_eq_output {n : ℕ} (a : Parameters) (f : Objective n)
    (coin : Bool) (times : Fin n → ℝ) :
    coinOutput n a f coin times = output n a f (coin, fun _ => 0) times := by
  have h := fold_toCoinState a f times (timedArrivals univ times)
    ⟨(insuredPolicy n a).toTimed.initial (coin, fun _ => 0) (f ∅), ∅, ∅⟩
  exact congrArg (fun s => s.accepted) h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Execution -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- The accepted set remains among the observed elements, also for the timed runner. -/
theorem timedRunList_observed {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (l : List (Fin n)) :
    (timedRunList P cap f seed times l).accepted ⊆
      (timedRunList P cap f seed times l).seen := by
  have step (s : TimedState P) (e : Fin n) (h : s.accepted ⊆ s.seen) :
      (timedAdvance P cap f times s e).accepted ⊆
        (timedAdvance P cap f times s e).seen := by
    have hh := (timedAdvance_no_recall P cap f times s e).trans (insert_subset_insert e h)
    have hseen : (timedAdvance P cap f times s e).seen = insert e s.seen := by
      simp only [timedAdvance]
      split <;> rfl
    rw [hseen]
    exact hh
  have aux : ∀ (l : List (Fin n)) (s : TimedState P), s.accepted ⊆ s.seen →
      (l.foldl (timedAdvance P cap f times) s).accepted ⊆
        (l.foldl (timedAdvance P cap f times) s).seen := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => intro s hs; exact ih _ (step s e hs)
  exact aux l _ (by simp)

/-- After the sample, rejection leaves the price branch's substantive state
unchanged. The separate query counter still records a request. -/
theorem price_rejection_unchanged {n : ℕ} (a : Parameters) (q : Memory n)
    (raw : ℝ) (v : View n) (answer : Option ℝ) (hp : a.p ≤ raw)
    (hr : ((pricePlan a q raw v).resume answer).2 = false) :
    ((pricePlan a q raw v).resume answer).1 = q := by
  classical
  by_cases ht : a.T < (raw - a.p) / (1 - a.p) ∨ a.k ≤ v.accepted.card
  · simp [pricePlan, not_lt.mpr hp, ht]
  · by_cases hacc : price a q.sampleMax ((raw - a.p) / (1 - a.p)) v.accepted.card <
        answer.getD 0 - q.value
    · simp [pricePlan, not_lt.mpr hp, ht, hacc] at hr
    · simp [pricePlan, not_lt.mpr hp, ht, hacc]

/-- The running cache is the value of the accepted set. No second value query
is hidden in the marginal comparison. -/
def CacheCorrect {n : ℕ} (a : Parameters) (f : Objective n)
    (s : TimedState (insuredPolicy n a).toTimed) : Prop :=
  s.accepted ⊆ s.seen ∧
    (s.memory.1.priceBranch = true → s.memory.1.value = f s.accepted)

theorem cache_advance {n : ℕ} (a : Parameters) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (insuredPolicy n a).toTimed) (e : Fin n)
    (hs : CacheCorrect a f s) :
    CacheCorrect a f (timedAdvance (insuredPolicy n a).toTimed a.k f times s e) := by
  classical
  have hsub : insert e s.accepted ⊆ insert e s.seen := insert_subset_insert e hs.1
  have hquery : (insert e s.accepted) ∩ insert e s.seen = insert e s.accepted :=
    inter_eq_left.mpr hsub
  unfold CacheCorrect timedAdvance
  split
  · rename_i hcap
    simp only [SingleQueryPolicy.toTimed, insuredPolicy, view]
    cases hb : s.memory.1.priceBranch
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, recordPlan]
      split
      · exact ⟨hs.1.trans (subset_insert _ _), by simp [hb]⟩
      · simp only [Option.map_some, Option.getD_some, Observation.value]
        constructor
        · have hchoice (b : Bool) :
              (if b then insert e s.accepted else s.accepted) ⊆ insert e s.seen := by
            cases b
            · exact hs.1.trans (subset_insert _ _)
            · exact hsub
          exact hchoice _
        · simp
    · simp only [hb, ↓reduceIte, pricePlan]
      split
      · simp only [Option.map_some, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hs.1.trans (subset_insert _ _), fun _ => hs.2 hb⟩
      · simp only [not_le.mpr hcap, or_false]
        split
        · exact ⟨hs.1.trans (subset_insert _ _), fun _ => hs.2 hb⟩
        · simp only [Option.map_some, Option.getD_some, Observation.value, hquery]
          split
          · exact ⟨hsub, fun _ => rfl⟩
          · exact ⟨hs.1.trans (subset_insert _ _), fun _ => hs.2 hb⟩
  · exact ⟨hs.1.trans (subset_insert _ _), hs.2⟩

theorem cache_runList {n : ℕ} (a : Parameters) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) (l : List (Fin n)) :
    CacheCorrect a f (timedRunList (insuredPolicy n a).toTimed a.k f seed times l) := by
  have aux : ∀ (l : List (Fin n)) (s : TimedState (insuredPolicy n a).toTimed),
      CacheCorrect a f s →
      CacheCorrect a f (l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f times) s) := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih => intro s hs; exact ih _ (cache_advance a f times s e hs)
  exact aux l _ ⟨by simp, fun _ => rfl⟩

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PostCore -/
section
/-! The deterministic price subroutine after conditioning on a fixed sample and
its fixed maximum M. Refinement to the full sampled policy is a separate obligation. -/
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def postStep {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := by
  classical
  exact if times i ≤ a.T ∧ A.card < a.k ∧ price a M (times i) A.card < f (insert i A) - f A
    then insert i A else A

noncomputable def postRunList {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) : Finset (Fin n) :=
  l.foldl (postStep a f M times) ∅

noncomputable def postBefore {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) : Finset (Fin n) :=
  postRunList a f M times ((timedArrivals S times).filter (fun i => times i < t))

noncomputable def postScore {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (A : Finset (Fin n)) (i : Fin n) (t : ℝ) : ℝ := by
  classical
  exact if A.card < a.k then max (f (insert i A) - f A - price a M t A.card) 0 else 0

theorem postStep_growth {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) :
    A ⊆ postStep a f M times A i := by
  unfold postStep
  split
  · exact subset_insert _ _
  · rfl

theorem postFold_growth {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (l : List (Fin n)) :
    A ⊆ l.foldl (postStep a f M times) A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => exact (postStep_growth a f M times A i).trans (ih _)

theorem postStep_cap {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) (hA : A.card ≤ a.k) :
    (postStep a f M times A i).card ≤ a.k := by
  unfold postStep
  split
  · rename_i h
    exact (card_insert_le _ _).trans (by omega)
  · exact hA

theorem postRunList_cap {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) : (postRunList a f M times l).card ≤ a.k := by
  have aux : ∀ (l : List (Fin n)) (A : Finset (Fin n)), A.card ≤ a.k →
      (l.foldl (postStep a f M times) A).card ≤ a.k := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih => intro A hA; exact ih _ (postStep_cap a f M times A i hA)
  exact aux l ∅ (by simp)

/-- Removing every occurrence of an unaccepted item leaves the entire retained
set unchanged. No submodularity or stochastic independence premise is needed. -/
theorem postFold_delete {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ l.foldl (postStep a f M times) A) :
    l.foldl (postStep a f M times) A =
      (l.filter (fun e => e ≠ i)).foldl (postStep a f M times) A := by
  classical
  induction l generalizing A with
  | nil => rfl
  | cons e l ih =>
    have hi' : i ∉ postStep a f M times A e := fun h => hi (postFold_growth a f M times _ l h)
    by_cases he : e = i
    · subst e
      have hs : postStep a f M times A i = A := by
        unfold postStep at hi' ⊢
        split at hi' <;> simp_all
      simpa only [List.foldl_cons, hs, List.filter_cons, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte] using ih A (by simpa [hs] using hi)
    · simpa [List.foldl_cons, List.filter_cons, he] using ih _ hi

theorem postBefore_delete {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t : ℝ)
    (ht : Function.Injective times) (hi : i ∉ postBefore a f M times S t) :
    postBefore a f M times S t = postBefore a f M times (S.erase i) t := by
  unfold postBefore postRunList at hi ⊢
  rw [timedArrivals_erase S times ht i]
  have h := postFold_delete a f M times
    ((timedArrivals S times).filter (fun e => times e < t)) ∅ i hi
  simpa only [List.filter_filter, Bool.and_comm] using h

theorem postScore_nonneg {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (A : Finset (Fin n)) (i : Fin n) (t : ℝ) : 0 ≤ postScore a f M A i t := by
  unfold postScore
  split
  · exact le_max_right _ _
  · rfl

theorem postScore_of_mem {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (hM : 0 ≤ M) (A : Finset (Fin n)) (i : Fin n) (t : ℝ) (hi : i ∈ A) :
    postScore a f M A i t = 0 := by
  have h := price_nonneg a M t A.card hM
  simp [postScore, insert_eq_of_mem hi, max_eq_right (by linarith : -price a M t A.card ≤ 0)]

/-- Actual scores are bounded by scores in the deleted run, pointwise. -/
theorem postBefore_deletion_score {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (hM : 0 ≤ M) (times : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u t : ℝ)
    (ht : Function.Injective times) :
    postScore a f M (postBefore a f M times S u) i t ≤
      postScore a f M (postBefore a f M times (S.erase i) u) i t := by
  classical
  by_cases hi : i ∈ postBefore a f M times S u
  · rw [postScore_of_mem a f M hM _ i t hi]
    exact postScore_nonneg _ _ _ _ _ _
  · rw [postBefore_delete a f M times S i u ht hi]

/-- Submodular residual score inequality, with the exact hard-cap loss. -/
theorem postScore_residual {n : ℕ} (a : Parameters) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (A B : Finset (Fin n)) (hB : B.card ≤ a.b) (t : ℝ) :
    f B * (if A.card < a.k then 1 else 0) - f A -
      (a.b : ℝ) * (if A.card < a.k then price a M t A.card else 0) ≤
      ∑ i ∈ B, postScore a f M A i t := by
  classical
  by_cases hcap : A.card < a.k
  · simp only [hcap, ↓reduceIte, mul_one, postScore]
    have h := excess_gain hf hm A B (price a M t A.card)
    have hb : (B.card : ℝ) ≤ a.b := by exact_mod_cast hB
    have hc := mul_le_mul_of_nonneg_right hb (price_nonneg a M t A.card hM)
    linarith
  · simp only [hcap, ↓reduceIte, mul_zero, zero_sub, sub_zero, postScore, sum_const_zero]
    exact neg_nonpos.mpr (hn A)

noncomputable def postPayment {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) : ℝ := by
  classical
  exact if times i ≤ a.T ∧ A.card < a.k ∧ price a M (times i) A.card < f (insert i A)-f A
    then price a M (times i) A.card else 0

/-- At an arrival before T, the gain minus its price equals the positive score.
This is the one-item identity used in the deletion/Fubini argument. -/
theorem postStep_net_gain {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) (ht : times i ≤ a.T) :
    f (postStep a f M times A i) - f A - postPayment a f M times A i =
      postScore a f M A i (times i) := by
  classical
  by_cases hcap : A.card < a.k
  · by_cases hprice : price a M (times i) A.card < f (insert i A) - f A
    · simp only [postStep, postPayment, postScore, ht, hcap, hprice, and_self, ↓reduceIte]
      exact (max_eq_left (by linarith)).symm
    · simp only [postStep, postPayment, postScore, ht, hcap, hprice, and_false, ↓reduceIte,
        sub_self, sub_zero]
      exact (max_eq_right (by linarith)).symm
  · simp [postStep, postPayment, postScore, ht, hcap]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Refinement -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def rescaledTimes {n : ℕ} (a : Parameters) (raw : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (raw i-a.p)/(1-a.p)

/-- Exact refinement of one genuine post-sample price transition to the
set-only analysis core. All oracle answers here are restricted observations;
cache correctness supplies the old value without an extra query. -/
theorem advance_price_refinement {n : ℕ} (a : Parameters) (f : Objective n)
    (raw : Fin n → ℝ) (s : TimedState (insuredPolicy n a).toTimed) (i : Fin n)
    (hs : CacheCorrect a f s) (hb : s.memory.1.priceBranch = true)
    (hp : a.p ≤ raw i) :
    let next := timedAdvance (insuredPolicy n a).toTimed a.k f raw s i
    next.accepted = postStep a f s.memory.1.sampleMax (rescaledTimes a raw) s.accepted i ∧
    next.memory.1.priceBranch = true ∧ next.memory.1.sampleMax = s.memory.1.sampleMax := by
  classical
  dsimp only
  have hquery : insert i s.accepted ∩ insert i s.seen = insert i s.accepted :=
    inter_eq_left.mpr (insert_subset_insert i hs.1)
  have hv := hs.2 hb
  by_cases hcap : s.accepted.card < a.k
  · by_cases ht : a.T < (raw i-a.p)/(1-a.p)
    · simp [timedAdvance, hcap, SingleQueryPolicy.toTimed, insuredPolicy, hb,
        pricePlan, not_lt.mpr hp, ht, postStep, rescaledTimes, not_le.mpr ht]
    · by_cases hprice : price a s.memory.1.sampleMax ((raw i-a.p)/(1-a.p)) s.accepted.card <
          f (insert i s.accepted) - f s.accepted
      all_goals simp [timedAdvance, hcap, SingleQueryPolicy.toTimed, insuredPolicy, hb,
        pricePlan, view, not_lt.mpr hp, ht, not_le.mpr hcap, Observation.value, hquery,
        hv, hprice, postStep, rescaledTimes, le_of_not_gt ht]
  · simp [timedAdvance, hcap, postStep, hb]

/-- Complete post-sample execution refinement, starting from any correctly
cached sampled state. The sample itself remains a separate proof obligation. -/
theorem fold_price_refinement {n : ℕ} (a : Parameters) (f : Objective n)
    (raw : Fin n → ℝ) (l : List (Fin n)) (hl : ∀ i ∈ l, a.p ≤ raw i)
    (s : TimedState (insuredPolicy n a).toTimed) (hs : CacheCorrect a f s)
    (hb : s.memory.1.priceBranch = true) :
    (l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f raw) s).accepted =
      l.foldl (postStep a f s.memory.1.sampleMax (rescaledTimes a raw)) s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have hstep := advance_price_refinement a f raw s i hs hb (hl i (by simp))
    have hnext := cache_advance a f raw s i hs
    simp only [List.foldl_cons]
    rw [ih (fun j hj => hl j (by simp [hj])) _ hnext hstep.2.1,
      hstep.1, hstep.2.2]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.SampleExecution -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

noncomputable def setGainMaximum {n : ℕ} (f : Objective n) (S : Finset (Fin n)) : ℝ :=
  (insert 0 (S.image (fun i => f {i} - f ∅))).max' (by simp)

theorem setGainMaximum_nonneg {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    0 ≤ setGainMaximum f S := le_max' _ 0 (mem_insert_self _ _)

theorem singleton_gain_le_maximum {n : ℕ} (f : Objective n) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ S) : f {i} - f ∅ ≤ setGainMaximum f S :=
  le_max' (insert 0 (S.image (fun j => f {j} - f ∅))) _
    (mem_insert_of_mem (mem_image.mpr ⟨i, hi, rfl⟩))

theorem setGainMaximum_le {n : ℕ} (f : Objective n) (S : Finset (Fin n)) (W : ℝ)
    (h0 : 0 ≤ W) (hS : ∀ i ∈ S, f {i} - f ∅ ≤ W) : setGainMaximum f S ≤ W := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact h0
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hS i hi

@[simp] theorem setGainMaximum_empty {n : ℕ} (f : Objective n) :
    setGainMaximum f ∅ = 0 := by simp [setGainMaximum]

theorem setGainMaximum_insert {n : ℕ} (f : Objective n) (S : Finset (Fin n)) (i : Fin n) :
    setGainMaximum f (insert i S) = max (setGainMaximum f S) (f {i} - f ∅) := by
  apply le_antisymm
  · apply setGainMaximum_le
    · exact (setGainMaximum_nonneg f S).trans (le_max_left _ _)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_max_right _ _
      · exact (singleton_gain_le_maximum f S j hj).trans (le_max_left _ _)
  · apply max_le
    · apply setGainMaximum_le
      · exact setGainMaximum_nonneg f _
      · intro j hj
        exact singleton_gain_le_maximum f _ j (mem_insert_of_mem hj)
    · exact singleton_gain_le_maximum f _ i (mem_insert_self _ _)

/-- Full price-branch state after sampling a specified set. The counter is
explicit, so this representation includes the queries made during sampling. -/
noncomputable def sampledState {n : ℕ} (a : Parameters) (f : Objective n)
    (marks : Fin n → ℝ) (S : Finset (Fin n)) (queries : ℕ) :
    TimedState (insuredPolicy n a).toTimed where
  memory := (⟨true, marks, f ∅, f ∅, setGainMaximum f S, none, false⟩, queries)
  seen := S
  accepted := ∅

theorem advance_sampledState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks raw : Fin n → ℝ) (S : Finset (Fin n)) (q : ℕ)
    (i : Fin n) (hi : raw i < a.p) :
    timedAdvance (insuredPolicy n a).toTimed a.k f raw (sampledState a f marks S q) i =
      sampledState a f marks (insert i S) (q+1) := by
  have hquery : insert i ({i} ∩ S) = ({i} : Finset (Fin n)) := by
    ext j
    simp only [mem_insert, mem_inter, mem_singleton]
    tauto
  simp [timedAdvance, sampledState, hk, hquery, SingleQueryPolicy.toTimed, insuredPolicy,
    pricePlan, hi, view, Observation.value, setGainMaximum_insert]

theorem fold_sampledState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks raw : Fin n → ℝ) (l : List (Fin n))
    (hl : ∀ i ∈ l, raw i < a.p) (S : Finset (Fin n)) (q : ℕ) :
    l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f raw)
      (sampledState a f marks S q) =
      sampledState a f marks (S ∪ l.toFinset) (q+l.length) := by
  induction l generalizing S q with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, advance_sampledState a hk f marks raw S q i (hl i (by simp))]
    rw [ih (fun j hj => hl j (by simp [hj]))]
    have hset : insert i S ∪ l.toFinset = S ∪ (i :: l).toFinset := by
      ext j
      simp only [mem_union, List.toFinset_cons, mem_insert]
      tauto
    rw [hset]
    congr 1
    simp only [List.length_cons]
    omega

/-- Exact decomposition of the actual online price branch, including the sample
phase. No hypothesis about a correctly cached sampled state remains. -/
theorem output_price_decomposition {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks raw : Fin n → ℝ) :
    output n a f (true, marks) raw =
      ((timedArrivals univ raw).filter (fun i => a.p ≤ raw i)).foldl
        (postStep a f (sampleMaximum a f raw) (rescaledTimes a raw)) ∅ := by
  let l := timedArrivals univ raw
  let pre := l.filter (fun i => raw i < a.p)
  let post := l.filter (fun i => a.p ≤ raw i)
  have hpart : pre ++ post = l :=
    sorted_filter_partition_lt raw l (timedArrivals_sorted univ raw) a.p
  have hpre : ∀ i ∈ pre, raw i < a.p := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hpost : ∀ i ∈ post, a.p ≤ raw i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hset : pre.toFinset = univ.filter (fun i => raw i < a.p) := by
    ext i
    simp [pre, l]
  have hfold := fold_sampledState a hk f marks raw pre hpre ∅ 1
  simp only [empty_union] at hfold
  have hinit : (⟨((insuredPolicy n a).toTimed.initial (true, marks) (f ∅)), ∅, ∅⟩ :
      TimedState (insuredPolicy n a).toTimed) = sampledState a f marks ∅ 1 := by
    simp [sampledState, insuredPolicy, SingleQueryPolicy.toTimed]
  change (l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f raw) _).accepted = _
  rw [hinit, ← hpart, List.foldl_append, hfold]
  rw [fold_price_refinement a f raw post hpost _
    (by exact ⟨by simp [sampledState], fun _ => rfl⟩) (by rfl)]
  change post.foldl (postStep a f (setGainMaximum f pre.toFinset) (rescaledTimes a raw)) ∅ = _
  rw [hset]
  rfl

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PostIndependence -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

theorem postRunList_congr {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times times' : Fin n → ℝ) (l : List (Fin n)) (ht : ∀ i ∈ l, times i = times' i) :
    postRunList a f M times l = postRunList a f M times' l := by
  apply List.foldl_ext
  intro A i hi
  simp only [postStep, ht i hi]

theorem postBefore_congr {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times times' : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ)
    (ht : ∀ i ∈ S, times i = times' i) :
    postBefore a f M times S u = postBefore a f M times' S u := by
  unfold postBefore
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  have hfilter : (timedArrivals S times).filter (fun i => times i < u) =
      (timedArrivals S times).filter (fun i => times' i < u) := by
    apply List.filter_congr
    intro i hi
    rw [ht i ((mem_timedArrivals S times i).mp hi)]
  rw [← hfilter]
  exact postRunList_congr a f M times times' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi)))

/-- Independence of the deleted clock holds on every path, including ties. -/
theorem deleted_clock_independent {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t u : ℝ) :
    postBefore a f M times (S.erase i) t =
      postBefore a f M (Function.update times i u) (S.erase i) t := by
  apply postBefore_congr
  intro j hj
  simp [Function.update_of_ne (mem_erase.mp hj).1]

/-- Actual and deleted executions agree strictly before the item's arrival. -/
theorem postBefore_at_arrival_delete {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (ht : Function.Injective times) :
    postBefore a f M times S (times i) = postBefore a f M times (S.erase i) (times i) := by
  unfold postBefore
  rw [timedArrivals_before_delete S times ht i (times i) le_rfl]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.SampleSplice -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem splice_cutoff_iff {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (flags times : Fin n → ℝ) (ht : ∀ i, 0 ≤ times i ∧ times i < 1) (i : Fin n) :
    spliceTimes p flags times i < p ↔ i ∈ sampleSet p flags := by
  unfold spliceTimes uniformSplice sampleSet
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with hi
  · simp only [hi, iff_true]
    nlinarith [(ht i).2]
  · simp only [hi, iff_false]
    have hmul := mul_nonneg (sub_nonneg.mpr hp1.le) (ht i).1
    linarith

theorem splice_injective {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (flags times : Fin n → ℝ) (ht : ∀ i, 0 ≤ times i ∧ times i < 1)
    (hinj : Function.Injective times) : Function.Injective (spliceTimes p flags times) := by
  intro i j hij
  have hi := splice_cutoff_iff p hp0 hp1 flags times ht i
  have hj := splice_cutoff_iff p hp0 hp1 flags times ht j
  have hsame : flags i ≤ p ↔ flags j ≤ p := by
    rw [hij] at hi
    simpa only [sampleSet, mem_filter, mem_univ, true_and] using hi.symm.trans hj
  unfold spliceTimes uniformSplice at hij
  by_cases h : flags i ≤ p
  · rw [if_pos h, if_pos (hsame.mp h)] at hij
    exact hinj (mul_left_cancel₀ hp0.ne' hij)
  · rw [if_neg h, if_neg (fun hj => h (hsame.mpr hj))] at hij
    apply hinj
    nlinarith

theorem timedArrivals_eq_of_comparisons {n : ℕ} (S : Finset (Fin n))
    (raw times : Fin n → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, (raw i ≤ raw j ↔ times i ≤ times j)) :
    timedArrivals S raw = timedArrivals S times := by
  have hsort := List.map_mergeSort (f := id) (l := S.toList)
    (r := fun i j => decide (raw i ≤ raw j)) (s := fun i j => decide (times i ≤ times j))
    (by intro i hi j hj; simp only [id_eq, h i (mem_toList.mp hi) j (mem_toList.mp hj)])
  simpa only [timedArrivals, List.map_id] using hsort

/-- Conditioning on independent sample flags leaves independent uniform
post-sample clocks. This is the exact execution identity for that representation;
`spliceTimes_preserving` supplies its law. -/
theorem output_price_splice {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp0 : 0 < a.p) (hp1 : a.p < 1) (f : Objective n)
    (marks flags times : Fin n → ℝ) (ht : ∀ i, 0 ≤ times i ∧ times i < 1)
    (hinj : Function.Injective times) :
    output n a f (true, marks) (spliceTimes a.p flags times) =
      postRunList a f (setGainMaximum f (sampleSet a.p flags)) times
        (timedArrivals (univ \ sampleSet a.p flags) times) := by
  let raw := spliceTimes a.p flags times
  let R := univ \ sampleSet a.p flags
  have hrinj : Function.Injective raw := splice_injective a.p hp0 hp1 flags times ht hinj
  have hsample : univ.filter (fun i => raw i < a.p) = sampleSet a.p flags := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact splice_cutoff_iff a.p hp0 hp1 flags times ht i
  have hR : R = univ.filter (fun i => a.p ≤ raw i) := by
    dsimp [R]
    rw [← hsample]
    ext i
    simp [not_lt]
  have hraw (i : Fin n) (hi : i ∈ R) : raw i = a.p + (1-a.p)*times i := by
    have hnot : ¬flags i ≤ a.p := by simpa [R, sampleSet] using (mem_sdiff.mp hi).2
    simp [raw, spliceTimes, uniformSplice, hnot]
  have hscaled (i : Fin n) (hi : i ∈ R) : rescaledTimes a raw i = times i := by
    simp only [rescaledTimes, hraw i hi, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne_of_gt hp1))
  have hsort : timedArrivals R raw = timedArrivals R times := by
    apply timedArrivals_eq_of_comparisons
    intro i hi j hj
    rw [hraw i hi, hraw j hj, add_le_add_iff_left, mul_le_mul_iff_right₀ (sub_pos.mpr hp1)]
  have hM : sampleMaximum a f raw = setGainMaximum f (sampleSet a.p flags) := by
    change setGainMaximum f (univ.filter (fun i => raw i < a.p)) = _
    rw [hsample]
  rw [output_price_decomposition a hk, hM]
  change (((timedArrivals univ raw).filter (fun i => a.p ≤ raw i)).foldl _ ∅) = _
  rw [← timedArrivals_filter univ raw hrinj, ← hR, hsort]
  exact postRunList_congr a f _ (rescaledTimes a raw) times _
    (fun i hi => hscaled i ((mem_timedArrivals R times i).mp hi))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Ledger -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Exact integral of the potential drift between consecutive acceptances. -/
theorem potential_interval (a : Parameters) (j : ℕ) (u v : ℝ)
    (huv : u ≤ v) (hv : v ≤ a.T) :
    potential a v j - potential a u j =
      -(a.b : ℝ) * ∫ t in u..v, delta a t j := by
  have hder (x : ℝ) :
      HasDerivAt (fun t => potentialExpr j a.c ((a.b : ℝ) * (a.T-t)))
        (-(a.b : ℝ) * tailExpr (a.c-j) ((a.b : ℝ) * (a.T-x))) x := by
    have hh := (hasDerivAt_potentialExpr j a.c ((a.b : ℝ) * (a.T-x))).comp x
      (((hasDerivAt_const x a.T).sub (hasDerivAt_id x)).const_mul (a.b : ℝ))
    convert hh using 1 <;> simp [Function.comp_def] <;> ring
  have hc : Continuous (fun t : ℝ => -(a.b : ℝ) *
      tailExpr (a.c-j) ((a.b : ℝ) * (a.T-t))) :=
    continuous_const.mul ((continuous_tailExpr _).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hc.intervalIntegrable (a := u) (b := v))
  rw [potential_eq_expr a v j hv, potential_eq_expr a u j (huv.trans hv), ← h,
    intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le huv] at hx
  have hxT : x ≤ a.T := hx.2.trans hv
  exact (poissonTail_eq _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxT)) _).symm

/-- One drift interval followed by one acceptance. -/
theorem potential_interval_jump (a : Parameters) (j : ℕ) (u v : ℝ)
    (huv : u ≤ v) (hv : v ≤ a.T) :
    potential a v (j+1) - potential a u j = delta a v j -
      (a.b : ℝ) * ∫ t in u..v, delta a t j := by
  have hd := potential_interval a j u v huv hv
  have hj := potential_jump a v j
  linarith

/-- Exact finite path ledger. `times 0` is zero; `times (j+1)` is the time
of acceptance j+1. The final interval ends at a possibly stopped time tau.
This identity applies to any finite acceptance path. -/
theorem potential_path_ledger (a : Parameters) (N : ℕ) (times : ℕ → ℝ)
    (hzero : times 0 = 0) (hmono : Monotone times) (tau : ℝ)
    (hN : times N ≤ tau) (hT : tau ≤ a.T) :
    (∑ j ∈ range N, delta a (times (j+1)) j) - (a.b : ℝ) *
      ((∑ j ∈ range N, ∫ t in times j..times (j+1), delta a t j) +
        ∫ t in times N..tau, delta a t N) =
      potential a tau N - potential a 0 0 := by
  have hi (j : ℕ) (hj : j ∈ range N) := potential_interval_jump a j (times j) (times (j+1))
    (hmono (by omega)) ((hmono (by simp only [mem_range] at hj; omega)).trans (hN.trans hT))
  have hs := sum_congr rfl hi
  have htel : (∑ j ∈ range N, (potential a (times (j+1)) (j+1) -
      potential a (times j) j)) = potential a (times N) N - potential a 0 0 := by
    simpa [hzero] using sum_range_sub (fun j => potential a (times j) j) N
  have hlast := potential_interval a N (times N) tau hN hT
  rw [htel, sum_sub_distrib, ← mul_sum] at hs
  linarith

/-- The nonnegative terminal potential gives the insured lower bound -M C. -/
theorem potential_path_lower_bound (a : Parameters) (N : ℕ) (times : ℕ → ℝ)
    (hzero : times 0 = 0) (hmono : Monotone times) (tau : ℝ)
    (hN : times N ≤ tau) (hT : tau ≤ a.T) (M : ℝ) (hM : 0 ≤ M) :
    -M * potential a 0 0 ≤ M *
      ((∑ j ∈ range N, delta a (times (j+1)) j) - (a.b : ℝ) *
        ((∑ j ∈ range N, ∫ t in times j..times (j+1), delta a t j) +
          ∫ t in times N..tau, delta a t N)) := by
  rw [potential_path_ledger a N times hzero hmono tau hN hT]
  have h := mul_nonneg hM (potential_nonneg a tau N)
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Measurability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- The clamped extension of the Poisson tail is continuous on all real means. -/
theorem continuous_poissonTail (d : ℕ) : Continuous (fun x => poissonTail x d) := by
  have heq (x : ℝ) : poissonTail x d = tailExpr d (max x 0) := by
    calc
      poissonTail x d = poissonTail (x.toNNReal : ℝ) d := by
        simp only [poissonTail, Real.toNNReal_coe]
      _ = tailExpr d (x.toNNReal : ℝ) := poissonTail_eq _ x.toNNReal.coe_nonneg d
      _ = tailExpr d (max x 0) := by rw [Real.coe_toNNReal']
  simp_rw [heq]
  exact (continuous_tailExpr d).comp (continuous_id.max continuous_const)

theorem continuous_price (a : Parameters) (M : ℝ) (j : ℕ) :
    Continuous (fun t => price a M t j) := by
  unfold price delta
  exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.sub continuous_id))).mul
    ((continuous_poissonTail _).comp (continuous_const.mul (continuous_const.sub continuous_id)))

abbrev Outcome (n : ℕ) := Memory n × Bool × ℕ

def evaluatePlan {n : ℕ} (plan : QueryPlan (Memory n) n)
    (ev : Finset (Fin n) → ℝ) : Outcome n :=
  let out := plan.resume (plan.query.map ev)
  (out.1, out.2, if plan.query.isSome then 1 else 0)

/-- Measurable continuation through the price step. All memory updates are
fixed once the current state and oracle answers are fixed; time only selects
between finitely many branches. -/
theorem measurable_price_continuation {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {n : ℕ} (a : Parameters) (q : Memory n) (v : View n)
    (ev : Finset (Fin n) → ℝ) (raw : Ω → ℝ) (hr : Measurable raw)
    (H : Outcome n → Ω → β) (hH : ∀ out, Measurable (H out)) :
    Measurable (fun x => H (evaluatePlan (pricePlan a q (raw x) v) ev) x) := by
  classical
  let t := fun x => (raw x - a.p) / (1-a.p)
  have ht : Measurable t := (hr.sub measurable_const).div_const _
  let sample : Outcome n := ({q with sampleMax := max q.sampleMax (ev {v.current} - q.f0)}, false, 1)
  let stop : Outcome n := (q, false, 0)
  let accept : Outcome n := ({q with value := ev (insert v.current v.accepted)}, true, 1)
  let reject : Outcome n := (q, false, 1)
  have hpost : Measurable (fun x => if price a q.sampleMax (t x) v.accepted.card <
      ev (insert v.current v.accepted) - q.value then H accept x else H reject x) := Measurable.ite
    (measurableSet_lt ((continuous_price a q.sampleMax v.accepted.card).measurable.comp ht)
      measurable_const) (hH accept) (hH reject)
  have hstop : MeasurableSet {x | a.T < t x ∨ a.k ≤ v.accepted.card} := by
    by_cases hk : a.k ≤ v.accepted.card
    · convert (MeasurableSet.univ : MeasurableSet (Set.univ : Set Ω)) using 1
      ext x; simp [hk]
    · convert (measurableSet_lt (measurable_const (a := a.T)) ht) using 1
      ext x; simp [hk]
  have hh : Measurable (fun x => if raw x < a.p then H sample x else
      if a.T < t x ∨ a.k ≤ v.accepted.card then H stop x else
      if price a q.sampleMax (t x) v.accepted.card < ev (insert v.current v.accepted) - q.value
      then H accept x else H reject x) := Measurable.ite
    (measurableSet_lt hr measurable_const) (hH sample)
    (Measurable.ite (p := fun x => a.T < t x ∨ a.k ≤ v.accepted.card) hstop (hH stop) hpost)
  convert hh using 1
  funext x
  by_cases hs : raw x < a.p
  · simp [evaluatePlan, pricePlan, hs, sample, t]
  · by_cases he : a.T < (raw x-a.p)/(1-a.p) ∨ a.k ≤ v.accepted.card
    · simp [evaluatePlan, pricePlan, hs, he, stop, t]
    · by_cases hp : price a q.sampleMax ((raw x-a.p)/(1-a.p)) v.accepted.card <
          ev (insert v.current v.accepted) - q.value
      all_goals simp [evaluatePlan, pricePlan, hs, he, hp, accept, reject, t]

theorem measurable_record_continuation {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {n : ℕ} (a : Parameters) (q : Memory n) (v : View n)
    (ev : Finset (Fin n) → ℝ) (raw : Ω → ℝ) (hr : Measurable raw)
    (H : Outcome n → Ω → β) (hH : ∀ out, Measurable (H out)) :
    Measurable (fun x => H (evaluatePlan (recordPlan a q (raw x) v) ev) x) := by
  classical
  by_cases hs : q.stopped = true
  · simpa [evaluatePlan, recordPlan, hs] using hH (q, false, 0)
  · let key := (ev {v.current}, q.marks v.current, v.current.val)
    let isRecord := match q.best with
      | none => True
      | some old => higher key old
    let qbest : Memory n := {q with best := if isRecord then some key else q.best}
    let accept : Outcome n := ({qbest with stopped := true}, true, 1)
    let reject : Outcome n := ({qbest with stopped := false}, false, 1)
    have hh : Measurable (fun x => if a.p ≤ raw x ∧ isRecord then H accept x else H reject x) :=
      Measurable.ite
      ((measurableSet_le measurable_const hr).inter
        (show MeasurableSet {x : Ω | isRecord} by measurability))
      (hH accept) (hH reject)
    convert hh using 1
    funext x
    cases hb : q.best with
    | none =>
      by_cases hp : a.p ≤ raw x
      all_goals simp [evaluatePlan, recordPlan, hs, hb, hp, key, qbest, accept, reject, isRecord]
    | some old =>
      by_cases hpri : higher (ev {v.current}, q.marks v.current, v.current.val) old
      all_goals by_cases hp : a.p ≤ raw x
      all_goals simp [evaluatePlan, recordPlan, hs, hb, hp, hpri, key, qbest, accept, reject, isRecord]

/-- A measurable continuation through one actual timed transition. The proof
uses only its current-clock coordinate and the restricted observed oracle. -/
theorem measurable_advance_continuation {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {n : ℕ} (a : Parameters) (f : Objective n)
    (s : TimedState (coinPolicy n a).toTimed) (e : Fin n)
    (times : Ω → Fin n → ℝ) (ht : Measurable (fun x => times x e))
    (H : TimedState (coinPolicy n a).toTimed → Ω → β) (hH : ∀ s', Measurable (H s')) :
    Measurable (fun x => H (timedAdvance (coinPolicy n a).toTimed a.k f (times x) s e) x) := by
  classical
  by_cases hcap : s.accepted.card < a.k
  · let o : Observation n := ⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩
    let update : Outcome n → TimedState (coinPolicy n a).toTimed := fun out =>
      ⟨(out.1, s.memory.2+out.2.2), insert e s.seen,
        if out.2.1 then insert e s.accepted else s.accepted⟩
    let next := fun out => H (update out)
    have hn : ∀ out, Measurable (next out) := fun out => hH (update out)
    cases hb : s.memory.1.priceBranch
    · have hh := measurable_record_continuation a s.memory.1 (view o) o.value
        (fun x => times x e) ht next hn
      simpa only [timedAdvance, hcap, ↓reduceIte, SingleQueryPolicy.toTimed,
        coinPolicy, insuredPolicy, hb, Bool.false_eq_true, o, next, update, evaluatePlan] using hh
    · have hh := measurable_price_continuation a s.memory.1 (view o) o.value
        (fun x => times x e) ht next hn
      simpa only [timedAdvance, hcap, ↓reduceIte, SingleQueryPolicy.toTimed,
        coinPolicy, insuredPolicy, hb, o, next, update, evaluatePlan] using hh
  · simpa [timedAdvance, hcap] using hH ⟨s.memory, insert e s.seen, s.accepted⟩

theorem measurable_fixed_list {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} (a : Parameters) (f : Objective n) (times : Ω → Fin n → ℝ)
    (ht : ∀ e, Measurable (fun x => times x e)) (l : List (Fin n))
    (s : TimedState (coinPolicy n a).toTimed)
    (H : TimedState (coinPolicy n a).toTimed → β) :
    Measurable (fun x => H (l.foldl (timedAdvance (coinPolicy n a).toTimed a.k f (times x)) s)) := by
  induction l generalizing s with
  | nil => simpa only [List.foldl_nil] using (measurable_const (a := H s))
  | cons e l ih =>
    exact measurable_advance_continuation a f s e times (ht e)
      (fun s' x => H (l.foldl (timedAdvance (coinPolicy n a).toTimed a.k f (times x)) s')) ih

/-- Measurable finite selection without any measurable-space structure on the
internal policy memory. -/
theorem measurable_finite_select {Ω β ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (g : ι → Ω → β) (hg : ∀ i, Measurable (g i)) (pick : Ω → ι)
    (hp : Measurable pick) : Measurable (fun x => g (pick x) x) := by
  classical
  by_cases h : Nonempty ι
  · let i0 := Classical.choice h
    have aux (S : Finset ι) : Measurable (fun x => if pick x ∈ S then g (pick x) x else g i0 x) := by
      induction S using Finset.induction_on with
      | empty => simpa using hg i0
      | @insert i S hi ih =>
        have hh : Measurable (fun x => if pick x = i then g i x else
            if pick x ∈ S then g (pick x) x else g i0 x) :=
          Measurable.ite (hp (measurableSet_singleton i)) (hg i) ih
        convert hh using 1
        funext x
        by_cases he : pick x = i <;> simp [he]
    simpa using aux univ
  · haveI : IsEmpty ι := not_nonempty_iff.mp h
    haveI : IsEmpty Ω := ⟨fun x => isEmptyElim (pick x)⟩
    intro S hS
    have he : (fun x => g (pick x) x) ⁻¹' S = ∅ := by ext x; exact isEmptyElim x
    rw [he]
    exact MeasurableSet.empty

/-- Sorting is selected by finitely many measurable pairwise comparisons. -/
theorem measurable_coinOutput_fixed (n : ℕ) (a : Parameters) (f : Objective n) (coin : Bool) :
    Measurable (fun times => coinOutput n a f coin times) := by
  classical
  let cmp := fun times : Fin n → ℝ => fun ij : Fin n × Fin n => decide (times ij.1 ≤ times ij.2)
  have hc : Measurable cmp := measurable_time_comparisons id (fun e => measurable_pi_apply e)
  exact measurable_finite_select
    (fun (comparisons : (Fin n × Fin n) → Bool) times =>
      ((univ.toList.mergeSort (fun i j => comparisons (i,j))).foldl
        (timedAdvance (coinPolicy n a).toTimed a.k f times)
        ⟨(coinPolicy n a).toTimed.initial coin (f ∅), ∅, ∅⟩).accepted)
    (fun _ => measurable_fixed_list a f id (fun e => measurable_pi_apply e) _ _
      (fun s => s.accepted)) cmp hc

theorem measurable_coinOutput (n : ℕ) (a : Parameters) (f : Objective n) :
    Measurable (fun z : (Fin n → ℝ) × Bool => coinOutput n a f z.2 z.1) := by
  apply measurable_from_prod_countable_left
  intro coin
  exact measurable_coinOutput_fixed n a f coin

theorem coin_admissible (n : ℕ) (a : Parameters) (hp : a.p < 1) (hC : 0 ≤ a.Cbar) :
    CoinAdmissible n a := by
  letI := clocks_probability n
  letI := coinLaw_probability a hp hC
  intro f
  exact finite_value_integrable _ _ (measurable_coinOutput n a f) f

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PostMeasurability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Jointly measurable step for the set-only price subroutine. -/
theorem measurable_postStep {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (a : Parameters) (f : Objective n) (M : ℝ) (times : Ω → Fin n → ℝ)
    (i : Fin n) (ht : Measurable (fun x => times x i))
    (A : Ω → Finset (Fin n)) (hA : Measurable A) :
    Measurable (fun x => postStep a f M (times x) (A x) i) := by
  classical
  have h (B : Finset (Fin n)) : Measurable (fun x => postStep a f M (times x) B i) := by
    by_cases hcap : B.card < a.k
    · have hp := (continuous_price a M B.card).measurable.comp ht
      have hh : Measurable (fun x => if times x i ≤ a.T ∧
          price a M (times x i) B.card < f (insert i B)-f B then insert i B else B) :=
        Measurable.ite ((measurableSet_le ht measurable_const).inter
          (measurableSet_lt hp measurable_const)) measurable_const measurable_const
      simpa only [postStep, hcap, true_and] using hh
    · simpa [postStep, hcap] using (measurable_const (a := B) : Measurable (fun _ : Ω => B))
  have hprod : Measurable (fun z : Finset (Fin n) × Ω => postStep a f M (times z.2) z.1 i) :=
    measurable_from_prod_countable_right h
  exact hprod.comp (hA.prodMk measurable_id)

theorem measurable_postFold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (a : Parameters) (f : Objective n) (M : ℝ) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun x => times x i)) (l : List (Fin n))
    (A : Ω → Finset (Fin n)) (hA : Measurable A) :
    Measurable (fun x => l.foldl (postStep a f M (times x)) (A x)) := by
  induction l generalizing A with
  | nil => exact hA
  | cons i l ih =>
    exact ih _ (measurable_postStep a f M times i (ht i) A hA)

/-- Joint measurability in all clocks and the observation time. -/
theorem measurable_postBefore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (a : Parameters) (f : Objective n) (M : ℝ) (times : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun x => times x i)) (S : Finset (Fin n))
    (u : Ω → ℝ) (hu : Measurable u) :
    Measurable (fun x => postBefore a f M (times x) S (u x)) := by
  classical
  have hb : Measurable (fun x i => decide (times x i < u x)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (ht i) hu
  exact measurable_finite_select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) x =>
      ((S.toList.mergeSort (fun i j => choice.1 (i,j))).filter choice.2).foldl
        (postStep a f M (times x)) ∅)
    (fun _ => measurable_postFold a f M times ht _ (fun _ => ∅) measurable_const)
    (fun x => ((fun ij => decide (times x ij.1 ≤ times x ij.2)),
      (fun i => decide (times x i < u x))))
    ((measurable_time_comparisons times ht).prodMk hb)

theorem measurable_postScore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (a : Parameters) (f : Objective n) (M : ℝ) (A : Ω → Finset (Fin n))
    (hA : Measurable A) (i : Fin n) (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun x => postScore a f M (A x) i (t x)) := by
  classical
  have h (B : Finset (Fin n)) : Measurable (fun x => postScore a f M B i (t x)) := by
    by_cases hcap : B.card < a.k
    · simpa [postScore, hcap] using
        (measurable_const.sub ((continuous_price a M B.card).measurable.comp ht)).max measurable_const
    · simpa [postScore, hcap] using (measurable_const (a := (0 : ℝ)) : Measurable (fun _ : Ω => (0 : ℝ)))
  have hprod : Measurable (fun z : Finset (Fin n) × Ω => postScore a f M z.1 i (t z.2)) :=
    measurable_from_prod_countable_right h
  exact hprod.comp (hA.prodMk measurable_id)

/-- A fixed finite objective gives a uniform bound on all positive scores. -/
theorem postScore_bound {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (A : Finset (Fin n)) (i : Fin n) (t : ℝ) :
    ‖postScore a f M A i t‖ ≤ 2 * ∑ B : Finset (Fin n), ‖f B‖ := by
  classical
  have hA : ‖f A‖ ≤ ∑ B : Finset (Fin n), ‖f B‖ := single_le_sum (fun B _ => norm_nonneg _) (mem_univ A)
  have hAi : ‖f (insert i A)‖ ≤ ∑ B : Finset (Fin n), ‖f B‖ :=
    single_le_sum (fun B _ => norm_nonneg _) (mem_univ (insert i A))
  have hprice := price_nonneg a M t A.card hM
  rw [Real.norm_eq_abs, abs_of_nonneg (postScore_nonneg a f M A i t)]
  unfold postScore
  split
  · apply max_le
    · have h1 := le_abs_self (f (insert i A))
      have h2 := neg_le_abs (f A)
      rw [← Real.norm_eq_abs] at h1 h2
      linarith
    · positivity
  · positivity

theorem postBefore_score_integrable {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin n)) (i : Fin n) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => postScore a f M
      (postBefore a f M z.1 S z.2) i z.2) ((uniformClocks n).prod unitLaw) := by
  letI := clocks_probability n
  have hs := measurable_postBefore a f M Prod.fst (fun e => (measurable_pi_apply e).comp measurable_fst)
    S Prod.snd measurable_snd
  have hm := measurable_postScore a f M _ hs i Prod.snd measurable_snd
  apply Integrable.of_bound hm.aestronglyMeasurable (2 * ∑ B : Finset (Fin n), ‖f B‖)
  exact Filter.Eventually.of_forall (fun z => postScore_bound a f M hM _ i z.2)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ExecutedLedger -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem weighted_price (a : Parameters) (M t : ℝ) (j : ℕ) :
    Real.exp (t-a.T) * price a M t j = M * delta a t j := by
  have he : Real.exp (t-a.T) * Real.exp (a.T-t) = 1 := by rw [← Real.exp_add]; simp
  unfold price
  calc
    _ = M * (Real.exp (t-a.T) * Real.exp (a.T-t)) * delta a t j := by ring
    _ = _ := by rw [he]; ring

noncomputable def activePrice {n : ℕ} (a : Parameters) (M : ℝ)
    (A : Finset (Fin n)) (t : ℝ) : ℝ :=
  if A.card < a.k then M * delta a t A.card else 0

noncomputable def paidPath {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | A, i::l => Real.exp (times i-a.T) * postPayment a f M times A i +
      paidPath a f M times (postStep a f M times A i) l

/-- A single executed step satisfies the exact potential balance. -/
theorem executed_potential_step {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n)
    (hcap : A.card < a.k) (s : ℝ) (hs : s ≤ times i) (hT : times i ≤ a.T) :
    Real.exp (times i-a.T) * postPayment a f M times A i -
      (a.b : ℝ) * (∫ t in s..times i, activePrice a M A t) =
        M * (potential a (times i) (postStep a f M times A i).card - potential a s A.card) := by
  classical
  simp only [activePrice, hcap, ↓reduceIte, intervalIntegral.integral_const_mul]
  by_cases hp : price a M (times i) A.card < f (insert i A) - f A
  · have hi : i ∉ A := by
      intro hi
      rw [insert_eq_of_mem hi, sub_self] at hp
      exact (not_lt_of_ge (price_nonneg a M (times i) A.card hM)) hp
    simp only [postPayment, postStep, hT, hcap, hp, and_self, ↓reduceIte, card_insert_of_notMem hi]
    rw [weighted_price]
    have h := congrArg (fun x : ℝ => M*x) (potential_interval_jump a A.card s (times i) hs hT)
    nlinarith
  · simp only [postPayment, postStep, hT, hcap, hp, and_false, ↓reduceIte, mul_zero, zero_sub]
    have h := congrArg (fun x : ℝ => M*x) (potential_interval a A.card s (times i) hs hT)
    nlinarith

theorem frozen_path {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (hcap : ¬A.card < a.k)
    (l : List (Fin n)) (s : ℝ) :
    paidPath a f M times A l = 0 ∧
      pathIntegral (postStep a f M times) times (activePrice a M) a.T A s l = 0 := by
  induction l generalizing s with
  | nil => simp [paidPath, pathIntegral, activePrice, hcap]
  | cons i l ih =>
    simpa [paidPath, pathIntegral, postPayment, postStep, activePrice, hcap] using ih (times i)

/-- Price ledger for the executed post-sample subroutine, including its hard
cap. This has no abstract accepted-trace premise. -/
theorem executed_price_ledger {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (times : Fin n → ℝ) (l : List (Fin n))
    (A : Finset (Fin n)) (s : ℝ) (hsT : s ≤ a.T)
    (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (ht : ∀ i ∈ l, s ≤ times i ∧ times i ≤ a.T) :
    -M * potential a s A.card ≤ paidPath a f M times A l - (a.b : ℝ) *
      pathIntegral (postStep a f M times) times (activePrice a M) a.T A s l := by
  induction l generalizing A s with
  | nil =>
    by_cases hcap : A.card < a.k
    · simp only [paidPath, pathIntegral, activePrice, hcap, ↓reduceIte,
        intervalIntegral.integral_const_mul]
      have h := congrArg (fun x : ℝ => M*x) (potential_interval a A.card s a.T hsT le_rfl)
      have hn := mul_nonneg hM (potential_nonneg a a.T A.card)
      nlinarith
    · rw [(frozen_path a f M times A hcap [] s).1, (frozen_path a f M times A hcap [] s).2]
      have h := mul_nonneg hM (potential_nonneg a s A.card)
      nlinarith
  | cons i l ih =>
    by_cases hcap : A.card < a.k
    · have hi := ht i (by simp)
      have hs := List.pairwise_cons.mp hsort
      have htail := ih (postStep a f M times A i) (times i) hi.2 hs.2
        (fun j hj => ⟨hs.1 j hj, (ht j (by simp [hj])).2⟩)
      have hstep := executed_potential_step a f M hM times A i hcap s hi.1 hi.2
      simp only [paidPath, pathIntegral]
      nlinarith
    · rw [(frozen_path a f M times A hcap (i::l) s).1,
        (frozen_path a f M times A hcap (i::l) s).2]
      have h := mul_nonneg hM (potential_nonneg a s A.card)
      nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ValueLedger -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem exponential_weight_integral (T s t : ℝ) :
    (∫ u in s..t, Real.exp (u-T)) = Real.exp (t-T) - Real.exp (s-T) := by
  have hd (u : ℝ) : HasDerivAt (fun x => Real.exp (x-T)) (Real.exp (u-T)) u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).sub_const T).exp
  have hc : Continuous (fun u => Real.exp (u-T)) := Real.continuous_exp.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable s t)

noncomputable def gainPath {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | A, i::l => Real.exp (times i-a.T) * (f (postStep a f M times A i) - f A) +
      gainPath a f M times (postStep a f M times A i) l

/-- Exact integration by parts for the executed finite value path. -/
theorem gainPath_identity {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (s : ℝ) (l : List (Fin n)) :
    gainPath a f M times A l = f (l.foldl (postStep a f M times) A) -
      Real.exp (s-a.T) * f A -
      pathIntegral (postStep a f M times) times (fun B t => Real.exp (t-a.T)*f B) a.T A s l := by
  induction l generalizing A s with
  | nil =>
    simp only [gainPath, pathIntegral, List.foldl_nil, intervalIntegral.integral_mul_const,
      exponential_weight_integral, sub_self, Real.exp_zero]
    ring
  | cons i l ih =>
    have h := ih (postStep a f M times A i) (times i)
    simp only [gainPath, pathIntegral, List.foldl_cons, intervalIntegral.integral_mul_const,
      exponential_weight_integral]
    linarith

noncomputable def scorePath {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | A, i::l => Real.exp (times i-a.T) * postScore a f M A i (times i) +
      scorePath a f M times (postStep a f M times A i) l

/-- Every discounted value jump minus its actual payment is its score at
arrival. The equality holds on the full executed path, including rejections. -/
theorem gainPath_sub_paidPath {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (l : List (Fin n))
    (ht : ∀ i ∈ l, times i ≤ a.T) :
    gainPath a f M times A l - paidPath a f M times A l = scorePath a f M times A l := by
  induction l generalizing A with
  | nil => simp [gainPath, paidPath, scorePath]
  | cons i l ih =>
    have hstep := congrArg (fun x : ℝ => Real.exp (times i-a.T) * x)
      (postStep_net_gain a f M times A i (ht i (by simp)))
    have htail := ih (postStep a f M times A i) (fun j hj => ht j (by simp [hj]))
    simp only [gainPath, paidPath, scorePath]
    nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PathAlgebra -/
section
namespace SubmodularSecretary.InsuredPrice
open MeasureTheory

/-- Linearity of the finite chronological path integral. -/
theorem pathIntegral_add {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H G : State → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) (hG : ∀ q, Continuous (G q))
    (T : ℝ) (q : State) (s : ℝ) (l : List E) :
    pathIntegral step times (fun q t => H q t + G q t) T q s l =
      pathIntegral step times H T q s l + pathIntegral step times G T q s l := by
  induction l generalizing q s with
  | nil => exact intervalIntegral.integral_add ((hH q).intervalIntegrable s T) ((hG q).intervalIntegrable s T)
  | cons i l ih =>
    simp only [pathIntegral, ih,
      intervalIntegral.integral_add ((hH q).intervalIntegrable s (times i))
        ((hG q).intervalIntegrable s (times i))]
    ring

theorem pathIntegral_sub {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H G : State → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) (hG : ∀ q, Continuous (G q))
    (T : ℝ) (q : State) (s : ℝ) (l : List E) :
    pathIntegral step times (fun q t => H q t - G q t) T q s l =
      pathIntegral step times H T q s l - pathIntegral step times G T q s l := by
  induction l generalizing q s with
  | nil => exact intervalIntegral.integral_sub ((hH q).intervalIntegrable s T) ((hG q).intervalIntegrable s T)
  | cons i l ih =>
    simp only [pathIntegral, ih,
      intervalIntegral.integral_sub ((hH q).intervalIntegrable s (times i))
        ((hG q).intervalIntegrable s (times i))]
    ring

theorem pathIntegral_const_mul {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H : State → ℝ → ℝ) (c T : ℝ) (q : State) (s : ℝ) (l : List E) :
    pathIntegral step times (fun q t => c * H q t) T q s l = c * pathIntegral step times H T q s l := by
  induction l generalizing q s with
  | nil => exact intervalIntegral.integral_const_mul _ _
  | cons i l ih => simp only [pathIntegral, ih, intervalIntegral.integral_const_mul]; ring

/-- Monotonicity of the finite path integral, with every chronological and
continuity premise explicit. -/
theorem pathIntegral_mono {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H G : State → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) (hG : ∀ q, Continuous (G q))
    (hHG : ∀ q t, H q t ≤ G q t) (T : ℝ) (q : State) (s : ℝ) (l : List E)
    (hsT : s ≤ T) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (ht : ∀ i ∈ l, s ≤ times i ∧ times i ≤ T) :
    pathIntegral step times H T q s l ≤ pathIntegral step times G T q s l := by
  induction l generalizing q s with
  | nil =>
    exact intervalIntegral.integral_mono_on hsT ((hH q).intervalIntegrable s T)
      ((hG q).intervalIntegrable s T) (fun t _ => hHG q t)
  | cons i l ih =>
    have hi := ht i (by simp)
    have hs := List.pairwise_cons.mp hsort
    exact add_le_add (intervalIntegral.integral_mono_on hi.1
      ((hH q).intervalIntegrable s (times i)) ((hG q).intervalIntegrable s (times i))
      (fun t _ => hHG q t))
      (ih (step q i) (times i) hi.2 hs.2 (fun j hj => ⟨hs.1 j hj, (ht j (by simp [hj])).2⟩))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ValueBound -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem continuous_postScore {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (A : Finset (Fin n)) (i : Fin n) : Continuous (fun t => postScore a f M A i t) := by
  classical
  by_cases hcap : A.card < a.k
  · simpa [postScore, hcap] using
      (continuous_const.sub (continuous_price a M A.card)).max continuous_const
  · simpa [postScore, hcap] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

theorem continuous_activePrice {n : ℕ} (a : Parameters) (M : ℝ) (A : Finset (Fin n)) :
    Continuous (activePrice a M A) := by
  change Continuous (fun t => if A.card < a.k then M * delta a t A.card else 0)
  by_cases hcap : A.card < a.k
  · simp only [hcap, ↓reduceIte, delta]
    exact continuous_const.mul ((continuous_poissonTail (a.c-A.card)).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  · simp only [hcap, ↓reduceIte]
    exact continuous_const

/-- Deterministic value ledger for the executed price core. The remaining
probabilistic steps must compare expected scorePath to the integrated scores,
then bound the cap-loss term and average over the sample. No such steps are
hidden as conclusions of this theorem. -/
theorem executed_value_bound {n : ℕ} (a : Parameters) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (B : Finset (Fin n)) (hB : B.card ≤ a.b)
    (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) (s : ℝ)
    (hsT : s ≤ a.T) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (ht : ∀ i ∈ l, s ≤ times i ∧ times i ≤ a.T) :
    Real.exp (s-a.T)*f A + f B *
      pathIntegral (postStep a f M times) times
        (fun C t => Real.exp (t-a.T) * (if C.card < a.k then 1 else 0)) a.T A s l +
      scorePath a f M times A l -
      pathIntegral (postStep a f M times) times
        (fun C t => Real.exp (t-a.T) * ∑ i ∈ B, postScore a f M C i t) a.T A s l -
      M * potential a s A.card ≤ f (l.foldl (postStep a f M times) A) := by
  classical
  let U := fun C : Finset (Fin n) => fun t => Real.exp (t-a.T) * (if C.card < a.k then 1 else 0)
  let V := fun C : Finset (Fin n) => fun t => Real.exp (t-a.T) * f C
  let P := activePrice (n := n) a M
  let Z := fun C : Finset (Fin n) => fun t => Real.exp (t-a.T) * ∑ i ∈ B, postScore a f M C i t
  have hU (C) : Continuous (U C) := by dsimp [U]; fun_prop
  have hV (C) : Continuous (V C) := by dsimp [V]; fun_prop
  have hP (C) : Continuous (P C) := continuous_activePrice a M C
  have hZ (C) : Continuous (Z C) :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      (continuous_finset_sum B (fun i _ => continuous_postScore a f M C i))
  have hpoint (C : Finset (Fin n)) (t : ℝ) :
      f B * U C t - V C t - (a.b : ℝ)*P C t ≤ Z C t := by
    have h := mul_le_mul_of_nonneg_left (postScore_residual a f hf hm hn M hM C B hB t)
      (Real.exp_pos (t-a.T)).le
    have he := weighted_price a M t C.card
    by_cases hcap : C.card < a.k
    · simp only [hcap, ↓reduceIte, mul_one] at h
      dsimp [U, V, P, Z, activePrice]
      simp only [hcap, ↓reduceIte, mul_one]
      nlinarith
    · simp only [hcap, ↓reduceIte, mul_zero, zero_sub, sub_zero] at h
      dsimp [U, V, P, Z, activePrice]
      simp only [hcap, ↓reduceIte, mul_zero, zero_sub, sub_zero]
      simpa only [mul_neg] using h
  have hres := pathIntegral_mono (postStep a f M times) times
    (fun C t => f B*U C t - V C t - (a.b : ℝ)*P C t) Z
    (fun C => ((continuous_const.mul (hU C)).sub (hV C)).sub (continuous_const.mul (hP C)))
    hZ hpoint a.T A s l hsT hsort ht
  rw [pathIntegral_sub (postStep a f M times) times
      (fun C t => f B*U C t - V C t) (fun C t => (a.b : ℝ)*P C t)
      (fun C => (continuous_const.mul (hU C)).sub (hV C))
      (fun C => continuous_const.mul (hP C)),
    pathIntegral_sub (postStep a f M times) times (fun C t => f B*U C t) V
      (fun C => continuous_const.mul (hU C)) hV,
    pathIntegral_const_mul, pathIntegral_const_mul] at hres
  have hp := executed_price_ledger a f M hM times l A s hsT hsort ht
  have hv := gainPath_identity a f M times A s l
  have hnet := gainPath_sub_paidPath a f M times A l (fun i hi => (ht i hi).2)
  change Real.exp (s-a.T)*f A + f B * pathIntegral _ _ U _ _ _ _ + scorePath a f M times A l -
    pathIntegral _ _ Z _ _ _ _ - M*potential a s A.card ≤ _
  change gainPath a f M times A l = _ - _ - pathIntegral _ _ V _ _ _ _ at hv
  change -M*potential a s A.card ≤ _ - (a.b : ℝ)*pathIntegral _ _ P _ _ _ _ at hp
  linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.CoordinateRefresh -/
section
namespace SubmodularSecretary.InsuredPrice
open MeasureTheory

noncomputable def splitClocks {n : ℕ} (i : Fin (n+1)) :
    (Fin (n+1) → ℝ) ≃ᵐ (Fin n → ℝ) × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).trans MeasurableEquiv.prodComm

theorem splitClocks_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (splitClocks i) (uniformClocks (n+1)) ((uniformClocks n).prod unitLaw) := by
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) i).trans
    Measure.measurePreserving_swap

theorem splitClocks_update {n : ℕ} (i : Fin (n+1)) (times : Fin (n+1) → ℝ) (u : ℝ) :
    splitClocks i (Function.update times i u) = ((splitClocks i times).1, u) := by
  ext j <;> simp [splitClocks, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv,
    MeasurableEquiv.prodComm, Fin.removeNth, Fin.succAbove_ne]

theorem splitClocks_replace {n : ℕ} (i : Fin (n+1)) (times : Fin (n+1) → ℝ) (u : ℝ) :
    (splitClocks i).symm ((splitClocks i times).1,u) = Function.update times i u := by
  apply (splitClocks i).injective
  simp only [MeasurableEquiv.apply_symm_apply, splitClocks_update]

/-- Resampling one clock preserves the independent uniform-clock law. -/
theorem clock_refresh_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun z : (Fin (n+1) → ℝ) × ℝ => Function.update z.1 i z.2)
      ((uniformClocks (n+1)).prod unitLaw) (uniformClocks (n+1)) := by
  have h1 := (splitClocks_preserving i).prod (MeasurePreserving.id unitLaw)
  have h2 := replace_second_preserving (uniformClocks n) unitLaw
  have h3 := (splitClocks_preserving i).symm
  convert h3.comp (h2.comp h1) using 1
  funext z
  exact (splitClocks_replace i z.1 z.2).symm

theorem clock_integral_refresh {n : ℕ} (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℝ)
    (hF : Integrable F (uniformClocks (n+1))) :
    (∫ times, ∫ u, F (Function.update times i u) ∂unitLaw ∂uniformClocks (n+1)) =
      ∫ times, F times ∂uniformClocks (n+1) := by
  have hp := clock_refresh_preserving i
  have hi := hp.integrable_comp_of_integrable hF
  calc
    _ = ∫ z, F (Function.update z.1 i z.2) ∂(uniformClocks (n+1)).prod unitLaw :=
      (integral_prod _ hi).symm
    _ = _ := preserving_integral hp F hF.aestronglyMeasurable

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.DeletionExpectation -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Joint integrability for arbitrary measurable clock/time substitutions and
any measurable weight between zero and one. -/
theorem weighted_score_integrable {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) [IsFiniteMeasure mu] {n : ℕ} (a : Parameters)
    (f : Objective n) (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin n)) (i : Fin n)
    (times : Ω → Fin n → ℝ) (ht : ∀ e, Measurable (fun x => times x e))
    (u : Ω → ℝ) (hu : Measurable u) (w : ℝ → ℝ) (hw : Measurable w)
    (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) :
    Integrable (fun x => w (u x) * postScore a f M
      (postBefore a f M (times x) S (u x)) i (u x)) mu := by
  have hs := measurable_postBefore a f M times ht S u hu
  have hm := (hw.comp hu).mul (measurable_postScore a f M _ hs i u hu)
  apply Integrable.of_bound hm.aestronglyMeasurable (2 * ∑ B : Finset (Fin n), ‖f B‖)
  filter_upwards [] with x
  change ‖w (u x) * postScore a f M (postBefore a f M (times x) S (u x)) i (u x)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
  exact (mul_le_mul_of_nonneg_right (hw1 _) (norm_nonneg _)).trans
    (by simpa using postScore_bound a f M hM (postBefore a f M (times x) S (u x)) i (u x))

/-- The one-item deletion/Fubini inequality for the actual post-sample core.
No price-bound or independence hypothesis remains in this theorem. The weight
is any measurable [0,1]-valued function (in particular the truncated integrating
factor). The full sampled-policy value theorem is still a separate obligation. -/
theorem weighted_deletion_expectation {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin n)) (i : Fin n)
    (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) :
    (∫ u, w u * (∫ times, postScore a f M (postBefore a f M times S u) i u
        ∂uniformClocks n) ∂unitLaw) ≤
      ∫ times, w (times i) * postScore a f M
        (postBefore a f M times S (times i)) i (times i) ∂uniformClocks n := by
  let H := fun (z : (Fin n → ℝ) × ℝ) =>
    w z.2 * postScore a f M (postBefore a f M z.1 S z.2) i z.2
  let D := fun (z : (Fin n → ℝ) × ℝ) =>
    w z.2 * postScore a f M (postBefore a f M z.1 (S.erase i) z.2) i z.2
  let F := fun times : Fin n → ℝ =>
    w (times i) * postScore a f M (postBefore a f M times (S.erase i) (times i)) i (times i)
  have hH : Integrable H ((uniformClocks n).prod unitLaw) :=
    weighted_score_integrable _ a f M hM S i Prod.fst
      (fun e => (measurable_pi_apply e).comp measurable_fst) Prod.snd measurable_snd w hw hw0 hw1
  have hD : Integrable D ((uniformClocks n).prod unitLaw) :=
    weighted_score_integrable _ a f M hM (S.erase i) i Prod.fst
      (fun e => (measurable_pi_apply e).comp measurable_fst) Prod.snd measurable_snd w hw hw0 hw1
  have hF : Integrable F (uniformClocks n) :=
    weighted_score_integrable _ a f M hM (S.erase i) i id (fun e => measurable_pi_apply e)
      (fun times => times i) (measurable_pi_apply i) w hw hw0 hw1
  have hcomp : (∫ z, H z ∂(uniformClocks n).prod unitLaw) ≤
      ∫ z, D z ∂(uniformClocks n).prod unitLaw := by
    apply integral_mono_ae hH hD
    have hae := (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae
      (uniform_timestamps_distinct n)
    filter_upwards [hae] with z hz
    exact mul_le_mul_of_nonneg_left
      (postBefore_deletion_score a f M hM z.1 S i z.2 z.2 hz) (hw0 _)
  have hrefresh : (∫ z, D z ∂(uniformClocks n).prod unitLaw) =
      ∫ times, F times ∂uniformClocks n := by
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [integral_prod _ hD, ← clock_integral_refresh i F hF]
      apply integral_congr_ae
      filter_upwards [] with times
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [D, F]
      rw [Function.update_self, ← deleted_clock_independent a f M times S i u u]
  have hactual : (∫ times, F times ∂uniformClocks n) =
      ∫ times, w (times i) * postScore a f M
        (postBefore a f M times S (times i)) i (times i) ∂uniformClocks n := by
    apply integral_congr_ae
    filter_upwards [uniform_timestamps_distinct n] with times ht
    dsimp [F]
    rw [postBefore_at_arrival_delete a f M times S i ht]
  rw [integral_prod_symm _ hH] at hcomp
  simp only [H, integral_const_mul] at hcomp
  exact hcomp.trans_eq (hrefresh.trans hactual)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ScorePath -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- The path score is exactly the sum of scores immediately before each
arrival. Strict order is required only to identify the prefix by its clock. -/
theorem scorePath_eq_sum {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => times i < times j)) (A : Finset (Fin n)) :
    scorePath a f M times A l =
      ∑ i ∈ l.toFinset, Real.exp (times i-a.T) * postScore a f M
        ((l.filter (fun j => times j < times i)).foldl (postStep a f M times) A) i (times i) := by
  induction l generalizing A with
  | nil => simp [scorePath]
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hi : i ∉ l := fun h => (lt_irrefl (times i)) (hs.1 i h)
    have hnil : l.filter (fun j => times j < times i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      simpa only [decide_eq_true_eq] using not_lt_of_ge (hs.1 j hj).le
    rw [scorePath, ih hs.2, List.toFinset_cons, sum_insert (by simpa using hi)]
    simp only [List.filter_cons, lt_self_iff_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, hnil, List.foldl_nil]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hij := hs.1 j (List.mem_toFinset.mp hj)
    simp only [List.filter_cons, hij, decide_true, ↓reduceIte, List.foldl_cons]

/-- Post-horizon arrivals cannot change the output. -/
theorem postFold_before_horizon {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) :
    l.foldl (postStep a f M times) A =
      (l.filter (fun i => times i ≤ a.T)).foldl (postStep a f M times) A := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : times i ≤ a.T
    · simpa only [List.filter_cons, hi, decide_true, ↓reduceIte, List.foldl_cons] using
        ih (postStep a f M times A i)
    · have hstep : postStep a f M times A i = A := by simp [postStep, hi]
      simpa only [List.filter_cons, hi, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.foldl_cons, hstep] using ih A

/-- A bounded integrating factor, including the policy's stopping horizon. -/
noncomputable def scoreWeight (T t : ℝ) : ℝ :=
  if t ≤ T then Real.exp (t-T) else 0

theorem scoreWeight_nonneg (T t : ℝ) : 0 ≤ scoreWeight T t := by
  unfold scoreWeight
  split <;> positivity

theorem scoreWeight_le_one (T t : ℝ) : scoreWeight T t ≤ 1 := by
  unfold scoreWeight
  split
  · exact Real.exp_le_one_iff.mpr (by linarith)
  · norm_num

theorem measurable_scoreWeight (T : ℝ) : Measurable (scoreWeight T) := by
  unfold scoreWeight
  exact Measurable.ite measurableSet_Iic
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).measurable)
    measurable_const

/-- At the horizon, the executed score path is the sum of weighted scores of
all active items; items after the horizon contribute zero. -/
theorem scorePath_horizon_sum {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (S : Finset (Fin n)) (hinj : Function.Injective times) :
    scorePath a f M times ∅ ((timedArrivals S times).filter (fun i => times i ≤ a.T)) =
      ∑ i ∈ S, scoreWeight a.T (times i) *
        postScore a f M (postBefore a f M times S (times i)) i (times i) := by
  let l := timedArrivals S times
  have hstrict : l.Pairwise (fun i j => times i < times j) := by
    have hle := timedArrivals_sorted S times
    have hne := timedArrivals_nodup S times
    have hh : l.Pairwise (fun i j => times i ≤ times j ∧ i ≠ j) := hle.and hne
    apply hh.imp
    intro i j h
    exact lt_of_le_of_ne h.1 (fun he => h.2 (hinj he))
  rw [scorePath_eq_sum a f M times _ (hstrict.filter _)]
  have hset : (l.filter (fun i => times i ≤ a.T)).toFinset = S.filter (fun i => times i ≤ a.T) := by
    ext i
    simp [l]
  change (∑ i ∈ (l.filter (fun i => times i ≤ a.T)).toFinset, _) = _
  rw [hset, sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases ht : times i ≤ a.T
  · simp only [ht, ↓reduceIte, scoreWeight]
    have hfilter : (l.filter (fun j => times j ≤ a.T)).filter (fun j => times j < times i) =
        l.filter (fun j => times j < times i) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro j _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · tauto
      · intro h
        exact ⟨h, h.le.trans ht⟩
    rw [hfilter]
    rfl
  · simp [scoreWeight, ht]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ScoreExpectation -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Integrability of the actual finite path score, obtained from its almost-sure
arrival-score representation. -/
theorem scorePath_integrable {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin n)) :
    Integrable (fun times => scorePath a f M times ∅
      ((timedArrivals S times).filter (fun i => times i ≤ a.T))) (uniformClocks n) := by
  have hsum : Integrable (fun times => ∑ i ∈ S, scoreWeight a.T (times i) *
      postScore a f M (postBefore a f M times S (times i)) i (times i)) (uniformClocks n) :=
    integrable_finsetSum S (fun i _ => weighted_score_integrable _ a f M hM S i
      id (fun e => measurable_pi_apply e) (fun times => times i) (measurable_pi_apply i)
      (scoreWeight a.T) (measurable_scoreWeight _) (scoreWeight_nonneg _) (scoreWeight_le_one _))
  apply hsum.congr
  filter_upwards [uniform_timestamps_distinct n] with times ht
  exact (scorePath_horizon_sum a f M times S ht).symm

/-- The expected integrated score of any fixed benchmark contained in the
active set is at most the expected score actually earned along the price path.
This closes the score cancellation in the deterministic value ledger; it does
not assert a cap-probability or sample-averaging bound. -/
theorem expected_score_cancellation {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (S B : Finset (Fin n)) (hBS : B ⊆ S) :
    (∫ times, ∫ u, scoreWeight a.T u *
      ∑ i ∈ B, postScore a f M (postBefore a f M times S u) i u
      ∂unitLaw ∂uniformClocks n) ≤
      ∫ times, scorePath a f M times ∅
        ((timedArrivals S times).filter (fun i => times i ≤ a.T)) ∂uniformClocks n := by
  let H := fun (i : Fin n) (z : (Fin n → ℝ) × ℝ) =>
    scoreWeight a.T z.2 * postScore a f M (postBefore a f M z.1 S z.2) i z.2
  let F := fun (i : Fin n) (times : Fin n → ℝ) =>
    scoreWeight a.T (times i) * postScore a f M
      (postBefore a f M times S (times i)) i (times i)
  have hH (i) : Integrable (H i) ((uniformClocks n).prod unitLaw) :=
    weighted_score_integrable _ a f M hM S i Prod.fst
      (fun e => (measurable_pi_apply e).comp measurable_fst) Prod.snd measurable_snd
      (scoreWeight a.T) (measurable_scoreWeight _) (scoreWeight_nonneg _) (scoreWeight_le_one _)
  have hF (i) : Integrable (F i) (uniformClocks n) :=
    weighted_score_integrable _ a f M hM S i id (fun e => measurable_pi_apply e)
      (fun times => times i) (measurable_pi_apply i)
      (scoreWeight a.T) (measurable_scoreWeight _) (scoreWeight_nonneg _) (scoreWeight_le_one _)
  have hsum := integrable_finsetSum B (fun i _ => hH i)
  have hleft : (∫ times, ∫ u, scoreWeight a.T u *
      ∑ i ∈ B, postScore a f M (postBefore a f M times S u) i u ∂unitLaw ∂uniformClocks n) =
      ∑ i ∈ B, ∫ z, H i z ∂(uniformClocks n).prod unitLaw := by
    rw [← integral_finsetSum B (fun i _ => hH i), integral_prod _ hsum]
    simp only [H, mul_sum]
  have hsingle (i : Fin n) : (∫ z, H i z ∂(uniformClocks n).prod unitLaw) ≤
      ∫ times, F i times ∂uniformClocks n := by
    rw [integral_prod_symm _ (hH i)]
    simp only [H, integral_const_mul]
    exact weighted_deletion_expectation a f M hM S i (scoreWeight a.T)
      (measurable_scoreWeight _) (scoreWeight_nonneg _) (scoreWeight_le_one _)
  have hsub : (∑ i ∈ B, ∫ times, F i times ∂uniformClocks n) ≤
      ∑ i ∈ S, ∫ times, F i times ∂uniformClocks n := by
    apply sum_le_sum_of_subset_of_nonneg hBS
    intro i _ _
    apply integral_nonneg
    intro times
    exact mul_nonneg (scoreWeight_nonneg _ _) (postScore_nonneg _ _ _ _ _ _)
  rw [hleft]
  calc
    _ ≤ ∑ i ∈ B, ∫ times, F i times ∂uniformClocks n := sum_le_sum (fun i _ => hsingle i)
    _ ≤ ∑ i ∈ S, ∫ times, F i times ∂uniformClocks n := hsub
    _ = ∫ times, ∑ i ∈ S, F i times ∂uniformClocks n :=
      (integral_finsetSum S (fun i _ => hF i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [uniform_timestamps_distinct n] with times ht
      exact (scorePath_horizon_sum a f M times S ht).symm

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PathExecution -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- The continuous path ledger is the integral of the actual strict-before
execution. The finitely many arrival endpoints do not affect the integral. -/
theorem pathIntegral_postBefore {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (times : Fin n → ℝ) (hT : 0 ≤ a.T)
    (ht : ∀ i ∈ S, 0 ≤ times i)
    (H : Finset (Fin n) → ℝ → ℝ) (hH : ∀ A, Continuous (H A)) :
    pathIntegral (postStep a f M times) times H a.T ∅ 0
      ((timedArrivals S times).filter (fun i => times i ≤ a.T)) =
      ∫ u in 0..a.T, H (postBefore a f M times S u) u := by
  let l := (timedArrivals S times).filter (fun i => times i ≤ a.T)
  have hs : l.Pairwise (fun i j => times i ≤ times j) :=
    (timedArrivals_sorted S times).filter _
  have hl : ∀ i ∈ l, 0 ≤ times i ∧ times i ≤ a.T := by
    intro i hi
    have h := List.mem_filter.mp hi
    exact ⟨ht i ((mem_timedArrivals S times i).mp h.1), of_decide_eq_true h.2⟩
  rw [(pathIntegral_eq_integral (postStep a f M times) times H hH a.T ∅ 0 l hT hs hl).2]
  have hne : ∀ᵐ u : ℝ ∂volume, ∀ i : Fin n, u ≠ times i := by
    rw [ae_all_iff]
    intro i
    exact volume.ae_ne (times i)
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hne] with u hu
  intro huI
  rw [Set.uIoc_of_le hT] at huI
  rw [pathAt_eq_fold_filter _ _ _ _ hs]
  have hfilter : l.filter (fun i => times i ≤ u) =
      (timedArrivals S times).filter (fun i => times i < u) := by
    dsimp [l]
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      exact lt_of_le_of_ne h.1 (hu i).symm
    · intro h
      exact ⟨h.le, h.le.trans huI.2⟩
  rw [hfilter]
  rfl

/-- The bounded score weight realizes the interval integrating factor under the
uniform clock law. No integrability convention is needed for this identity. -/
theorem scoreWeight_integral (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (g : ℝ → ℝ) :
    (∫ u, scoreWeight T u * g u ∂unitLaw) = ∫ u in 0..T, Real.exp (u-T)*g u := by
  have h : (fun u => scoreWeight T u*g u) =
      (fun u => if u ≤ T then Real.exp (u-T)*g u else 0) := by
    funext u
    by_cases hu : u ≤ T <;> simp [scoreWeight, hu]
  rw [h]
  exact unit_integral_truncate _ T hT0 hT1

/-- The integrated scores in the executed value ledger cancel in expectation
against the scores earned on arrivals. -/
theorem expected_path_score_cancellation {n : ℕ} (a : Parameters)
    (hT0 : 0 ≤ a.T) (hT1 : a.T ≤ 1) (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (S B : Finset (Fin n)) (hBS : B ⊆ S) :
    (∫ times, pathIntegral (postStep a f M times) times
      (fun A u => Real.exp (u-a.T) * ∑ i ∈ B, postScore a f M A i u) a.T ∅ 0
      ((timedArrivals S times).filter (fun i => times i ≤ a.T)) ∂uniformClocks n) ≤
      ∫ times, scorePath a f M times ∅
        ((timedArrivals S times).filter (fun i => times i ≤ a.T)) ∂uniformClocks n := by
  have h := expected_score_cancellation a f M hM S B hBS
  simp_rw [scoreWeight_integral a.T hT0 hT1] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [uniform_timestamps_interior n] with times ht
  exact pathIntegral_postBefore a f M S times hT0 (fun i _ => (ht i).1)
    _ (fun A => (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
      (continuous_finset_sum B (fun i _ => continuous_postScore a f M A i)))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.FixedSample -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Every finite state statistic of the pre-arrival path is integrable after
multiplication by the bounded integrating factor. -/
theorem weighted_state_integrable {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (S : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2 *
      g (postBefore a f M z.1 S z.2)) ((uniformClocks n).prod unitLaw) := by
  have hs := measurable_postBefore a f M Prod.fst
    (fun e => (measurable_pi_apply e).comp measurable_fst) S Prod.snd measurable_snd
  have hg : Measurable g := measurable_of_countable g
  have hm := ((measurable_scoreWeight a.T).comp measurable_snd).mul (hg.comp hs)
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ A : Finset (Fin n), ‖g A‖)
  filter_upwards [] with z
  change ‖scoreWeight a.T z.2 * g (postBefore a f M z.1 S z.2)‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (scoreWeight_nonneg _ _)]
  exact (mul_le_mul_of_nonneg_right (scoreWeight_le_one _ _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using (single_le_sum (fun A _ => norm_nonneg (g A))
      (mem_univ (postBefore a f M z.1 S z.2))))

theorem postRun_value_integrable {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (S : Finset (Fin n)) :
    Integrable (fun times => f (postRunList a f M times (timedArrivals S times)))
      (uniformClocks n) := by
  have hs : Measurable (fun times : Fin n → ℝ =>
      postRunList a f M times (timedArrivals S times)) :=
    measurable_finite_select
      (fun (choice : (Fin n × Fin n) → Bool) times =>
        (S.toList.mergeSort (fun i j => choice (i,j))).foldl (postStep a f M times) ∅)
      (fun _ => measurable_postFold a f M id (fun i => measurable_pi_apply i) _
        (fun _ => ∅) measurable_const)
      (fun times ij => decide (times ij.1 ≤ times ij.2))
      (measurable_time_comparisons id (fun i => measurable_pi_apply i))
  have hf : Measurable f := measurable_of_countable f
  apply Integrable.of_bound (hf.comp hs).aestronglyMeasurable (∑ A : Finset (Fin n), ‖f A‖)
  filter_upwards [] with times
  exact single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)

/-- The complete fixed-sample expected-value bound for the executed capped core.
The remaining performance loss is the actual expected cap-free exposure. No
stochastic burst domination or sample averaging is assumed proved here. -/
theorem fixed_sample_value_bound {n : ℕ} (a : Parameters) (hT0 : 0 ≤ a.T) (hT1 : a.T ≤ 1)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (S B : Finset (Fin n)) (hBS : B ⊆ S) (hB : B.card ≤ a.b) :
    Real.exp (-a.T)*f ∅ + f B *
      (∫ times, ∫ u, scoreWeight a.T u *
        (if (postBefore a f M times S u).card < a.k then (1 : ℝ) else 0)
        ∂unitLaw ∂uniformClocks n) - M*potential a 0 0 ≤
      ∫ times, f (postRunList a f M times (timedArrivals S times)) ∂uniformClocks n := by
  letI := clocks_probability n
  let U := fun times : Fin n → ℝ => ∫ u, scoreWeight a.T u *
    (if (postBefore a f M times S u).card < a.k then (1 : ℝ) else 0) ∂unitLaw
  let Z := fun times : Fin n → ℝ => ∫ u, scoreWeight a.T u *
    ∑ i ∈ B, postScore a f M (postBefore a f M times S u) i u ∂unitLaw
  let G := fun times : Fin n → ℝ => scorePath a f M times ∅
    ((timedArrivals S times).filter (fun i => times i ≤ a.T))
  let V := fun times : Fin n → ℝ => f (postRunList a f M times (timedArrivals S times))
  have hU : Integrable U (uniformClocks n) :=
    (weighted_state_integrable a f M S (fun A => if A.card < a.k then 1 else 0)).integral_prod_left
  have hZjoint : Integrable (fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2 *
      ∑ i ∈ B, postScore a f M (postBefore a f M z.1 S z.2) i z.2)
      ((uniformClocks n).prod unitLaw) := by
    simp_rw [mul_sum]
    exact integrable_finsetSum B (fun i _ => weighted_score_integrable _ a f M hM S i
      Prod.fst (fun e => (measurable_pi_apply e).comp measurable_fst) Prod.snd measurable_snd
      (scoreWeight a.T) (measurable_scoreWeight _) (scoreWeight_nonneg _) (scoreWeight_le_one _))
  have hZ : Integrable Z (uniformClocks n) := hZjoint.integral_prod_left
  have hG : Integrable G (uniformClocks n) := scorePath_integrable a f M hM S
  have hV : Integrable V (uniformClocks n) := postRun_value_integrable a f M S
  have hpoint : ∀ᵐ times ∂uniformClocks n,
      Real.exp (-a.T)*f ∅ + f B*U times + G times - Z times - M*potential a 0 0 ≤ V times := by
    filter_upwards [uniform_timestamps_interior n] with times ht
    let l := (timedArrivals S times).filter (fun i => times i ≤ a.T)
    have hl : ∀ i ∈ l, 0 ≤ times i ∧ times i ≤ a.T := by
      intro i hi
      exact ⟨(ht i).1, of_decide_eq_true (List.mem_filter.mp hi).2⟩
    have h := executed_value_bound a f hf hm hn M hM B hB times l ∅ 0 hT0
      ((timedArrivals_sorted S times).filter _) hl
    have hcu (A : Finset (Fin n)) : Continuous (fun u : ℝ =>
        Real.exp (u-a.T)*(if A.card < a.k then (1 : ℝ) else 0)) := by fun_prop
    have hcz (A : Finset (Fin n)) : Continuous (fun u : ℝ =>
        Real.exp (u-a.T)*∑ i ∈ B, postScore a f M A i u) :=
      (Real.continuous_exp.comp (continuous_id.sub continuous_const)).mul
        (continuous_finset_sum B (fun i _ => continuous_postScore a f M A i))
    rw [pathIntegral_postBefore a f M S times hT0 (fun i _ => (ht i).1) _ hcu,
      pathIntegral_postBefore a f M S times hT0 (fun i _ => (ht i).1) _ hcz] at h
    rw [← scoreWeight_integral a.T hT0 hT1, ← scoreWeight_integral a.T hT0 hT1] at h
    have hout := postFold_before_horizon a f M times (timedArrivals S times) ∅
    simpa only [zero_sub, card_empty, U, Z, G, V, postRunList, hout] using h
  have hint := integral_mono_ae
    (((((integrable_const (Real.exp (-a.T)*f ∅)).add (hU.const_mul (f B))).add hG).sub hZ).sub
      (integrable_const (M*potential a 0 0))) hV hpoint
  simp only [Pi.sub_apply, Pi.add_apply] at hint
  have hC : Integrable (fun _ : Fin n → ℝ => Real.exp (-a.T)*f ∅) (uniformClocks n) := integrable_const _
  have hD : Integrable (fun _ : Fin n → ℝ => M*potential a 0 0) (uniformClocks n) := integrable_const _
  have hCU : Integrable (fun x => Real.exp (-a.T)*f ∅ + f B*U x) (uniformClocks n) := hC.add (hU.const_mul _)
  have hCUG : Integrable (fun x => Real.exp (-a.T)*f ∅ + f B*U x + G x) (uniformClocks n) := hCU.add hG
  have hCUGZ : Integrable (fun x => Real.exp (-a.T)*f ∅ + f B*U x + G x - Z x) (uniformClocks n) := hCUG.sub hZ
  rw [integral_sub hCUGZ hD, integral_sub hCUG hZ,
    integral_add hCU hG, integral_add hC (hU.const_mul (f B))] at hint
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hint
  have hcancel := expected_score_cancellation a f M hM S B hBS
  change (∫ times, Z times ∂uniformClocks n) ≤ ∫ times, G times ∂uniformClocks n at hcancel
  change Real.exp (-a.T)*f ∅ + f B*(∫ times, U times ∂uniformClocks n) - M*potential a 0 0 ≤ _
  linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Sample -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem sampleMaximum_nonneg {n : ℕ} (a : Parameters) (f : Objective n)
    (times : Fin n → ℝ) : 0 ≤ sampleMaximum a f times := by
  classical
  exact le_max' _ 0 (mem_insert_self _ _)

theorem sampleMaximum_le {n : ℕ} (a : Parameters) (hk : 1 ≤ a.k) (f : Objective n)
    (times : Fin n → ℝ) : sampleMaximum a f times ≤ optimum a.k f - f ∅ := by
  classical
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact sub_nonneg.mpr (le_optimum a.k f ∅ (by simp))
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact sub_le_sub_right (le_optimum a.k f {i} (by simpa using hk)) _

theorem sampleMaximum_measurable {n : ℕ} (a : Parameters) (f : Objective n) :
    Measurable (sampleMaximum a f) := by
  classical
  let flags := fun times : Fin n → ℝ => fun i => decide (times i < a.p)
  have hflags : Measurable flags := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    have hlt : MeasurableSet {times : Fin n → ℝ | times i < a.p} :=
      measurableSet_lt (measurable_pi_apply i) measurable_const
    simpa only [flags, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using hlt
  let maximum := fun flags : Fin n → Bool =>
    (insert 0 ((univ.filter (fun i => flags i = true)).image (fun i => f {i} - f ∅))).max' (by simp)
  convert (show Measurable maximum from Measurable.of_discrete).comp hflags using 1
  ext times
  simp [sampleMaximum, maximum, flags, Function.comp_def]

theorem sampleMaximum_integrable {n : ℕ} (a : Parameters) (f : Objective n) :
    Integrable (sampleMaximum a f) (uniformClocks n) := by
  classical
  letI := clocks_probability n
  have hn : ∀ times, 0 ≤ sampleMaximum a f times := sampleMaximum_nonneg a f
  have hb : ∀ times, sampleMaximum a f times ≤
      ∑ i : Fin n, |f {i} - f ∅| := by
    intro times
    apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · positivity
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (le_abs_self _).trans (single_le_sum (f := fun j : Fin n => |f {j} - f ∅|) (fun j _ => abs_nonneg _) (mem_univ i))
  apply Integrable.of_bound (sampleMaximum_measurable a f).aestronglyMeasurable
    (∑ i : Fin n, |f {i} - f ∅|)
  exact Filter.Eventually.of_forall fun times => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn times)]
    exact hb times

theorem meanSampleMaximum_nonneg (n : ℕ) (a : Parameters) (f : Objective n) :
    0 ≤ meanSampleMaximum n a f := integral_nonneg (sampleMaximum_nonneg a f)

theorem meanSampleMaximum_le (n : ℕ) (a : Parameters) (hk : 1 ≤ a.k) (f : Objective n) :
    meanSampleMaximum n a f ≤ optimum a.k f - f ∅ := by
  letI := clocks_probability n
  have h := integral_mono (sampleMaximum_integrable a f)
    (integrable_const (optimum a.k f - f ∅)) (sampleMaximum_le a hk f)
  simpa [meanSampleMaximum] using h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.SampleAveraging -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def sampledCoreValue {n : ℕ} (a : Parameters) (f : Objective n)
    (flags times : Fin n → ℝ) : ℝ :=
  f (postRunList a f (setGainMaximum f (sampleSet a.p flags)) times
    (timedArrivals (univ \ sampleSet a.p flags) times))

theorem sample_splice_value_ae {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp0 : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) :
    (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
      f (coinOutput n a f true (spliceTimes a.p z.1 z.2))) =ᵐ[(uniformClocks n).prod (uniformClocks n)]
      (fun z => sampledCoreValue a f z.1 z.2) := by
  have hinterior := (measurePreserving_snd (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
    (uniform_timestamps_interior n)
  have hdistinct := (measurePreserving_snd (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
    (uniform_timestamps_distinct n)
  filter_upwards [hinterior, hdistinct] with z ht hi
  have h := output_price_splice a hk hp0 hp1 f (fun _ => 0) z.1 z.2 ht hi
  rw [coinOutput_eq_output]
  exact congrArg f h

theorem sampledCoreValue_integrable {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp0 : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) :
    Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => sampledCoreValue a f z.1 z.2)
      ((uniformClocks n).prod (uniformClocks n)) := by
  have hF : Integrable (fun times => f (coinOutput n a f true times)) (uniformClocks n) :=
    finite_value_integrable _ _ (measurable_coinOutput_fixed n a f true) f
  have hcomp := (spliceTimes_preserving n a.p hp0.le hp1.le).integrable_comp_of_integrable hF
  exact hcomp.congr (sample_splice_value_ae a hk hp0 hp1 f)

/-- The actual price branch equals the average of the independent fixed-sample
cores. Both integrability and the execution/law correspondence are discharged. -/
theorem price_expectation_sample_decomposition {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp0 : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) :
    branchExpectation n a f true =
      ∫ flags, ∫ times, sampledCoreValue a f flags times ∂uniformClocks n ∂uniformClocks n := by
  have hF : Integrable (fun times => f (coinOutput n a f true times)) (uniformClocks n) :=
    finite_value_integrable _ _ (measurable_coinOutput_fixed n a f true) f
  have h := preserving_integral (spliceTimes_preserving n a.p hp0.le hp1.le) _ hF.aestronglyMeasurable
  change _ = branchExpectation n a f true at h
  rw [← h, integral_congr_ae (sample_splice_value_ae a hk hp0 hp1 f)]
  exact integral_prod _ (sampledCoreValue_integrable a hk hp0 hp1 f)

/-- The same sample statistic is used by the actual online sample and by the
independent-flags representation. -/
theorem sampleMaximum_splice {n : ℕ} (a : Parameters) (hp0 : 0 < a.p) (hp1 : a.p < 1)
    (f : Objective n) (flags times : Fin n → ℝ) (ht : ∀ i, 0 ≤ times i ∧ times i < 1) :
    sampleMaximum a f (spliceTimes a.p flags times) = setGainMaximum f (sampleSet a.p flags) := by
  have hset : univ.filter (fun i => spliceTimes a.p flags times i < a.p) = sampleSet a.p flags := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact splice_cutoff_iff a.p hp0 hp1 flags times ht i
  change setGainMaximum f _ = _
  rw [hset]

/-- The sample maximum in the insurance assembly is exactly the flags-average
used in conditioning the price analysis. -/
theorem meanSampleMaximum_flags {n : ℕ} (a : Parameters) (hp0 : 0 < a.p) (hp1 : a.p < 1)
    (f : Objective n) :
    meanSampleMaximum n a f = ∫ flags, setGainMaximum f (sampleSet a.p flags) ∂uniformClocks n := by
  letI := clocks_probability n
  have hF := sampleMaximum_integrable a f
  have hcomp := (spliceTimes_preserving n a.p hp0.le hp1.le).integrable_comp_of_integrable hF
  have heq : (fun z : (Fin n → ℝ) × (Fin n → ℝ) => sampleMaximum a f (spliceTimes a.p z.1 z.2))
      =ᵐ[(uniformClocks n).prod (uniformClocks n)]
      (fun z => setGainMaximum f (sampleSet a.p z.1)) := by
    have hinterior := (measurePreserving_snd (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
      (uniform_timestamps_interior n)
    filter_upwards [hinterior] with z ht
    exact sampleMaximum_splice a hp0 hp1 f z.1 z.2 ht
  have h := preserving_integral (spliceTimes_preserving n a.p hp0.le hp1.le) _ hF.aestronglyMeasurable
  change _ = meanSampleMaximum n a f at h
  rw [← h, integral_congr_ae heq, integral_prod _ (hcomp.congr heq)]
  simp only [integral_const, probReal_univ, one_smul]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BernoulliSets -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Exact probability of a specified sample intersection with a fixed set. -/
theorem sample_intersection_indicator {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (O S : Finset (Fin n)) (hSO : S ⊆ O) :
    (∫ flags, if O ∩ sampleSet p flags = S then (1 : ℝ) else 0 ∂uniformClocks n) =
      p^S.card * (1-p)^(O.card-S.card) := by
  let g := fun (i : Fin n) (t : ℝ) => if i ∈ O then
    (if decide (t ≤ p) = decide (i ∈ S) then (1 : ℝ) else 0) else 1
  have hpoint (flags : Fin n → ℝ) :
      (if O ∩ sampleSet p flags = S then (1 : ℝ) else 0) = ∏ i, g i (flags i) := by
    simp only [g, prod_ite_mem, univ_inter, prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i hi
      have he := Finset.ext_iff.mp h i
      simpa [mem_inter, sampleSet, hi] using he
    · intro h
      ext i
      by_cases hi : i ∈ O
      · simpa [mem_inter, sampleSet, hi] using h i hi
      · have his : i ∉ S := fun hs => hi (hSO hs)
        simp [hi, his]
  simp_rw [hpoint]
  change (∫ flags, ∏ i, g i (flags i) ∂Measure.pi (fun _ : Fin n => unitLaw)) = _
  rw [integral_fin_nat_prod_eq_prod]
  have hi (i : Fin n) : (∫ t, g i t ∂unitLaw) = if i ∈ O then
      (if i ∈ S then p else 1-p) else 1 := by
    by_cases hio : i ∈ O
    · simp only [g, hio, ↓reduceIte]
      simpa only [decide_eq_true_eq] using mark_bit_integral p hp0 hp1 (decide (i ∈ S))
    · simp [g, hio]
  simp_rw [hi]
  rw [prod_ite_mem, univ_inter, prod_ite]
  have hfilter : O.filter (fun i => i ∈ S) = S := filter_mem_eq_inter.trans (inter_eq_right.mpr hSO)
  have hfilter' : O.filter (fun i => i ∉ S) = O \ S := by ext i; simp
  rw [hfilter, hfilter']
  simp [card_sdiff_of_subset hSO]

/-- Every statistic of the sampled intersection has the exact finite Bernoulli
subset average. This identity includes arbitrary submodular value statistics. -/
theorem sample_intersection_average {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (O : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    (∫ flags, F (O ∩ sampleSet p flags) ∂uniformClocks n) =
      ∑ S ∈ O.powerset, p^S.card*(1-p)^(O.card-S.card)*F S := by
  have hpoint (flags : Fin n → ℝ) : F (O ∩ sampleSet p flags) =
      ∑ S ∈ O.powerset, (if O ∩ sampleSet p flags = S then (1 : ℝ) else 0)*F S := by
    rw [sum_eq_single (O ∩ sampleSet p flags)]
    · simp
    · intro S hS hne
      simp [Ne.symm hne]
    · simp [inter_subset_left]
  have hi (S : Finset (Fin n)) : Integrable (fun flags =>
      (if O ∩ sampleSet p flags = S then (1 : ℝ) else 0)*F S) (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n p)
      (fun sample => (if O ∩ sample = S then 1 else 0)*F S)
  simp_rw [hpoint]
  rw [integral_finsetSum O.powerset (fun S _ => hi S)]
  apply sum_congr rfl
  intro S hS
  rw [integral_mul_const, sample_intersection_indicator p hp0 hp1 O S (mem_powerset.mp hS)]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BinomialMean -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory ProbabilityTheory
open scoped unitInterval ProbabilityTheory

noncomputable def binomialWeight (k : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ)*p^j*(1-p)^(k-j)

theorem binomialWeight_sum (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j ∈ range (k+1), binomialWeight k p j) = 1 := by
  let q : I := ⟨p,hp0,hp1⟩
  have h := integral_binomial (n := k) (p := q) (fun _ : ℕ => (1 : ℝ))
  simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one,
    ← Nat.range_succ_eq_Iic, q, binomialWeight] using h.symm

theorem binomialWeight_mean (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j ∈ range (k+1), binomialWeight k p j*(j : ℝ)) = p*k := by
  let q : I := ⟨p,hp0,hp1⟩
  have h := integral_of_hasLaw_binomial (n := k) (p := q) (HasLaw.id (μ := Bin(ℝ, k, q)))
  rw [integral_map_cast_binomial] at h
  simpa only [id_eq, smul_eq_mul, ← Nat.range_succ_eq_Iic, q, binomialWeight] using h

/-- The paper's exact pi coefficient is the expected retained benchmark
cardinality divided by k, after capping the nonsampled optimum at k-s. -/
theorem binomial_capped_mean (k s : ℕ) (hk : 0 < k) (hs : s ≤ k)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ j ∈ range (k+1), binomialWeight k p j * ((k-max s j : ℕ) : ℝ)) =
      (k : ℝ)*pi k s p := by
  have hpoint (j : ℕ) (hj : j ∈ range (k+1)) :
      ((k-max s j : ℕ) : ℝ) = (k : ℝ)-j-((s-j : ℕ) : ℝ) := by
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    have hn : k-max s j+j+(s-j) = k := by omega
    have hr := congrArg (fun x : ℕ => (x : ℝ)) hn
    push_cast at hr
    linarith
  have hsum : (∑ j ∈ range (k+1), binomialWeight k p j * ((k-max s j : ℕ) : ℝ)) =
      (k : ℝ)*(1-p) - ∑ j ∈ range (k+1), binomialWeight k p j * ((s-j : ℕ) : ℝ) := by
    calc
      _ = ∑ j ∈ range (k+1), ((k : ℝ)*binomialWeight k p j -
          binomialWeight k p j*j - binomialWeight k p j*((s-j : ℕ) : ℝ)) := by
        apply sum_congr rfl
        intro j hj
        rw [hpoint j hj]
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, binomialWeight_sum k p hp0 hp1,
          binomialWeight_mean k p hp0 hp1]
        ring
  have htruncate : (∑ j ∈ range (k+1), binomialWeight k p j * ((s-j : ℕ) : ℝ)) =
      ∑ j ∈ range s, binomialWeight k p j * ((s-j : ℕ) : ℝ) := by
    symm
    apply sum_subset (range_mono (by omega : s ≤ k+1))
    intro j hj hjs
    have hsj : s ≤ j := by simpa only [mem_range, not_lt] using hjs
    simp [Nat.sub_eq_zero_of_le hsj]
  rw [hsum, htruncate]
  unfold pi
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
  have heq : (∑ j ∈ range s, binomialWeight k p j * ((s-j : ℕ) : ℝ)) =
      ∑ j ∈ range s, ((s-j : ℕ) : ℝ)*(k.choose j : ℝ)*p^j*(1-p)^(k-j) := by
    apply sum_congr rfl
    intro j hj
    dsimp [binomialWeight]
    ring
  rw [heq]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BudgetThinning -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Every statistic of a sampled cardinality has the exact binomial average. -/
theorem sample_cardinality_average {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (O : Finset (Fin n)) (F : ℕ → ℝ) :
    (∫ flags, F (O ∩ sampleSet p flags).card ∂uniformClocks n) =
      ∑ j ∈ range (O.card+1), binomialWeight O.card p j*F j := by
  rw [sample_intersection_average p hp0 hp1 O (fun S => F S.card),sum_powerset]
  apply sum_congr rfl
  intro j hj
  have he (S : Finset (Fin n)) (hS : S ∈ O.powersetCard j) :
      p^S.card*(1-p)^(O.card-S.card)*F S.card = p^j*(1-p)^(O.card-j)*F j := by
    rw [(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl he,sum_const,card_powersetCard]
  simp only [nsmul_eq_mul,binomialWeight]
  ring

noncomputable def sampleShortfall (k s : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (k+1), binomialWeight k p j*((s-j : ℕ) : ℝ)

theorem sampleShortfall_nonneg (k s : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ sampleShortfall k s p := by
  apply sum_nonneg
  intro j hj
  unfold binomialWeight
  positivity

/-- A larger benchmark has a stochastically larger sampled intersection.
The coupling uses the same independent sample flags on nested fixed sets. -/
theorem sampleShortfall_antitone (s : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Antitone (fun k => sampleShortfall k s p) := by
  intro k K hkK
  obtain ⟨O,hO,hcard⟩ := exists_subset_card_eq (s := (univ : Finset (Fin K))) (by simpa using hkK)
  have hi (A : Finset (Fin K)) : Integrable
      (fun flags => ((s-(A ∩ sampleSet p flags).card : ℕ) : ℝ)) (uniformClocks K) :=
    finite_value_integrable _ _ (sampleSet_measurable K p)
      (fun S => ((s-(A ∩ S).card : ℕ) : ℝ))
  have h := integral_mono (hi univ) (hi O) (fun flags => by
    have hc : (O ∩ sampleSet p flags).card ≤ (univ ∩ sampleSet p flags).card :=
      card_le_card (inter_subset_inter hO (Subset.refl _))
    exact (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le_sub_left hc s))
  rw [sample_cardinality_average p hp0 hp1 (univ : Finset (Fin K)) (fun j => ((s-j : ℕ) : ℝ)),
    sample_cardinality_average p hp0 hp1 O (fun j => ((s-j : ℕ) : ℝ)),card_univ,Fintype.card_fin,hcard] at h
  exact h

theorem pi_eq_shortfall (k s : ℕ) (hs : s ≤ k) (p : ℝ) :
    pi k s p = 1-p-sampleShortfall k s p/k := by
  have ht : sampleShortfall k s p =
      ∑ j ∈ range s, ((s-j : ℕ) : ℝ)*(k.choose j : ℝ)*p^j*(1-p)^(k-j) := by
    unfold sampleShortfall
    have he : (∑ j ∈ range (k+1), binomialWeight k p j*((s-j : ℕ) : ℝ)) =
        ∑ j ∈ range s, binomialWeight k p j*((s-j : ℕ) : ℝ) := by
      symm
      apply sum_subset (range_mono (by omega : s ≤ k+1))
      intro j hj hjs
      have hj' : s ≤ j := by simpa only [mem_range,not_lt] using hjs
      simp [Nat.sub_eq_zero_of_le hj']
    rw [he]
    apply sum_congr rfl
    intro j hj
    unfold binomialWeight
    ring
  rw [ht]
  rfl

/-- Uniform-budget step (i) in `mon:cor:rows`: the thinning coefficient can be
bounded below at the row's initial budget. -/
theorem pi_mono_budget (k K s : ℕ) (hk : 0 < k) (hs : s ≤ k) (hkK : k ≤ K)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : pi k s p ≤ pi K s p := by
  rw [pi_eq_shortfall k s hs,pi_eq_shortfall K s (hs.trans hkK)]
  apply sub_le_sub_left
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hk.trans_le hkK
  calc
    sampleShortfall K s p/K ≤ sampleShortfall k s p/K :=
      div_le_div_of_nonneg_right (sampleShortfall_antitone s p hp0 hp1 hkK) hK0.le
    _ ≤ sampleShortfall k s p/k :=
      div_le_div_of_nonneg_left (sampleShortfall_nonneg k s p hp0 hp1) hk0 (by exact_mod_cast hkK)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BudgetBurst -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Uniform-budget step (iii) of `mon:cor:rows`: all extra release windows at
a larger budget require at least the smaller budget's full-window cap. -/
theorem burst_mono_budget (a A : Parameters) (hk : A.k ≤ a.k) (hm : a.m = A.m)
    (hT : a.T = A.T) (hAm : A.m < A.k) (t : ℝ) (u U : ℕ → ℝ)
    (hu : ∀ d ∈ Icc 1 A.c, u d ≤ U d) {ell : ℕ} (times : Fin ell → ℝ) :
    Burst a t u times → Burst A t U times := by
  rintro (⟨d,hd,hcount⟩ | hcount)
  · by_cases hdA : d ≤ A.c
    · left
      have hd' : d ∈ Icc 1 A.c := mem_Icc.mpr ⟨(mem_Icc.mp hd).1,hdA⟩
      refine ⟨d,hd',?_⟩
      rw [hm,hT] at hcount
      apply hcount.trans
      apply windowCount_mono times
      · exact max_le_max_left 0 (sub_le_sub_left (hu d hd') A.T)
      · exact le_rfl
    · right
      have hthreshold : A.k ≤ a.m+d-1 := by
        have hdc : A.k-A.m < d := by simpa only [Parameters.c,not_le] using hdA
        omega
      apply (hthreshold.trans hcount).trans
      apply windowCount_mono times
      · exact le_max_left _ _
      · exact le_rfl
  · exact Or.inr (hk.trans hcount)

theorem burstProbability_mono_budget (a A : Parameters) (hk : A.k ≤ a.k) (hm : a.m = A.m)
    (hT : a.T = A.T) (hp : a.p = A.p) (hp0 : 0 < A.p) (hp1 : A.p < 1)
    (hAm : A.m < A.k) (t : ℝ) (u U : ℕ → ℝ)
    (hu : ∀ d ∈ Icc 1 A.c, u d ≤ U d) :
    burstProbability a t u ≤ burstProbability A t U := by
  apply (burstProbability_summable a (by simpa only [hp] using hp0) (by simpa only [hp] using hp1) t u).tsum_le_tsum _
    (burstProbability_summable A hp0 hp1 t U)
  intro ell
  letI := clocks_probability ell
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp0.le (pow_nonneg (by linarith) _))
  exact measureReal_mono (fun times h => burst_mono_budget a A hk hm hT hAm t u U hu times h)

theorem burstLoss_mono_budget (a A : Parameters) (hk : A.k ≤ a.k) (hm : a.m = A.m)
    (hT : a.T = A.T) (hp : a.p = A.p) (hp0 : 0 < A.p) (hp1 : A.p < 1)
    (hT0 : 0 ≤ A.T) (hAm : A.m < A.k) (u U : ℕ → ℝ)
    (hu : ∀ d ∈ Icc 1 A.c, u d ≤ U d) : burstLoss a u ≤ burstLoss A U := by
  unfold burstLoss
  rw [hT]
  apply intervalIntegral.integral_mono_on hT0
  · simpa only [hT] using burstLoss_integrable a (by simpa only [hp] using hp0) (by simpa only [hp] using hp1) u
  · exact burstLoss_integrable A hp0 hp1 U
  · intro t ht
    exact mul_le_mul_of_nonneg_left
      (burstProbability_mono_budget a A hk hm hT hp hp0 hp1 hAm t u U hu) (Real.exp_pos _).le

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowFacts -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Exact finite data check: every advertised row value is at least 0.3706.
This checks the table entries only, not the policy performance certificates. -/
theorem rows_value_floor : ∀ r ∈ rows, (3706/10000 : ℚ) ≤ r.g := by
  norm_num [rows]

/-- Basic rational parameter conditions for every row; these are separate from
all Poisson, burst, and expected-value bounds. -/
theorem rows_parameters : ∀ r ∈ rows,
    2 ≤ r.K ∧ 1 ≤ r.m ∧ r.m < r.K ∧ r.s < r.K ∧
    0 < r.p ∧ r.p < 1 ∧ 0 < r.T ∧ r.T < 1 ∧ r.g < 1 := by
  norm_num [rows]

theorem row_parameters_valid (r : Row) (hr : r ∈ rows) (k : ℕ) (hk : r.K ≤ k) (C : ℚ) :
    (r.parameters k C).Valid := by
  obtain ⟨hK,hm0,hmK,hsK,hp0,hp1,hT0,hT1,hg⟩ := rows_parameters r hr
  refine ⟨hK.trans hk,?_,?_,?_,?_,hm0,hmK.trans_le hk,hsK.trans_le hk⟩
  · change (0 : ℝ) < (r.p : ℝ)
    exact_mod_cast hp0
  · change (r.p : ℝ) < 1
    exact_mod_cast hp1
  · change (0 : ℝ) < (r.T : ℝ)
    exact_mod_cast hT0
  · change (r.T : ℝ) ≤ 1
    exact_mod_cast hT1.le

/-- Row selection is defined for every budget at least 22, without using any
performance assertion about the selected row. -/
theorem exists_largest_row (k : ℕ) (hk : 22 ≤ k) :
    ∃ r ∈ rows, r.K ≤ k ∧ ∀ r' ∈ rows, r'.K ≤ k → r'.K ≤ r.K := by
  classical
  let eligible := rows.toFinset.filter (fun r => r.K ≤ k)
  have he : eligible.Nonempty := by
    refine ⟨⟨22,1853/5000,273/2000,3487/5000,2,3,300⟩,?_⟩
    simp only [eligible,mem_filter,List.mem_toFinset]
    exact ⟨by simp [rows],hk⟩
  obtain ⟨r,hr,hmax⟩ := exists_max_image eligible (fun r => r.K) he
  have hr' := mem_filter.mp hr
  refine ⟨r,List.mem_toFinset.mp hr'.1,hr'.2,?_⟩
  intro r' hr' hk'
  exact hmax r' (mem_filter.mpr ⟨List.mem_toFinset.mpr hr',hk'⟩)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BudgetCoefficient -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def canonicalRelease (a : Parameters) (d : ℕ) : ℝ := min a.T (release a.b d)

theorem canonicalRelease_le_row (r : Row) (hr : r ∈ rows) (C : ℚ)
    (k : ℕ) (hk : r.K ≤ k) (U : ℕ → ℝ)
    (hU : ∀ d ∈ Icc 1 (r.parameters r.K C).c,
      canonicalRelease (r.parameters r.K C) d ≤ U d) :
    ∀ d ∈ Icc 1 (r.parameters r.K C).c, canonicalRelease (r.parameters k C) d ≤ U d := by
  intro d hd
  have hs : r.s < r.K := (rows_parameters r hr).2.2.2.1
  have hb : 1 ≤ r.K-r.s := by omega
  have hbk : r.K-r.s ≤ k-r.s := Nat.sub_le_sub_right hk _
  apply le_trans _ (hU d hd)
  apply min_le_min_left
  exact release_antitone_b hb hbk d (mem_Icc.mp hd).1

/-- The row's thinning and burst bounds apply uniformly to every larger budget.
The insurance constant is kept fixed, as required by `mon:cor:rows`. -/
theorem coefficient_mono_budget (r : Row) (hr : r ∈ rows) (C : ℚ) (hC : 0 ≤ C)
    (k : ℕ) (hk : r.K ≤ k) (U : ℕ → ℝ)
    (hU : ∀ d ∈ Icc 1 (r.parameters r.K C).c,
      canonicalRelease (r.parameters r.K C) d ≤ U d) :
    coefficient (r.parameters r.K C) U ≤
      coefficient (r.parameters k C) (canonicalRelease (r.parameters k C)) := by
  have hA := row_parameters_valid r hr r.K le_rfl C
  have ha := row_parameters_valid r hr k hk C
  have hp := hA.2.1
  have hp1 := hA.2.2.1
  have hT := hA.2.2.2.1.le
  change (0 : ℝ) ≤ (r.T : ℝ) at hT
  have hCm : (0 : ℝ) ≤ (r.parameters r.K C).Cbar := by change 0 ≤ (C : ℝ); exact_mod_cast hC
  have hpi := pi_mono_budget r.K k r.s (by have := hA.1; change 2 ≤ r.K at this; omega)
    (by have := hA.2.2.2.2.2.2.2; exact this.le) hk (r.p : ℝ) hp.le hp1.le
  have hB := burstLoss_mono_budget (r.parameters k C) (r.parameters r.K C)
    hk rfl rfl rfl hp hp1 hT hA.2.2.2.2.2.2.1
    (canonicalRelease (r.parameters k C)) U (canonicalRelease_le_row r hr C k hk U hU)
  have he : 0 ≤ 1-Real.exp (-(r.T : ℝ)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hinner := sub_le_sub (mul_le_mul_of_nonneg_right hpi he) hB
  exact mul_le_mul_of_nonneg_left hinner (alpha_bounds (r.parameters r.K C) hp1 hCm).1.le

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowRelease -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Certified release-window enlargement for a row. -/
noncomputable def rowRelease (r : Row) (d : ℕ) : ℝ :=
  scaled releaseScale ((releaseUnits r)[d-1]?.getD 0)

theorem scaled_releaseFullUnits (u : ℕ) :
    scaled certificateScale (releaseFullUnits u) = scaled releaseScale u := by
  norm_num [scaled,releaseFullUnits,certificateScale,releaseScale,Nat.cast_mul]
  <;> ring

/-- H4 interpreted as an upper bound on every canonical release window. -/
theorem row_release_bound (r : Row) (hr : r ∈ rows) (C : ℚ) (d : ℕ)
    (hd : d ∈ Icc 1 (r.parameters r.K C).c) :
    canonicalRelease (r.parameters r.K C) d ≤ rowRelease r d := by
  have hd0 : 1 ≤ d := (mem_Icc.mp hd).1
  have hdc : d ≤ r.K-r.m := (mem_Icc.mp hd).2
  change min (r.T : ℝ) (release (r.K-r.s) d) ≤ _
  obtain hclip | ⟨hu,hm,hcheck⟩ := releaseEntryCheck_spec r hr d hd0 hdc
  · apply (min_le_left _ _).trans
    unfold rowRelease scaled
    have hh := (Rat.cast_le (K := ℝ)).mpr hclip
    simpa only [Rat.cast_div,Rat.cast_natCast] using hh
  · have hsK := (rows_parameters r hr).2.2.2.1
    have hb : 1 ≤ r.K-r.s := by omega
    have hS : 0 < certificateScale := by norm_num [certificateScale]
    have hu' : 0 < expSumDn certificateScale
        (releaseFullUnits ((releaseUnits r)[d-1]?.getD 0)) 203 := by
      simpa only [releaseExpLower,expLowerFast_eq] using hu
    have hm' : 0 < expSumDn certificateScale
        ((r.K-r.s)*releaseFullUnits ((releaseUnits r)[d-1]?.getD 0))
        (releaseMeanLength r ((releaseUnits r)[d-1]?.getD 0)) := by
      simpa only [releaseMeanExpLower,releaseMeanUnits,expLowerFast_eq] using hm
    have hc' : divUp certificateScale
        (expSumUp certificateScale ((r.K-r.s)*releaseFullUnits ((releaseUnits r)[d-1]?.getD 0)) d)
        (expSumDn certificateScale ((r.K-r.s)*releaseFullUnits ((releaseUnits r)[d-1]?.getD 0))
          (releaseMeanLength r ((releaseUnits r)[d-1]?.getD 0))) +
        divUp certificateScale certificateScale
          (expSumDn certificateScale (releaseFullUnits ((releaseUnits r)[d-1]?.getD 0)) 203) ≤ certificateScale := by
      simpa only [releaseCDFUpper,releaseMeanExpLower,releaseExpLower,releaseMeanUnits,
        weightedUpperFast_cdf,expLowerFast_eq] using hcheck
    have hh := release_fixedPoint certificateScale
      (releaseFullUnits ((releaseUnits r)[d-1]?.getD 0)) (r.K-r.s) d 203
      (releaseMeanLength r ((releaseUnits r)[d-1]?.getD 0)) hS hb hd0 hu' hm' hc'
    rw [scaled_releaseFullUnits] at hh
    exact (min_le_right _ _).trans hh

/-- Monotonicity of the certified window enlargements, needed by the burst
recursion. Its finite data condition is part of `rows_release_checks`. -/
theorem rowRelease_monotone (r : Row) (hr : r ∈ rows) :
    MonotoneOn (rowRelease r) (Set.Icc 1 (r.K-r.m)) := by
  obtain ⟨hlen,hpair⟩ := rowRelease_data r hr
  intro i hi j hj hij
  have hi' : i-1 < (releaseUnits r).length := by rw [hlen]; have := hi.1; have := hi.2; omega
  have hj' : j-1 < (releaseUnits r).length := by rw [hlen]; have := hj.1; have := hj.2; omega
  have hle : (releaseUnits r)[i-1] ≤ (releaseUnits r)[j-1] := by
    rcases eq_or_lt_of_le hij with he | hl
    · subst j; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hpair) (i-1) (j-1) hi' hj' (by have := hi.1; omega)
  unfold rowRelease scaled
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj']
  simp only [Option.getD_some]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.CertificateGrid -/
section
namespace SubmodularSecretary.InsuredPrice

/-- The certificate's nonuniform right-endpoint grid, with exact zero and T
endpoints and upward rounding in the interior. -/
def certificateGrid (T G i : ℕ) : ℕ :=
  if i = 0 then 0 else min T (T*(G^2-(G-i)^2)/G^2+1)

theorem certificateGrid_zero (T G : ℕ) : certificateGrid T G 0 = 0 := by simp [certificateGrid]

theorem certificateGrid_end (T G : ℕ) (hG : 0 < G) : certificateGrid T G G = T := by
  have hG2 : 0 < G^2 := pow_pos hG _
  simp [certificateGrid,hG.ne',Nat.mul_div_cancel _ hG2]

theorem certificateGrid_monotone (T G : ℕ) : Monotone (certificateGrid T G) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i; rw [certificateGrid_zero]; exact Nat.zero_le _
  have hj : j ≠ 0 := by omega
  simp only [certificateGrid,hi,hj,↓reduceIte]
  apply min_le_min le_rfl
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.sub_le_sub_left hij G) 2) (G^2)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowEncoding -/
section
namespace SubmodularSecretary.InsuredPrice

def rowProbabilityUnits (r : Row) : ℕ := (r.p*(certificateScale : ℚ)).num.toNat
def rowTimeUnits (r : Row) : ℕ := (r.T*(certificateScale : ℚ)).num.toNat

def rowReleaseFullUnits (r : Row) (d : ℕ) : ℕ :=
  releaseFullUnits ((releaseUnits r)[d-1]?.getD 0)

set_option maxRecDepth 4096

/-- Exact decimal encoding checks, separate from every performance inequality. -/
theorem rows_encoding : ∀ r ∈ rows,
    0 < rowProbabilityUnits r ∧ rowProbabilityUnits r ≤ certificateScale ∧
    (rowProbabilityUnits r : ℚ)/certificateScale = r.p ∧
    (rowTimeUnits r : ℚ)/certificateScale = r.T ∧ 0 < r.grid := by
  norm_num [rows,rowProbabilityUnits,rowTimeUnits,certificateScale]

theorem rowProbabilityUnits_cast (r : Row) (hr : r ∈ rows) :
    scaled certificateScale (rowProbabilityUnits r) = (r.p : ℝ) := by
  have hh := congrArg (fun x : ℚ => (x : ℝ)) (rows_encoding r hr).2.2.1
  simpa only [scaled,Rat.cast_div,Rat.cast_natCast] using hh

theorem rowTimeUnits_cast (r : Row) (hr : r ∈ rows) :
    scaled certificateScale (rowTimeUnits r) = (r.T : ℝ) := by
  have hh := congrArg (fun x : ℚ => (x : ℝ)) (rows_encoding r hr).2.2.2.1
  simpa only [scaled,Rat.cast_div,Rat.cast_natCast] using hh

theorem rowReleaseFullUnits_cast (r : Row) (d : ℕ) :
    scaled certificateScale (rowReleaseFullUnits r d) = rowRelease r d := scaled_releaseFullUnits _

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowBurst -/
section
namespace SubmodularSecretary.InsuredPrice

def rowComputedLossUnits (r : Row) : ℕ :=
  burstLossUnits certificateScale (rowProbabilityUnits r) r.K r.m (rowTimeUnits r) r.grid
    (rowReleaseFullUnits r) (certificateGrid (rowTimeUnits r) r.grid)

def rowLossBound (r : Row) : ℚ := (rowComputedLossUnits r : ℚ)/certificateScale

/-- H5 for every row: the computed integer loss bound encloses the actual
integrated burst loss. Its size is checked only in the final score test. -/
theorem row_burst_loss_bound (r : Row) (hr : r ∈ rows) (C : ℚ) :
    burstLoss (r.parameters r.K C) (rowRelease r) ≤ (rowLossBound r : ℝ) := by
  obtain ⟨hK,hm,hmK,hsK,hp,hp1,hT,hT1,hg⟩ := rows_parameters r hr
  obtain ⟨hP,hPS,hpr,hTr,hG⟩ := rows_encoding r hr
  have hh := burstLoss_fixedPoint (r.parameters r.K C) hm hmK
    (by change (0 : ℝ) < (r.p : ℝ); exact_mod_cast hp)
    (by change (r.p : ℝ) < 1; exact_mod_cast hp1)
    (by change (r.T : ℝ) ≤ 1; exact_mod_cast hT1.le)
    (rowRelease r) (rowRelease_monotone r hr)
    certificateScale (rowProbabilityUnits r) (rowTimeUnits r) r.grid
    (by norm_num [certificateScale]) hP hPS (rowProbabilityUnits_cast r hr) (rowTimeUnits_cast r hr)
    (rowReleaseFullUnits r) (certificateGrid (rowTimeUnits r) r.grid) (rowReleaseFullUnits_cast r)
    (certificateGrid_zero _ _) (certificateGrid_end _ _ hG) (certificateGrid_monotone _ _)
  simpa only [rowLossBound,rowComputedLossUnits,scaled,Row.parameters,Rat.cast_div,Rat.cast_natCast] using hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.OvershootRatios -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- The finite ratio lower bounds in `mon:lem:mono`. The branch test uses
addition, so the paper's integer subtraction cannot underflow in ℕ. -/
noncomputable def overshootTau (K m s : ℕ) (T : ℝ) (i : ℕ) : ℝ :=
  if i+s+1 ≤ m then T else ((K-s : ℕ) : ℝ)*T/((K-m+1+i : ℕ) : ℝ)

noncomputable def overshootSigma (K m s L : ℕ) (T : ℝ) : ℝ :=
  ∑ l ∈ range L, ∏ i ∈ range (l+1), overshootTau K m s T i

theorem overshootTau_nonneg (K m s : ℕ) (T : ℝ) (hT : 0 ≤ T) (i : ℕ) :
    0 ≤ overshootTau K m s T i := by
  unfold overshootTau
  split_ifs <;> positivity

theorem overshootTau_pos (K m s : ℕ) (hs : s < K) (T : ℝ) (hT : 0 < T) (i : ℕ) :
    0 < overshootTau K m s T i := by
  have hKs : 0 < K-s := by omega
  unfold overshootTau
  split_ifs <;> positivity

theorem overshootSigma_pos (K m s L : ℕ) (hs : s < K) (hL : 1 ≤ L)
    (T : ℝ) (hT : 0 < T) : 0 < overshootSigma K m s L T := by
  have h := single_le_sum (f := fun l => ∏ i ∈ range (l+1), overshootTau K m s T i)
    (fun l hl => prod_nonneg (fun i hi => overshootTau_nonneg K m s T hT.le i))
    (mem_range.mpr (by omega : 0 < L))
  have h0 := overshootTau_pos K m s hs T hT 0
  have hh : overshootTau K m s T 0 ≤ overshootSigma K m s L T := by
    simpa only [Nat.zero_add,prod_range_one,overshootSigma] using h
  exact h0.trans_le hh

/-- Every Poisson successive-mass ratio above the relevant budget mean is
bounded below by the row's fixed ratio certificate. -/
theorem overshootTau_le_ratio (K k m s : ℕ) (hKk : K ≤ k) (hm : m < K) (hs : s < K)
    (T x : ℝ) (hT : 0 ≤ T) (hx : ((k-s : ℕ) : ℝ)*T ≤ x) (i : ℕ) :
    overshootTau K m s T i ≤ x/((k-m+1+i : ℕ) : ℝ) := by
  have hmk : m ≤ k := hm.le.trans hKk
  have hsk : s ≤ k := hs.le.trans hKk
  have hd : (0 : ℝ) < ((k-m+1+i : ℕ) : ℝ) := by positivity
  have hD : (0 : ℝ) < ((K-m+1+i : ℕ) : ℝ) := by positivity
  unfold overshootTau
  split_ifs with hoff
  · apply (le_div_iff₀ hd).mpr
    have hden : k-m+1+i ≤ k-s := by omega
    have hdenR : (((k-m+1+i : ℕ) : ℝ)) ≤ ((k-s : ℕ) : ℝ) := by exact_mod_cast hden
    have hh := mul_le_mul_of_nonneg_right hdenR hT
    nlinarith
  · apply le_trans _ (div_le_div_of_nonneg_right hx hd.le)
    apply (div_le_div_iff₀ hD hd).mpr
    rw [Nat.cast_sub hs.le,Nat.cast_sub hsk]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sub hm.le,Nat.cast_sub hmk]
    have hKkR : (K : ℝ) ≤ k := by exact_mod_cast hKk
    have hoffR : (m : ℝ) ≤ (i : ℝ)+s+1 := by
      exact_mod_cast (show m ≤ i+s+1 from by omega)
    have hnon := mul_nonneg (sub_nonneg.mpr hKkR)
      (mul_nonneg hT (sub_nonneg.mpr hoffR))
    nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.OvershootMonotonicity -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

noncomputable def budgetOvershoot (k m s : ℕ) (T : ℝ) : ℝ :=
  potentialExpr 0 (k-m) (((k-s : ℕ) : ℝ)*T)

/-- `mon:lem:mono`: a finite ratio-product certificate implies the claimed
uniform-in-budget nonincrease of the Poisson overshoot. -/
theorem budgetOvershoot_antitone (K m s L : ℕ) (hm : m < K) (hs : s < K) (hL : 1 ≤ L)
    (T η : ℝ) (hT : 0 < T) (hη : 1/overshootSigma K m s L T ≤ η)
    (hlog : T*η ≤ Real.log (1+η)) :
    AntitoneOn (fun k => budgetOvershoot k m s T) (Set.Ici K) := by
  have hSigma := overshootSigma_pos K m s L hs hL T hT
  have hηpos : 0 < η := (div_pos zero_lt_one hSigma).trans_le hη
  have hηSigma : 1 ≤ η*overshootSigma K m s L T := (div_le_iff₀ hSigma).mp hη
  have hexp : Real.exp (η*T) ≤ 1+η := by
    have hh := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < 1+η)] at hh
    simpa only [mul_comm] using hh
  apply antitoneOn_nat_Ici_of_succ_le
  intro k hk
  have hmk : m ≤ k := hm.le.trans hk
  have hsk : s ≤ k := hs.le.trans hk
  let μ := ((k-s : ℕ) : ℝ)*T
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hT.le
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      poissonMass (k-m) (μ+t) ≤ η*tailExpr (k-m+1) (μ+t) := by
    apply tail_boundary_le_of_finite_ratios (k-m) L (μ+t) η (add_nonneg hμ ht.1) (overshootTau K m s T)
      (fun i _ => overshootTau_nonneg K m s T hT.le i) _ hηpos.le hηSigma
    intro i hi
    have hh := overshootTau_le_ratio K k m s hk hm hs T (μ+t) hT.le (by exact le_add_of_nonneg_right ht.1) i
    convert hh using 1 <;> congr 2 <;> omega
  have hh := overshoot_step_nonincreasing (k-m) μ T η hμ hT.le hηpos hexp hb
  have hc : k+1-m = (k-m)+1 := by omega
  have hμ' : (((k+1-s : ℕ) : ℝ)*T) = μ+T := by
    rw [show k+1-s = (k-s)+1 by omega,Nat.cast_add,Nat.cast_one]
    dsimp [μ]
    ring
  simpa only [budgetOvershoot,hc,hμ'] using hh

/-- Connect the analytic budget expression to the actual price potential. -/
theorem potential_budgetOvershoot (a : Parameters) (hT : 0 ≤ a.T) :
    potential a 0 0 = budgetOvershoot a.k a.m a.s a.T := by
  rw [potential_eq_expr a 0 0 hT]
  simp only [budgetOvershoot,Parameters.c,Parameters.b,sub_zero]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowOvershootCheck -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Exact kernel-checked H2 certificates for the selected row. Eight terms suffice
with the rational logarithm bound, so no logarithm approximation is needed. -/
theorem rows_overshoot_rational : ∀ r ∈ rows,
    (r.T : ℝ)*(2+1/overshootSigma r.K r.m r.s 8 (r.T : ℝ)) ≤ 2 := by
  norm_num [rows,overshootSigma,overshootTau,sum_range_succ,prod_range_succ]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowOvershoot -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- A rational sufficient condition for the logarithmic hypothesis in
`mon:lem:mono`, using `log(1+eta) >= 2 eta/(2+eta)`. -/
theorem overshoot_log_of_rational (T η : ℝ) (hη : 0 ≤ η)
    (h : T*(2+η) ≤ 2) : T*η ≤ Real.log (1+η) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg hη)
  apply (le_div_iff₀ (by linarith : 0 < η+2)).mpr
  have hh := mul_le_mul_of_nonneg_right h hη
  nlinarith

/-- Uniform-in-budget overshoot nonincrease, now with all finite hypotheses
verified for every row. This is H2, not the remaining cost/score certificate. -/
theorem row_overshoot_antitone (r : Row) (hr : r ∈ rows) :
    AntitoneOn (fun k => budgetOvershoot k r.m r.s (r.T : ℝ)) (Set.Ici r.K) := by
  obtain ⟨hK,hm0,hmK,hsK,hp0,hp1,hT0,hT1,hg⟩ := rows_parameters r hr
  have hT : (0 : ℝ) < (r.T : ℝ) := by exact_mod_cast hT0
  apply budgetOvershoot_antitone r.K r.m r.s 8 hmK hsK (by norm_num) (r.T : ℝ)
    (1/overshootSigma r.K r.m r.s 8 (r.T : ℝ)) hT le_rfl
  exact overshoot_log_of_rational _ _
    (div_nonneg zero_le_one (overshootSigma_pos _ _ _ _ hsK (by norm_num) _ hT).le)
    (rows_overshoot_rational r hr)

/-- For every certified parameter row, its actual potential at every larger
budget is bounded by the potential at the row's base budget. -/
theorem row_potential_le_base (r : Row) (hr : r ∈ rows) (C : ℚ) (k : ℕ) (hk : r.K ≤ k) :
    potential (r.parameters k C) 0 0 ≤ potential (r.parameters r.K C) 0 0 := by
  have hT : (0 : ℝ) ≤ (r.T : ℝ) := by
    have hh := (rows_parameters r hr).2.2.2.2.2.2.1
    exact_mod_cast hh.le
  rw [potential_budgetOvershoot _ hT,potential_budgetOvershoot _ hT]
  simpa only [Row.parameters] using row_overshoot_antitone r hr (by simp : r.K ∈ Set.Ici r.K) hk hk

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowCost -/
section
namespace SubmodularSecretary.InsuredPrice

/-- H3 at the base budget, with the finite computation interpreted by the
proved real-arithmetic, Taylor, and Poisson-positive-part bounds. -/
theorem row_base_cost (r : Row) (hr : r ∈ rows) (C : ℚ) :
    potential (r.parameters r.K C) 0 0 ≤ (rowInsurance r : ℝ) := by
  obtain ⟨hμ,hE,hcost⟩ := rowCostCheck_spec r hr
  have hS : 0 < certificateScale := by norm_num [certificateScale]
  have hμ' : scaled certificateScale (rowMeanUnits r) =
      ((r.K-r.s : ℕ) : ℝ)*(r.T : ℝ) := by
    unfold scaled
    have hh := congrArg (fun x : ℚ => (x : ℝ)) hμ.symm
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_mul] using hh
  have hE' : 0 < expSumDn certificateScale (rowMeanUnits r) (rowTaylorLength r) := by
    simpa only [rowExpLower,expLowerFast_eq] using hE
  have hb := potential_fixedPoint certificateScale (rowMeanUnits r) (r.K-r.m) (rowTaylorLength r) hS hE'
  have he : scaled certificateScale (rowMeanUnits r)-((r.K-r.m : ℕ) : ℝ)+
      scaled certificateScale (divUp certificateScale
        (weightedExpSumUp certificateScale (rowMeanUnits r) (r.K-r.m))
        (expSumDn certificateScale (rowMeanUnits r) (rowTaylorLength r))) = (rowCostBound r : ℝ) := by
    simp only [rowCostBound,rowWeightedUpper,rowExpLower,weightedUpperFast_cost,
      expLowerFast_eq,scaled,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast]
  rw [he] at hb
  have hcost' : (rowCostBound r : ℝ) ≤ (rowInsurance r : ℝ) := by exact_mod_cast hcost
  have hT : (0 : ℝ) ≤ (r.T : ℝ) := by
    have ht := (rows_parameters r hr).2.2.2.2.2.2.1
    exact_mod_cast ht.le
  rw [potential_budgetOvershoot _ hT]
  change potentialExpr 0 (r.K-r.m) (((r.K-r.s : ℕ) : ℝ)*(r.T : ℝ)) ≤ _
  rw [← hμ']
  exact hb.trans hcost'

/-- Uniform H3 for the selected row and all budgets at least the row threshold. -/
theorem row_uniform_cost (r : Row) (hr : r ∈ rows) (C : ℚ) (k : ℕ) (hk : r.K ≤ k) :
    potential (r.parameters k C) 0 0 ≤ (rowInsurance r : ℝ) :=
  (row_potential_le_base r hr C k hk).trans (row_base_cost r hr C)

theorem rowInsurance_nonneg (r : Row) (hr : r ∈ rows) : 0 ≤ rowInsurance r := by
  have hh := (potential_nonneg (r.parameters r.K 0) 0 0).trans (row_base_cost r hr 0)
  exact_mod_cast hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordCore -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

structure RecordCoreState (n : ℕ) where
  best : Option (Fin n)
  winner : Option (Fin n)

noncomputable def recordCoreStep {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (q : RecordCoreState n) (i : Fin n) : RecordCoreState n :=
  if q.winner.isSome then q else
    if (match q.best with | none => True | some j => rank i < rank j) then
      ⟨some i, if p ≤ times i then some i else none⟩ else q

def recordCoreInitial (n : ℕ) : RecordCoreState n := ⟨none,none⟩

theorem recordCore_winner_stable {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (q : RecordCoreState n) (i : Fin n) (hi : q.winner = some i) (l : List (Fin n)) :
    l.foldl (recordCoreStep p rank times) q = q := by
  induction l with
  | nil => rfl
  | cons j l ih => simpa [recordCoreStep, hi] using ih

theorem recordCore_best_origin {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (l : List (Fin n)) (q : RecordCoreState n) :
    (l.foldl (recordCoreStep p rank times) q).best = q.best ∨
      ∃ i ∈ l, (l.foldl (recordCoreStep p rank times) q).best = some i := by
  induction l generalizing q with
  | nil => exact Or.inl rfl
  | cons i l ih =>
    have h := ih (recordCoreStep p rank times q i)
    simp only [List.foldl_cons]
    rcases h with h | ⟨j,hj,h⟩
    · rw [h]
      by_cases hw : q.winner.isSome = true
      · left
        simp [recordCoreStep, hw]
      · by_cases hr : (match q.best with | none => True | some j => rank i < rank j)
        · right
          refine ⟨i,by simp,?_⟩
          simp [recordCoreStep, hw, hr]
        · left
          simp [recordCoreStep, hw, hr]
    · exact Or.inr ⟨j,by simp [hj],h⟩

theorem recordCore_sample_no_winner {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, times i < p) (q : RecordCoreState n) (hq : q.winner = none) :
    (l.foldl (recordCoreStep p rank times) q).winner = none := by
  induction l generalizing q with
  | nil => exact hq
  | cons i l ih =>
    apply ih (fun j hj => hl j (by simp [hj]))
    by_cases hr : (match q.best with | none => True | some j => rank i < rank j)
    all_goals simp [recordCoreStep, hq, hr, not_le.mpr (hl i (by simp))]

theorem recordCore_reject_lower {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (j : Fin n) (l : List (Fin n)) (hl : ∀ i ∈ l, rank j ≤ rank i) :
    l.foldl (recordCoreStep p rank times) ⟨some j,none⟩ = ⟨some j,none⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simpa [recordCoreStep, not_lt.mpr (hl i (by simp))] using ih (fun k hk => hl k (by simp [hk]))

/-- A sampled best predecessor prevents every earlier post-sample record; a
subsequent higher-priority item is therefore selected. -/
theorem recordCore_wins_with_sampled_predecessor {n : ℕ} (p : ℝ)
    (rank : Fin n → ℕ) (times : Fin n → ℝ) (i j : Fin n)
    (pre mid tail : List (Fin n)) (hpre : ∀ e ∈ pre, times e < p)
    (hbetter : ∀ e ∈ pre, rank j < rank e) (hjp : times j < p)
    (hmid : ∀ e ∈ mid, rank j ≤ rank e) (hij : rank i < rank j) (hip : p ≤ times i) :
    ((pre ++ j :: (mid ++ i :: tail)).foldl (recordCoreStep p rank times)
      (recordCoreInitial n)).winner = some i := by
  let q := pre.foldl (recordCoreStep p rank times) (recordCoreInitial n)
  have hq : q.winner = none := recordCore_sample_no_winner p rank times pre hpre _ rfl
  have hrecord : (match q.best with | none => True | some e => rank j < rank e) := by
    have ho := recordCore_best_origin p rank times pre (recordCoreInitial n)
    change q.best = none ∨ ∃ e ∈ pre, q.best = some e at ho
    rcases ho with ho | ⟨e,he,ho⟩
    · simp [ho]
    · simp [ho, hbetter e he]
  have hjstep : recordCoreStep p rank times q j = ⟨some j,none⟩ := by
    simp [recordCoreStep, hq, hrecord, not_le.mpr hjp]
  simp only [List.foldl_append, List.foldl_cons]
  change (tail.foldl (recordCoreStep p rank times)
    (recordCoreStep p rank times (mid.foldl (recordCoreStep p rank times)
      (recordCoreStep p rank times q j)) i)).winner = _
  rw [hjstep, recordCore_reject_lower p rank times j mid hmid]
  have histep : recordCoreStep p rank times ⟨some j,none⟩ i = ⟨some i,some i⟩ := by
    simp [recordCoreStep, hij, hip]
  rw [histep, recordCore_winner_stable p rank times _ i rfl]

/-- If the candidate arrives first, it is selected whenever it is after p. -/
theorem recordCore_wins_first {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ)
    (i : Fin n) (tail : List (Fin n)) (hip : p ≤ times i) :
    ((i::tail).foldl (recordCoreStep p rank times) (recordCoreInitial n)).winner = some i := by
  simp only [List.foldl_cons]
  have hs : recordCoreStep p rank times (recordCoreInitial n) i = ⟨some i,some i⟩ := by
    simp [recordCoreStep, recordCoreInitial, hip]
  rw [hs, recordCore_winner_stable p rank times _ i rfl]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordRefinement -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

def fixedRecordKey {n : ℕ} (f : Objective n) (i : Fin n) : ℝ × ℝ × ℕ := (f {i},0,i.val)

noncomputable def recordState {n : ℕ} (a : Parameters) (f : Objective n)
    (q : RecordCoreState n) (seen : Finset (Fin n)) (queries : ℕ) :
    TimedState (coinPolicy n a).toTimed where
  memory := (⟨false, fun _ => 0, f ∅, f ∅, 0, q.best.map (fixedRecordKey f), q.winner.isSome⟩, queries)
  seen := seen
  accepted := q.winner.toFinset

/-- Exact transition refinement for the executed Record branch, including the
restricted singleton query and the query counter. -/
theorem advance_recordState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (fixedRecordKey f i) (fixedRecordKey f j) ↔ rank i < rank j)
    (times : Fin n → ℝ) (q : RecordCoreState n) (seen : Finset (Fin n)) (queries : ℕ) (i : Fin n) :
    timedAdvance (coinPolicy n a).toTimed a.k f times (recordState a f q seen queries) i =
      recordState a f (recordCoreStep a.p rank times q i) (insert i seen)
        (if q.winner.isSome then queries else queries+1) := by
  have hquery : insert i ({i} ∩ seen) = ({i} : Finset (Fin n)) := by
    ext j
    simp only [mem_insert, mem_inter, mem_singleton]
    tauto
  rcases q with ⟨best,winner⟩
  cases winner with
  | some w =>
    by_cases hcap : 1 < a.k
    all_goals simp [timedAdvance, recordState, recordCoreStep, hcap,
      SingleQueryPolicy.toTimed, coinPolicy, insuredPolicy, recordPlan, view]
  | none =>
    cases best with
    | none =>
      by_cases hp : a.p ≤ times i
      all_goals simp [timedAdvance, recordState, recordCoreStep, hk, hp,
        SingleQueryPolicy.toTimed, coinPolicy, insuredPolicy, recordPlan, view,
        Observation.value, hquery, fixedRecordKey]
    | some j =>
      have hpri : higher (f {i}, (0 : ℝ), i.val) (fixedRecordKey f j) ↔ rank i < rank j := hpriority i j
      simp only [fixedRecordKey] at hpri
      by_cases hp : a.p ≤ times i
      all_goals by_cases hr : rank i < rank j
      all_goals simp [timedAdvance, recordState, recordCoreStep, hk, hp, hr,
        SingleQueryPolicy.toTimed, coinPolicy, insuredPolicy, recordPlan, view,
        Observation.value, hquery, fixedRecordKey, hpri]

theorem fold_recordState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (fixedRecordKey f i) (fixedRecordKey f j) ↔ rank i < rank j)
    (times : Fin n → ℝ) (l : List (Fin n)) (q : RecordCoreState n)
    (seen : Finset (Fin n)) (queries : ℕ) :
    ∃ seen' queries', l.foldl (timedAdvance (coinPolicy n a).toTimed a.k f times)
      (recordState a f q seen queries) =
      recordState a f (l.foldl (recordCoreStep a.p rank times) q) seen' queries' := by
  induction l generalizing q seen queries with
  | nil => exact ⟨seen,queries,rfl⟩
  | cons i l ih =>
    simp only [List.foldl_cons, advance_recordState a hk f rank hpriority]
    exact ih _ _ _

/-- The actual one-coin Record output is exactly the rank-record core's winner.
A strict-priority representation is the only hypothesis about `rank`. -/
theorem coinRecord_output {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (fixedRecordKey f i) (fixedRecordKey f j) ↔ rank i < rank j)
    (times : Fin n → ℝ) :
    coinOutput n a f false times =
      ((timedArrivals univ times).foldl (recordCoreStep a.p rank times) (recordCoreInitial n)).winner.toFinset := by
  obtain ⟨seen,queries,h⟩ := fold_recordState a hk f rank hpriority times
    (timedArrivals univ times) (recordCoreInitial n) ∅ 1
  exact congrArg (fun s => s.accepted) h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordPriority -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

noncomputable def prioritySortKey {n : ℕ} (f : Objective n) (i : Fin n) :
    OrderDual (Lex (ℝ × ℕ)) := OrderDual.toDual (toLex (f {i}, i.val))

theorem prioritySortKey_injective {n : ℕ} (f : Objective n) : Function.Injective (prioritySortKey f) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : OrderDual (Lex (ℝ × ℕ)) => (ofLex (OrderDual.ofDual x)).2) h

noncomputable def priorityEnumeration {n : ℕ} (f : Objective n) : Equiv.Perm (Fin n) :=
  Tuple.sort (prioritySortKey f)

noncomputable def priorityRank {n : ℕ} (f : Objective n) (i : Fin n) : ℕ :=
  ((priorityEnumeration f).symm i).val

theorem priorityRank_injective {n : ℕ} (f : Objective n) : Function.Injective (priorityRank f) :=
  Fin.val_injective.comp (priorityEnumeration f).symm.injective

theorem fixedRecordKey_priorityRank {n : ℕ} (f : Objective n) (i j : Fin n) :
    higher (fixedRecordKey f i) (fixedRecordKey f j) ↔ priorityRank f i < priorityRank f j := by
  have hs : StrictMono (prioritySortKey f ∘ priorityEnumeration f) :=
    (Tuple.monotone_sort (prioritySortKey f)).strictMono_of_injective
      ((prioritySortKey_injective f).comp (priorityEnumeration f).injective)
  have hkey : prioritySortKey f i < prioritySortKey f j ↔
      higher (fixedRecordKey f i) (fixedRecordKey f j) := by
    change (toLex (f {j},j.val) : Lex (ℝ × ℕ)) < toLex (f {i},i.val) ↔ _
    simp [Prod.Lex.toLex_lt_toLex, higher, fixedRecordKey, eq_comm]
  rw [← hkey]
  have h := hs.lt_iff_lt (a := (priorityEnumeration f).symm i) (b := (priorityEnumeration f).symm j)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, priorityRank, Fin.lt_def] using h

theorem priority_values_antitone {n : ℕ} (f : Objective n) :
    Antitone (fun j : Fin n => f {priorityEnumeration f j}) := by
  intro i j hij
  by_contra h
  have hval : f {priorityEnumeration f i} < f {priorityEnumeration f j} := lt_of_not_ge h
  have hh : higher (fixedRecordKey f (priorityEnumeration f j)) (fixedRecordKey f (priorityEnumeration f i)) :=
    Or.inl hval
  have hr := (fixedRecordKey_priorityRank f _ _).mp hh
  simp only [priorityRank, Equiv.symm_apply_apply] at hr
  exact (not_lt_of_ge hij) hr

/-- The priority-order hypothesis is discharged for the literal one-coin
implementation, including arbitrary singleton ties. -/
theorem coinRecord_output_ranked {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) :
    coinOutput n a f false times =
      ((timedArrivals univ times).foldl (recordCoreStep a.p (priorityRank f) times)
        (recordCoreInitial n)).winner.toFinset :=
  coinRecord_output a hk f (priorityRank f) (fixedRecordKey_priorityRank f) times

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordEvents -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

/-- A concrete sufficient winning event: the candidate is after sampling,
a lower-priority item j was sampled, and every item above j other than the
candidate arrives after the candidate. -/
theorem recordCore_predecessor_event {n : ℕ} (p : ℝ) (rank : Fin n → ℕ)
    (hrank : Function.Injective rank) (times : Fin n → ℝ) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => times i < times j)) (i j : Fin n)
    (hi : i ∈ l) (hj : j ∈ l) (hip : p ≤ times i) (hjp : times j < p)
    (hij : rank i < rank j)
    (hlater : ∀ e ∈ l, e ≠ i → rank e < rank j → times i < times e) :
    (l.foldl (recordCoreStep p rank times) (recordCoreInitial n)).winner = some i := by
  obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp hj
  have hs := List.pairwise_append.mp hsort
  have hprej (e) (he : e ∈ pre) : times e < times j := hs.2.2 e he j (by simp)
  have hji : times j < times i := hjp.trans_le hip
  have hiRest : i ∈ rest := by
    rcases List.mem_append.mp hi with hi | hi
    · exact False.elim ((not_lt_of_gt hji) (hprej i hi))
    · rcases List.mem_cons.mp hi with he | hi
      · subst i
        exact False.elim ((lt_irrefl _) hij)
      · exact hi
  obtain ⟨mid,tail,hrest⟩ := List.mem_iff_append.mp hiRest
  subst rest
  have hrestsort := (List.pairwise_cons.mp hs.2.1).2
  have hmidi (e) (he : e ∈ mid) : times e < times i :=
    (List.pairwise_append.mp hrestsort).2.2 e he i (by simp)
  apply recordCore_wins_with_sampled_predecessor p rank times i j pre mid tail
  · intro e he
    exact (hprej e he).trans hjp
  · intro e he
    by_contra hnot
    have hle : rank e ≤ rank j := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hei : e ≠ i := by intro h; subst e; exact (not_lt_of_gt hji) (hprej i he)
      have hlate := hlater e (by simp [he]) hei hlt
      exact (not_lt_of_gt ((hprej e he).trans hji)) hlate
    · have hej := hrank heq
      subst e
      exact (lt_irrefl _) (hprej j he)
  · exact hjp
  · intro e he
    by_contra hnot
    have hlt : rank e < rank j := lt_of_not_ge hnot
    have hei : e ≠ i := by intro h; subst e; exact (lt_irrefl _) (hmidi i he)
    have hlate := hlater e (by simp [he]) hei hlt
    exact (not_lt_of_gt (hmidi e he)) hlate
  · exact hij
  · exact hip

/-- The complementary sufficient event has no predecessor at all: every other
item arrives later than the candidate. -/
theorem recordCore_first_event {n : ℕ} (p : ℝ) (rank : Fin n → ℕ)
    (times : Fin n → ℝ) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => times i < times j)) (i : Fin n) (hi : i ∈ l)
    (hip : p ≤ times i) (hlater : ∀ e ∈ l, e ≠ i → times i < times e) :
    (l.foldl (recordCoreStep p rank times) (recordCoreInitial n)).winner = some i := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp hi
  have hpre : pre = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    have hlt := (List.pairwise_append.mp hsort).2.2 e he i (by simp)
    have hei : e ≠ i := by intro h; subst e; exact (lt_irrefl _) hlt
    have hlate := hlater e (by simp [he]) hei
    exact (not_lt_of_gt hlt) hlate
  subst pre
  exact recordCore_wins_first p rank times i tail hip

/-- Actual one-coin Record selection on the sampled-predecessor event. -/
theorem coinRecord_predecessor_event {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (i j : Fin n) (hip : a.p ≤ times i) (hjp : times j < a.p)
    (hij : priorityRank f i < priorityRank f j)
    (hlater : ∀ e, e ≠ i → priorityRank f e < priorityRank f j → times i < times e) :
    coinOutput n a f false times = {i} := by
  have hle := timedArrivals_sorted univ times
  have hne := timedArrivals_nodup univ times
  have hh : (timedArrivals univ times).Pairwise (fun i j => times i ≤ times j ∧ i ≠ j) := hle.and hne
  have hs : (timedArrivals univ times).Pairwise (fun i j => times i < times j) := by
    apply hh.imp
    intro i j h
    exact lt_of_le_of_ne h.1 (fun he => h.2 (hinj he))
  rw [coinRecord_output_ranked a hk f times,
    recordCore_predecessor_event a.p (priorityRank f) (priorityRank_injective f) times _ hs i j
      (by simp) (by simp) hip hjp hij (fun e _ => hlater e)]
  rfl

/-- Actual selection when the first arrival is after sampling. -/
theorem coinRecord_first_event {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (i : Fin n) (hip : a.p ≤ times i)
    (hlater : ∀ e, e ≠ i → times i < times e) :
    coinOutput n a f false times = {i} := by
  have hh := (timedArrivals_sorted univ times).and (timedArrivals_nodup univ times)
  have hs : (timedArrivals univ times).Pairwise (fun i j => times i < times j) := by
    apply hh.imp
    intro i j h
    exact lt_of_le_of_ne h.1 (fun he => h.2 (hinj he))
  rw [coinRecord_output_ranked a hk f times,
    recordCore_first_event a.p (priorityRank f) times _ hs i (by simp) hip
      (fun e _ => hlater e)]
  rfl

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.MarkedRecordRefinement -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

def markedRecordKey {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) (i : Fin n) : ℝ × ℝ × ℕ := (f {i},marks i,i.val)

noncomputable def markedRecordState {n : ℕ} (a : Parameters) (f : Objective n) (marks : Fin n → ℝ)
    (q : RecordCoreState n) (seen : Finset (Fin n)) (queries : ℕ) :
    TimedState (insuredPolicy n a).toTimed where
  memory := (⟨false, marks, f ∅, f ∅, 0, q.best.map (markedRecordKey f marks), q.winner.isSome⟩, queries)
  seen := seen
  accepted := q.winner.toFinset

/-- Exact transition refinement for the executed Record branch, including the
restricted singleton query and the query counter. -/
theorem advance_markedRecordState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks : Fin n → ℝ) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (markedRecordKey f marks i) (markedRecordKey f marks j) ↔ rank i < rank j)
    (times : Fin n → ℝ) (q : RecordCoreState n) (seen : Finset (Fin n)) (queries : ℕ) (i : Fin n) :
    timedAdvance (insuredPolicy n a).toTimed a.k f times (markedRecordState a f marks q seen queries) i =
      markedRecordState a f marks (recordCoreStep a.p rank times q i) (insert i seen)
        (if q.winner.isSome then queries else queries+1) := by
  have hquery : insert i ({i} ∩ seen) = ({i} : Finset (Fin n)) := by
    ext j
    simp only [mem_insert, mem_inter, mem_singleton]
    tauto
  rcases q with ⟨best,winner⟩
  cases winner with
  | some w =>
    by_cases hcap : 1 < a.k
    all_goals simp [timedAdvance, markedRecordState, recordCoreStep, hcap,
      SingleQueryPolicy.toTimed, insuredPolicy, recordPlan, view]
  | none =>
    cases best with
    | none =>
      by_cases hp : a.p ≤ times i
      all_goals simp [timedAdvance, markedRecordState, recordCoreStep, hk, hp,
        SingleQueryPolicy.toTimed, insuredPolicy, recordPlan, view,
        Observation.value, hquery, markedRecordKey]
    | some j =>
      have hpri : higher (f {i}, marks i, i.val) (markedRecordKey f marks j) ↔ rank i < rank j := hpriority i j
      simp only [markedRecordKey] at hpri
      by_cases hp : a.p ≤ times i
      all_goals by_cases hr : rank i < rank j
      all_goals simp [timedAdvance, markedRecordState, recordCoreStep, hk, hp, hr,
        SingleQueryPolicy.toTimed, insuredPolicy, recordPlan, view,
        Observation.value, hquery, markedRecordKey, hpri]

theorem fold_markedRecordState {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks : Fin n → ℝ) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (markedRecordKey f marks i) (markedRecordKey f marks j) ↔ rank i < rank j)
    (times : Fin n → ℝ) (l : List (Fin n)) (q : RecordCoreState n)
    (seen : Finset (Fin n)) (queries : ℕ) :
    ∃ seen' queries', l.foldl (timedAdvance (insuredPolicy n a).toTimed a.k f times)
      (markedRecordState a f marks q seen queries) =
      markedRecordState a f marks (l.foldl (recordCoreStep a.p rank times) q) seen' queries' := by
  induction l generalizing q seen queries with
  | nil => exact ⟨seen,queries,rfl⟩
  | cons i l ih =>
    simp only [List.foldl_cons, advance_markedRecordState a hk f marks rank hpriority]
    exact ih _ _ _

/-- The actual marked Record output is exactly the rank-record core's winner.
A strict-priority representation is the only hypothesis about `rank`. -/
theorem markedRecord_output {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks : Fin n → ℝ) (rank : Fin n → ℕ)
    (hpriority : ∀ i j, higher (markedRecordKey f marks i) (markedRecordKey f marks j) ↔ rank i < rank j)
    (times : Fin n → ℝ) :
    output n a f (false,marks) times =
      ((timedArrivals univ times).foldl (recordCoreStep a.p rank times) (recordCoreInitial n)).winner.toFinset := by
  obtain ⟨seen,queries,h⟩ := fold_markedRecordState a hk f marks rank hpriority times
    (timedArrivals univ times) (recordCoreInitial n) ∅ 1
  exact congrArg (fun s => s.accepted) h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.MarkedPriority -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

noncomputable def markedSortKey {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) (i : Fin n) :
    OrderDual (Lex (ℝ × Lex (ℝ × ℕ))) :=
  OrderDual.toDual (toLex (f {i},toLex (marks i,i.val)))

theorem markedSortKey_injective {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) :
    Function.Injective (markedSortKey f marks) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun x : OrderDual (Lex (ℝ × Lex (ℝ × ℕ))) =>
    (ofLex (ofLex (OrderDual.ofDual x)).2).2) h

noncomputable def markedEnumeration {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (markedSortKey f marks)

noncomputable def markedRank {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) (i : Fin n) : ℕ :=
  ((markedEnumeration f marks).symm i).val

theorem markedKey_rank {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) (i j : Fin n) :
    higher (markedRecordKey f marks i) (markedRecordKey f marks j) ↔ markedRank f marks i < markedRank f marks j := by
  have hs : StrictMono (markedSortKey f marks ∘ markedEnumeration f marks) :=
    (Tuple.monotone_sort (markedSortKey f marks)).strictMono_of_injective
      ((markedSortKey_injective f marks).comp (markedEnumeration f marks).injective)
  have hkey : markedSortKey f marks i < markedSortKey f marks j ↔
      higher (markedRecordKey f marks i) (markedRecordKey f marks j) := by
    change (toLex (f {j},toLex (marks j,j.val)) : Lex (ℝ × Lex (ℝ × ℕ))) <
      toLex (f {i},toLex (marks i,i.val)) ↔ _
    simp [Prod.Lex.toLex_lt_toLex,higher,markedRecordKey,eq_comm]
  rw [← hkey]
  have h := hs.lt_iff_lt (a := (markedEnumeration f marks).symm i) (b := (markedEnumeration f marks).symm j)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,markedRank,Fin.lt_def] using h

theorem marked_values_antitone {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) :
    Antitone (fun j : Fin n => f {markedEnumeration f marks j}) := by
  intro i j hij
  by_contra h
  have hval : f {markedEnumeration f marks i} < f {markedEnumeration f marks j} := lt_of_not_ge h
  have hh : higher (markedRecordKey f marks (markedEnumeration f marks j))
      (markedRecordKey f marks (markedEnumeration f marks i)) := Or.inl hval
  have hr := (markedKey_rank f marks _ _).mp hh
  simp only [markedRank,Equiv.symm_apply_apply] at hr
  exact (not_lt_of_ge hij) hr

theorem markedRecord_output_ranked {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks times : Fin n → ℝ) :
    output n a f (false,marks) times =
      ((timedArrivals univ times).foldl (recordCoreStep a.p (markedRank f marks) times)
        (recordCoreInitial n)).winner.toFinset :=
  markedRecord_output a hk f marks (markedRank f marks) (markedKey_rank f marks) times

/-- Priority rank is the number of strictly better keys, including both tie breakers. -/
theorem markedRank_eq_card {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) (i : Fin n) :
    markedRank f marks i = (univ.filter (fun j => higher (markedRecordKey f marks j) (markedRecordKey f marks i))).card := by
  rw [markedRank,← Fin.card_Iio ((markedEnumeration f marks).symm i)]
  apply card_bij (fun j _ => markedEnumeration f marks j)
  · intro j hj
    simp only [mem_filter,mem_univ,true_and,markedKey_rank,markedRank,Equiv.symm_apply_apply]
    exact (show j < (markedEnumeration f marks).symm i from mem_Iio.mp hj)
  · intro j hj j' hj' hh
    exact (markedEnumeration f marks).injective hh
  · intro j hj
    refine ⟨(markedEnumeration f marks).symm j,?_,Equiv.apply_symm_apply _ _⟩
    apply mem_Iio.mpr
    exact (markedKey_rank f marks j i).mp (mem_filter.mp hj).2

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordCoreMeasurability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def recordCoreOutput {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) (times : Fin n → ℝ) : Finset (Fin n) :=
  ((timedArrivals univ times).foldl (recordCoreStep p rank times) (recordCoreInitial n)).winner.toFinset

theorem measurable_recordCore_fold {n : ℕ} (p : ℝ) (rank : Fin n → ℕ)
    (l : List (Fin n)) (q : RecordCoreState n) :
    Measurable (fun times : Fin n → ℝ => (l.foldl (recordCoreStep p rank times) q).winner.toFinset) := by
  induction l generalizing q with
  | nil => simpa only [List.foldl_nil] using (measurable_const (a := q.winner.toFinset))
  | cons i l ih =>
    by_cases hw : q.winner.isSome = true
    · simpa only [List.foldl_cons,recordCoreStep,hw,↓reduceIte] using ih q
    · have hyes (heq : ∀ times : Fin n → ℝ, recordCoreStep p rank times q i =
          ⟨some i,if p ≤ times i then some i else none⟩) :
          Measurable (fun times : Fin n → ℝ =>
            ((i::l).foldl (recordCoreStep p rank times) q).winner.toFinset) := by
        have hh : Measurable (fun times : Fin n → ℝ => if p ≤ times i then
            (l.foldl (recordCoreStep p rank times) ⟨some i,some i⟩).winner.toFinset else
            (l.foldl (recordCoreStep p rank times) ⟨some i,none⟩).winner.toFinset) :=
          Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i))
            (ih ⟨some i,some i⟩) (ih ⟨some i,none⟩)
        convert hh using 1
        funext times
        simp only [List.foldl_cons,heq]
        split_ifs <;> rfl
      cases hb : q.best with
      | none =>
        apply hyes
        intro times
        simp [recordCoreStep,hw,hb]
      | some j =>
        by_cases hr : rank i < rank j
        · apply hyes
          intro times
          simp [recordCoreStep,hw,hb,hr]
        · simpa [List.foldl_cons,recordCoreStep,hw,hb,hr] using ih q

theorem measurable_recordCoreOutput {n : ℕ} (p : ℝ) (rank : Fin n → ℕ) :
    Measurable (recordCoreOutput p rank) := by
  let cmp := fun times : Fin n → ℝ => fun ij : Fin n × Fin n => decide (times ij.1 ≤ times ij.2)
  have hc : Measurable cmp := measurable_time_comparisons id (fun e => measurable_pi_apply e)
  exact measurable_finite_select
    (fun (comparisons : (Fin n × Fin n) → Bool) times =>
      ((univ.toList.mergeSort (fun i j => comparisons (i,j))).foldl
        (recordCoreStep p rank times) (recordCoreInitial n)).winner.toFinset)
    (fun _ => measurable_recordCore_fold p rank _ _) cmp hc

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.MarkedMeasurability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def markedRanks {n : ℕ} (f : Objective n) (marks : Fin n → ℝ) : Fin n → Fin (n+1) :=
  fun i => ⟨markedRank f marks i,Nat.lt_succ_of_lt ((markedEnumeration f marks).symm i).isLt⟩

theorem measurable_marked_comparisons {n : ℕ} (f : Objective n) :
    Measurable (fun marks : Fin n → ℝ => fun ij : Fin n × Fin n =>
      decide (higher (markedRecordKey f marks ij.1) (markedRecordKey f marks ij.2))) := by
  apply measurable_pi_lambda
  intro ij
  apply measurable_to_bool
  simp only [Set.preimage,Set.mem_singleton_iff,decide_eq_true_eq,id_eq]
  unfold higher markedRecordKey
  measurability

theorem measurable_markedRanks {n : ℕ} (f : Objective n) : Measurable (markedRanks f) := by
  let decode := fun (cmp : (Fin n × Fin n) → Bool) (i : Fin n) =>
    (⟨(univ.filter (fun j => cmp (j,i) = true)).card,
      Nat.lt_succ_of_le ((card_le_card (filter_subset _ _)).trans (by simp))⟩ : Fin (n+1))
  have hd : Measurable decode := measurable_of_finite _
  have hh := hd.comp (measurable_marked_comparisons f)
  convert hh using 1
  funext marks i
  apply Fin.ext
  simp only [markedRanks,decode,Function.comp_apply,Fin.val_mk,decide_eq_true_eq]
  exact markedRank_eq_card f marks i

/-- Joint clock/mark measurability of the paper's Record output. Its uncountable
marks affect execution only through a finite measurable rank table. -/
theorem measurable_markedRecord_output {n : ℕ} (a : Parameters) (hk : 0 < a.k) (f : Objective n) :
    Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => output n a f (false,z.2) z.1) := by
  have hh := measurable_finite_select
    (fun (rank : Fin n → Fin (n+1)) (z : (Fin n → ℝ) × (Fin n → ℝ)) =>
      recordCoreOutput a.p (fun i => (rank i).val) z.1)
    (fun rank => (measurable_recordCoreOutput a.p (fun i => (rank i).val)).comp measurable_fst)
    (fun z => markedRanks f z.2) ((measurable_markedRanks f).comp measurable_snd)
  convert hh using 1
  funext z
  exact markedRecord_output_ranked a hk f z.2 z.1

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PaperMeasurability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- The price output is independent of every tie mark, on every clock path. -/
theorem markedPrice_eq_coin {n : ℕ} (a : Parameters) (hk : 0 < a.k) (f : Objective n)
    (marks times : Fin n → ℝ) : output n a f (true,marks) times = coinOutput n a f true times := by
  rw [coinOutput_eq_output,output_price_decomposition a hk,output_price_decomposition a hk]

theorem measurable_paperOutput {n : ℕ} (a : Parameters) (hk : 0 < a.k) (f : Objective n) :
    Measurable (fun z : (Fin n → ℝ) × Seed n => output n a f z.2 z.1) := by
  have hP : Measurable (fun z : (Fin n → ℝ) × Seed n => coinOutput n a f true z.1) :=
    (measurable_coinOutput_fixed n a f true).comp measurable_fst
  have hR : Measurable (fun z : (Fin n → ℝ) × Seed n => output n a f (false,z.2.2) z.1) :=
    (measurable_markedRecord_output a hk f).comp (measurable_fst.prodMk (measurable_snd.snd))
  have hcoin : MeasurableSet {z : (Fin n → ℝ) × Seed n | z.2.1 = true} :=
    (measurable_snd.fst) (measurableSet_singleton true)
  have hh : Measurable (fun z : (Fin n → ℝ) × Seed n => if z.2.1 = true then
      coinOutput n a f true z.1 else output n a f (false,z.2.2) z.1) :=
    Measurable.ite hcoin hP hR
  convert hh using 1
  funext z
  rcases z with ⟨times,coin,marks⟩
  cases coin
  · simp
  · simp [markedPrice_eq_coin a hk]

/-- Integrability under the paper's full seed law, including continuous marks. -/
theorem paper_admissible (n : ℕ) (a : Parameters) (hk : 0 < a.k)
    (hp : a.p < 1) (hC : 0 ≤ a.Cbar) : Admissible n a := by
  letI := clocks_probability n
  letI := seedLaw_probability n a hp hC
  intro f
  exact finite_value_integrable _ _ (measurable_paperOutput a hk f) f

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordSample -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def rankSampleIndicator {n : ℕ} (p : ℝ) (i : Fin n) (times : Fin n → ℝ) : ℝ :=
  if Iic i ∩ sampleSet p times = {i} then 1 else 0

theorem rankSample_integrable {n : ℕ} (p : ℝ) (i : Fin n) :
    Integrable (rankSampleIndicator p i) (uniformClocks n) :=
  finite_value_integrable _ _ (sampleSet_measurable n p)
    (fun S => if Iic i ∩ S = {i} then 1 else 0)

theorem rankSample_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    (∫ times, rankSampleIndicator p i times ∂uniformClocks n) = p*(1-p)^i.val := by
  have h := sample_intersection_indicator p hp0 hp1 (Iic i) {i} (by simp)
  simpa only [rankSampleIndicator,card_singleton,Fin.card_Iic,pow_one,Nat.add_sub_cancel] using h

/-- The sample maximum is the value of the first sampled singleton rank,
with zero when the sample is empty. -/
theorem sampleMaximum_rank_sum {n : ℕ} (p : ℝ) (f : Objective n) (hm : MonotoneObjective f)
    (times : Fin n → ℝ) :
    setGainMaximum f (sampleSet p times) =
      ∑ i : Fin n, rankSampleIndicator p i (times ∘ priorityEnumeration f)*
        (f {priorityEnumeration f i}-f ∅) := by
  let R := sampleSet p (times ∘ priorityEnumeration f)
  have hmem (j : Fin n) : j ∈ R ↔ priorityEnumeration f j ∈ sampleSet p times := by
    simp [R,sampleSet,Function.comp_apply]
  by_cases hR : R.Nonempty
  · let i := R.min' hR
    have hi : i ∈ R := min'_mem R hR
    have hmin (j : Fin n) (hj : j ∈ R) : i ≤ j := min'_le R j hj
    have he : Iic i ∩ R = {i} := by
      ext j
      simp only [mem_inter,mem_Iic,mem_singleton]
      constructor
      · intro hj
        exact le_antisymm hj.1 (hmin j hj.2)
      · intro hj
        subst j
        exact ⟨le_rfl,hi⟩
    have hval : setGainMaximum f (sampleSet p times) = f {priorityEnumeration f i}-f ∅ := by
      apply le_antisymm
      · apply setGainMaximum_le
        · exact sub_nonneg.mpr (hm _ _ (empty_subset _))
        · intro j hj
          have hjR : (priorityEnumeration f).symm j ∈ R := by
            rw [hmem,Equiv.apply_symm_apply]
            exact hj
          have hv := priority_values_antitone f (hmin _ hjR)
          simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hv (f ∅)
      · exact singleton_gain_le_maximum f _ _ ((hmem i).mp hi)
    rw [sum_eq_single i]
    · rw [hval]
      simp [rankSampleIndicator,(show sampleSet p (times ∘ priorityEnumeration f) = R from rfl),he]
    · intro j hj hji
      have hn : Iic j ∩ R ≠ {j} := by
        intro hh
        have hjR : j ∈ R := (mem_inter.mp (by rw [hh]; simp : j ∈ Iic j ∩ R)).2
        have hiJ : i ∈ Iic j ∩ R := mem_inter.mpr ⟨mem_Iic.mpr (hmin j hjR),hi⟩
        rw [hh] at hiJ
        exact hji (mem_singleton.mp hiJ).symm
      simp [rankSampleIndicator,(show sampleSet p (times ∘ priorityEnumeration f) = R from rfl),hn]
    · simp
  · have hr : R = ∅ := not_nonempty_iff_eq_empty.mp hR
    have hs : sampleSet p times = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hmj := (hmem ((priorityEnumeration f).symm j)).mpr (by simpa using hj)
      simpa [hr] using hmj
    rw [hs,setGainMaximum_empty]
    apply Eq.symm
    apply sum_eq_zero
    intro i hi
    simp [rankSampleIndicator,(show sampleSet p (times ∘ priorityEnumeration f) = R from rfl),hr]

/-- Exact geometric rank weights for the actual sampled maximum. -/
theorem meanSampleMaximum_rank_sum {n : ℕ} (a : Parameters) (hp0 : 0 < a.p) (hp1 : a.p < 1)
    (f : Objective n) (hm : MonotoneObjective f) :
    meanSampleMaximum n a f = ∑ i : Fin n, a.p*(1-a.p)^i.val*(f {priorityEnumeration f i}-f ∅) := by
  rw [meanSampleMaximum_flags a hp0 hp1 f]
  simp_rw [sampleMaximum_rank_sum a.p f hm]
  have hi (i : Fin n) : Integrable (fun times =>
      rankSampleIndicator a.p i (times ∘ priorityEnumeration f)*(f {priorityEnumeration f i}-f ∅))
      (uniformClocks n) :=
    ((uniform_reindex_preserving (priorityEnumeration f)).integrable_comp_of_integrable
      (rankSample_integrable a.p i)).mul_const _
  rw [integral_finsetSum univ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i hi
  rw [integral_mul_const,uniform_integral_reindex,rankSample_integral a.p hp0.le hp1.le]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordIntegral -/
section
namespace SubmodularSecretary.InsuredPrice
open MeasureTheory

/-- The elementary integral used in the Record insurance step. -/
theorem record_density_integral (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫ t in p..1, p / t^2) = 1-p := by
  have hc : ContinuousOn (fun t : ℝ => p / t^2) (Set.Icc p 1) := by
    intro t ht
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt (hp.trans_le ht.1)))).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => p/t^2) volume p 1 := hc.intervalIntegrable_of_Icc hp1
  have hd (t : ℝ) (ht : t ∈ Set.uIcc p 1) : HasDerivAt (fun t => -p/t) (p/t^2) t := by
    rw [Set.uIcc_of_le hp1] at ht
    have ht0 : t ≠ 0 := ne_of_gt (hp.trans_le ht.1)
    convert (hasDerivAt_inv ht0).const_mul (-p) using 1
    · ext x; simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [h]
  field_simp
  ring

/-- `mon:thm:insured`, insurance paragraph: the summed Record density lower
bound dominates (1-p) times the chance that at least one of j top items is
sampled. This is an analytic lemma; linking that density to the policy is a
separate outstanding probabilistic obligation. -/
theorem record_insurance_integral (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (j : ℕ) :
    (1-p) * (1-(1-p)^j) ≤ ∫ t in p..1, p/t^2 * (1-(1-t)^j) := by
  have hc : ContinuousOn (fun t : ℝ => p/t^2) (Set.Icc p 1) := by
    intro t ht
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ (ne_of_gt (hp.trans_le ht.1)))).continuousWithinAt
  have hi : IntervalIntegrable (fun t : ℝ => p/t^2) volume p 1 := hc.intervalIntegrable_of_Icc hp1.le
  have hj : IntervalIntegrable (fun t : ℝ => 1-(1-t)^j) volume p 1 :=
    (continuous_const.sub ((continuous_const.sub continuous_id).pow j)).intervalIntegrable p 1
  have hleft := hi.mul_const (1-(1-p)^j)
  have hright : IntervalIntegrable (fun t : ℝ => p/t^2 * (1-(1-t)^j)) volume p 1 :=
    (hc.mul (continuous_const.sub ((continuous_const.sub continuous_id).pow j)).continuousOn).intervalIntegrable_of_Icc hp1.le
  have h := intervalIntegral.integral_mono_on hp1.le hleft hright (fun t ht => by
    have hpow : (1-t)^j ≤ (1-p)^j :=
      pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 _) _
    apply mul_le_mul_of_nonneg_left (by linarith)
    exact div_nonneg hp.le (sq_nonneg t))
  rw [intervalIntegral.integral_mul_const, record_density_integral p hp hp1.le] at h
  exact h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordDensity -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

/-- Finite winning density supplied by the disjoint predecessor events.
The first term is the event that the candidate is the first arrival. -/
noncomputable def recordDensity (p : ℝ) (n i : ℕ) (t : ℝ) : ℝ :=
  (1-t)^(n-1) + p * ∑ j ∈ range (n-1-i), (1-t)^(i+j)

theorem recordDensity_lower (p t : ℝ) (hp : 0 < p) (hpt : p ≤ t) (ht : t ≤ 1)
    (n i : ℕ) (hi : i < n) : p/t*(1-t)^i ≤ recordDensity p n i t := by
  have ht0 : 0 < t := hp.trans_le hpt
  have hn : n-1 = i+(n-1-i) := by omega
  have hg := geom_sum_mul_neg (1-t) (n-1-i)
  have he : t * recordDensity p n i t =
      p*(1-t)^i + (t-p)*(1-t)^(n-1) := by
    unfold recordDensity
    simp_rw [pow_add]
    rw [← mul_sum]
    rw [hn, pow_add]
    simp only [Nat.add_sub_cancel_left]
    have hg' : (∑ j ∈ range (n-1-i), (1-t)^j)*t = 1-(1-t)^(n-1-i) := by
      convert hg using 1 <;> ring
    nlinarith [congrArg (fun x : ℝ => p*(1-t)^i*x) hg']
  have hnon : 0 ≤ (t-p)*(1-t)^(n-1) := mul_nonneg (sub_nonneg.mpr hpt)
    (pow_nonneg (sub_nonneg.mpr ht) _)
  apply (mul_le_mul_iff_right₀ ht0).mp
  calc
    t*(p/t*(1-t)^i) = p*(1-t)^i := by field_simp
    _ ≤ t*recordDensity p n i t := by rw [he]; linarith

/-- Finite summation by parts transfers prefix probability bounds to every
nonnegative decreasing value sequence. -/
theorem weighted_prefix_domination (n : ℕ) (v A B : ℕ → ℝ)
    (hv : ∀ i < n, 0 ≤ v i) (hmono : ∀ i, i+1 < n → v (i+1) ≤ v i)
    (hprefix : ∀ j ≤ n, (∑ i ∈ range j, A i) ≤ ∑ i ∈ range j, B i) :
    (∑ i ∈ range n, v i*A i) ≤ ∑ i ∈ range n, v i*B i := by
  cases n with
  | zero => simp
  | succ n =>
    have ha := sum_range_by_parts v A (n+1)
    have hb := sum_range_by_parts v B (n+1)
    simp only [smul_eq_mul, Nat.add_sub_cancel] at ha hb
    rw [ha, hb]
    apply sub_le_sub
    · exact mul_le_mul_of_nonneg_left (hprefix _ le_rfl) (hv n (by omega))
    · apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonpos_left (hprefix (i+1) (by have := mem_range.mp hi; omega))
        (sub_nonpos.mpr (hmono i (by have := mem_range.mp hi; omega)))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordComparison -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory

theorem rank_density_integrable (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    IntervalIntegrable (fun t : ℝ => p/t*(1-t)^i) volume p 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc hp1
  exact (continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hp.trans_le ht.1))).mul
    ((continuous_const.sub continuous_id).pow i).continuousOn

/-- Prefix sums of the standard winning density have the insurance lower bound. -/
theorem record_density_prefix (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (j : ℕ) :
    (∑ i ∈ range j, (1-p)*p*(1-p)^i) ≤
      ∑ i ∈ range j, ∫ t in p..1, p/t*(1-t)^i := by
  have hA : (∑ i ∈ range j, (1-p)*p*(1-p)^i) = (1-p)*(1-(1-p)^j) := by
    rw [← mul_sum]
    have hh := geom_sum_mul_neg (1-p) j
    nlinarith [congrArg (fun x : ℝ => (1-p)*x) hh]
  have hB : (∑ i ∈ range j, ∫ t in p..1, p/t*(1-t)^i) =
      ∫ t in p..1, p/t^2*(1-(1-t)^j) := by
    rw [← intervalIntegral.integral_finsetSum (fun i _ => rank_density_integrable p hp hp1.le i)]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le hp1.le] at ht
      exact ne_of_gt (hp.trans_le ht.1)
    dsimp only
    rw [← mul_sum]
    have hh := geom_sum_mul_neg (1-t) j
    have hh' : t*(∑ i ∈ range j, (1-t)^i) = 1-(1-t)^j := by nlinarith
    field_simp
    nlinarith [congrArg (fun x : ℝ => p*x) hh']
  rw [hA,hB]
  exact record_insurance_integral p hp hp1 j

/-- The Record density insures the geometric sample-rank average for every
nonnegative decreasing singleton-value sequence. -/
theorem record_weighted_comparison (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (n : ℕ) (v : ℕ → ℝ) (hv : ∀ i < n, 0 ≤ v i)
    (hmono : ∀ i, i+1 < n → v (i+1) ≤ v i) :
    (1-p)*(∑ i ∈ range n, p*(1-p)^i*v i) ≤
      ∑ i ∈ range n, v i*(∫ t in p..1, p/t*(1-t)^i) := by
  have h := weighted_prefix_domination n v (fun i => (1-p)*p*(1-p)^i)
    (fun i => ∫ t in p..1, p/t*(1-t)^i) hv hmono
    (fun j _ => record_density_prefix p hp hp1 j)
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.OrderedRecordSample -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem sampleMaximum_ordered_rank_sum {n : ℕ} (p : ℝ) (f : Objective n) (hm : MonotoneObjective f)
    (e : Equiv.Perm (Fin n)) (hsorted : Antitone (fun i => f {e i}))
    (times : Fin n → ℝ) :
    setGainMaximum f (sampleSet p times) =
      ∑ i : Fin n, rankSampleIndicator p i (times ∘ e)*
        (f {e i}-f ∅) := by
  let R := sampleSet p (times ∘ e)
  have hmem (j : Fin n) : j ∈ R ↔ e j ∈ sampleSet p times := by
    simp [R,sampleSet,Function.comp_apply]
  by_cases hR : R.Nonempty
  · let i := R.min' hR
    have hi : i ∈ R := min'_mem R hR
    have hmin (j : Fin n) (hj : j ∈ R) : i ≤ j := min'_le R j hj
    have he : Iic i ∩ R = {i} := by
      ext j
      simp only [mem_inter,mem_Iic,mem_singleton]
      constructor
      · intro hj
        exact le_antisymm hj.1 (hmin j hj.2)
      · intro hj
        subst j
        exact ⟨le_rfl,hi⟩
    have hval : setGainMaximum f (sampleSet p times) = f {e i}-f ∅ := by
      apply le_antisymm
      · apply setGainMaximum_le
        · exact sub_nonneg.mpr (hm _ _ (empty_subset _))
        · intro j hj
          have hjR : (e).symm j ∈ R := by
            rw [hmem,Equiv.apply_symm_apply]
            exact hj
          have hv := hsorted (hmin _ hjR)
          simpa only [Equiv.apply_symm_apply] using sub_le_sub_right hv (f ∅)
      · exact singleton_gain_le_maximum f _ _ ((hmem i).mp hi)
    rw [sum_eq_single i]
    · rw [hval]
      simp [rankSampleIndicator,(show sampleSet p (times ∘ e) = R from rfl),he]
    · intro j hj hji
      have hn : Iic j ∩ R ≠ {j} := by
        intro hh
        have hjR : j ∈ R := (mem_inter.mp (by rw [hh]; simp : j ∈ Iic j ∩ R)).2
        have hiJ : i ∈ Iic j ∩ R := mem_inter.mpr ⟨mem_Iic.mpr (hmin j hjR),hi⟩
        rw [hh] at hiJ
        exact hji (mem_singleton.mp hiJ).symm
      simp [rankSampleIndicator,(show sampleSet p (times ∘ e) = R from rfl),hn]
    · simp
  · have hr : R = ∅ := not_nonempty_iff_eq_empty.mp hR
    have hs : sampleSet p times = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hmj := (hmem ((e).symm j)).mpr (by simpa using hj)
      simpa [hr] using hmj
    rw [hs,setGainMaximum_empty]
    apply Eq.symm
    apply sum_eq_zero
    intro i hi
    simp [rankSampleIndicator,(show sampleSet p (times ∘ e) = R from rfl),hr]

theorem meanSampleMaximum_ordered_rank_sum {n : ℕ} (a : Parameters) (hp0 : 0 < a.p) (hp1 : a.p < 1)
    (f : Objective n) (hm : MonotoneObjective f)
    (e : Equiv.Perm (Fin n)) (hsorted : Antitone (fun i => f {e i})) :
    meanSampleMaximum n a f = ∑ i : Fin n, a.p*(1-a.p)^i.val*(f {e i}-f ∅) := by
  rw [meanSampleMaximum_flags a hp0 hp1 f]
  simp_rw [sampleMaximum_ordered_rank_sum a.p f hm e hsorted]
  have hi (i : Fin n) : Integrable (fun times =>
      rankSampleIndicator a.p i (times ∘ e)*(f {e i}-f ∅))
      (uniformClocks n) :=
    ((uniform_reindex_preserving (e)).integrable_comp_of_integrable
      (rankSample_integrable a.p i)).mul_const _
  rw [integral_finsetSum univ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i hi
  rw [integral_mul_const,uniform_integral_reindex,rankSample_integral a.p hp0.le hp1.le]

theorem record_ordered_rank_comparison {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (f : Objective n) (hm : MonotoneObjective f)
    (e : Equiv.Perm (Fin n)) (hsorted : Antitone (fun i => f {e i})) :
    (1-p)*(∑ i : Fin n, p*(1-p)^i.val*(f {e i}-f ∅)) ≤
      ∑ i : Fin n, (f {e i}-f ∅)*
        (∫ t in p..1, p/t*(1-t)^i.val) := by
  let v := fun i : ℕ => if h : i < n then f {e ⟨i,h⟩}-f ∅ else 0
  have hv (i : ℕ) (hi : i < n) : 0 ≤ v i := by
    simp only [v,dif_pos hi]
    exact sub_nonneg.mpr (hm _ _ (empty_subset _))
  have hmono (i : ℕ) (hi : i+1 < n) : v (i+1) ≤ v i := by
    have hi' : i < n := by omega
    simp only [v,dif_pos hi,dif_pos hi']
    exact sub_le_sub_right (hsorted (show (⟨i,hi'⟩ : Fin n) ≤ ⟨i+1,hi⟩ from by
      exact Nat.le_succ i)) _
  have h := record_weighted_comparison p hp hp1 n v hv hmono
  have hFin : (1-p)*(∑ i : Fin n, p*(1-p)^i.val*v i.val) ≤
      ∑ i : Fin n, v i.val*(∫ t in p..1, p/t*(1-t)^i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p*(1-p)^i*v i) n,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => v i*(∫ t in p..1, p/t*(1-t)^i)) n]
    exact h
  simpa only [v,Fin.is_lt,↓reduceDIte] using hFin


end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordRectangles -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem unit_strict_lower (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∫ t, if t < p then (1 : ℝ) else 0 ∂unitLaw) = p := by
  calc
    _ = ∫ t, if t ≤ p then (1 : ℝ) else 0 ∂unitLaw := by
      apply integral_congr_ae
      filter_upwards [unitLaw.ae_ne p] with t ht
      congr 1
      exact propext (lt_iff_le_and_ne.trans (and_iff_left ht))
    _ = p := uniform_coin_test p hp0 hp1

theorem record_rectangle_integral {n : ℕ} (p t : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (L H : Finset (Fin n)) (hdis : Disjoint L H) :
    (∫ times, if (∀ i ∈ L, times i < p) ∧ (∀ i ∈ H, t < times i)
      then (1 : ℝ) else 0 ∂uniformClocks n) = p^L.card*(1-t)^H.card := by
  let g := fun (i : Fin n) (u : ℝ) => if i ∈ L then
    (if u < p then (1 : ℝ) else 0) else if i ∈ H then
    (if t < u then 1 else 0) else 1
  have hpoint (times : Fin n → ℝ) :
      (if (∀ i ∈ L, times i < p) ∧ (∀ i ∈ H, t < times i) then (1 : ℝ) else 0) =
        ∏ i, g i (times i) := by
    have hg (i : Fin n) : g i (times i) =
        if (i ∈ L → times i < p) ∧ (i ∈ H → t < times i) then 1 else 0 := by
      have hd := disjoint_left.mp hdis
      by_cases hl : i ∈ L
      · have hh : i ∉ H := fun h => hd hl h
        simp [g, hl, hh]
      · by_cases hh : i ∈ H <;> simp [g, hl, hh]
    simp_rw [hg, prod_boole]
    congr 1
    simp only [mem_univ, forall_const]
    exact propext ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
  simp_rw [hpoint]
  change (∫ times, ∏ i, g i (times i) ∂Measure.pi (fun _ : Fin n => unitLaw)) = _
  rw [integral_fin_nat_prod_eq_prod]
  have hg (i : Fin n) : (∫ u, g i u ∂unitLaw) =
      (if i ∈ L then p else 1)*(if i ∈ H then 1-t else 1) := by
    by_cases hl : i ∈ L
    · have hh : i ∉ H := fun h => disjoint_left.mp hdis hl h
      simp [g, hl, hh, unit_strict_lower p hp0 hp1]
    · by_cases hh : i ∈ H
      · have hu := mark_bit_integral t ht0 ht1 false
        simpa [g, hl, hh, not_le] using hu
      · simp [g, hl, hh]
  simp_rw [hg]
  rw [prod_mul_distrib]
  simp only [prod_ite_mem, univ_inter, prod_const, prod_const_one, mul_one]

noncomputable def recordBox {n : ℕ} (p : ℝ) (i : Fin n) (L H : Finset (Fin n))
    (times : Fin n → ℝ) : ℝ :=
  if p ≤ times i ∧ (∀ j ∈ L, times j < p) ∧ (∀ j ∈ H, times i < times j) then 1 else 0

theorem recordBox_measurable {n : ℕ} (p : ℝ) (i : Fin n) (L H : Finset (Fin n)) :
    Measurable (recordBox p i L H) := by
  apply Measurable.ite _ measurable_const measurable_const
  have hL : MeasurableSet {times : Fin n → ℝ | ∀ j ∈ L, times j < p} := by
    simpa only [Set.setOf_forall, Finset.mem_coe] using MeasurableSet.biInter L.countable_toSet
      (fun j _ => (measurableSet_lt (measurable_pi_apply j) measurable_const :
        MeasurableSet {times : Fin n → ℝ | times j < p}))
  have hH : MeasurableSet {times : Fin n → ℝ | ∀ j ∈ H, times i < times j} := by
    simpa only [Set.setOf_forall, Finset.mem_coe] using MeasurableSet.biInter H.countable_toSet
      (fun j _ => (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j) :
        MeasurableSet {times : Fin n → ℝ | times i < times j}))
  exact (measurableSet_le measurable_const (measurable_pi_apply i)).inter (hL.inter hH)

theorem recordBox_integrable {n : ℕ} (p : ℝ) (i : Fin n) (L H : Finset (Fin n)) :
    Integrable (recordBox p i L H) (uniformClocks n) := by
  apply Integrable.of_bound (recordBox_measurable p i L H).aestronglyMeasurable 1
  filter_upwards with times
  unfold recordBox
  split_ifs <;> norm_num

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordBoxIntegral -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem recordBox_refresh {n : ℕ} (p t : ℝ) (i : Fin n) (L H : Finset (Fin n))
    (hiL : i ∉ L) (hiH : i ∉ H) (times : Fin n → ℝ) :
    recordBox p i L H (Function.update times i t) =
      if p ≤ t then
        (if (∀ j ∈ L, times j < p) ∧ (∀ j ∈ H, t < times j) then 1 else 0) else 0 := by
  have hL : (∀ j ∈ L, Function.update times i t j < p) ↔ ∀ j ∈ L, times j < p := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hiL (h ▸ hj))]
  have hH : (∀ j ∈ H, t < Function.update times i t j) ↔ ∀ j ∈ H, t < times j := by
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    rw [Function.update_of_ne (show j ≠ i from fun h => hiH (h ▸ hj))]
  simp only [recordBox, Function.update_self, hL, hH]
  split_ifs <;> simp_all

/-- Exact integration of a candidate-arrival rectangle. The candidate clock is
removed by a measure-preserving refresh; all remaining constraints are independent. -/
theorem recordBox_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin n) (L H : Finset (Fin n))
    (hiL : i ∉ L) (hiH : i ∉ H) (hdis : Disjoint L H) :
    (∫ times, recordBox p i L H times ∂uniformClocks n) =
      ∫ t in p..1, p^L.card*(1-t)^H.card := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [← clock_integral_refresh i _ (recordBox_integrable p i L H)]
    have hi : Integrable (fun z : (Fin (n+1) → ℝ) × ℝ =>
        recordBox p i L H (Function.update z.1 i z.2)) ((uniformClocks (n+1)).prod unitLaw) :=
      (clock_refresh_preserving i).integrable_comp_of_integrable
      (recordBox_integrable p i L H)
    rw [integral_integral_swap hi]
    calc
      _ = ∫ t, (Set.Ici p).indicator (fun t => p^L.card*(1-t)^H.card) t ∂unitLaw := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        simp_rw [recordBox_refresh p t i L H hiL hiH]
        by_cases hp : p ≤ t
        · simp only [Set.indicator, Set.mem_Ici, hp, ↓reduceIte]
          exact record_rectangle_integral p t hp0 hp1 ht.1 ht.2 L H hdis
        · simp [Set.indicator, Set.mem_Ici, hp]
      _ = _ := unit_integral_suffix _ p hp0 hp1

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordWitness -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

def RecordWitness {n : ℕ} (p : ℝ) (rank : Fin n → ℕ)
    (times : Fin n → ℝ) (i : Fin n) (j : Option (Fin n)) : Prop :=
  p ≤ times i ∧ match j with
    | none => ∀ e, e ≠ i → times i < times e
    | some j => rank i < rank j ∧ times j < p ∧
        ∀ e, e ≠ i → rank e < rank j → times i < times e

theorem RecordWitness.unique_predecessor {n : ℕ} (p : ℝ) (rank : Fin n → ℕ)
    (hr : Function.Injective rank) (times : Fin n → ℝ) (i : Fin n)
    (j j' : Option (Fin n)) (h : RecordWitness p rank times i j)
    (h' : RecordWitness p rank times i j') : j = j' := by
  cases j with
  | none =>
    cases j' with
    | none => rfl
    | some j' =>
      have hne : j' ≠ i := by intro he; subst j'; exact (lt_irrefl _) h'.2.1
      have hl := h.2 j' hne
      exact False.elim (by linarith [h'.2.2.1,h.1])
  | some j =>
    cases j' with
    | none =>
      have hne : j ≠ i := by intro he; subst j; exact (lt_irrefl _) h.2.1
      have hl := h'.2 j hne
      exact False.elim (by linarith [h.2.2.1,h.1])
    | some j' =>
      congr 1
      apply hr
      rcases lt_trichotomy (rank j) (rank j') with hlt | he | hgt
      · have hne : j ≠ i := by intro he; subst j; exact (lt_irrefl _) h.2.1
        have hl := h'.2.2.2 j hne hlt
        exact False.elim (by linarith [h.2.2.1,h.1])
      · exact he
      · have hne : j' ≠ i := by intro he; subst j'; exact (lt_irrefl _) h'.2.1
        have hl := h.2.2.2 j' hne hgt
        exact False.elim (by linarith [h'.2.2.1,h.1])

theorem coinRecord_witness {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (i : Fin n) (j : Option (Fin n)) (h : RecordWitness a.p (priorityRank f) times i j) :
    coinOutput n a f false times = {i} := by
  cases j with
  | none => exact coinRecord_first_event a hk f times hinj i h.1 h.2
  | some j =>
    exact coinRecord_predecessor_event a hk f times hinj i j
      h.1 h.2.2.1 h.2.1 h.2.2.2

theorem coinRecord_witness_unique {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (z z' : Fin n × Option (Fin n))
    (h : RecordWitness a.p (priorityRank f) times z.1 z.2)
    (h' : RecordWitness a.p (priorityRank f) times z'.1 z'.2) : z = z' := by
  have hi : z.1 = z'.1 := singleton_injective
    ((coinRecord_witness a hk f times hinj _ _ h).symm.trans
      (coinRecord_witness a hk f times hinj _ _ h'))
  apply Prod.ext hi
  rw [← hi] at h'
  exact RecordWitness.unique_predecessor a.p _ (priorityRank_injective f) times _ _ _ h h'

/-- A finite family of disjoint events supports at most one value contribution. -/
theorem weighted_unique_events {α : Type*} [Fintype α] (E : α → Prop)
    (v : α → ℝ) (z : ℝ) (hz : 0 ≤ z)
    (hu : ∀ i j, E i → E j → i = j) (hv : ∀ i, E i → v i ≤ z) :
    (∑ i, if E i then v i else 0) ≤ z := by
  by_cases hex : ∃ i, E i
  · obtain ⟨i,hi⟩ := hex
    rw [sum_eq_single i]
    · simpa [hi] using hv i hi
    · intro j hj hji
      have hn : ¬ E j := fun he => hji (hu j i he hi)
      simp [hn]
    · simp
  · have he : ∀ i, ¬ E i := not_exists.mp hex
    simpa [he] using hz

/-- The actual Record gain dominates the sum of the disjoint witness values. -/
theorem record_witness_value_bound {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (hm : MonotoneObjective f)
    (times : Fin n → ℝ) (hinj : Function.Injective times) :
    (∑ z : Fin n × Option (Fin n),
      if RecordWitness a.p (priorityRank f) times z.1 z.2 then f {z.1}-f ∅ else 0) ≤
      f (coinOutput n a f false times)-f ∅ := by
  apply weighted_unique_events
  · exact sub_nonneg.mpr (hm _ _ (empty_subset _))
  · exact coinRecord_witness_unique a hk f times hinj
  · intro z hz
    rw [coinRecord_witness a hk f times hinj _ _ hz]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordRankWitness -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem rank_witness_transfer {n : ℕ} (p : ℝ) (f : Objective n)
    (times : Fin n → ℝ) (i : Fin n) (j : Option (Fin n))
    (h : RecordWitness p Fin.val (times ∘ priorityEnumeration f) i j) :
    RecordWitness p (priorityRank f) times (priorityEnumeration f i)
      (j.map (priorityEnumeration f)) := by
  refine ⟨h.1, ?_⟩
  cases j with
  | none =>
    intro e he
    have he' : (priorityEnumeration f).symm e ≠ i := by
      intro hh
      exact he (by rw [← Equiv.apply_symm_apply (priorityEnumeration f) e,hh])
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.2 _ he'
  | some j =>
    refine ⟨?_,h.2.2.1,?_⟩
    · simpa only [priorityRank,Equiv.symm_apply_apply] using h.2.1
    · intro e he hr
      have he' : (priorityEnumeration f).symm e ≠ i := by
        intro hh
        exact he (by rw [← Equiv.apply_symm_apply (priorityEnumeration f) e,hh])
      have hr' : ((priorityEnumeration f).symm e).val < j.val := by
        simpa only [priorityRank,Equiv.symm_apply_apply] using hr
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2.2.2 _ he' hr'

theorem rank_witness_unique {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (z z' : Fin n × Option (Fin n))
    (h : RecordWitness a.p Fin.val (times ∘ priorityEnumeration f) z.1 z.2)
    (h' : RecordWitness a.p Fin.val (times ∘ priorityEnumeration f) z'.1 z'.2) : z = z' := by
  have hh := coinRecord_witness_unique a hk f times hinj
    (priorityEnumeration f z.1,z.2.map (priorityEnumeration f))
    (priorityEnumeration f z'.1,z'.2.map (priorityEnumeration f))
    (rank_witness_transfer a.p f times _ _ h) (rank_witness_transfer a.p f times _ _ h')
  have hi : z.1 = z'.1 := (priorityEnumeration f).injective (congrArg Prod.fst hh)
  apply Prod.ext hi
  rw [← hi] at h'
  exact RecordWitness.unique_predecessor a.p Fin.val Fin.val_injective _ _ _ _ h h'

theorem rank_witness_value_bound {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (hm : MonotoneObjective f)
    (times : Fin n → ℝ) (hinj : Function.Injective times) :
    (∑ z : Fin n × Option (Fin n),
      if RecordWitness a.p Fin.val (times ∘ priorityEnumeration f) z.1 z.2
        then f {priorityEnumeration f z.1}-f ∅ else 0) ≤
      f (coinOutput n a f false times)-f ∅ := by
  apply weighted_unique_events
  · exact sub_nonneg.mpr (hm _ _ (empty_subset _))
  · exact rank_witness_unique a hk f times hinj
  · intro z hz
    rw [coinRecord_witness a hk f times hinj _ _ (rank_witness_transfer _ f times _ _ hz)]

noncomputable def rankWitnessIndicator {n : ℕ} (p : ℝ) (i : Fin n)
    (j : Option (Fin n)) (times : Fin n → ℝ) : ℝ :=
  if RecordWitness p Fin.val times i j then 1 else 0

theorem rankWitness_none {n : ℕ} (p : ℝ) (i : Fin n) :
    rankWitnessIndicator p i none = recordBox p i ∅ (univ.erase i) := by
  funext times
  unfold rankWitnessIndicator recordBox
  congr 1
  apply propext
  simp [RecordWitness]

theorem rankWitness_some {n : ℕ} (p : ℝ) (i j : Fin n) :
    rankWitnessIndicator p i (some j) =
      if i < j then recordBox p i {j} ((Iio j).erase i) else fun _ => 0 := by
  ext times
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte, rankWitnessIndicator,RecordWitness,recordBox,
      mem_singleton,forall_eq,mem_erase,mem_Iio,Fin.lt_def]
    congr 1
    apply propext
    have hij' : i.val < j.val := hij
    simp only [hij',true_and]
    tauto
  · have hij' : ¬ i.val < j.val := hij
    simp only [hij,↓reduceIte,rankWitnessIndicator,RecordWitness,hij',false_and,and_false,ite_false]

theorem rankWitness_integrable {n : ℕ} (p : ℝ) (i : Fin n) (j : Option (Fin n)) :
    Integrable (rankWitnessIndicator p i j) (uniformClocks n) := by
  cases j with
  | none => rw [rankWitness_none]; exact recordBox_integrable _ _ _ _
  | some j =>
    rw [rankWitness_some]
    split_ifs
    · exact recordBox_integrable _ _ _ _
    · exact integrable_const _

theorem rankWitness_none_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    (∫ times, rankWitnessIndicator p i none times ∂uniformClocks n) =
      ∫ t in p..1, (1-t)^(n-1) := by
  rw [rankWitness_none, recordBox_integral p hp0 hp1 i ∅ (univ.erase i)
    (by simp) (by simp) (by simp)]
  simp

theorem rankWitness_some_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i j : Fin n) (hij : i < j) :
    (∫ times, rankWitnessIndicator p i (some j) times ∂uniformClocks n) =
      ∫ t in p..1, p*(1-t)^(j.val-1) := by
  rw [rankWitness_some,if_pos hij, recordBox_integral p hp0 hp1 i {j} ((Iio j).erase i)
    (by simpa using ne_of_lt hij) (by simp) (by simp)]
  simp [card_erase_of_mem (mem_Iio.mpr hij)]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordProbability -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem sum_higher_powers {n : ℕ} (i : Fin n) (q : ℝ) :
    (∑ j : Fin n, if i < j then q^(j.val-1) else 0) =
      ∑ r ∈ range (n-1-i.val), q^(i.val+r) := by
  have hh := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if i.val < j then q^(j-1) else 0) n
  change (∑ j : Fin n, if i.val < j.val then q^(j.val-1) else 0) = _
  rw [hh, ← sum_filter]
  have he : (range n).filter (fun j => i.val < j) = Ico (i.val+1) n := by
    ext j
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he, sum_Ico_eq_sum_range]
  have hn : n-(i.val+1) = n-1-i.val := by omega
  rw [hn]
  apply sum_congr rfl
  intro r hr
  congr 1
  omega

theorem recordDensity_integrable (p : ℝ) (n i : ℕ) :
    IntervalIntegrable (recordDensity p n i) volume p 1 := by
  apply Continuous.intervalIntegrable
  unfold recordDensity
  exact ((continuous_const.sub continuous_id).pow _).add
    (continuous_const.mul (continuous_finsetSum _ (fun _ _ =>
      (continuous_const.sub continuous_id).pow _)))

theorem rankWitness_total_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    (∑ j : Option (Fin n), ∫ times, rankWitnessIndicator p i j times ∂uniformClocks n) =
      ∫ t in p..1, recordDensity p n i.val t := by
  rw [Fintype.sum_option,rankWitness_none_integral p hp0 hp1]
  have he (j : Fin n) : (∫ times, rankWitnessIndicator p i (some j) times ∂uniformClocks n) =
      ∫ t in p..1, if i < j then p*(1-t)^(j.val-1) else 0 := by
    by_cases hij : i < j
    · simp only [hij,↓reduceIte]
      exact rankWitness_some_integral p hp0 hp1 i j hij
    · simp [rankWitness_some,hij]
  simp_rw [he]
  have hi (j : Fin n) : IntervalIntegrable (fun t : ℝ => if i < j then p*(1-t)^(j.val-1) else 0)
      volume p 1 := by
    split_ifs
    · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  rw [← intervalIntegral.integral_finsetSum (fun j _ => hi j)]
  have hi₀ : IntervalIntegrable (fun t : ℝ => (1-t)^(n-1)) volume p 1 :=
    ((continuous_const.sub continuous_id).pow _).intervalIntegrable p 1
  have hiSum : IntervalIntegrable (fun t : ℝ => ∑ j : Fin n,
      if i < j then p*(1-t)^(j.val-1) else 0) volume p 1 := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ (fun j _ => hi j)
  rw [← intervalIntegral.integral_add hi₀ hiSum]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  unfold recordDensity
  congr 1
  have hs : (∑ j : Fin n, if i < j then p*(1-t)^(j.val-1) else 0) =
      p*∑ j : Fin n, if i < j then (1-t)^(j.val-1) else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hs,sum_higher_powers]

/-- The probability of all sufficient winning events for a fixed rank dominates
the standard p/t times survival density. -/
theorem rankWitness_density_lower {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (i : Fin n) :
    (∫ t in p..1, p/t*(1-t)^i.val) ≤
      ∑ j : Option (Fin n), ∫ times, rankWitnessIndicator p i j times ∂uniformClocks n := by
  rw [rankWitness_total_integral p hp.le hp1.le]
  have hc : ContinuousOn (fun t : ℝ => p/t*(1-t)^i.val) (Set.Icc p 1) := by
    apply ContinuousOn.mul
    · exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hp.trans_le ht.1))
    · exact ((continuous_const.sub continuous_id).pow _).continuousOn
  apply intervalIntegral.integral_mono_on hp1.le (hc.intervalIntegrable_of_Icc hp1.le)
    (recordDensity_integrable p n i.val)
  intro t ht
  exact recordDensity_lower p t hp ht.1 ht.2 n i.val i.isLt

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordExpectedValue -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Integration of the disjoint winning witnesses gives a lower bound on the
actual Record branch, with no assumed probability or independence premise. -/
theorem record_expected_witnesses {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (hm : MonotoneObjective f) :
    (∑ i : Fin n, (f {priorityEnumeration f i}-f ∅)*
      ∑ j : Option (Fin n), ∫ times, rankWitnessIndicator a.p i j times ∂uniformClocks n) ≤
      branchExpectation n a f false-f ∅ := by
  let W := fun (z : Fin n × Option (Fin n)) (times : Fin n → ℝ) =>
    rankWitnessIndicator a.p z.1 z.2 (times ∘ priorityEnumeration f)*
      (f {priorityEnumeration f z.1}-f ∅)
  have hi (z : Fin n × Option (Fin n)) : Integrable (W z) (uniformClocks n) :=
    ((uniform_reindex_preserving (priorityEnumeration f)).integrable_comp_of_integrable
      (rankWitness_integrable a.p z.1 z.2)).mul_const _
  have hf : Integrable (fun times => f (coinOutput n a f false times)) (uniformClocks n) :=
    finite_value_integrable _ _ (measurable_coinOutput_fixed n a f false) f
  have hpoint : ∀ᵐ times ∂uniformClocks n, (∑ z, W z times) ≤
      f (coinOutput n a f false times)-f ∅ := by
    filter_upwards [uniform_timestamps_distinct n] with times ht
    simpa only [W,rankWitnessIndicator,ite_mul,one_mul,zero_mul] using
      rank_witness_value_bound a hk f hm times ht
  have h := integral_mono_ae (integrable_finsetSum _ (fun z _ => hi z))
    (hf.sub (integrable_const (f ∅))) hpoint
  simp only [Pi.sub_apply] at h
  rw [integral_finsetSum univ (fun z _ => hi z), integral_sub hf (integrable_const (f ∅))] at h
  have he (z : Fin n × Option (Fin n)) :
      (∫ times, W z times ∂uniformClocks n) =
        (f {priorityEnumeration f z.1}-f ∅)*
          ∫ times, rankWitnessIndicator a.p z.1 z.2 times ∂uniformClocks n := by
    dsimp [W]
    rw [integral_mul_const,uniform_integral_reindex,mul_comm]
  simp_rw [he] at h
  rw [Fintype.sum_prod_type] at h
  simp only [← mul_sum,integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  exact h

/-- Actual expected gain dominates the standard rank density integral. -/
theorem record_expected_density {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) (hm : MonotoneObjective f) :
    (∑ i : Fin n, (f {priorityEnumeration f i}-f ∅)*
      ∫ t in a.p..1, a.p/t*(1-t)^i.val) ≤ branchExpectation n a f false-f ∅ := by
  apply le_trans _ (record_expected_witnesses a hk f hm)
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (rankWitness_density_lower a.p hp hp1 i)
    (sub_nonneg.mpr (hm _ _ (empty_subset _)))

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.OrderedRecordInsurance -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Sufficient winning events for an arbitrary fixed ordering of singleton
values. This contract is discharged separately by each implemented tie rule. -/
def OrderedRecordEvents {n : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → Finset (Fin n)) : Prop :=
  ∀ times, Function.Injective times → ∀ i j,
    RecordWitness p Fin.val (times ∘ e) i j → g times = {e i}

theorem ordered_record_witness_unique {n : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → Finset (Fin n)) (hg : OrderedRecordEvents p e g)
    (times : Fin n → ℝ) (hinj : Function.Injective times)
    (z z' : Fin n × Option (Fin n))
    (h : RecordWitness p Fin.val (times ∘ e) z.1 z.2)
    (h' : RecordWitness p Fin.val (times ∘ e) z'.1 z'.2) : z = z' := by
  have hi : z.1 = z'.1 := e.injective (singleton_injective
    ((hg times hinj _ _ h).symm.trans (hg times hinj _ _ h')))
  apply Prod.ext hi
  rw [← hi] at h'
  exact RecordWitness.unique_predecessor p Fin.val Fin.val_injective _ _ _ _ h h'

theorem ordered_record_expected_witnesses {n : ℕ} (p : ℝ) (e : Equiv.Perm (Fin n))
    (g : (Fin n → ℝ) → Finset (Fin n)) (hg : OrderedRecordEvents p e g)
    (f : Objective n) (hm : MonotoneObjective f)
    (hf : Integrable (fun times => f (g times)) (uniformClocks n)) :
    (∑ i : Fin n, (f {e i}-f ∅)*
      ∑ j : Option (Fin n), ∫ times, rankWitnessIndicator p i j times ∂uniformClocks n) ≤
      (∫ times, f (g times) ∂uniformClocks n)-f ∅ := by
  let W := fun (z : Fin n × Option (Fin n)) (times : Fin n → ℝ) =>
    rankWitnessIndicator p z.1 z.2 (times ∘ e)*(f {e z.1}-f ∅)
  have hi (z : Fin n × Option (Fin n)) : Integrable (W z) (uniformClocks n) :=
    ((uniform_reindex_preserving e).integrable_comp_of_integrable
      (rankWitness_integrable p z.1 z.2)).mul_const _
  have hpoint : ∀ᵐ times ∂uniformClocks n, (∑ z, W z times) ≤ f (g times)-f ∅ := by
    filter_upwards [uniform_timestamps_distinct n] with times ht
    simp only [W,rankWitnessIndicator,ite_mul,one_mul,zero_mul]
    apply weighted_unique_events
    · exact sub_nonneg.mpr (hm _ _ (empty_subset _))
    · exact ordered_record_witness_unique p e g hg times ht
    · intro z hz
      rw [hg times ht _ _ hz]
  have h := integral_mono_ae (integrable_finsetSum _ (fun z _ => hi z))
    (hf.sub (integrable_const (f ∅))) hpoint
  simp only [Pi.sub_apply] at h
  rw [integral_finsetSum univ (fun z _ => hi z), integral_sub hf (integrable_const (f ∅))] at h
  have heq (z : Fin n × Option (Fin n)) :
      (∫ times, W z times ∂uniformClocks n) = (f {e z.1}-f ∅)*
        ∫ times, rankWitnessIndicator p z.1 z.2 times ∂uniformClocks n := by
    dsimp [W]
    rw [integral_mul_const,uniform_integral_reindex,mul_comm]
  simp_rw [heq] at h
  rw [Fintype.sum_prod_type] at h
  simp only [← mul_sum,integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  exact h

/-- Insurance holds for every fixed singleton ordering, once its concrete
winning-event contract and integrability are supplied. -/
theorem ordered_record_insurance {n : ℕ} (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (e : Equiv.Perm (Fin n)) (g : (Fin n → ℝ) → Finset (Fin n))
    (hg : OrderedRecordEvents a.p e g) (f : Objective n) (hm : MonotoneObjective f)
    (hsorted : Antitone (fun i => f {e i}))
    (hf : Integrable (fun times => f (g times)) (uniformClocks n)) :
    f ∅+(1-a.p)*meanSampleMaximum n a f ≤ ∫ times, f (g times) ∂uniformClocks n := by
  have hw := ordered_record_expected_witnesses a.p e g hg f hm hf
  have hd : (∑ i : Fin n, (f {e i}-f ∅)*(∫ t in a.p..1, a.p/t*(1-t)^i.val)) ≤
      (∫ times, f (g times) ∂uniformClocks n)-f ∅ := by
    apply le_trans _ hw
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (rankWitness_density_lower a.p hp hp1 i)
      (sub_nonneg.mpr (hm _ _ (empty_subset _)))
  have hc := record_ordered_rank_comparison a.p hp hp1 f hm e hsorted
  rw [meanSampleMaximum_ordered_rank_sum a hp hp1 f hm e hsorted]
  linarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.MarkedRecordEvents -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem marked_witness_transfer {n : ℕ} (p : ℝ) (f : Objective n) (marks : Fin n → ℝ)
    (times : Fin n → ℝ) (i : Fin n) (j : Option (Fin n))
    (h : RecordWitness p Fin.val (times ∘ markedEnumeration f marks) i j) :
    RecordWitness p (markedRank f marks) times (markedEnumeration f marks i)
      (j.map (markedEnumeration f marks)) := by
  refine ⟨h.1, ?_⟩
  cases j with
  | none =>
    intro e he
    have he' : (markedEnumeration f marks).symm e ≠ i := by
      intro hh
      exact he (by rw [← Equiv.apply_symm_apply (markedEnumeration f marks) e,hh])
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.2 _ he'
  | some j =>
    refine ⟨?_,h.2.2.1,?_⟩
    · simpa only [markedRank,Equiv.symm_apply_apply] using h.2.1
    · intro e he hr
      have he' : (markedEnumeration f marks).symm e ≠ i := by
        intro hh
        exact he (by rw [← Equiv.apply_symm_apply (markedEnumeration f marks) e,hh])
      have hr' : ((markedEnumeration f marks).symm e).val < j.val := by
        simpa only [markedRank,Equiv.symm_apply_apply] using hr
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.2.2.2 _ he' hr'


theorem markedRecord_witness {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks times : Fin n → ℝ) (hinj : Function.Injective times)
    (i : Fin n) (j : Option (Fin n)) (h : RecordWitness a.p (markedRank f marks) times i j) :
    output n a f (false,marks) times = {i} := by
  have hh := (timedArrivals_sorted univ times).and (timedArrivals_nodup univ times)
  have hs : (timedArrivals univ times).Pairwise (fun i j => times i < times j) := by
    apply hh.imp
    intro i j h
    exact lt_of_le_of_ne h.1 (fun he => h.2 (hinj he))
  rw [markedRecord_output_ranked a hk f marks times]
  cases j with
  | none =>
    rw [recordCore_first_event a.p (markedRank f marks) times _ hs i (by simp) h.1
      (fun e _ => h.2 e)]
    rfl
  | some j =>
    have hr : Function.Injective (markedRank f marks) :=
      Fin.val_injective.comp (markedEnumeration f marks).symm.injective
    rw [recordCore_predecessor_event a.p (markedRank f marks) hr times _ hs i j
      (by simp) (by simp) h.1 h.2.2.1 h.2.1 (fun e _ => h.2.2.2 e)]
    rfl

theorem markedRecord_events {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (f : Objective n) (marks : Fin n → ℝ) :
    OrderedRecordEvents a.p (markedEnumeration f marks) (output n a f (false,marks)) := by
  intro times ht i j h
  exact markedRecord_witness a hk f marks times ht _ _ (marked_witness_transfer a.p f marks times i j h)

/-- Record insurance for every fixed mark vector, including mark ties. -/
theorem markedRecord_insurance {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) (hm : MonotoneObjective f)
    (marks : Fin n → ℝ) :
    f ∅+(1-a.p)*meanSampleMaximum n a f ≤
      ∫ times, f (output n a f (false,marks) times) ∂uniformClocks n := by
  have hmeas : Measurable (fun times => output n a f (false,marks) times) :=
    (measurable_markedRecord_output a hk f).comp (measurable_id.prodMk measurable_const)
  exact ordered_record_insurance a hp hp1 (markedEnumeration f marks) _
    (markedRecord_events a hk f marks) f hm (marked_values_antitone f marks)
    (finite_value_integrable _ _ hmeas f)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.NormalizedCore -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

def gainObjective {n : ℕ} (f : Objective n) : Objective n := fun A => f A - f ∅

theorem gainObjective_nonneg {n : ℕ} (f : Objective n) (hm : MonotoneObjective f) :
    Nonnegative (gainObjective f) := fun A => sub_nonneg.mpr (hm ∅ A (empty_subset _))

theorem gainObjective_submodular {n : ℕ} (f : Objective n) (hf : Submodular f) :
    Submodular (gainObjective f) := by
  intro A B
  have h := hf A B
  dsimp [gainObjective]
  linarith

theorem gainObjective_monotone {n : ℕ} (f : Objective n) (hm : MonotoneObjective f) :
    MonotoneObjective (gainObjective f) := fun A B h => sub_le_sub_right (hm A B h) _

@[simp] theorem postStep_gainObjective {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (times : Fin n → ℝ) (A : Finset (Fin n)) (i : Fin n) :
    postStep a (gainObjective f) M times A i = postStep a f M times A i := by
  have h : (f (insert i A)-f ∅) - (f A-f ∅) = f (insert i A)-f A := by ring
  simp only [postStep, gainObjective, h]

@[simp] theorem postRunList_gainObjective {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (times : Fin n → ℝ) (l : List (Fin n)) :
    postRunList a (gainObjective f) M times l = postRunList a f M times l := by
  have h : postStep a (gainObjective f) M times = postStep a f M times := by
    funext A i
    exact postStep_gainObjective a f M times A i
  simp only [postRunList, h]

@[simp] theorem postBefore_gainObjective {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (times : Fin n → ℝ) (S : Finset (Fin n)) (t : ℝ) :
    postBefore a (gainObjective f) M times S t = postBefore a f M times S t := by
  simp only [postBefore, postRunList_gainObjective]

/-- Actual expected weighted time spent at the hard cap, for a fixed sample. -/
noncomputable def capExposure {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (S : Finset (Fin n)) : ℝ :=
  ∫ times, ∫ u, scoreWeight a.T u *
    (if a.k ≤ (postBefore a f M times S u).card then (1 : ℝ) else 0)
    ∂unitLaw ∂uniformClocks n

theorem free_exposure_add_cap {n : ℕ} (a : Parameters) (hT0 : 0 ≤ a.T) (hT1 : a.T ≤ 1)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) :
    (∫ times, ∫ u, scoreWeight a.T u *
      (if (postBefore a f M times S u).card < a.k then (1 : ℝ) else 0)
      ∂unitLaw ∂uniformClocks n) + capExposure a f M S = 1-Real.exp (-a.T) := by
  letI := clocks_probability n
  let U := fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2 *
    (if (postBefore a f M z.1 S z.2).card < a.k then (1 : ℝ) else 0)
  let C := fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2 *
    (if a.k ≤ (postBefore a f M z.1 S z.2).card then (1 : ℝ) else 0)
  have hU : Integrable U ((uniformClocks n).prod unitLaw) :=
    weighted_state_integrable a f M S (fun A => if A.card < a.k then 1 else 0)
  have hC : Integrable C ((uniformClocks n).prod unitLaw) :=
    weighted_state_integrable a f M S (fun A => if a.k ≤ A.card then 1 else 0)
  change (∫ times, ∫ u, U (times,u) ∂unitLaw ∂uniformClocks n) +
    (∫ times, ∫ u, C (times,u) ∂unitLaw ∂uniformClocks n) = _
  rw [← integral_prod _ hU, ← integral_prod _ hC, ← integral_add hU hC]
  have heq : (fun z => U z + C z) = (fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2) := by
    funext z
    dsimp [U, C]
    by_cases h : (postBefore a f M z.1 S z.2).card < a.k
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  rw [heq]
  have hW : Integrable (fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2)
      ((uniformClocks n).prod unitLaw) := by
    simpa only [mul_one] using weighted_state_integrable a f M S (fun _ => 1)
  rw [integral_prod _ hW]
  have hw : (∫ u, scoreWeight a.T u ∂unitLaw) = 1-Real.exp (-a.T) := by
    have h := scoreWeight_integral a.T hT0 hT1 (fun _ => 1)
    simpa only [mul_one, exponential_weight_integral, sub_self, Real.exp_zero, zero_sub] using h
  simp only [hw, integral_const, probReal_univ, one_smul]

/-- Fixed-sample bound in the paper's baseline convention, with the actual
weighted cap probability. This theorem has no unproved branch-bound premise. -/
theorem fixed_sample_cap_bound {n : ℕ} (a : Parameters) (hT0 : 0 ≤ a.T) (hT1 : a.T ≤ 1)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (M : ℝ) (hM : 0 ≤ M) (S B : Finset (Fin n)) (hBS : B ⊆ S) (hB : B.card ≤ a.b) :
    f ∅ + (1-Real.exp (-a.T)-capExposure a f M S)*(f B-f ∅) - M*potential a 0 0 ≤
      ∫ times, f (postRunList a f M times (timedArrivals S times)) ∂uniformClocks n := by
  letI := clocks_probability n
  have h := fixed_sample_value_bound a hT0 hT1 (gainObjective f)
    (gainObjective_submodular f hf) (gainObjective_monotone f hm) (gainObjective_nonneg f hm)
    M hM S B hBS hB
  simp only [postBefore_gainObjective, postRunList_gainObjective, gainObjective, sub_self,
    mul_zero, zero_add] at h
  rw [integral_sub (postRun_value_integrable a f M S) (integrable_const (f ∅))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hc := free_exposure_add_cap a hT0 hT1 f M S
  have he := eq_sub_of_add_eq hc
  rw [he] at h
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.UniformSubset -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

/-- Counting deletion probabilities under a uniform fixed-cardinality subset.
The empty ground set is handled separately by callers. -/
theorem uniform_subset_omission {n : ℕ} (O : Finset (Fin n)) (r : ℕ) (hr : r ≤ O.card)
    (i : Fin n) (hi : i ∈ O) :
    (∑ B : Finset (Fin n), if i ∈ O \ B then
      (if B ∈ O.powersetCard r then ((O.card.choose r : ℕ) : ℝ)⁻¹ else 0) else 0) =
      1-(r : ℝ)/O.card := by
  let S := O.powersetCard r
  let w : ℝ := (O.card.choose r : ℝ)⁻¹
  have hpoint (B : Finset (Fin n)) :
      (if i ∈ O \ B then (if B ∈ O.powersetCard r then w else 0) else 0) =
      (if B ∈ S.filter (fun B => i ∉ B) then w else 0) := by
    by_cases hb : i ∈ B <;> by_cases hB : B ∈ S <;> simp [S, mem_sdiff, hi, hb] at hB ⊢ <;> simp_all
  change (∑ B : Finset (Fin n), if i ∈ O \ B then (if B ∈ O.powersetCard r then w else 0) else 0) = _
  simp_rw [hpoint]
  have hs : S.filter (fun B => i ∉ B) = (O.erase i).powersetCard r := by
    ext B
    simp [S, mem_powersetCard, subset_erase]
    tauto
  rw [hs]
  simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_powersetCard,
    card_erase_of_mem hi]
  have hk : 0 < O.card := card_pos.mpr ⟨i,hi⟩
  have hchoose : 0 < (O.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hkn : O.card-1+1 = O.card := Nat.sub_add_cancel hk
  have hn : (O.card-1).choose r * O.card = O.card.choose r * (O.card-r) := by
    simpa only [hkn] using Nat.choose_mul_succ_eq (O.card-1) r
  have hreal : ((O.card-1).choose r : ℝ)*(O.card : ℝ) =
      (O.card.choose r : ℝ)*((O.card : ℝ)-r) := by
    exact_mod_cast hn
  have hkreal : (O.card : ℝ) ≠ 0 := by positivity
  dsimp [w]
  field_simp
  nlinarith

/-- Uniform r-subsets preserve at least r/|O| of the value of a nonnegative
submodular objective. No independent membership assumption is used. -/
theorem uniform_subset_value {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (r : ℕ) (hr : r ≤ O.card) (hO : 0 < O.card) :
    ((r : ℝ)/O.card)*f O ≤
      ∑ B : Finset (Fin n), (if B ∈ O.powersetCard r then (O.card.choose r : ℝ)⁻¹ else 0)*f B := by
  let w := fun B : Finset (Fin n) => if B ∈ O.powersetCard r then (O.card.choose r : ℝ)⁻¹ else 0
  have hw (B) : 0 ≤ w B := by dsimp [w]; split <;> positivity
  have hc : 0 < (O.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hsum : ∑ B, w B = 1 := by
    simp only [w, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_powersetCard]
    exact mul_inv_cancel₀ hc.ne'
  have hq : 0 ≤ 1-(r : ℝ)/O.card := by
    apply sub_nonneg.mpr
    apply (div_le_one (by exact_mod_cast hO)).mpr
    exact_mod_cast hr
  have hbound (i : Fin n) : (∑ B, if i ∈ O \ B then w B else 0) ≤ 1-(r : ℝ)/O.card := by
    by_cases hi : i ∈ O
    · exact (uniform_subset_omission O r hr i hi).le
    · simpa [mem_sdiff, hi] using hq
  have h := random_set_nonnegative_bound (fun A => f (O \ A)) (submodular_delete_from f hf O)
    (fun A => hn (O \ A)) w hw hsum (fun B => O \ B) (1-(r : ℝ)/O.card) hq hbound
  have heq : (∑ B, w B * f (O \ (O \ B))) = ∑ B, w B * f B := by
    apply sum_congr rfl
    intro B hB
    by_cases hb : B ∈ O.powersetCard r
    · have hs := (mem_powersetCard.mp hb).1
      have hset : O \ (O \ B) = B := by
        ext i
        simp only [mem_sdiff]
        constructor
        · tauto
        · intro hi
          exact ⟨hs hi, by tauto⟩
      rw [hset]
    · simp only [w, hb, ↓reduceIte, zero_mul]
  rw [heq] at h
  simpa only [sub_sub_cancel, sdiff_empty] using h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BestSubset -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

theorem exists_bestSubset {n : ℕ} (f : Objective n) (b : ℕ) (R : Finset (Fin n)) :
    ∃ B : Finset (Fin n), B ⊆ R ∧ B.card ≤ b ∧
      ∀ C, C ⊆ R → C.card ≤ b → f C ≤ f B := by
  let choices := R.powerset.filter (fun B => B.card ≤ b)
  have hchoices : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨B,hB,hval⟩ := choices.exists_mem_eq_sup' hchoices f
  refine ⟨B, (mem_powerset.mp (mem_filter.mp hB).1), (mem_filter.mp hB).2, ?_⟩
  intro C hCR hCb
  rw [← hval]
  exact le_sup' f (by simp [choices, hCR, hCb])

/-- A deterministic best b-subset, used only as an offline proof benchmark. It
is not queried or computed by the online policy. -/
noncomputable def bestSubset {n : ℕ} (f : Objective n) (b : ℕ) (R : Finset (Fin n)) : Finset (Fin n) :=
  Classical.choose (exists_bestSubset f b R)

theorem bestSubset_spec {n : ℕ} (f : Objective n) (b : ℕ) (R : Finset (Fin n)) :
    bestSubset f b R ⊆ R ∧ (bestSubset f b R).card ≤ b ∧
      ∀ C, C ⊆ R → C.card ≤ b → f C ≤ f (bestSubset f b R) :=
  Classical.choose_spec (exists_bestSubset f b R)

theorem bestSubset_value_lower {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (b r : ℕ) (R : Finset (Fin n)) (hr : r ≤ R.card) (hrb : r ≤ b) :
    ((r : ℝ)/R.card)*f R ≤ f (bestSubset f b R) := by
  by_cases hR : R.card = 0
  · have hr0 : r = 0 := by omega
    simpa only [hr0, Nat.cast_zero, zero_div, zero_mul] using hn (bestSubset f b R)
  · have hRpos : 0 < R.card := by omega
    have h := uniform_subset_value f hf hn R r hr hRpos
    have hc : 0 < (R.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
    let w := fun C : Finset (Fin n) => if C ∈ R.powersetCard r then (R.card.choose r : ℝ)⁻¹ else 0
    have hsum : ∑ C, w C = 1 := by
      simp only [w, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, card_powersetCard]
      exact mul_inv_cancel₀ hc.ne'
    have hbound : (∑ C, w C*f C) ≤ ∑ C, w C*f (bestSubset f b R) := by
      apply sum_le_sum
      intro C hC
      by_cases hcR : C ∈ R.powersetCard r
      · have hh := mem_powersetCard.mp hcR
        apply mul_le_mul_of_nonneg_left ((bestSubset_spec f b R).2.2 C hh.1 (hh.2 ▸ hrb))
        simp only [w, hcR, ↓reduceIte]
        positivity
      · simp only [w, hcR, ↓reduceIte, zero_mul, le_refl]
    rw [← sum_mul, hsum, one_mul] at hbound
    exact h.trans hbound

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ThinningValue -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem uniform_subset_sum_value {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (r : ℕ) (hr : r ≤ O.card) (hO : 0 < O.card) :
    ((r : ℝ)/O.card)*(O.card.choose r : ℝ)*f O ≤ ∑ B ∈ O.powersetCard r, f B := by
  have h := uniform_subset_value f hf hn O r hr hO
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum] at h
  have hc : 0 < (O.card.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hh := mul_le_mul_of_nonneg_left h hc.le
  rw [mul_inv_cancel_left₀ hc.ne'] at hh
  nlinarith

theorem uniform_bestSubset_sum {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (b r : ℕ) (hr : r ≤ O.card) (hO : 0 < O.card) :
    (O.card.choose r : ℝ)*((min b r : ℕ) : ℝ)/O.card*f O ≤
      ∑ R ∈ O.powersetCard r, f (bestSubset f b R) := by
  by_cases hr0 : r = 0
  · simp only [hr0, Nat.min_zero, Nat.cast_zero, mul_zero, zero_div, zero_mul]
    exact sum_nonneg (fun R _ => hn _)
  · have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hcoef : 0 ≤ ((min b r : ℕ) : ℝ)/(r : ℝ) := by positivity
    have hpoint : ((min b r : ℕ) : ℝ)/(r : ℝ) * (∑ R ∈ O.powersetCard r, f R) ≤
        ∑ R ∈ O.powersetCard r, f (bestSubset f b R) := by
      rw [mul_sum]
      apply sum_le_sum
      intro R hR
      have hcard := (mem_powersetCard.mp hR).2
      simpa only [hcard] using bestSubset_value_lower f hf hn b (min b r) R
        (by rw [hcard]; exact min_le_right _ _) (min_le_left _ _)
    have h := mul_le_mul_of_nonneg_left (uniform_subset_sum_value f hf hn O r hr hO) hcoef
    have heq : ((min b r : ℕ) : ℝ)/(r : ℝ) *
        (((r : ℝ)/O.card)*(O.card.choose r : ℝ)*f O) =
        (O.card.choose r : ℝ)*((min b r : ℕ) : ℝ)/O.card*f O := by
      field_simp
    rw [heq] at h
    exact h.trans hpoint

theorem remaining_set_average {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (O : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    (∫ flags, F (O \ sampleSet p flags) ∂uniformClocks n) =
      ∑ R ∈ O.powerset, (1-p)^R.card*p^(O.card-R.card)*F R := by
  have h := sample_intersection_average p hp0 hp1 O (fun S => F (O \ S))
  have hset (flags : Fin n → ℝ) : O \ (O ∩ sampleSet p flags) = O \ sampleSet p flags := by
    ext i
    simp only [mem_sdiff, mem_inter]
    tauto
  simp_rw [hset] at h
  rw [h]
  apply sum_bij (fun S _ => O \ S)
  · intro S hS
    exact mem_powerset.mpr sdiff_subset
  · intro S hS T hT heq
    have hSO := mem_powerset.mp hS
    have hTO := mem_powerset.mp hT
    ext i
    have hmem := Finset.ext_iff.mp heq i
    simp only [mem_sdiff] at hmem
    constructor <;> intro hi
    · have hio := hSO hi
      tauto
    · have hio := hTO hi
      tauto
  · intro R hR
    refine ⟨O \ R, mem_powerset.mpr sdiff_subset, ?_⟩
    ext i
    have hs := mem_powerset.mp hR
    simp only [mem_sdiff]
    constructor
    · tauto
    · intro hi
      exact ⟨hs hi, by tauto⟩
  · intro S hS
    have hs := mem_powerset.mp hS
    rw [card_sdiff_of_subset hs, Nat.sub_sub_self (card_le_card hs)]
    ring

/-- Expected value of a best capped subset of the nonsampled part of a fixed
benchmark, expressed first by its exact finite cardinality average. -/
theorem expected_bestSubset_cardinality {n : ℕ} (f : Objective n) (hf : Submodular f)
    (hn : Nonnegative f) (O : Finset (Fin n)) (hO : 0 < O.card)
    (b : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ r ∈ range (O.card+1), (1-p)^r*p^(O.card-r)*(O.card.choose r : ℝ)*
      ((min b r : ℕ) : ℝ)/O.card)*f O ≤
      ∫ flags, f (bestSubset f b (O \ sampleSet p flags)) ∂uniformClocks n := by
  rw [remaining_set_average p hp0 hp1 O (fun R => f (bestSubset f b R)), sum_powerset, sum_mul]
  apply sum_le_sum
  intro r hr
  have hrO : r ≤ O.card := by have := mem_range.mp hr; omega
  have h := mul_le_mul_of_nonneg_left (uniform_bestSubset_sum f hf hn O b r hrO hO)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) r) (pow_nonneg hp0 (O.card-r)))
  rw [mul_sum] at h
  convert h using 1
  · ring
  · apply sum_congr rfl
    intro R hR
    rw [(mem_powersetCard.mp hR).2]

/-- Identifies the retained-cardinality average with exactly pi, using the
binomial mean and finite shortfall sum from `mon:sec:price`. -/
theorem retained_cardinality_coefficient (k s : ℕ) (hk : 0 < k) (hs : s ≤ k)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ r ∈ range (k+1), (1-p)^r*p^(k-r)*(k.choose r : ℝ)*
      ((min (k-s) r : ℕ) : ℝ)/k) = pi k s p := by
  rw [← sum_range_reflect (fun r => (1-p)^r*p^(k-r)*(k.choose r : ℝ)*
    ((min (k-s) r : ℕ) : ℝ)/k) (k+1)]
  simp only [Nat.add_sub_cancel_right]
  have heq : (∑ j ∈ range (k+1), (1-p)^(k-j)*p^(k-(k-j))*(k.choose (k-j) : ℝ)*
      ((min (k-s) (k-j) : ℕ) : ℝ)/k) =
      (∑ j ∈ range (k+1), binomialWeight k p j*((k-max s j : ℕ) : ℝ))/(k : ℝ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    have hjk : j ≤ k := by have := mem_range.mp hj; omega
    have hmin : min (k-s) (k-j) = k-max s j := by omega
    rw [Nat.sub_sub_self hjk, Nat.choose_symm hjk, hmin]
    dsimp [binomialWeight]
    ring
  rw [heq, binomial_capped_mean k s hk hs p hp0 hp1]
  exact mul_div_cancel_left₀ _ (by positivity : (k : ℝ) ≠ 0)

/-- The exact thinning coefficient is proved for a fixed benchmark set. -/
theorem expected_bestSubset_pi {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (hO : 0 < O.card) (s : ℕ) (hs : s ≤ O.card)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pi O.card s p*f O ≤ ∫ flags, f (bestSubset f (O.card-s) (O \ sampleSet p flags)) ∂uniformClocks n := by
  have h := expected_bestSubset_cardinality f hf hn O hO (O.card-s) p hp0 hp1
  rw [retained_cardinality_coefficient O.card s hO hs p hp0 hp1] at h
  exact h

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.AcceptanceTrace -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

/-- The list of actual acceptances, extracted from the same step predicate as
the implemented post-sample core. Rejected arrivals do not enter this list. -/
noncomputable def acceptanceTrace {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → List (Fin n)
  | _, [] => []
  | A, i::l => if times i ≤ a.T ∧ A.card < a.k ∧
      price a M (times i) A.card < f (insert i A)-f A
    then i :: acceptanceTrace a f M times (insert i A) l
    else acceptanceTrace a f M times A l

/-- Every entry records the genuine acceptance inequality against the set of
previous acceptances. This predicate is proved for the extracted trace below. -/
def ValidTrace {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) : Finset (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | A, i::l => i ∉ A ∧ times i ≤ a.T ∧ A.card < a.k ∧
      price a M (times i) A.card < f (insert i A)-f A ∧
      ValidTrace a f M times (insert i A) l

theorem acceptanceTrace_sublist {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) :
    (acceptanceTrace a f M times A l).Sublist l := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih =>
    simp only [acceptanceTrace]
    split
    · exact (ih (insert i A)).cons_cons i
    · exact (ih A).cons i

theorem acceptanceTrace_valid {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) :
    ValidTrace a f M times A (acceptanceTrace a f M times A l) := by
  induction l generalizing A with
  | nil => trivial
  | cons i l ih =>
    simp only [acceptanceTrace]
    split
    · rename_i h
      have hi : i ∉ A := by
        intro hi
        have hp := price_nonneg a M (times i) A.card hM
        rw [insert_eq_of_mem hi, sub_self] at h
        linarith [h.2.2]
      exact ⟨hi, h.1, h.2.1, h.2.2, ih _⟩
    · exact ih _

theorem acceptanceTrace_output {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (l : List (Fin n)) (A : Finset (Fin n)) :
    l.foldl (postStep a f M times) A = A ∪ (acceptanceTrace a f M times A l).toFinset := by
  induction l generalizing A with
  | nil => simp [acceptanceTrace]
  | cons i l ih =>
    simp only [List.foldl_cons, postStep, acceptanceTrace]
    split
    · simp only [↓reduceIte, List.toFinset_cons]
      rw [ih]
      ext j
      simp only [mem_union, mem_insert]
      tauto
    · exact ih A

theorem validTrace_length {n : ℕ} (a : Parameters) (f : Objective n) (M : ℝ)
    (times : Fin n → ℝ) (A : Finset (Fin n)) (l : List (Fin n))
    (h : ValidTrace a f M times A l) :
    (A ∪ l.toFinset).card = A.card+l.length := by
  induction l generalizing A with
  | nil => simp
  | cons i l ih =>
    have hh : ValidTrace a f M times (insert i A) l := h.2.2.2.2
    have hset : A ∪ (i::l).toFinset = insert i A ∪ l.toFinset := by
      ext j
      simp only [mem_union, mem_insert, List.toFinset_cons]
      tauto
    rw [hset, ih _ hh, card_insert_of_notMem h.1]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The release condition for each actual normal acceptance, indexed by its
position in the acceptance trace. -/
theorem validTrace_normal_release {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (M : ℝ) (hM : 0 ≤ M) (times : Fin n → ℝ) (A : Finset (Fin n))
    (l : List (Fin n)) (h : ValidTrace a f M times A l)
    (hpos : ∀ i ∈ l, 0 ≤ times i) :
    ∀ j : Fin l.length, f {l.get j}-f ∅ ≤ M →
      ∃ d ∈ Icc 1 a.c, A.card+j.val = a.c-d ∧ a.T-release a.b d < times (l.get j) := by
  induction l generalizing A with
  | nil => intro j; exact Fin.elim0 j
  | cons i l ih =>
    intro j hj
    cases j using Fin.cases with
    | zero =>
      have hr := normalRelease n a f ha hf hm A i M (times i) h.1 hM
        (hpos i (by simp)) h.2.1 (by simpa using hj) h.2.2.2.1
      simpa using hr.2
    | succ j =>
      have hr := ih (insert i A) h.2.2.2.2 (fun e he => hpos e (by simp [he])) j (by simpa using hj)
      simpa [card_insert_of_notMem h.1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ExceptionalCount -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Exceptional items are precisely those with singleton gain above the
sample maximum. This is determined by the sample, before post-sample clocks. -/
noncomputable def exceptionalSet {n : ℕ} (f : Objective n) (sample : Finset (Fin n)) :
    Finset (Fin n) := univ.filter (fun i => setGainMaximum f sample < f {i}-f ∅)

theorem exceptional_not_sampled {n : ℕ} (f : Objective n) (sample : Finset (Fin n)) :
    Disjoint (exceptionalSet f sample) sample := by
  apply disjoint_left.mpr
  intro i hi hs
  exact (not_lt_of_ge (singleton_gain_le_maximum f sample i hs)) (mem_filter.mp hi).2

/-- If at least j items are exceptional, no member of any top-j singleton
prefix was sampled. Ties may use any fixed public order. -/
theorem exceptional_avoid_prefix {n : ℕ} (f : Objective n)
    (J sample : Finset (Fin n))
    (hpriority : ∀ i ∈ J, ∀ j ∉ J, f {j} ≤ f {i})
    (hcard : J.card ≤ (exceptionalSet f sample).card) : Disjoint J sample := by
  apply disjoint_left.mpr
  intro i hi his
  have hmax := singleton_gain_le_maximum f sample i his
  have hsub : exceptionalSet f sample ⊆ J.erase i := by
    intro j hj
    have hex := (mem_filter.mp hj).2
    apply mem_erase.mpr
    constructor
    · intro he
      subst j
      linarith
    · by_contra hnot
      have hpri := hpriority i hi j hnot
      linarith
  have hc := card_le_card hsub
  rw [card_erase_of_mem hi] at hc
  have hipos := card_pos.mpr ⟨i,hi⟩
  omega

/-- Every finite real tuple has a top-j set, including singleton ties. -/
theorem exists_top_set {n : ℕ} (v : Fin n → ℝ) (j : ℕ) (hj : j ≤ n) :
    ∃ J : Finset (Fin n), J.card = j ∧ ∀ i ∈ J, ∀ k ∉ J, v k ≤ v i := by
  by_cases hjn : j < n
  · let e := Tuple.sort (fun i => -v i)
    let cut : Fin n := ⟨j, hjn⟩
    let J := (Iio cut).map e.toEmbedding
    refine ⟨J, ?_, ?_⟩
    · simp [J, cut]
    · intro i hi k hk
      obtain ⟨r, hr, rfl⟩ := mem_map.mp hi
      have hkr : ¬ e.symm k < cut := by
        intro h
        apply hk
        exact mem_map.mpr ⟨e.symm k, mem_Iio.mpr h, e.apply_symm_apply k⟩
      have hri : r ≤ e.symm k := (mem_Iio.mp hr).le.trans (le_of_not_gt hkr)
      have h := Tuple.monotone_sort (fun i => -v i) hri
      dsimp [Function.comp_def] at h
      change -v (e r) ≤ -v (e (e.symm k)) at h
      rw [e.apply_symm_apply] at h
      exact neg_le_neg_iff.mp h
  · have he : j = n := by omega
    refine ⟨univ, by simp [he], ?_⟩
    intro i hi k hk
    exact False.elim (hk (mem_univ k))

theorem sample_avoidance_integral {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (J : Finset (Fin n)) :
    (∫ flags, if Disjoint J (sampleSet p flags) then (1 : ℝ) else 0 ∂uniformClocks n) =
      (1-p)^J.card := by
  let g := fun (i : Fin n) (t : ℝ) => if i ∈ J then
    (if decide (t ≤ p) = false then (1 : ℝ) else 0) else 1
  have hpoint (flags : Fin n → ℝ) :
      (if Disjoint J (sampleSet p flags) then (1 : ℝ) else 0) = ∏ i, g i (flags i) := by
    simp only [g, prod_ite_mem, univ_inter, prod_boole]
    congr 1
    simp [disjoint_left, sampleSet, not_le]
  simp_rw [hpoint]
  change (∫ flags, ∏ i, g i (flags i) ∂Measure.pi (fun _ : Fin n => unitLaw)) = _
  rw [integral_fin_nat_prod_eq_prod]
  have hi (i : Fin n) : (∫ t, g i t ∂unitLaw) = if i ∈ J then 1-p else 1 := by
    by_cases h : i ∈ J
    · simp only [g, h, ↓reduceIte]
      exact mark_bit_integral p hp0 hp1 false
    · simp [g, h]
  simp only [hi, prod_ite_mem, univ_inter, prod_const]

/-- The actual number of exceptional items is dominated in tail by the
geometric law used by the paper. This result does not yet couple the burst
windows or prove the policy's cap-probability comparison. -/
theorem exceptional_count_tail {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Objective n) (j : ℕ) :
    (∫ flags, if j ≤ (exceptionalSet f (sampleSet p flags)).card then (1 : ℝ) else 0
      ∂uniformClocks n) ≤ (1-p)^j := by
  by_cases hj : j ≤ n
  · obtain ⟨J,hJ,hpriority⟩ := exists_top_set (fun i => f {i}) j hj
    have hleft : Integrable (fun flags =>
        if j ≤ (exceptionalSet f (sampleSet p flags)).card then (1 : ℝ) else 0) (uniformClocks n) :=
      finite_value_integrable _ _ (sampleSet_measurable n p)
        (fun sample => if j ≤ (exceptionalSet f sample).card then 1 else 0)
    have hright : Integrable (fun flags =>
        if Disjoint J (sampleSet p flags) then (1 : ℝ) else 0) (uniformClocks n) :=
      finite_value_integrable _ _ (sampleSet_measurable n p)
        (fun sample => if Disjoint J sample then 1 else 0)
    calc
      _ ≤ ∫ flags, if Disjoint J (sampleSet p flags) then (1 : ℝ) else 0 ∂uniformClocks n := by
        apply integral_mono hleft hright
        intro flags
        by_cases h : j ≤ (exceptionalSet f (sampleSet p flags)).card
        · have hd := exceptional_avoid_prefix f J (sampleSet p flags) hpriority (hJ ▸ h)
          simp [h, hd]
        · simp only [h, ↓reduceIte]
          split <;> norm_num
      _ = _ := by rw [sample_avoidance_integral p hp0 hp1 J, hJ]
  · have hzero (flags : Fin n → ℝ) : ¬j ≤ (exceptionalSet f (sampleSet p flags)).card := by
      have hc := card_le_univ (exceptionalSet f (sampleSet p flags))
      simp only [Fintype.card_fin] at hc
      omega
    simp only [hzero, ↓reduceIte, integral_zero]
    exact pow_nonneg (sub_nonneg.mpr hp1) j

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.ExecutedBurst -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset
open scoped Classical

theorem clipped_release_condition (T r root u : ℝ) (hr : 0 < r)
    (hroot : T-root < r) (hu : min T root ≤ u) : T-u < r := by
  rcases le_total T root with h | h
  · rw [min_eq_left h] at hu
    linarith
  · rw [min_eq_right h] at hu
    linarith

/-- Cap-to-burst for the actual core execution. The acceptance trace and its
release witnesses are extracted here, rather than assumed by the theorem. -/
theorem postRun_cap_burst {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (M : ℝ) (hM : 0 ≤ M) (times : Fin n → ℝ) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => times i < times j))
    (t : ℝ) (ht : ∀ i ∈ l, 0 < times i ∧ times i ≤ t)
    (hcap : (postRunList a f M times l).card = a.k)
    (u : ℕ → ℝ) (hu : ∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d)
    {ell : ℕ} (clocks : Fin ell → ℝ)
    (hexceptional : ∀ i ∈ l, M < f {i}-f ∅ → ∃ e, clocks e = times i) :
    Burst a t u clocks := by
  let L := acceptanceTrace a f M times ∅ l
  have hsub : L.Sublist l := acceptanceTrace_sublist a f M times l ∅
  have hvalid : ValidTrace a f M times ∅ L := acceptanceTrace_valid a f M hM times l ∅
  have hlen : L.length = a.k := by
    have hout := acceptanceTrace_output a f M times l ∅
    have hcount := validTrace_length a f M times ∅ L hvalid
    change (l.foldl (postStep a f M times) ∅).card = a.k at hcap
    rw [hout] at hcap
    simp only [card_empty, zero_add] at hcount
    exact hcount.symm.trans hcap
  let index := fun j : Fin a.k => (⟨j.val, by rw [hlen]; exact j.isLt⟩ : Fin L.length)
  let pick := fun j : Fin a.k => L.get (index j)
  let tau := fun j : Fin a.k => times (pick j)
  have hmem (j : Fin a.k) : pick j ∈ l := hsub.subset (List.get_mem L (index j))
  have hstrict : StrictMono tau := by
    intro i j hij
    exact (hsort.sublist hsub).rel_get_of_lt (show index i < index j from hij)
  have hpos (j) : 0 < tau j := (ht (pick j) (hmem j)).1
  have hbefore (j) : tau j ≤ t := (ht (pick j) (hmem j)).2
  let E := univ.filter (fun j : Fin a.k => M < f {pick j}-f ∅)
  apply cap_trace_burst a ha t u tau hstrict hpos hbefore E
  · intro j hj
    have hnormal : f {pick j}-f ∅ ≤ M := by simpa [E, not_lt] using hj
    have hr := validTrace_normal_release a ha f hf hm M hM times ∅ L hvalid
      (fun i hi => (ht i (hsub.subset hi)).1.le) (index j) hnormal
    obtain ⟨d,hd,hcard,hrelease⟩ := hr
    refine ⟨d,hd,?_,clipped_release_condition a.T (tau j) (release a.b d) (u d)
      (hpos j) hrelease (hu d hd)⟩
    simpa [index] using hcard
  · intro j hj
    exact hexceptional (pick j) (hmem j) (mem_filter.mp hj).2

noncomputable def exceptionalEnumeration {n : ℕ} (f : Objective n) (sample : Finset (Fin n)) :
    Fin (exceptionalSet f sample).card ≃ {i // i ∈ exceptionalSet f sample} :=
  (Fintype.equivFinOfCardEq (by simp)).symm

noncomputable def exceptionalClocks {n : ℕ} (f : Objective n) (sample : Finset (Fin n))
    (times : Fin n → ℝ) : Fin (exceptionalSet f sample).card → ℝ :=
  fun e => times (exceptionalEnumeration f sample e).val

/-- The full capped event, on a fixed sample, implies a burst among the actual
exceptional arrival clocks. Their distribution is a separate probability step. -/
theorem postBefore_cap_exceptional_burst {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (sample : Finset (Fin n)) (times : Fin n → ℝ) (hinj : Function.Injective times)
    (hpos : ∀ i, 0 < times i) (t : ℝ)
    (hcap : a.k ≤ (postBefore a f (setGainMaximum f sample) times (univ \ sample) t).card)
    (u : ℕ → ℝ) (hu : ∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) :
    Burst a t u (exceptionalClocks f sample times) := by
  let l := (timedArrivals (univ \ sample) times).filter (fun i => times i < t)
  have hsort : l.Pairwise (fun i j => times i < times j) := by
    have hle := (timedArrivals_sorted (univ \ sample) times).filter (fun i => times i < t)
    have hne := ((timedArrivals_nodup (univ \ sample) times).filter (fun i => times i < t))
    have hh : l.Pairwise (fun i j => times i ≤ times j ∧ i ≠ j) := hle.and hne
    apply hh.imp
    intro i j h
    exact lt_of_le_of_ne h.1 (fun he => h.2 (hinj he))
  apply postRun_cap_burst a ha f hf hm (setGainMaximum f sample) (setGainMaximum_nonneg f sample)
    times l hsort t
  · intro i hi
    exact ⟨hpos i, (of_decide_eq_true (List.mem_filter.mp hi).2).le⟩
  · exact le_antisymm (postRunList_cap a f _ times l) hcap
  · exact hu
  · intro i hi hgain
    have he : i ∈ exceptionalSet f sample := mem_filter.mpr ⟨mem_univ _,hgain⟩
    refine ⟨(exceptionalEnumeration f sample).symm ⟨i,he⟩, ?_⟩
    simp [exceptionalClocks]

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.GeometricDomination -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem finite_layer_sum (h : ℕ → ℝ) (n x : ℕ) (hx : x ≤ n) :
    h x = h 0 + ∑ j ∈ range n, (h (j+1)-h j)*(if j < x then 1 else 0) := by
  have hs : (∑ j ∈ range x, (h (j+1)-h j)*(if j < x then 1 else 0)) =
      ∑ j ∈ range n, (h (j+1)-h j)*(if j < x then 1 else 0) := by
    apply sum_subset (range_mono hx)
    intro j hj hjx
    simp only [mem_range] at hjx
    simp [hjx]
  rw [← hs]
  have he : (∑ j ∈ range x, (h (j+1)-h j)*(if j < x then 1 else 0)) =
      ∑ j ∈ range x, (h (j+1)-h j) := by
    apply sum_congr rfl
    intro j hj
    simp [mem_range.mp hj]
  rw [he, sum_range_sub]
  ring

theorem geometric_tail_sum (p : ℝ) (hp : 0 < p) (hp1 : p < 1) (j : ℕ) :
    HasSum (fun ell : ℕ => p*(1-p)^ell*(if j < ell then 1 else 0)) ((1-p)^(j+1)) := by
  let F := fun ell : ℕ => p*(1-p)^ell*(if j < ell then 1 else 0)
  have hs : HasSum (fun ell => F (ell+(j+1))) ((1-p)^(j+1)) := by
    convert (geometric_weights p hp hp1).mul_left ((1-p)^(j+1)) using 1
    · funext ell
      dsimp [F]
      rw [if_pos (by omega), mul_one, pow_add]
      ring
    · ring
  have hz : (∑ ell ∈ range (j+1), F ell) = 0 := by
    apply sum_eq_zero
    intro ell hell
    have hle : ¬j < ell := by have := mem_range.mp hell; omega
    simp [F, hle]
  have h := (hasSum_nat_add_iff (j+1)).mp hs
  simpa only [hz, add_zero] using h

/-- Finite lower layer expansion inside the geometric average. -/
theorem geometric_layers_le (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (h : ℕ → ℝ) (hmono : Monotone h) (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) (n : ℕ) :
    h 0 + ∑ j ∈ range n, (h (j+1)-h j)*(1-p)^(j+1) ≤ ∑' ell, p*(1-p)^ell*h ell := by
  let D := fun j => h (j+1)-h j
  let L := fun ell => h 0 + ∑ j ∈ range n, D j*(if j < ell then 1 else 0)
  have hlayer (ell : ℕ) : L ell ≤ h ell := by
    have heq : L ell = h (min ell n) := by
      rw [finite_layer_sum h n (min ell n) (min_le_right _ _)]
      dsimp [L, D]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hjn := mem_range.mp hj
      simp only [lt_min_iff, hjn, and_true]
    rw [heq]
    exact hmono (min_le_left _ _)
  have hsD (j : ℕ) : HasSum (fun ell => D j*(p*(1-p)^ell*(if j < ell then 1 else 0)))
      (D j*(1-p)^(j+1)) := (geometric_tail_sum p hp hp1 j).mul_left (D j)
  have hs : HasSum (fun ell => p*(1-p)^ell*L ell)
      (h 0 + ∑ j ∈ range n, D j*(1-p)^(j+1)) := by
    have hh := ((geometric_weights p hp hp1).mul_right (h 0)).add
      (hasSum_sum (fun j (_ : j ∈ range n) => hsD j))
    convert hh using 1
    · funext ell
      dsimp [L]
      rw [mul_add, mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      ring
    · simp
  have htarget : Summable (fun ell => p*(1-p)^ell*h ell) := by
    apply Summable.of_nonneg_of_le _ _ (geometric_weights p hp hp1).summable
    · intro ell
      exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1.le) _)) (h0 ell)
    · intro ell
      exact mul_le_of_le_one_right (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1.le) _)) (h1 ell)
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_le_tsum (fun ell => mul_le_mul_of_nonneg_left (hlayer ell)
    (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1.le) _))) htarget

/-- Geometric tail domination controls every bounded increasing statistic of
the actual exceptional count. No independence of the count and sample is assumed. -/
theorem exceptional_monotone_expectation {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (f : Objective n) (h : ℕ → ℝ) (hmono : Monotone h)
    (h0 : ∀ j, 0 ≤ h j) (h1 : ∀ j, h j ≤ 1) :
    (∫ flags, h (exceptionalSet f (sampleSet p flags)).card ∂uniformClocks n) ≤
      ∑' ell, p*(1-p)^ell*h ell := by
  letI := clocks_probability n
  let X := fun flags : Fin n → ℝ => (exceptionalSet f (sampleSet p flags)).card
  let D := fun j => h (j+1)-h j
  have hD (j) : 0 ≤ D j := sub_nonneg.mpr (hmono (Nat.le_succ j))
  have hX (flags) : X flags ≤ n := by
    simpa only [X, Fintype.card_fin] using card_le_univ (exceptionalSet f (sampleSet p flags))
  have htail (j : ℕ) : Integrable (fun flags => if j < X flags then (1 : ℝ) else 0) (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n p)
      (fun sample => if j < (exceptionalSet f sample).card then 1 else 0)
  have hsum : Integrable (fun flags => ∑ j ∈ range n, D j*(if j < X flags then 1 else 0))
      (uniformClocks n) := integrable_finsetSum _ (fun j _ => (htail j).const_mul (D j))
  have heq (flags) : h (X flags) = h 0 + ∑ j ∈ range n, D j*(if j < X flags then 1 else 0) :=
    finite_layer_sum h n (X flags) (hX flags)
  change (∫ flags, h (X flags) ∂uniformClocks n) ≤ _
  simp_rw [heq]
  rw [integral_add (integrable_const (h 0)) hsum, integral_finsetSum _ (fun j _ => (htail j).const_mul (D j))]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  apply le_trans _ (geometric_layers_le p hp hp1 h hmono h0 h1 n)
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (hD j)
  simpa only [Nat.succ_le_iff] using exceptional_count_tail p hp.le hp1.le f (j+1)

/-- The average burst probability at the actual exceptional count is at most
the paper's infinite geometric mixture. The remaining cap comparison must
still identify the execution event with such exceptional-clock bursts. -/
theorem exceptional_burst_average_le {n : ℕ} (a : Parameters) (hp : 0 < a.p) (hp1 : a.p < 1)
    (f : Objective n) (t : ℝ) (u : ℕ → ℝ) :
    (∫ flags, (uniformClocks (exceptionalSet f (sampleSet a.p flags)).card).real
      {clocks | Burst a t u clocks} ∂uniformClocks n) ≤ burstProbability a t u := by
  exact exceptional_monotone_expectation a.p hp hp1 f _ (burst_probability_monotone_count a t u)
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.AveragedPrice -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem capExposure_nonneg {n : ℕ} (a : Parameters) (f : Objective n)
    (M : ℝ) (S : Finset (Fin n)) : 0 ≤ capExposure a f M S := by
  apply integral_nonneg
  intro times
  apply integral_nonneg
  intro u
  apply mul_nonneg (scoreWeight_nonneg _ _)
  split <;> norm_num

/-- Average actual cap loss over the independent sample flags. -/
noncomputable def meanCapExposure (n : ℕ) (a : Parameters) (f : Objective n) : ℝ :=
  ∫ flags, capExposure a f (setGainMaximum f (sampleSet a.p flags))
    (univ \ sampleSet a.p flags) ∂uniformClocks n

/-- Averaging the executed fixed-sample theorem gives the actual price branch
bound. The benchmark is any deterministic choice from the remaining elements,
with cardinality at most b. Its expected value and the mean cap loss remain
explicit; neither is replaced by an unproved coefficient. -/
theorem averaged_price_bound {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (B : Finset (Fin n) → Finset (Fin n))
    (hBsub : ∀ sample, B sample ⊆ univ \ sample)
    (hBcard : ∀ sample, (B sample).card ≤ a.b) :
    f ∅ + (1-Real.exp (-a.T)) *
      (∫ flags, f (B (sampleSet a.p flags))-f ∅ ∂uniformClocks n) -
      meanCapExposure n a f * (optimum a.k f-f ∅) -
      potential a 0 0 * meanSampleMaximum n a f ≤ branchExpectation n a f true := by
  letI := clocks_probability n
  have hk : 0 < a.k := by have := ha.1; omega
  have hp0 := ha.2.1
  have hp1 := ha.2.2.1
  have hT0 := ha.2.2.2.1.le
  have hT1 := ha.2.2.2.2.1
  let W := fun flags : Fin n → ℝ => f (B (sampleSet a.p flags))-f ∅
  let C := fun flags : Fin n → ℝ => capExposure a f
    (setGainMaximum f (sampleSet a.p flags)) (univ \ sampleSet a.p flags)
  let M := fun flags : Fin n → ℝ => setGainMaximum f (sampleSet a.p flags)
  let V := fun flags : Fin n → ℝ => ∫ times, sampledCoreValue a f flags times ∂uniformClocks n
  have hW : Integrable W (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p) (fun sample => f (B sample)-f ∅)
  have hC : Integrable C (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p)
      (fun sample => capExposure a f (setGainMaximum f sample) (univ \ sample))
  have hM : Integrable M (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p) (setGainMaximum f)
  have hV : Integrable V (uniformClocks n) :=
    (sampledCoreValue_integrable a hk hp0 hp1 f).integral_prod_left
  have hpoint (flags : Fin n → ℝ) :
      f ∅ + (1-Real.exp (-a.T))*W flags - C flags*(optimum a.k f-f ∅) -
        potential a 0 0 * M flags ≤ V flags := by
    let sample := sampleSet a.p flags
    have h := fixed_sample_cap_bound a hT0 hT1 f hf hm (setGainMaximum f sample)
      (setGainMaximum_nonneg f sample) (univ \ sample) (B sample) (hBsub sample) (hBcard sample)
    have hopt : f (B sample) ≤ optimum a.k f :=
      le_optimum a.k f (B sample) ((hBcard sample).trans (Nat.sub_le _ _))
    have hcap := capExposure_nonneg a f (setGainMaximum f sample) (univ \ sample)
    have hmul := mul_nonneg hcap (sub_nonneg.mpr hopt)
    change f ∅ + (1-Real.exp (-a.T))*W flags - C flags*(optimum a.k f-f ∅) -
      potential a 0 0*M flags ≤ V flags
    dsimp [W, C, M, V, sampledCoreValue, sample] at *
    nlinarith
  have h0 : Integrable (fun _ : Fin n → ℝ => f ∅) (uniformClocks n) := integrable_const _
  have h1 : Integrable (fun flags => f ∅+(1-Real.exp (-a.T))*W flags) (uniformClocks n) :=
    h0.add (hW.const_mul _)
  have h2 : Integrable (fun flags => f ∅+(1-Real.exp (-a.T))*W flags - C flags*(optimum a.k f-f ∅))
      (uniformClocks n) := h1.sub (hC.mul_const _)
  have h3 : Integrable (fun flags => f ∅+(1-Real.exp (-a.T))*W flags - C flags*(optimum a.k f-f ∅) -
      potential a 0 0*M flags) (uniformClocks n) := h2.sub (hM.const_mul _)
  have hint := integral_mono h3 hV hpoint
  rw [integral_sub h2 (hM.const_mul _), integral_sub h1 (hC.mul_const _),
    integral_add h0 (hW.const_mul _)] at hint
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const] at hint
  rw [price_expectation_sample_decomposition a hk hp0 hp1 f,
    meanSampleMaximum_flags a hp0 hp1 f]
  exact hint

/-- Remaining thinning obligation from the thinned-benchmark paragraph of
`mon:thm:insured`. This is a proposition,
not a proof or an axiom: the expected capped benchmark must attain pi. -/
def ThinnedBenchmark : Prop :=
  ∀ a : Parameters, a.Valid → ∀ n : ℕ, a.k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
    ∃ B : Finset (Fin n) → Finset (Fin n),
      (∀ sample, B sample ⊆ univ \ sample) ∧
      (∀ sample, (B sample).card ≤ a.b) ∧
      pi a.k a.s a.p * (optimum a.k f-f ∅) ≤
        ∫ flags, f (B (sampleSet a.p flags))-f ∅ ∂uniformClocks n

/-- Remaining stochastic cap-to-geometric-burst comparison in
`mon:thm:insured`. The deterministic release and last-normal lemmas do not by
themselves prove this expectation inequality. -/
def BurstCapDomination : Prop :=
  ∀ a : Parameters, a.Valid → ∀ n : ℕ, a.k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
    ∀ u : ℕ → ℝ, (∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) →
      meanCapExposure n a f ≤ burstLoss a u

/-- Conditional reduction only: both the thinning and stochastic burst
comparison are still premises, not completed parts of the headline. -/
theorem priceAffineBound_of_thinning_and_cap (hthin : ThinnedBenchmark)
    (hcap : BurstCapDomination) : PriceAffineBound := by
  intro a ha n hkn f hn hf hm u hu
  obtain ⟨B, hBs, hBc, hBval⟩ := hthin a ha n hkn f hn hf hm
  have h := averaged_price_bound a ha f hf hm B hBs hBc
  have hcoef : 0 ≤ 1-Real.exp (-a.T) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.2.2.2.1.le)
  have hopt : 0 ≤ optimum a.k f-f ∅ := sub_nonneg.mpr (le_optimum a.k f ∅ (by simp))
  have hmul1 := mul_le_mul_of_nonneg_left hBval hcoef
  have hmul2 := mul_le_mul_of_nonneg_right (hcap a ha n hkn f hn hf hm u hu) hopt
  nlinarith

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.BurstLaw -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

/-- Restricting the independent clocks to the sample-determined exceptional
set, and enumerating it, leaves exactly the appropriate uniform product law. -/
theorem exceptionalClocks_preserving {n : ℕ} (f : Objective n) (sample : Finset (Fin n)) :
    MeasurePreserving (exceptionalClocks f sample) (uniformClocks n)
      (uniformClocks (exceptionalSet f sample).card) := by
  let E := exceptionalSet f sample
  letI : Fintype {i : Fin n // i ∈ E} := Subtype.fintype (fun i => i ∈ E)
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => unitLaw) (fun i => i ∈ E)
  have hrestrict := (measurePreserving_fst
    (μ := Measure.pi (fun _ : {i // i ∈ E} => unitLaw))
    (ν := Measure.pi (fun _ : {i // i ∉ E} => unitLaw))).comp hsplit
  have henum := measurePreserving_piCongrLeft
    (fun _ : Fin E.card => unitLaw) (exceptionalEnumeration f sample).symm
  have h := henum.comp hrestrict
  convert h using 1
  · funext times i
    simp [exceptionalClocks, MeasurableEquiv.piCongrLeft,
      MeasurableEquiv.piEquivPiSubtypeProd, Function.comp_def, Equiv.piCongrLeft_apply]
  all_goals rfl

theorem uniform_clocks_positive (n : ℕ) :
    ∀ᵐ times ∂uniformClocks n, ∀ i, 0 < times i := by
  apply Filter.eventually_all.mpr
  intro i
  have hne := (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
    (unitLaw.ae_ne 0)
  filter_upwards [uniform_timestamps_interior n, hne] with times ht hi
  exact lt_of_le_of_ne (ht i).1 hi.symm

noncomputable def capIndicator {n : ℕ} (a : Parameters) (f : Objective n)
    (sample : Finset (Fin n)) (times : Fin n → ℝ) (t : ℝ) : ℝ :=
  if a.k ≤ (postBefore a f (setGainMaximum f sample) times (univ \ sample) t).card then 1 else 0

theorem capIndicator_integrable {n : ℕ} (a : Parameters) (f : Objective n)
    (sample : Finset (Fin n)) (t : ℝ) :
    Integrable (fun times => capIndicator a f sample times t) (uniformClocks n) :=
  finite_value_integrable _ _
    (measurable_postBefore a f _ id (fun i => measurable_pi_apply i) _ (fun _ => t) measurable_const)
    (fun A => if a.k ≤ A.card then 1 else 0)

/-- Conditional cap probability is bounded by the burst probability with the
actual number of exceptional elements. The execution and clock-law premises
have both been discharged. -/
theorem cap_probability_le_burst {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (sample : Finset (Fin n)) (t : ℝ) (u : ℕ → ℝ)
    (hu : ∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) :
    (∫ times, capIndicator a f sample times t ∂uniformClocks n) ≤
      (uniformClocks (exceptionalSet f sample).card).real {clocks | Burst a t u clocks} := by
  have hp := exceptionalClocks_preserving f sample
  have hB := burst_indicator_integrable a t u (exceptionalSet f sample).card
  rw [← burst_indicator_integral a t u (exceptionalSet f sample).card,
    ← preserving_integral hp _ hB.aestronglyMeasurable]
  apply integral_mono_ae (capIndicator_integrable a f sample t) (hp.integrable_comp_of_integrable hB)
  filter_upwards [uniform_clocks_positive n, uniform_timestamps_distinct n] with times ht hi
  by_cases hc : a.k ≤ (postBefore a f (setGainMaximum f sample) times (univ \ sample) t).card
  · have hb := postBefore_cap_exceptional_burst a ha f hf hm sample times hi ht t hc u hu
    simp [capIndicator, hc, hb]
  · simp only [capIndicator, hc, ↓reduceIte, Function.comp_apply]
    split <;> norm_num

/-- Averaging over the sample yields the paper's pointwise cap-probability
bound by its geometric mixture. Integrating in time remains separate. -/
theorem averaged_cap_probability_le {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (t : ℝ) (u : ℕ → ℝ)
    (hu : ∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) :
    (∫ flags, ∫ times, capIndicator a f (sampleSet a.p flags) times t
      ∂uniformClocks n ∂uniformClocks n) ≤ burstProbability a t u := by
  have hleft : Integrable (fun flags => ∫ times, capIndicator a f (sampleSet a.p flags) times t
      ∂uniformClocks n) (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p)
      (fun sample => ∫ times, capIndicator a f sample times t ∂uniformClocks n)
  have hright : Integrable (fun flags =>
      (uniformClocks (exceptionalSet f (sampleSet a.p flags)).card).real {clocks | Burst a t u clocks})
      (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p)
      (fun sample => (uniformClocks (exceptionalSet f sample).card).real {clocks | Burst a t u clocks})
  exact (integral_mono hleft hright (fun flags =>
    cap_probability_le_burst a ha f hf hm (sampleSet a.p flags) t u hu)).trans
    (exceptional_burst_average_le a ha.2.1 ha.2.2.1 f t u)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.IntegratedCap -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem capExposure_swap {n : ℕ} (a : Parameters) (f : Objective n) (sample : Finset (Fin n)) :
    capExposure a f (setGainMaximum f sample) (univ \ sample) =
      ∫ u, scoreWeight a.T u * (∫ times, capIndicator a f sample times u ∂uniformClocks n) ∂unitLaw := by
  have h := weighted_state_integrable a f (setGainMaximum f sample) (univ \ sample)
    (fun A => if a.k ≤ A.card then (1 : ℝ) else 0)
  unfold capExposure
  rw [integral_integral_swap h]
  simp only [integral_const_mul, capIndicator]

/-- Joint boundedness and measurability justify both sample/time Fubini swaps. -/
theorem cap_average_weight_integrable {n : ℕ} (a : Parameters) (f : Objective n) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => scoreWeight a.T z.2 *
      (∫ times, capIndicator a f (sampleSet a.p z.1) times z.2 ∂uniformClocks n))
      ((uniformClocks n).prod unitLaw) := by
  let F := fun z : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
    scoreWeight a.T z.1.2 * capIndicator a f (sampleSet a.p z.1.1) z.2 z.1.2
  have hfixed (sample : Finset (Fin n)) : Measurable
      (fun z : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
        scoreWeight a.T z.1.2 * capIndicator a f sample z.2 z.1.2) := by
    have hstate := measurable_postBefore a f (setGainMaximum f sample) Prod.snd
      (fun i => (measurable_pi_apply i).comp measurable_snd) (univ \ sample)
      (fun z : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) => z.1.2) (measurable_snd.comp measurable_fst)
    have hind : Measurable (fun A : Finset (Fin n) => if a.k ≤ A.card then (1 : ℝ) else 0) :=
      measurable_of_countable _
    exact ((measurable_scoreWeight a.T).comp (measurable_snd.comp measurable_fst)).mul (hind.comp hstate)
  have hF : Measurable F := measurable_finite_select _ hfixed
    (fun z => sampleSet a.p z.1.1)
    ((sampleSet_measurable n a.p).comp (measurable_fst.comp measurable_fst))
  have hi : Integrable F (((uniformClocks n).prod unitLaw).prod (uniformClocks n)) := by
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    filter_upwards [] with z
    dsimp [F, capIndicator]
    split
    · simpa only [mul_one, Real.norm_eq_abs, abs_of_nonneg (scoreWeight_nonneg _ _)] using
        scoreWeight_le_one a.T z.1.2
    · simp
  have h := hi.integral_prod_left
  simpa only [F, integral_const_mul] using h

theorem meanCapExposure_swap {n : ℕ} (a : Parameters) (f : Objective n) :
    meanCapExposure n a f =
      ∫ u, scoreWeight a.T u * (∫ flags, ∫ times,
        capIndicator a f (sampleSet a.p flags) times u ∂uniformClocks n ∂uniformClocks n) ∂unitLaw := by
  unfold meanCapExposure
  simp_rw [capExposure_swap]
  rw [integral_integral_swap (cap_average_weight_integrable a f)]
  simp only [integral_const_mul]

/-- The actual mean cap exposure is bounded by the geometric burst loss of
`mon:thm:insured`, including all larger release-window bounds. -/
theorem meanCapExposure_le_burstLoss {n : ℕ} (a : Parameters) (ha : a.Valid)
    (f : Objective n) (hf : Submodular f) (hm : MonotoneObjective f)
    (u : ℕ → ℝ) (hu : ∀ d ∈ Icc 1 a.c, min a.T (release a.b d) ≤ u d) :
    meanCapExposure n a f ≤ burstLoss a u := by
  have hp := ha.2.1
  have hp1 := ha.2.2.1
  have hleft := (cap_average_weight_integrable a f).integral_prod_right
  have hright : Integrable (fun t => scoreWeight a.T t*burstProbability a t u) unitLaw := by
    have hm := (measurable_scoreWeight a.T).mul ((burstProbability_monotone a hp hp1 u).measurable)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with t
    change ‖scoreWeight a.T t*burstProbability a t u‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (scoreWeight_nonneg _ _)
      (burstProbability_nonneg a hp.le hp1.le t u))]
    exact (mul_le_mul_of_nonneg_left (burstProbability_le_one a hp hp1 t u)
      (scoreWeight_nonneg _ _)).trans (by simpa using scoreWeight_le_one a.T t)
  rw [meanCapExposure_swap]
  have hli : Integrable (fun t => scoreWeight a.T t * (∫ flags, ∫ times,
      capIndicator a f (sampleSet a.p flags) times t ∂uniformClocks n ∂uniformClocks n)) unitLaw := by
    simpa only [integral_const_mul] using hleft
  have h := integral_mono hli hright (fun t => mul_le_mul_of_nonneg_left
    (averaged_cap_probability_le a ha f hf hm t u hu) (scoreWeight_nonneg _ _))
  exact h.trans_eq (scoreWeight_integral a.T ha.2.2.2.1.le ha.2.2.2.2.1 _)

/-- Discharges the cap component, without any stochastic hypotheses. -/
theorem burstCapDomination : BurstCapDomination := by
  intro a ha n hkn f hn hf hm u hu
  exact meanCapExposure_le_burstLoss a ha f hf hm u hu

/-- With the cap comparison proved, the affine price bound has only the
thinned-benchmark coefficient left as a premise. -/
theorem priceAffineBound_of_thinning (hthin : ThinnedBenchmark) : PriceAffineBound :=
  priceAffineBound_of_thinning_and_cap hthin burstCapDomination

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Mixture -/
section
namespace SubmodularSecretary.InsuredPrice
open MeasureTheory

/-- Actual product-law expectation decomposes into its two branches. The
integrability premise is explicit and is not discharged by this lemma. -/
theorem coinExpectation_mixture (n : ℕ) (a : Parameters) (f : Objective n)
    (hp : a.p < 1) (hC : 0 ≤ a.Cbar)
    (hi : Integrable (fun z => f (coinOutput n a f z.2 z.1))
      ((uniformClocks n).prod (coinLaw a))) :
    coinExpectation n a f = a.alpha * branchExpectation n a f true +
      (1-a.alpha) * branchExpectation n a f false := by
  letI := clocks_probability n
  letI := coinLaw_probability a hp hC
  have ha := alpha_bounds a hp hC
  rw [coinExpectation, integral_prod_symm _ hi]
  change (∫ coin, branchExpectation n a f coin ∂coinLaw a) = _
  have hb (coin : Bool) : Integrable (branchExpectation n a f) (Measure.dirac coin) :=
    integrable_dirac (by finiteness)
  rw [coinLaw, integral_add_measure
    ((hb true).smul_measure ENNReal.ofReal_ne_top)
    ((hb false).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal ha.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- The insurance cancellation, including the f0 term, is purely algebraic.
The price and record inequalities are assumptions, not asserted results. -/
theorem insurance_cancellation (a : Parameters) (hp : a.p < 1)
    (C M f0 W A F R : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ a.Cbar) (hM : 0 ≤ M)
    (hprice : f0 + A * W - C * M ≤ F)
    (hrecord : f0 + (1-a.p) * M ≤ R) :
    f0 + a.alpha * A * W ≤ a.alpha * F + (1-a.alpha) * R := by
  have ha := alpha_bounds a hp (hC0.trans hC)
  have hd : 1-a.p+a.Cbar ≠ 0 := ne_of_gt (by linarith : 0 < 1-a.p+a.Cbar)
  have hid : (1-a.alpha)*(1-a.p)-a.alpha*C = a.alpha*(a.Cbar-C) := by
    unfold Parameters.alpha
    field_simp
    <;> ring
  have hidM := congrArg (fun x : ℝ => x * M) hid
  have hnonneg : 0 ≤ a.alpha*(a.Cbar-C)*M :=
    mul_nonneg (mul_nonneg ha.1.le (sub_nonneg.mpr hC)) hM
  have hP := mul_le_mul_of_nonneg_left hprice ha.1.le
  have hR := mul_le_mul_of_nonneg_left hrecord (sub_nonneg.mpr ha.2)
  nlinarith

/-- Conditional assembly of `mon:thm:insured` for the one-coin variant.
Outstanding premises: joint integrability, the affine price bound, and record
insurance. This theorem is deliberately not called the insured guarantee. -/
theorem insured_from_branch_bounds (n : ℕ) (a : Parameters) (f : Objective n)
    (hp : a.p < 1) (hC : potential a 0 0 ≤ a.Cbar) (u : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M)
    (hi : Integrable (fun z => f (coinOutput n a f z.2 z.1))
      ((uniformClocks n).prod (coinLaw a)))
    (hprice : f ∅ + (pi a.k a.s a.p * (1-Real.exp (-a.T)) - burstLoss a u) *
      (optimum a.k f - f ∅) - potential a 0 0 * M ≤ branchExpectation n a f true)
    (hrecord : f ∅ + (1-a.p)*M ≤ branchExpectation n a f false) :
    f ∅ + coefficient a u * (optimum a.k f - f ∅) ≤ coinExpectation n a f := by
  rw [coinExpectation_mixture n a f hp ((potential_nonneg a 0 0).trans hC) hi]
  exact insurance_cancellation a hp _ M (f ∅) (optimum a.k f - f ∅) _ _ _
    (potential_nonneg a 0 0) hC hM hprice hrecord

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Assembly -/
section
namespace SubmodularSecretary.InsuredPrice

/-- Conditional headline assembly. The two named mathematical components are
explicit premises. Neither is an axiom or an established result of this file. -/
theorem coinInsuredGuarantee_of_components
    (hprice : PriceAffineBound) (hrecord : RecordInsurance) : CoinInsuredGuarantee := by
  intro a ha hC n hn
  have hp : a.p < 1 := ha.2.2.1
  have hi := coin_admissible n a hp ((potential_nonneg a 0 0).trans hC)
  refine ⟨hi, ?_⟩
  intro f hnon hsub hmon u hu
  exact insured_from_branch_bounds n a f hp hC u (meanSampleMaximum n a f)
    (meanSampleMaximum_nonneg n a f) (hi f)
    (hprice a ha n hn f hnon hsub hmon u hu) (hrecord a ha n hn f hnon hsub hmon)

theorem queryGuarantee : QueryGuarantee := insured_queries

theorem oneCoinQueryGuarantee : OneCoinQueryGuarantee := coin_queries

theorem feasibility : Feasibility := insured_cap

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.Thinning -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem exists_optimum_exact_card {n : ℕ} (k : ℕ) (hkn : k ≤ n)
    (f : Objective n) (hm : MonotoneObjective f) :
    ∃ O : Finset (Fin n), O.card = k ∧ f O = optimum k f := by
  let choices := (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)
  have hchoices : choices.Nonempty := ⟨∅, by simp [choices]⟩
  obtain ⟨A,hA,hval⟩ := choices.exists_mem_eq_sup' hchoices f
  have hAk : A.card ≤ k := (mem_filter.mp hA).2
  obtain ⟨O,hAO,hOU,hOk⟩ := exists_subsuperset_card_eq (subset_univ A) hAk (by simpa using hkn)
  refine ⟨O,hOk,le_antisymm (le_optimum k f O hOk.le) ?_⟩
  change choices.sup' hchoices f ≤ f O
  rw [hval]
  exact hm A O hAO

/-- Completes the thinned-benchmark step of `mon:thm:insured` with a
deterministic best capped subset, which dominates randomized thinning. This
benchmark is used only in the proof and is not computed by the policy. -/
theorem thinnedBenchmark : ThinnedBenchmark := by
  intro a ha n hkn f hn hf hm
  have hk : 0 < a.k := by have := ha.1; omega
  have hs : a.s ≤ a.k := ha.2.2.2.2.2.2.2.le
  let g := gainObjective f
  have hgsub : Submodular g := gainObjective_submodular f hf
  have hgnon : Nonnegative g := gainObjective_nonneg f hm
  obtain ⟨O,hOk,hOval⟩ := exists_optimum_exact_card a.k hkn f hm
  let B := fun sample : Finset (Fin n) => bestSubset g a.b (univ \ sample)
  refine ⟨B,fun sample => (bestSubset_spec g a.b _).1,
    fun sample => (bestSubset_spec g a.b _).2.1, ?_⟩
  have h := expected_bestSubset_pi g hgsub hgnon O (by rw [hOk]; exact hk)
    a.s (by rw [hOk]; exact hs) a.p ha.2.1.le ha.2.2.1.le
  have hl : Integrable (fun flags => g (bestSubset g a.b (O \ sampleSet a.p flags))) (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p)
      (fun sample => g (bestSubset g a.b (O \ sample)))
  have hr : Integrable (fun flags => g (B (sampleSet a.p flags))) (uniformClocks n) :=
    finite_value_integrable _ _ (sampleSet_measurable n a.p) (fun sample => g (B sample))
  have hcomp : (∫ flags, g (bestSubset g a.b (O \ sampleSet a.p flags)) ∂uniformClocks n) ≤
      ∫ flags, g (B (sampleSet a.p flags)) ∂uniformClocks n := by
    apply integral_mono hl hr
    intro flags
    apply (bestSubset_spec g a.b (univ \ sampleSet a.p flags)).2.2
    · apply (bestSubset_spec g a.b _).1.trans
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
    · exact (bestSubset_spec g a.b _).2.1
  rw [hOk] at h
  change pi a.k a.s a.p * (f O-f ∅) ≤ _ at h
  rw [hOval] at h
  exact h.trans hcomp

/-- The affine price-branch guarantee `mon:eq:affine` for the actual restricted
query implementation, with all thinning, cap, and sample-averaging steps proved. -/
theorem priceAffineBound : PriceAffineBound := priceAffineBound_of_thinning thinnedBenchmark

/-- Conditional headline: only Record insurance remains a premise for the
literal one-coin variant. This is not the unconditional theorem. -/
theorem coinInsuredGuarantee_of_record (hrecord : RecordInsurance) : CoinInsuredGuarantee :=
  coinInsuredGuarantee_of_components priceAffineBound hrecord

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RecordInsurance -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

theorem record_rank_comparison {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (f : Objective n) (hm : MonotoneObjective f) :
    (1-p)*(∑ i : Fin n, p*(1-p)^i.val*(f {priorityEnumeration f i}-f ∅)) ≤
      ∑ i : Fin n, (f {priorityEnumeration f i}-f ∅)*
        (∫ t in p..1, p/t*(1-t)^i.val) := by
  let v := fun i : ℕ => if h : i < n then f {priorityEnumeration f ⟨i,h⟩}-f ∅ else 0
  have hv (i : ℕ) (hi : i < n) : 0 ≤ v i := by
    simp only [v,dif_pos hi]
    exact sub_nonneg.mpr (hm _ _ (empty_subset _))
  have hmono (i : ℕ) (hi : i+1 < n) : v (i+1) ≤ v i := by
    have hi' : i < n := by omega
    simp only [v,dif_pos hi,dif_pos hi']
    exact sub_le_sub_right (priority_values_antitone f (show (⟨i,hi'⟩ : Fin n) ≤ ⟨i+1,hi⟩ from by
      exact Nat.le_succ i)) _
  have h := record_weighted_comparison p hp hp1 n v hv hmono
  have hFin : (1-p)*(∑ i : Fin n, p*(1-p)^i.val*v i.val) ≤
      ∑ i : Fin n, v i.val*(∫ t in p..1, p/t*(1-t)^i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p*(1-p)^i*v i) n,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => v i*(∫ t in p..1, p/t*(1-t)^i)) n]
    exact h
  simpa only [v,Fin.is_lt,↓reduceDIte] using hFin

/-- `mon:thm:insured`, Record insurance, for the actual one-coin implementation.
All event extraction, independent-clock integration, rank comparison, and sample
maximum identities are discharged. -/
theorem recordInsurance : RecordInsurance := by
  intro a ha n hkn f hn hs hm
  have hk : 0 < a.k := by have := ha.1; omega
  have h₁ := record_rank_comparison a.p ha.2.1 ha.2.2.1 f hm
  have h₂ := record_expected_density a hk ha.2.1 ha.2.2.1 f hm
  rw [meanSampleMaximum_rank_sum a ha.2.1 ha.2.2.1 f hm]
  linarith

/-- `mon:thm:insured` for the literal one-coin variant, with fixed public label
ties. This is unconditional: both actual branch guarantees are proved. -/
theorem coinInsuredGuarantee : CoinInsuredGuarantee :=
  coinInsuredGuarantee_of_record recordInsurance

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.PaperGuarantee -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset MeasureTheory
open scoped Classical

noncomputable def markedBranchExpectation (n : ℕ) (a : Parameters) (f : Objective n) (coin : Bool) : ℝ :=
  ∫ marks, ∫ times, f (output n a f (coin,marks) times) ∂uniformClocks n ∂uniformClocks n

theorem markedBranch_integrable {n : ℕ} (a : Parameters) (hk : 0 < a.k) (f : Objective n) (coin : Bool) :
    Integrable (fun marks => ∫ times, f (output n a f (coin,marks) times) ∂uniformClocks n)
      (uniformClocks n) := by
  have hmeas : Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => output n a f (coin,z.2) z.1) :=
    (measurable_paperOutput a hk f).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact (finite_value_integrable _ _ hmeas f).integral_prod_right

theorem markedPrice_expectation {n : ℕ} (a : Parameters) (hk : 0 < a.k) (f : Objective n) :
    markedBranchExpectation n a f true = branchExpectation n a f true := by
  unfold markedBranchExpectation
  simp_rw [markedPrice_eq_coin a hk]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  rfl

theorem markedRecord_expectation {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp : 0 < a.p) (hp1 : a.p < 1) (f : Objective n) (hm : MonotoneObjective f) :
    f ∅+(1-a.p)*meanSampleMaximum n a f ≤ markedBranchExpectation n a f false := by
  have h := integral_mono (integrable_const (f ∅+(1-a.p)*meanSampleMaximum n a f))
    (markedBranch_integrable a hk f false) (markedRecord_insurance a hk hp hp1 f hm)
  simpa only [markedBranchExpectation,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

/-- Exact branch decomposition for the paper's full independent seed law. -/
theorem paperExpectation_mixture {n : ℕ} (a : Parameters) (hk : 0 < a.k)
    (hp : a.p < 1) (hC : 0 ≤ a.Cbar) (f : Objective n) :
    expectation n a f = a.alpha*markedBranchExpectation n a f true +
      (1-a.alpha)*markedBranchExpectation n a f false := by
  letI := clocks_probability n
  letI := coinLaw_probability a hp hC
  letI := seedLaw_probability n a hp hC
  have hi := paper_admissible n a hk hp hC f
  have hSeed := hi.integral_prod_right
  change Integrable (fun seed : Seed n => ∫ times, f (output n a f seed times) ∂uniformClocks n)
    ((coinLaw a).prod (uniformClocks n)) at hSeed
  rw [expectation,integral_prod_symm _ hi]
  change (∫ seed, (∫ times, f (output n a f seed times) ∂uniformClocks n)
    ∂(coinLaw a).prod (uniformClocks n)) = _
  rw [integral_prod _ hSeed]
  change (∫ coin, markedBranchExpectation n a f coin ∂coinLaw a) = _
  have hb (coin : Bool) : Integrable (markedBranchExpectation n a f) (Measure.dirac coin) :=
    integrable_dirac (by finiteness)
  have ha := alpha_bounds a hp hC
  rw [coinLaw,integral_add_measure
    ((hb true).smul_measure ENNReal.ofReal_ne_top)
    ((hb false).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,ENNReal.toReal_ofReal ha.1.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

/-- `mon:thm:insured` for the paper's actual independently marked policy,
including joint integrability and enlarged release windows. -/
theorem insuredGuarantee : InsuredGuarantee := by
  intro a ha hC n hn
  have hk : 0 < a.k := by have := ha.1; omega
  have hp := ha.2.2.1
  have hC0 := (potential_nonneg a 0 0).trans hC
  refine ⟨paper_admissible n a hk hp hC0,?_⟩
  intro f hnon hsub hmon u hu
  rw [paperExpectation_mixture a hk hp hC0 f,markedPrice_expectation a hk f]
  exact insurance_cancellation a hp _ (meanSampleMaximum n a f) (f ∅)
    (optimum a.k f-f ∅) _ _ _ (potential_nonneg a 0 0) hC
    (meanSampleMaximum_nonneg n a f)
    (priceAffineBound a ha n hn f hnon hsub hmon u hu)
    (markedRecord_expectation a hk ha.2.1 hp f hmon)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowReduction -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- The analytic obligations still to be discharged by the row certificates.
In particular, `cost` is a uniform-in-budget obligation, not a finite check. -/
structure RowAnalyticBounds (r : Row) (C : ℚ) (U : ℕ → ℝ) : Prop where
  cost : ∀ k : ℕ, r.K ≤ k → potential (r.parameters k C) 0 0 ≤ (C : ℝ)
  release : ∀ d ∈ Icc 1 (r.parameters r.K C).c,
    canonicalRelease (r.parameters r.K C) d ≤ U d
  score : (r.g : ℝ) < coefficient (r.parameters r.K C) U

theorem rowAnalytic_cost_nonneg (r : Row) (C : ℚ) (U : ℕ → ℝ) (h : RowAnalyticBounds r C U) :
    0 ≤ C := by
  have hh := (potential_nonneg (r.parameters r.K C) 0 0).trans (h.cost r.K le_rfl)
  exact_mod_cast hh

/-- Scalar conversion of the affine value guarantee to the advertised ratio,
including objectives whose optimum equals their empty-set value. -/
theorem affine_strict_ratio (g c f0 W E : ℝ) (hg : g < 1) (hc : g < c)
    (hf0 : 0 ≤ f0) (hW : f0 ≤ W) (hE : f0+c*(W-f0) ≤ E) :
    g*W ≤ E ∧ (0 < W → g < E/W) := by
  have hweak : g*W ≤ f0+c*(W-f0) := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hg.le) hf0
    have h₂ := mul_nonneg (sub_nonneg.mpr hc.le) (sub_nonneg.mpr hW)
    nlinarith
  refine ⟨hweak.trans hE,?_⟩
  intro hW0
  apply (lt_div_iff₀ hW0).mpr
  have hs : g*W < f0+c*(W-f0) := by
    rcases eq_or_lt_of_le hW with he | hl
    · rw [← he] at hW0 ⊢
      nlinarith
    · have hpos := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hl)
      have hnon := mul_nonneg (sub_nonneg.mpr hg.le) hf0
      nlinarith
  exact hs.trans_le hE

/-- Conditional row soundness for the paper's policy. The unresolved real
analytic certificate obligations are listed explicitly in `RowAnalyticBounds`. -/
theorem paper_row_of_analytic_bounds (r : Row) (hr : r ∈ rows) (C : ℚ) (U : ℕ → ℝ)
    (h : RowAnalyticBounds r C U) (k : ℕ) (hk : r.K ≤ k) (n : ℕ) (hn : k ≤ n) :
    Admissible n (r.parameters k C) ∧
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
      (r.g : ℝ)*optimum k f ≤ expectation n (r.parameters k C) f ∧
      (0 < optimum k f → (r.g : ℝ) < expectation n (r.parameters k C) f/optimum k f) := by
  have ha := row_parameters_valid r hr k hk C
  have hh := insuredGuarantee (r.parameters k C) ha (h.cost k hk) n hn
  refine ⟨hh.1,?_⟩
  intro f hnon hsub hmon
  have hE := hh.2 f hnon hsub hmon (canonicalRelease (r.parameters k C)) (fun _ _ => le_rfl)
  have hc := h.score.trans_le (coefficient_mono_budget r hr C (rowAnalytic_cost_nonneg r C U h) k hk U h.release)
  exact affine_strict_ratio _ _ _ _ _ (by exact_mod_cast (rows_parameters r hr).2.2.2.2.2.2.2.2)
    hc (hnon ∅) (le_optimum k f ∅ (by simp)) hE

/-- The same analytic row certificate suffices for the literal one-coin policy. -/
theorem coin_row_of_analytic_bounds (r : Row) (hr : r ∈ rows) (C : ℚ) (U : ℕ → ℝ)
    (h : RowAnalyticBounds r C U) (k : ℕ) (hk : r.K ≤ k) (n : ℕ) (hn : k ≤ n) :
    CoinAdmissible n (r.parameters k C) ∧
    ∀ f : Objective n, Nonnegative f → Submodular f → MonotoneObjective f →
      (r.g : ℝ)*optimum k f ≤ coinExpectation n (r.parameters k C) f := by
  have ha := row_parameters_valid r hr k hk C
  have hh := coinInsuredGuarantee (r.parameters k C) ha (h.cost k hk) n hn
  refine ⟨hh.1,?_⟩
  intro f hnon hsub hmon
  have hE := hh.2 f hnon hsub hmon (canonicalRelease (r.parameters k C)) (fun _ _ => le_rfl)
  have hc := h.score.trans_le (coefficient_mono_budget r hr C (rowAnalytic_cost_nonneg r C U h) k hk U h.release)
  exact (affine_strict_ratio _ _ _ _ _ (by exact_mod_cast (rows_parameters r hr).2.2.2.2.2.2.2.2)
    hc (hnon ∅) (le_optimum k f ∅ (by simp)) hE).1

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RationalScore -/
section
namespace SubmodularSecretary.InsuredPrice
open Finset

/-- Exact rational version of pi; no binomial approximation is required. -/
def rationalPi (k s : ℕ) (p : ℚ) : ℚ :=
  1-p-(∑ j ∈ range s, ((s-j : ℕ) : ℚ)*(Nat.choose k j : ℚ)*p^j*(1-p)^(k-j))/k

theorem rationalPi_cast (k s : ℕ) (p : ℚ) :
    (rationalPi k s p : ℝ) = pi k s (p : ℝ) := by
  simp [rationalPi,pi]

/-- Rational lower score from any explicit upper burst-loss bound. The positive
part coefficient uses an upper bound on exp(-T), proved independently. -/
def rationalScore (r : Row) (E L : ℚ) : ℚ :=
  (1-r.p)/(1-r.p+rowInsurance r)*(rationalPi r.K r.s r.p*(1-E)-L)

theorem rationalScore_le_coefficient (r : Row) (hr : r ∈ rows) (U : ℕ → ℝ)
    (E L : ℚ) (hE : Real.exp (-(r.T : ℝ)) ≤ (E : ℝ))
    (hL : burstLoss (r.parameters r.K (rowInsurance r)) U ≤ (L : ℝ))
    (hpi : 0 ≤ rationalPi r.K r.s r.p) :
    (rationalScore r E L : ℝ) ≤ coefficient (r.parameters r.K (rowInsurance r)) U := by
  have hp : (r.p : ℝ) < 1 := by exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1
  have hC : (0 : ℝ) ≤ (rowInsurance r : ℝ) := by exact_mod_cast rowInsurance_nonneg r hr
  have ha : 0 ≤ (1-(r.p : ℝ))/(1-(r.p : ℝ)+(rowInsurance r : ℝ)) := by positivity
  have hpi' : 0 ≤ pi r.K r.s (r.p : ℝ) := by rw [← rationalPi_cast]; exact_mod_cast hpi
  have hinner : pi r.K r.s (r.p : ℝ)*(1-(E : ℝ))-(L : ℝ) ≤
      pi r.K r.s (r.p : ℝ)*(1-Real.exp (-(r.T : ℝ)))-
        burstLoss (r.parameters r.K (rowInsurance r)) U := by
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_left hE 1) hpi'
    linarith
  have hh := mul_le_mul_of_nonneg_left hinner ha
  simpa only [rationalScore,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
    rationalPi_cast,coefficient,Parameters.alpha,Row.parameters] using hh

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowScoreCheck -/
section
namespace SubmodularSecretary.InsuredPrice

def rowExpNegativeUnits (r : Row) : ℕ :=
  divUp certificateScale certificateScale (expLowerFast certificateScale (rowTimeUnits r) 203)

def rowExpNegativeBound (r : Row) : ℚ := (rowExpNegativeUnits r : ℚ)/certificateScale

/-- H7 is a closed finite comparison. Its loss term evaluates the proved
rounded array recursion and Riemann sum, not an external loss table. -/
def rowScoreCheck (r : Row) : Bool := decide (
  0 ≤ rationalPi r.K r.s r.p ∧
  r.g < rationalScore r (rowExpNegativeBound r) (rowLossBound r))

/-- The finite score check for the selected row. Native evaluation is confined to this
closed Boolean statement; every connection to real probabilities is proved. -/
theorem rows_score_checks : rows.all rowScoreCheck = true := by
  native_decide

theorem rowScoreCheck_spec (r : Row) (hr : r ∈ rows) :
    0 ≤ rationalPi r.K r.s r.p ∧
    r.g < rationalScore r (rowExpNegativeBound r) (rowLossBound r) := by
  exact of_decide_eq_true (List.all_eq_true.mp rows_score_checks r hr)

end SubmodularSecretary.InsuredPrice
end

/-! ## InsuredPrice.RowTheorems -/
section
namespace SubmodularSecretary.InsuredPrice

/-- The finite upper bound used for exp(-T) in H7 is sound. -/
theorem row_exp_negative_bound (r : Row) (hr : r ∈ rows) :
    Real.exp (-(r.T : ℝ)) ≤ (rowExpNegativeBound r : ℝ) := by
  have hS : 0 < certificateScale := by norm_num [certificateScale]
  have hh := exp_neg_fixedPoint certificateScale (rowTimeUnits r) 203 hS
    (expSumDn_pos _ _ _ hS (by norm_num))
  rw [rowTimeUnits_cast r hr,← expLowerFast_eq] at hh
  simpa only [rowExpNegativeBound,rowExpNegativeUnits,scaled,Rat.cast_div,Rat.cast_natCast] using hh

/-- All analytic obligations of the selected row, discharged by the proved
finite checks and their real/probabilistic soundness theorems. -/
theorem row_analytic_bounds (r : Row) (hr : r ∈ rows) :
    RowAnalyticBounds r (rowInsurance r) (rowRelease r) := by
  refine ⟨fun k hk => row_uniform_cost r hr (rowInsurance r) k hk,
    fun d hd => row_release_bound r hr (rowInsurance r) d hd,?_⟩
  obtain ⟨hpi,hscore⟩ := rowScoreCheck_spec r hr
  have hs : (r.g : ℝ) < (rationalScore r (rowExpNegativeBound r) (rowLossBound r) : ℝ) := by
    exact_mod_cast hscore
  exact hs.trans_le (rationalScore_le_coefficient r hr (rowRelease r)
    (rowExpNegativeBound r) (rowLossBound r) (row_exp_negative_bound r hr)
    (row_burst_loss_bound r hr (rowInsurance r)) hpi)

/-- `mon:cor:rows`: every one of the selected row gives its advertised guarantee
uniformly in all larger budgets, ground-set sizes, and monotone objectives.
The strict quotient claim explicitly assumes positive OPT. -/
theorem certifiedRows : CertifiedRows := by
  intro r hr
  refine ⟨rowInsurance r,rowInsurance_nonneg r hr,?_⟩
  intro k hk n hn
  exact paper_row_of_analytic_bounds r hr (rowInsurance r) (rowRelease r)
    (row_analytic_bounds r hr) k hk n hn

/-- Final W8 target: the largest eligible row covers every 22 ≤ k < 10^6,
with the literal one-coin policy and a uniform insurance value per row. -/
theorem largestRowGuarantee : LargestRowGuarantee := by
  refine ⟨rows_value_floor,rowInsurance,fun r hr => rowInsurance_nonneg r hr,?_⟩
  intro k hk hkUpper
  obtain ⟨r,hr,hrk,hmax⟩ := exists_largest_row k hk
  refine ⟨r,hr,hrk,hmax,?_⟩
  intro n hn
  exact coin_row_of_analytic_bounds r hr (rowInsurance r) (rowRelease r)
    (row_analytic_bounds r hr) k hrk n hn

end SubmodularSecretary.InsuredPrice
end
