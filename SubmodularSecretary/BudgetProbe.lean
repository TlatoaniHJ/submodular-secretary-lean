import SubmodularSecretary.BudgetPolicy
import SubmodularSecretary.Pricing

/-! ## PoissonProbes.QueryProgram -/
section
namespace SubmodularSecretary.PoissonProbes
open PoissonPrices

variable {n : ℕ} {α β : Type}

noncomputable def bind (p : QueryProgram n α) (f : α → QueryProgram n β) : QueryProgram n β :=
  match p with
  | .pure a => f a
  | .ask S next => .ask S (fun v => bind (next v) f)

theorem run_bind (p : QueryProgram n α) (f : α → QueryProgram n β) (o : Observation n) :
    (bind p f).run o =
      let a := p.run o
      let b := (f a.1).run o
      (b.1, b.2 + a.2) := by
  induction p with
  | pure a => simp [bind, QueryProgram.run]
  | ask S next ih => simp [bind, QueryProgram.run, ih, Nat.add_assoc]

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonPrices.Barriers -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset MeasureTheory
open scoped Classical
variable {n : ℕ}

/-- Nonnegativity, not normalization, bounds every marginal by its singleton. -/
theorem marginal_le_singleton (f : Objective n) (hn : Nonnegative f)
    (hf : Submodular f) (A : Finset (Fin n)) (i : Fin n) :
    f (insert i A) - f A ≤ f {i} := by
  have h := hf {i} A
  rw [singleton_union] at h
  have h0 := hn ({i} ∩ A)
  linarith

/-- Actual observed-set oracle values agree with the objective on available
sets. This premise explicitly states consistency; it is not an oracle extension. -/
def Consistent (o : Observation n) (f : Objective n) : Prop :=
  o.current ∈ o.seen ∧ ∀ S, S ⊆ o.seen → o.value S = f S

/-- The deterministic counter barrier used in both `ek:lem-cox` and
`ek:lem-exempt`: after c normal slots, a normal element cannot be eligible. -/
theorem normal_ineligible (q : Parameters) (k : ℕ) (f : Objective n)
    (hn : Nonnegative f) (hf : Submodular f) (o : Observation n) (s : Snapshot n)
    (ho : Consistent o f) (hA : s.accepted ⊆ o.seen)
    (hM : 0 ≤ s.scale) (hnormal : f {o.current} ≤ s.scale)
    (t : ℝ) (ht : t ≤ q.T) (hc : k-q.m ≤ s.count) :
    ¬ eligible q k o s t := by
  have hi : {o.current} ⊆ o.seen := singleton_subset_iff.mpr ho.1
  have hiA : insert o.current s.accepted ⊆ o.seen := insert_subset ho.1 hA
  have he : ¬ isExempt q o s := by
    simp only [isExempt, ho.2 _ hi]
    exact fun h => (not_lt_of_ge hnormal) h.2
  intro hel
  have hprice := tailPrice_barrier q k s.scale t s.count hM ht hc
  have hm := marginal_le_singleton f hn hf s.accepted o.current
  simp only [eligible, he, ↓reduceIte, ho.2 _ hiA, ho.2 _ hA] at hel
  linarith [hel.2]

/-- Rejection after sampling retains the state and its entire history. This
property is essential for the deletion coupling, which is not proved here. -/
theorem post_rejection_unchanged (q : Parameters) (k : ℕ) (rawTime coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n)
    (hp : q.p ≤ rawTime) (hreject : (stepAt q k rawTime coin s history o).2 = false) :
    (stepAt q k rawTime coin s history o).1 = (s,history) := by
  unfold stepAt at *
  dsimp only at *
  split_ifs at * <;> simp_all <;> linarith


/-- The sample maximum is fixed after the sampling phase, even on acceptance. -/
theorem post_scale_fixed (q : Parameters) (k : ℕ) (rawTime coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n)
    (hp : q.p ≤ rawTime) :
    (stepAt q k rawTime coin s history o).1.1.scale = s.scale := by
  unfold stepAt
  dsimp only
  split_ifs <;> simp_all <;> linarith


/-- Each acceptance either uses one normal slot or is exempt; the latter
possibility exists only in the exempt variant. -/
theorem acceptance_counter (q : Parameters) (k : ℕ) (rawTime coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n)
    (haccept : (stepAt q k rawTime coin s history o).2 = true) :
    (stepAt q k rawTime coin s history o).1.1.count =
      s.count + (if isExempt q o s then 0 else 1) := by
  unfold stepAt at *
  dsimp only at *
  split_ifs at * <;> simp_all <;> linarith


end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.AnalysisCore -/
section
/-! Exact refinement of the observed-set runner by a full-objective analysis
core. The analysis core enforces the same hard cap. The full-objective oracle
is used only for analysis; all queries in the actual policy remain restricted.
These deterministic results do not prove the stochastic ledger. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical
variable {n : ℕ}

abbrev AnalysisCore (n : ℕ) := Snapshot n × List (ℝ × Snapshot n)

noncomputable def analysisObservation (f : Objective n) (i : Fin n) : Observation n :=
  ⟨univ, ∅, i, fun S => f S.val⟩

@[simp] theorem analysisObservation_value (f : Objective n) (i : Fin n)
    (S : Finset (Fin n)) : (analysisObservation f i).value S = f S := by
  simp [analysisObservation, Observation.value]

theorem snapshot_observed (r : Memory n) (Q : Finset (Fin n))
    (hc : r.current.accepted ⊆ Q)
    (hh : ∀ e ∈ r.history, e.2.accepted ⊆ Q) (u : ℝ) :
    (snapshot r u).accepted ⊆ Q := by
  have aux (l : List (ℝ × Snapshot n)) (hl : ∀ e ∈ l, e.2.accepted ⊆ Q) :
      ((l.find? (fun e => e.1 ≤ u)).getD (0, r.current)).2.accepted ⊆ Q := by
    induction l with
    | nil => simpa using hc
    | cons e l ih =>
      by_cases he : e.1 ≤ u
      · simpa [he] using hl e (by simp)
      · simpa [he] using ih (fun a ha => hl a (by simp [ha]))
  exact aux r.history hh

theorem eligible_analysisObservation (q : Parameters) (k : ℕ) (f : Objective n)
    (o : Observation n) (s : Snapshot n) (u : ℝ)
    (ho : Consistent o f) (hs : s.accepted ⊆ o.seen) :
    eligible q k o s u ↔ eligible q k (analysisObservation f o.current) s u := by
  have hi := ho.2 {o.current} (singleton_subset_iff.mpr ho.1)
  have hA := ho.2 s.accepted hs
  have hiA := ho.2 (insert o.current s.accepted) (insert_subset ho.1 hs)
  simp only [eligible, isExempt, hi, hA, hiA, analysisObservation_value]
  rfl

theorem exposure_analysisObservation (q : Parameters) (k : ℕ) (f : Objective n)
    (o : Observation n) (r : Memory n) (t : ℝ)
    (ho : Consistent o f) (hc : r.current.accepted ⊆ o.seen)
    (hh : ∀ e ∈ r.history, e.2.accepted ⊆ o.seen) :
    exposure q k o r t = exposure q k (analysisObservation f o.current) r t := by
  unfold exposure
  congr 1
  funext u
  rw [eligible_analysisObservation q k f o _ u ho (snapshot_observed r o.seen hc hh u)]

/-- Exact local bridge, including retrospective eligibility integrals. -/
theorem stepAt_analysisObservation (q : Parameters) (k : ℕ) (f : Objective n)
    (o : Observation n) (s : Snapshot n) (history : List (ℝ × Snapshot n))
    (rawTime coin : ℝ) (ho : Consistent o f) (hc : s.accepted ⊆ o.seen)
    (hh : ∀ e ∈ history, e.2.accepted ⊆ o.seen) :
    stepAt q k rawTime coin s history o =
      stepAt q k rawTime coin s history (analysisObservation f o.current) := by
  have hv : o.value {o.current} =
      (analysisObservation f o.current).value {(analysisObservation f o.current).current} := by
    rw [analysisObservation_value]
    exact ho.2 {o.current} (singleton_subset_iff.mpr ho.1)
  have he (t : ℝ) := eligible_analysisObservation q k f o s t ho hc
  have hx (t : ℝ) := exposure_analysisObservation q k f o
    (⟨fun _ => 0, s, history⟩ : Memory n) t ho hc hh
  have hi : isExempt q o s ↔ isExempt q (analysisObservation f o.current) s := by
    simp only [isExempt, hv]
  simp only [stepAt, hv, he, hx, hi]
  rfl

def CoreObserved (s : AnalysisCore n) (Q : Finset (Fin n)) : Prop :=
  s.1.accepted ⊆ Q ∧ ∀ e ∈ s.2, e.2.accepted ⊆ Q

theorem stepAt_observed (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (rawTime coin : ℝ) (Q : Finset (Fin n))
    (hs : CoreObserved s Q) (hi : o.current ∈ Q) :
    CoreObserved (stepAt q k rawTime coin s.1 s.2 o).1 Q := by
  unfold stepAt
  dsimp only
  split_ifs <;> simp_all [CoreObserved, Finset.insert_subset]
  all_goals exact hs.2

theorem stepAt_accepted (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (rawTime coin : ℝ) :
    (stepAt q k rawTime coin s.1 s.2 o).1.1.accepted =
      if (stepAt q k rawTime coin s.1 s.2 o).2 then
        insert o.current s.1.accepted else s.1.accepted := by
  unfold stepAt
  dsimp only
  split_ifs <;> simp_all

noncomputable def analysisStep (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) : AnalysisCore n :=
  if s.1.accepted.card < k then
    (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).1
  else s

def executionCore (q : Parameters) (k : ℕ) (s : TimedState (policy q n k)) :
    AnalysisCore n := (s.memory.current, s.memory.history)

def ExecutionConsistent (q : Parameters) (k : ℕ)
    (s : TimedState (policy q n k)) : Prop :=
  s.memory.current.accepted = s.accepted ∧ CoreObserved (executionCore q k s) s.seen

theorem advance_analysisCore (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (policy q n k)) (i : Fin n)
    (hs : ExecutionConsistent q k s) :
    executionCore q k (timedAdvance (policy q n k) k f times s i) =
      analysisStep q k f times s.memory.coins (executionCore q k s) i := by
  let o : Observation n := ⟨insert i s.seen, s.accepted, i, fun S => f S.val⟩
  have ho : Consistent o f := by
    refine ⟨mem_insert_self _ _, ?_⟩
    intro S hS
    change f (S ∩ insert i s.seen) = f S
    rw [inter_eq_left.mpr hS]
  have hc : s.memory.current.accepted ⊆ o.seen :=
    hs.2.1.trans (subset_insert _ _)
  have hh : ∀ e ∈ s.memory.history, e.2.accepted ⊆ o.seen :=
    fun e he => (hs.2.2 e he).trans (subset_insert _ _)
  have hb := stepAt_analysisObservation q k f o s.memory.current s.memory.history
    (times i) (s.memory.coins i) ho hc hh
  by_cases hcap : s.accepted.card < k
  · simpa only [executionCore, timedAdvance, hcap, ite_true, analysisStep,
      hs.1, policy, step] using congrArg Prod.fst hb
  · simp only [executionCore, timedAdvance, hcap, ite_false, analysisStep, hs.1]

theorem analysis_delete_rejected (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (pre post : List (Fin n))
    (i : Fin n) (hp : q.p ≤ times i)
    (hr : (stepAt q k (times i) (coins i)
      (pre.foldl (analysisStep q k f times coins) s).1
      (pre.foldl (analysisStep q k f times coins) s).2
      (analysisObservation f i)).2 = false) :
    (pre ++ i :: post).foldl (analysisStep q k f times coins) s =
      (pre ++ post).foldl (analysisStep q k f times coins) s := by
  have h := post_rejection_unchanged q k (times i) (coins i)
    (pre.foldl (analysisStep q k f times coins) s).1
    (pre.foldl (analysisStep q k f times coins) s).2
    (analysisObservation f i) hp hr
  simp only [List.foldl_append, List.foldl_cons]
  congr 1
  unfold analysisStep
  split_ifs
  · exact h
  · rfl

theorem advance_consistent (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (policy q n k)) (i : Fin n)
    (hs : ExecutionConsistent q k s) :
    ExecutionConsistent q k (timedAdvance (policy q n k) k f times s i) := by
  have hobs : CoreObserved (executionCore q k s) (insert i s.seen) :=
    ⟨hs.2.1.trans (subset_insert _ _),
      fun e he => (hs.2.2 e he).trans (subset_insert _ _)⟩
  by_cases hcap : s.accepted.card < k
  · simp only [timedAdvance, hcap, ite_true]
    constructor
    · exact (stepAt_accepted q k
          (⟨insert i s.seen, s.accepted, i, fun S => f S.val⟩ : Observation n)
          (s.memory.current, s.memory.history) (times i) (s.memory.coins i)).trans
          (by rw [hs.1]; rfl)
    · exact stepAt_observed q k _ (executionCore q k s) _ _ _ hobs (mem_insert_self _ _)
  · simpa only [timedAdvance, hcap, ite_false, ExecutionConsistent, executionCore] using
      And.intro hs.1 hobs

theorem advance_coins (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (policy q n k)) (i : Fin n) :
    (timedAdvance (policy q n k) k f times s i).memory.coins = s.memory.coins := by
  unfold timedAdvance
  split <;> rfl

theorem fold_analysisCore (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState (policy q n k))
    (hs : ExecutionConsistent q k s) :
    executionCore q k (l.foldl (timedAdvance (policy q n k) k f times) s) =
      l.foldl (analysisStep q k f times s.memory.coins) (executionCore q k s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (advance_consistent q k f times s i hs),
      advance_coins, advance_analysisCore q k f times s i hs, List.foldl_cons]

/-- Exact retained-state equality for every finite arrival list, including
sampling and hard-cap freezing; no assumptions on the objective are needed. -/
theorem runList_analysisCore (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    executionCore q k (timedRunList (policy q n k) k f coins times l) =
      l.foldl (analysisStep q k f times coins)
        (⟨∅, 0, 0⟩, [(0, ⟨∅, 0, 0⟩)]) := by
  apply fold_analysisCore
  simp [ExecutionConsistent, executionCore, CoreObserved, policy, initial]

theorem fold_consistent (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState (policy q n k))
    (hs : ExecutionConsistent q k s) :
    ExecutionConsistent q k (l.foldl (timedAdvance (policy q n k) k f times) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih => exact ih _ (advance_consistent q k f times s i hs)

theorem runList_consistent (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    ExecutionConsistent q k (timedRunList (policy q n k) k f coins times l) := by
  apply fold_consistent
  simp [ExecutionConsistent, executionCore, CoreObserved, policy, initial]

/-- Post-sample rejection can be deleted from the actual run without changing
its retained core or final accepted set. Its seen-set bookkeeping may change.
The premise uses the analysis oracle, which agrees with the observed oracle by
the local bridge and the proved run consistency invariant. -/
theorem runList_delete_rejected (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (hp : q.p ≤ times i)
    (hr : (stepAt q k (times i) (coins i)
      (timedRunList (policy q n k) k f coins times pre).memory.current
      (timedRunList (policy q n k) k f coins times pre).memory.history
      (analysisObservation f i)).2 = false) :
    executionCore q k
      (timedRunList (policy q n k) k f coins times (pre ++ i :: post)) =
        executionCore q k
          (timedRunList (policy q n k) k f coins times (pre ++ post)) ∧
    (timedRunList (policy q n k) k f coins times (pre ++ i :: post)).accepted =
      (timedRunList (policy q n k) k f coins times (pre ++ post)).accepted := by
  have hpre := runList_analysisCore q k f times coins pre
  have hc :
      executionCore q k
        (timedRunList (policy q n k) k f coins times (pre ++ i :: post)) =
      executionCore q k
        (timedRunList (policy q n k) k f coins times (pre ++ post)) := by
    rw [runList_analysisCore, runList_analysisCore]
    apply analysis_delete_rejected q k f times coins _ pre post i hp
    rw [← hpre]
    exact hr
  refine ⟨hc, ?_⟩
  have ha := congrArg (fun s : AnalysisCore n => s.1.accepted) hc
  simpa only [executionCore, (runList_consistent q k f times coins _).1] using ha

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonProbes.ProbePolicy -/
section
namespace SubmodularSecretary.PoissonProbes
open Finset PoissonPrices
open scoped Classical

/-- One independent rate-one process per label. Only the current label's
locations are inspected at an arrival. -/
abbrev Seed (n : ℕ) := Fin n → Beyond.ProbeProcess

structure CachedSnapshot (n : ℕ) where
  state : Snapshot n
  value : ℝ

structure Cache (n : ℕ) where
  current : CachedSnapshot n
  history : List (ℝ × CachedSnapshot n)

noncomputable def lookup {n : ℕ} (s : Cache n) (u : ℝ) : CachedSnapshot n :=
  ((s.history.find? (fun event => event.1 ≤ u)).getD (0, s.current)).2

noncomputable def cachedEligible {n : ℕ} (q : Parameters) (k : ℕ)
    (s : CachedSnapshot n) (singleton nextValue t : ℝ) : Prop :=
  s.state.accepted.card < k ∧
    (if q.variant = .exempt ∧ s.state.scale < singleton then 0
      else tailPrice q k s.state.scale t s.state.count) < nextValue - s.value

/-- Every historical probe makes exactly one observed-set query. The previous
accepted-set value is cached when that set is created. -/
noncomputable def probeTest {n : ℕ} (q : Parameters) (k : ℕ) (s : Cache n)
    (e : Fin n) (singleton t : ℝ) : List ℝ → QueryProgram n Bool
  | [] => .pure true
  | u :: us =>
    if 0 ≤ u ∧ u < t then
      .ask (insert e (lookup s u).state.accepted) (fun v =>
        if cachedEligible q k (lookup s u) singleton v u then .pure false
        else probeTest q k s e singleton t us)
    else probeTest q k s e singleton t us

structure ProbeMemory (n : ℕ) where
  cache : Cache n
  processes : Seed n
  enabled : Bool

noncomputable def initial {n : ℕ} (capped : Bool) (seed : Seed n) (emptyValue : ℝ) : ProbeMemory n :=
  let s : CachedSnapshot n := ⟨⟨∅, 0, 0⟩, emptyValue⟩
  ⟨⟨s, [(0,s)]⟩, seed, !capped || decide ((∑ i, (seed i).1) ≤ 4*n)⟩

noncomputable def finish {n : ℕ} (q : Parameters) (s : ProbeMemory n)
    (e : Fin n) (singleton nextValue t : ℝ) (accept : Bool) : ProbeMemory n × Bool :=
  if accept then
    let a : CachedSnapshot n :=
      ⟨{s.cache.current.state with
        accepted := insert e s.cache.current.state.accepted
        count := s.cache.current.state.count +
          (if q.variant = .exempt ∧ s.cache.current.state.scale < singleton then 0 else 1)}, nextValue⟩
    ({s with cache := ⟨a, (t,a)::s.cache.history⟩}, true)
  else (s, false)

noncomputable def postStep {n : ℕ} (q : Parameters) (k : ℕ) (s : ProbeMemory n)
    (e : Fin n) (singleton t : ℝ) : QueryProgram n (ProbeMemory n × Bool) :=
  .ask (insert e s.cache.current.state.accepted) fun nextValue =>
    if cachedEligible q k s.cache.current singleton nextValue t then
      bind (probeTest q k s.cache e singleton t
        (List.ofFn (fun j : Fin (s.processes e).1 => (s.processes e).2 j)))
        (fun pass => .pure (finish q s e singleton nextValue t pass))
    else .pure (s, false)

noncomputable def step {n : ℕ} (q : Parameters) (k : ℕ) (s : ProbeMemory n)
    (raw : ℝ) (_seen _accepted : Finset (Fin n)) (e : Fin n) :
    QueryProgram n (ProbeMemory n × Bool) :=
  if s.enabled then
    if raw < q.p then
      .ask {e} fun singleton =>
        let a : CachedSnapshot n :=
          ⟨{s.cache.current.state with scale := max s.cache.current.state.scale singleton},
            s.cache.current.value⟩
        .pure ({s with cache := ⟨a, [(0,a)]⟩}, false)
    else
      let t := (raw-q.p)/(1-q.p)
      if q.T < t then .pure (s, false)
      else if q.variant = .exempt then
        .ask {e} fun singleton => postStep q k s e singleton t
      else postStep q k s e 0 t
  else .pure (s, false)

/-- The required interface itself intersects every request with the observed
prefix. This policy never receives an objective callback. -/
noncomputable def probePolicy (q : Parameters) (n k : ℕ) (capped : Bool) :
    QueryPolicy (Seed n) n where
  State := ProbeMemory n
  initial := initial capped
  step := step q k

def ordinaryQueries (v : Variant) : ℕ := if v = .exempt then 2 else 1

theorem probeTest_queries {n : ℕ} (q : Parameters) (k : ℕ) (s : Cache n)
    (e : Fin n) (singleton t : ℝ) (us : List ℝ) (o : Observation n) :
    ((probeTest q k s e singleton t us).run o).2 ≤ us.length := by
  induction us with
  | nil => simp [probeTest, QueryProgram.run]
  | cons u us ih =>
    rw [probeTest.eq_def]
    dsimp only
    split
    · simp only [QueryProgram.run]
      split
      · simp [QueryProgram.run]
      · simpa using Nat.succ_le_succ ih
    · exact ih.trans (by simp)

theorem postStep_queries {n : ℕ} (q : Parameters) (k : ℕ) (s : ProbeMemory n)
    (e : Fin n) (singleton t : ℝ) (o : Observation n) :
    ((postStep q k s e singleton t).run o).2 ≤ 1 + (s.processes e).1 := by
  unfold postStep
  simp only [QueryProgram.run]
  split
  · simp only [run_bind, QueryProgram.run, Nat.zero_add]
    have h := probeTest_queries q k s.cache e singleton t
      (List.ofFn (fun j : Fin (s.processes e).1 => (s.processes e).2 j)) o
    simp only [List.length_ofFn] at h
    omega
  · simp [QueryProgram.run]

theorem step_queries {n : ℕ} (q : Parameters) (k : ℕ) (s : ProbeMemory n)
    (raw : ℝ) (seen accepted : Finset (Fin n)) (e : Fin n) (o : Observation n) :
    ((step q k s raw seen accepted e).run o).2 ≤ ordinaryQueries q.variant + (s.processes e).1 := by
  unfold step
  split
  · split
    · simp only [QueryProgram.run]
      have : 1 ≤ ordinaryQueries q.variant := by unfold ordinaryQueries; split <;> omega
      omega
    · dsimp only
      split
      · simp [QueryProgram.run]
      · split
        · rename_i hv
          simp only [QueryProgram.run]
          have h := postStep_queries q k s e (o.value {e}) ((raw-q.p)/(1-q.p)) o
          simp only [ordinaryQueries, hv, ite_true]
          omega
        · rename_i hv
          simpa only [ordinaryQueries, hv, ite_false] using
            postStep_queries q k s e 0 ((raw-q.p)/(1-q.p)) o
  · simp [QueryProgram.run]

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonPrices.History -/
section
/-! Retrospective snapshot lookup is stable under future updates. These are
sample-path facts needed to identify the exposure integral with the deleted
execution's eligibility process. -/
namespace SubmodularSecretary.PoissonPrices


noncomputable def analysisInitial {n : ℕ} (M : ℝ) : AnalysisCore n :=
  let s : Snapshot n := ⟨∅, M, 0⟩
  (s, [(0,s)])

noncomputable def analysisRunList {n : ℕ} (q : Parameters) (k : ℕ)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n)) : AnalysisCore n :=
  l.foldl (analysisStep q k f times coins) (analysisInitial M)

noncomputable def analysisSnapshot {n : ℕ} (s : AnalysisCore n) (u : ℝ) : Snapshot n :=
  snapshot ⟨fun _ => 0,s.1,s.2⟩ u

/-- An initial epoch is retained at every nonnegative analysis time. -/
def AnalysisHistoryCovers {n : ℕ} (s : AnalysisCore n) (u : ℝ) : Prop :=
  ∃ event, s.2.find? (fun event => event.1 ≤ u) = some event

theorem analysisInitial_covers {n : ℕ} (M u : ℝ) (hu : 0 ≤ u) :
    AnalysisHistoryCovers (analysisInitial (n := n) M) u := by
  simp [AnalysisHistoryCovers, analysisInitial, hu]

theorem analysisStep_covers {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u) (hq : AnalysisHistoryCovers s u) :
    AnalysisHistoryCovers (analysisStep q k f times coins s i) u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold analysisStep stepAt AnalysisHistoryCovers
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals by_cases htu : (times i-q.p)/(1-q.p) ≤ u <;> simp_all
  all_goals aesop

theorem analysisRunList_covers {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) :
    AnalysisHistoryCovers (analysisRunList q k f M times coins l) u := by
  have aux : ∀ (l : List (Fin n)) (s : AnalysisCore n), AnalysisHistoryCovers s u →
      AnalysisHistoryCovers (l.foldl (analysisStep q k f times coins) s) u := by
    intro l
    induction l with
    | nil => intro s hq; exact hq
    | cons i l ih => intro s hq; exact ih _ (analysisStep_covers q k f times coins s i u hu hq)
  exact aux l _ (analysisInitial_covers (n := n) M u hu)

/-- A post-sample transition cannot change an earlier historical snapshot,
even when it starts a new epoch or changes the current accepted set. -/
theorem analysisStep_snapshot_before {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (i : Fin n) (u : ℝ) (hq : AnalysisHistoryCovers s u)
    (hsample : q.p ≤ times i)
    (hu : u < (times i-q.p)/(1-q.p)) :
    analysisSnapshot (analysisStep q k f times coins s i) u = analysisSnapshot s u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold analysisSnapshot snapshot analysisStep stepAt
  simp only [if_neg (not_lt.mpr hsample)]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [not_le.mpr hu, hevent]

/-- Every snapshot at a given time survives an arbitrary suffix of strictly
later arrivals. -/
theorem analysisFold_snapshot_before {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) (hq : AnalysisHistoryCovers s u)
    (hsample : ∀ i ∈ l, q.p ≤ times i)
    (hlater : ∀ i ∈ l, u < (times i-q.p)/(1-q.p)) :
    analysisSnapshot (l.foldl (analysisStep q k f times coins) s) u = analysisSnapshot s u := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (analysisStep_covers q k f times coins s i u hu hq)
      (fun j hj => hsample j (by simp [hj])) (fun j hj => hlater j (by simp [hj]))]
    exact analysisStep_snapshot_before q k f times coins s i u hq (hsample i (by simp)) (hlater i (by simp))

/-- After a transition at or before u, lookup at u returns the current state
provided it did so before the transition. -/
theorem analysisStep_snapshot_after {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u)
    (hq : analysisSnapshot s u = s.1)
    (htime : (times i-q.p)/(1-q.p) ≤ u) :
    analysisSnapshot (analysisStep q k f times coins s i) u = (analysisStep q k f times coins s i).1 := by
  classical
  unfold analysisSnapshot snapshot analysisStep stepAt at *
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [htime]

theorem analysisRunList_snapshot_after {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (htime : ∀ i ∈ l, (times i-q.p)/(1-q.p) ≤ u) :
    analysisSnapshot (analysisRunList q k f M times coins l) u = (analysisRunList q k f M times coins l).1 := by
  have aux : ∀ (l : List (Fin n)) (s : AnalysisCore n), analysisSnapshot s u = s.1 →
      (∀ i ∈ l, (times i-q.p)/(1-q.p) ≤ u) →
      analysisSnapshot (l.foldl (analysisStep q k f times coins) s) u = (l.foldl (analysisStep q k f times coins) s).1 := by
    intro l
    induction l with
    | nil => intro s hq ht; exact hq
    | cons i l ih =>
      intro s hq ht
      exact ih _ (analysisStep_snapshot_after q k f times coins s i u hu hq (ht i (by simp)))
        (fun j hj => ht j (by simp [hj]))
  apply aux l (analysisInitial (n := n) M) _ htime
  simp [analysisSnapshot, snapshot, analysisInitial, hu]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ActiveRun -/
section
/-! Active-set and prefix execution, with independence of deleted coordinates
including at timestamp ties. -/
namespace SubmodularSecretary.PoissonPrices
open Finset

noncomputable def analysisActiveRun {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) : AnalysisCore n :=
  analysisRunList q k f M times coins (timedArrivals S times)

noncomputable def analysisBefore {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ) : AnalysisCore n :=
  analysisRunList q k f M times coins ((timedArrivals S times).filter (fun e => times e < u))

theorem analysisRunList_congr_on {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (l : List (Fin n))
    (ht : ∀ i ∈ l, times i = times' i) (hc : ∀ i ∈ l, coins i = coins' i) :
    analysisRunList q k f M times coins l = analysisRunList q k f M times' coins' l := by
  apply List.foldl_ext
  intro s i hi
  simp only [analysisStep, ht i hi, hc i hi]

theorem analysisBefore_delete {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u : ℝ)
    (hinj : Function.Injective times) (hu : u ≤ times i) :
    analysisBefore q k f M times coins S u = analysisBefore q k f M times coins (S.erase i) u := by
  unfold analysisBefore
  rw [timedArrivals_before_delete S times hinj i u hu]

theorem analysisActiveRun_eq_of_eqOn {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n))
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    analysisActiveRun q k f M times coins S = analysisActiveRun q k f M times' coins' S := by
  unfold analysisActiveRun
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  exact analysisRunList_congr_on q k f M times coins times' coins' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
    (fun i hi => hc i ((mem_timedArrivals S times i).mp hi))

theorem analysisBefore_eq_of_eqOn {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ)
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    analysisBefore q k f M times coins S u = analysisBefore q k f M times' coins' S u := by
  unfold analysisBefore
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  have hf : (timedArrivals S times).filter (fun i => times i < u) =
      (timedArrivals S times).filter (fun i => times' i < u) := by
    apply List.filter_congr
    intro i hi
    rw [ht i ((mem_timedArrivals S times i).mp hi)]
  rw [← hf]
  apply analysisRunList_congr_on
  · intro i hi
    exact ht i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))
  · intro i hi
    exact hc i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))

/-- Unconditional pointwise independence of both removed coordinates. -/
theorem deleted_analysis_independent {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t c : ℝ) :
    analysisActiveRun q k f M times coins (S.erase i) =
      analysisActiveRun q k f M (Function.update times i t) (Function.update coins i c) (S.erase i) := by
  apply analysisActiveRun_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

theorem deleted_analysis_prefix_independent {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u t c : ℝ) :
    analysisBefore q k f M times coins (S.erase i) u =
      analysisBefore q k f M (Function.update times i t) (Function.update coins i c) (S.erase i) u := by
  apply analysisBefore_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]


end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PoissonTail -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical NNReal

/-- The finite CDF expression used by the release-root certificates agrees
with the probability-measure definition of the price. -/
theorem poissonTail_eq (μ : ℝ) (hμ : 0 ≤ μ) (d : ℕ) :
    poissonTail μ d = 1 - Real.exp (-μ) * ∑ j ∈ range d, μ^j / (j.factorial : ℝ) := by
  let r : ℝ≥0 := ⟨μ, hμ⟩
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure r
  have hs : {z : ℕ | d ≤ z} = ((range d : Finset ℕ) : Set ℕ)ᶜ := by
    ext z
    simp
  have hr : (⟨max μ 0, le_max_right _ _⟩ : ℝ≥0) = r := by
    apply Subtype.ext
    exact max_eq_left hμ
  rw [poissonTail, hr, hs, measureReal_compl (Finset.measurableSet _), probReal_univ]
  rw [← sum_measureReal_singleton]
  have hpoint (j : ℕ) : (ProbabilityTheory.poissonMeasure r).real {j} =
      Real.exp (-μ) * μ^j / (j.factorial : ℝ) :=
    ProbabilityTheory.poissonMeasure_real_singleton r j
  simp_rw [hpoint]
  rw [mul_sum]
  simp only [mul_div_assoc]

/-- The derivative computation for each finite exponential polynomial can be
used without differentiating an infinite Poisson series. -/
theorem poissonTail_succ_sub (μ : ℝ) (hμ : 0 ≤ μ) (d : ℕ) :
    poissonTail μ d - poissonTail μ (d+1) =
      Real.exp (-μ) * μ^d / (d.factorial : ℝ) := by
  rw [poissonTail_eq μ hμ d, poissonTail_eq μ hμ (d+1), sum_range_succ]
  ring

/-- Monotonicity in the threshold, directly from the Poisson measure. -/
theorem poissonTail_antitone (μ : ℝ) : Antitone (poissonTail μ) := by
  intro d e hde
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure
    (⟨max μ 0, le_max_right _ _⟩ : ℝ≥0)
  exact measureReal_mono (fun z hz => hde.trans hz)
    (measure_ne_top (ProbabilityTheory.poissonMeasure ⟨max μ 0, le_max_right _ _⟩) _)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PoissonCalculus -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

noncomputable def expPartial (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range d, x^j / (j.factorial : ℝ)

noncomputable def tailExpression (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * expPartial d x

theorem expPartial_succ (d : ℕ) (x : ℝ) :
    expPartial (d+1) x = expPartial d x + x^d / (d.factorial : ℝ) := by
  exact sum_range_succ _ _

theorem expPartial_derivative (d : ℕ) (x : ℝ) :
    HasDerivAt (expPartial (d+1)) (expPartial d x) x := by
  have h : HasDerivAt (fun y : ℝ => ∑ j ∈ range (d+1), y^j / (j.factorial : ℝ))
      (∑ j ∈ range (d+1), (j : ℝ) * x^(j-1) * 1 / (j.factorial : ℝ)) x := by
    apply HasDerivAt.fun_sum
    intro j hj
    simpa only [id_eq, Pi.pow_apply] using
      ((hasDerivAt_id x).pow j).div_const (j.factorial : ℝ)
  have heq : (∑ j ∈ range (d+1),
      (j : ℝ) * x^(j-1) * 1 / (j.factorial : ℝ)) = expPartial d x := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, expPartial]
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hj0 : (j : ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  rw [heq] at h
  have hfun : (fun y : ℝ => ∑ j ∈ range (d+1), y^j / (j.factorial : ℝ)) =
      expPartial (d+1) := rfl
  rw [hfun] at h
  exact h

theorem tailExpression_derivative (d : ℕ) (x : ℝ) :
    HasDerivAt (tailExpression (d+1))
      (Real.exp (-x) * x^d / (d.factorial : ℝ)) x := by
  have h := (((hasDerivAt_id x).neg.exp).mul (expPartial_derivative d x)).const_sub 1
  convert h using 1
  · rfl
  · rw [expPartial_succ]
    simp only [Pi.neg_apply, id_eq]
    ring

theorem poissonTail_derivative (d : ℕ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => poissonTail y (d+1))
      (Real.exp (-x) * x^d / (d.factorial : ℝ)) x := by
  apply (tailExpression_derivative d x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact poissonTail_eq y hy.le (d+1)


theorem tailExpression_continuous (d : ℕ) : Continuous (tailExpression d) := by
  unfold tailExpression expPartial
  fun_prop

/-- The totalized price is continuous even at rate zero. -/
theorem poissonTail_continuous (d : ℕ) : Continuous (fun μ => poissonTail μ d) := by
  have heq : (fun μ => poissonTail μ d) =
      (fun μ => tailExpression d (max μ 0)) := by
    funext μ
    have hm : poissonTail μ d = poissonTail (max μ 0) d := by
      simp only [poissonTail, max_self, max_assoc]
    rw [hm]
    exact poissonTail_eq (max μ 0) (le_max_right _ _) d
  rw [heq]
  exact (tailExpression_continuous d).comp (continuous_id.max continuous_const)

/-- Increasing the Poisson rate increases each tail. -/
theorem poissonTail_monotone_rate (d : ℕ) : Monotone (fun μ => poissonTail μ d) := by
  cases d with
  | zero => intro x y hxy; simp only [poissonTail_zero]; rfl
  | succ d =>
    have hm : MonotoneOn (tailExpression (d+1)) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (tailExpression_continuous (d+1)).continuousOn
      · intro x hx
        exact (tailExpression_derivative d x).hasDerivWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := (interior_subset hx)
        positivity
    intro x y hxy
    have heq (z : ℝ) : poissonTail z (d+1) = tailExpression (d+1) (max z 0) := by
      have hz : poissonTail z (d+1) = poissonTail (max z 0) (d+1) := by
        simp only [poissonTail, max_self, max_assoc]
      rw [hz]
      exact poissonTail_eq (max z 0) (le_max_right _ _) (d+1)
    change poissonTail x (d+1) ≤ poissonTail y (d+1)
    rw [heq x, heq y]
    apply hm
    · exact le_max_right x 0
    · exact le_max_right y 0
    · exact max_le_max hxy le_rfl

theorem poissonTail_pos (μ : ℝ) (hμ : 0 < μ) (d : ℕ) : 0 < poissonTail μ d := by
  have h := poissonTail_succ_sub μ hμ.le d
  have hn := poissonTail_nonnegative μ (d+1)
  have hp : 0 < Real.exp (-μ) * μ^d / (d.factorial : ℝ) := by positivity
  linarith

theorem poissonTail_at_zero (d : ℕ) : poissonTail 0 (d+1) = 0 := by
  rw [poissonTail_eq 0 (by norm_num)]
  simp [sum_range_succ']

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Regularity -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

structure MeasurableSnapshot {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (s : Ω → Snapshot n) : Prop where
  accepted : Measurable (fun ω => (s ω).accepted)
  scale : Measurable (fun ω => (s ω).scale)
  count : Measurable (fun ω => (s ω).count)

theorem MeasurableSnapshot.const {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (s : Snapshot n) :
    MeasurableSnapshot (fun _ : Ω => s) := ⟨measurable_const, measurable_const, measurable_const⟩

theorem MeasurableSnapshot.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) {g : Ξ → Ω} (hg : Measurable g) :
    MeasurableSnapshot (s ∘ g) := ⟨hs.accepted.comp hg, hs.scale.comp hg, hs.count.comp hg⟩

theorem MeasurableSnapshot.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {s r : Ω → Snapshot n} (hs : MeasurableSnapshot s) (hr : MeasurableSnapshot r) :
    MeasurableSnapshot (fun ω => if p ω then s ω else r ω) := by
  constructor
  all_goals simp only [apply_ite]
  · exact Measurable.ite hp hs.accepted hr.accepted
  · exact Measurable.ite hp hs.scale hr.scale
  · exact Measurable.ite hp hs.count hr.count

theorem measurable_poissonTail : Measurable (fun p : ℝ × ℕ => poissonTail p.1 p.2) :=
  measurable_from_prod_countable_left (fun d => (poissonTail_continuous d).measurable)

theorem MeasurableSnapshot.price {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) (q : Parameters) (k : ℕ)
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => tailPrice q k (s ω).scale (t ω) (s ω).count) := by
  have hrate : Measurable (fun ω => (k : ℝ)*(q.T-t ω)) :=
    (measurable_const (a := (k : ℝ))).mul ((measurable_const (a := q.T)).sub ht)
  have hcount : Measurable (fun ω => k-q.m-(s ω).count) :=
    (Measurable.of_discrete : Measurable (fun j : ℕ => k-q.m-j)).comp hs.count
  have htail := measurable_poissonTail.comp (hrate.prodMk hcount)
  exact (hs.scale.mul htail).div ((ht.sub measurable_const).exp)

theorem MeasurableSnapshot.exempt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) (q : Parameters) (o : Observation n) :
    MeasurableSet {ω | isExempt q o (s ω)} := by
  by_cases hv : q.variant = .exempt
  · simpa only [isExempt, hv, true_and] using measurableSet_lt hs.scale
      (measurable_const (a := o.value {o.current}))
  · simp only [isExempt, hv, false_and, Set.ofPred_false, MeasurableSet.empty]

theorem MeasurableSnapshot.eligible {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) (q : Parameters) (k : ℕ)
    (o : Observation n) {t : Ω → ℝ} (ht : Measurable t) :
    MeasurableSet {ω | eligible q k o (s ω) (t ω)} := by
  have hw : Measurable (fun ω => o.value (insert o.current (s ω).accepted) -
      o.value (s ω).accepted) :=
    ((Measurable.of_discrete : Measurable (fun A : Finset (Fin n) =>
      o.value (insert o.current A))).comp hs.accepted).sub
        ((Measurable.of_discrete : Measurable o.value).comp hs.accepted)
  have hc : Measurable (fun ω => (s ω).accepted.card) :=
    (Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => A.card)).comp hs.accepted
  exact (measurableSet_lt hc measurable_const).inter
    (measurableSet_lt (Measurable.ite (hs.exempt q o) measurable_const (hs.price q k ht)) hw)

inductive MeasurableHistory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} :
    (Ω → List (ℝ × Snapshot n)) → Prop
  | nil : MeasurableHistory (fun _ => [])
  | cons {t : Ω → ℝ} {s : Ω → Snapshot n} {h : Ω → List (ℝ × Snapshot n)}
      (ht : Measurable t) (hs : MeasurableSnapshot s) (hh : MeasurableHistory h) :
      MeasurableHistory (fun ω => (t ω,s ω)::h ω)
  | ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
      {h₁ h₂ : Ω → List (ℝ × Snapshot n)} (h₁m : MeasurableHistory h₁) (h₂m : MeasurableHistory h₂) :
      MeasurableHistory (fun ω => if p ω then h₁ ω else h₂ ω)

theorem MeasurableHistory.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} {h : Ω → List (ℝ × Snapshot n)} (hh : MeasurableHistory h)
    {g : Ξ → Ω} (hg : Measurable g) : MeasurableHistory (h ∘ g) := by
  induction hh with
  | nil => exact .nil
  | cons ht hs hh ih => exact .cons (ht.comp hg) (hs.comp hg) ih
  | @ite p inst hp h₁ h₂ h₁m h₂m ih₁ ih₂ => exact .ite (hg hp) ih₁ ih₂

theorem MeasurableHistory.lookup {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {h : Ω → List (ℝ × Snapshot n)} (hh : MeasurableHistory h)
    {u : Ω → ℝ} (hu : Measurable u) {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) :
    MeasurableSnapshot (fun ω => (((h ω).find? (fun event => event.1 ≤ u ω)).getD (0,s ω)).2) := by
  induction hh with
  | nil => simpa using hs
  | @cons t r h ht hr hh ih =>
    have heq : (fun ω => ((((t ω,r ω)::h ω).find? (fun event => event.1 ≤ u ω)).getD (0,s ω)).2) =
        (fun ω => if t ω ≤ u ω then r ω else (((h ω).find? (fun event => event.1 ≤ u ω)).getD (0,s ω)).2) := by
      funext ω
      by_cases htu : t ω ≤ u ω <;> simp [htu]
    rw [heq]
    exact .ite (measurableSet_le ht hu) hr ih
  | @ite p inst hp h₁ h₂ h₁m h₂m ih₁ ih₂ =>
    have heq : (fun ω => (((if p ω then h₁ ω else h₂ ω).find?
        (fun event => event.1 ≤ u ω)).getD (0,s ω)).2) =
        (fun ω => if p ω then (((h₁ ω).find? (fun event => event.1 ≤ u ω)).getD (0,s ω)).2
          else (((h₂ ω).find? (fun event => event.1 ≤ u ω)).getD (0,s ω)).2) := by
      funext ω
      split <;> rfl
    rw [heq]
    exact .ite hp ih₁ ih₂

structure MeasurableMemory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (r : Ω → Memory n) : Prop where
  coins : ∀ i, Measurable (fun ω => (r ω).coins i)
  current : MeasurableSnapshot (fun ω => (r ω).current)
  history : MeasurableHistory (fun ω => (r ω).history)

theorem MeasurableMemory.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {r s : Ω → Memory n} (hr : MeasurableMemory r) (hs : MeasurableMemory s) :
    MeasurableMemory (fun ω => if p ω then r ω else s ω) := by
  constructor
  · intro i
    convert Measurable.ite hp (hr.coins i) (hs.coins i) using 1
    funext ω
    split_ifs <;> rfl
    all_goals infer_instance
  · simpa only [apply_ite] using MeasurableSnapshot.ite hp hr.current hs.current
  · simpa only [apply_ite] using MeasurableHistory.ite hp hr.history hs.history

theorem MeasurableMemory.exposure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {r : Ω → Memory n} (hr : MeasurableMemory r) (q : Parameters) (k : ℕ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) : Measurable (fun ω => exposure q k o (r ω) (t ω)) := by
  have hs := (hr.history.comp measurable_fst).lookup measurable_snd
    (hr.current.comp measurable_fst)
  unfold SubmodularSecretary.PoissonPrices.exposure
  exact measurable_variable_intervalIntegral _
    (Measurable.ite (hs.eligible q k o measurable_snd) measurable_const measurable_const) t ht

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.MeasurableTransition -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- The exact historical-integral transition preserves joint measurability. -/
theorem measurable_step {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Parameters) (k : ℕ) (o : Observation n) (r : Ω → Memory n)
    (hr : MeasurableMemory r) (raw : Ω → ℝ) (hraw : Measurable raw) :
    MeasurableMemory (fun ω => (step q k (r ω) (raw ω) o).1) ∧
      Measurable (fun ω => (step q k (r ω) (raw ω) o).2) := by
  let t : Ω → ℝ := fun ω => (raw ω-q.p)/(1-q.p)
  have ht : Measurable t := (hraw.sub measurable_const).div_const _
  let acc : Ω → Prop := fun ω => eligible q k o (r ω).current (t ω) ∧
    (r ω).coins o.current ≤ Real.exp (-exposure q k o (r ω) (t ω))
  have hacc : MeasurableSet {ω | acc ω} := (hr.current.eligible q k o ht).inter
    (measurableSet_le (hr.coins o.current) (hr.exposure q k o ht).neg.exp)
  have hexc := hr.current.exempt q o
  let accepted : Ω → Snapshot n := fun ω => {(r ω).current with
    accepted := insert o.current (r ω).current.accepted
    count := (r ω).current.count + (if isExempt q o (r ω).current then 0 else 1)}
  have haccepted : MeasurableSnapshot accepted := by
    refine ⟨?_, hr.current.scale, hr.current.count.add (Measurable.ite hexc measurable_const measurable_const)⟩
    exact (Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => insert o.current A)).comp hr.current.accepted
  let acceptedMemory : Ω → Memory n := fun ω =>
    ⟨(r ω).coins, accepted ω, (t ω, accepted ω)::(r ω).history⟩
  have hacceptedMemory : MeasurableMemory acceptedMemory :=
    ⟨hr.coins, haccepted, .cons ht haccepted hr.history⟩
  let sampled : Ω → Snapshot n := fun ω => {(r ω).current with
    scale := max (r ω).current.scale (o.value {o.current})}
  have hsampled : MeasurableSnapshot sampled :=
    ⟨hr.current.accepted, hr.current.scale.max measurable_const, hr.current.count⟩
  let sampledMemory : Ω → Memory n := fun ω => ⟨(r ω).coins, sampled ω, [(0,sampled ω)]⟩
  have hsampledMemory : MeasurableMemory sampledMemory :=
    ⟨hr.coins, hsampled, .cons measurable_const hsampled .nil⟩
  have hsample := measurableSet_lt hraw (measurable_const (a := q.p))
  have hstop := measurableSet_lt (measurable_const (a := q.T)) ht
  have hmemory := MeasurableMemory.ite hsample hsampledMemory
    (MeasurableMemory.ite hstop hr (MeasurableMemory.ite hacc hacceptedMemory hr))
  have hchoice : Measurable (fun ω =>
      if raw ω < q.p then false else if q.T < t ω then false else if acc ω then true else false) :=
    Measurable.ite hsample measurable_const
      (Measurable.ite hstop measurable_const (Measurable.ite hacc measurable_const measurable_const))
  have hexp (ω : Ω) (v : ℝ) :
      exposure q k o ⟨fun _ => 0, (r ω).current, (r ω).history⟩ v =
        exposure q k o (r ω) v := rfl
  constructor
  · convert hmemory using 1
    funext ω
    dsimp only [step, stepAt, t, acc, sampledMemory, sampled, acceptedMemory, accepted]
    simp only [hexp]
    split_ifs <;> rfl
  · convert hchoice using 1
    funext ω
    dsimp only [step, stepAt, t, acc]
    simp only [hexp]
    split_ifs <;> rfl

/-- Finite measurable selection for an arbitrary invariant closed under
measurable branching. This handles seen sets and timestamp sorting. -/
theorem finite_select {Ω ι α : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (H : (Ω → α) → Prop)
    (hite : ∀ (p : Ω → Prop) [DecidablePred p], MeasurableSet {ω | p ω} →
      ∀ f g, H f → H g → H (fun ω => if p ω then f ω else g ω))
    (f : ι → Ω → α) (hf : ∀ i, H (f i)) (fallback : Ω → α) (hfb : H fallback)
    (σ : Ω → ι) (hσ : Measurable σ) : H (fun ω => f (σ ω) ω) := by
  have aux (s : Finset ι) : H (fun ω => if σ ω ∈ s then f (σ ω) ω else fallback ω) := by
    induction s using Finset.induction_on with
    | empty => simpa using hfb
    | @insert i s hi ih =>
      have h := hite (fun ω => σ ω = i) (hσ (measurableSet_singleton i)) (f i)
        (fun ω => if σ ω ∈ s then f (σ ω) ω else fallback ω) (hf i) ih
      convert h using 1
      funext ω
      by_cases he : σ ω = i <;> simp [he]
  simpa using aux univ

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.MeasurableCore -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

structure MeasurableAnalysisCore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (s : Ω → AnalysisCore n) : Prop where
  current : MeasurableSnapshot (fun ω => (s ω).1)
  history : MeasurableHistory (fun ω => (s ω).2)

theorem MeasurableAnalysisCore.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {s r : Ω → AnalysisCore n} (hs : MeasurableAnalysisCore s) (hr : MeasurableAnalysisCore r) :
    MeasurableAnalysisCore (fun ω => if p ω then s ω else r ω) := by
  constructor
  all_goals simp only [apply_ite]
  · exact .ite hp hs.current hr.current
  · exact .ite hp hs.history hr.history

theorem MeasurableAnalysisCore.select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (s : ι → Ω → AnalysisCore n) (hs : ∀ i, MeasurableAnalysisCore (s i))
    (σ : Ω → ι) (hσ : Measurable σ) : MeasurableAnalysisCore (fun ω => s (σ ω) ω) :=
  finite_select MeasurableAnalysisCore (fun _ _ hp _ _ ha hb => .ite hp ha hb)
    s hs (fun _ => analysisInitial 0) ⟨.const _, .cons measurable_const (.const _) .nil⟩ σ hσ

theorem MeasurableAnalysisCore.step {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → AnalysisCore n} (hs : MeasurableAnalysisCore s)
    (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (i : Fin n) :
    MeasurableAnalysisCore (fun ω => analysisStep q k f (times ω) (coins ω) (s ω) i) := by
  have hm : MeasurableMemory (fun ω => ⟨coins ω, (s ω).1, (s ω).2⟩) :=
    ⟨hc, hs.current, hs.history⟩
  have hout := (measurable_step q k (analysisObservation f i) _ hm _ (ht i)).1
  have hcap : MeasurableSet {ω | (s ω).1.accepted.card < k} :=
    measurableSet_lt ((Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => A.card)).comp
      hs.current.accepted) measurable_const
  exact MeasurableAnalysisCore.ite hcap ⟨hout.current, hout.history⟩ hs

theorem measurable_analysisRunList {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) : MeasurableAnalysisCore (fun ω => analysisRunList q k f M (times ω) (coins ω) l) := by
  have aux : ∀ (l : List (Fin n)) (s : Ω → AnalysisCore n), MeasurableAnalysisCore s →
      MeasurableAnalysisCore (fun ω => l.foldl (analysisStep q k f (times ω) (coins ω)) (s ω)) := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons i l ih => intro s hs; exact ih _ (hs.step q k f times coins ht hc i)
  exact aux l _ ⟨.const _, .cons measurable_const (.const _) .nil⟩

theorem measurable_analysisActiveRun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) :
    MeasurableAnalysisCore (fun ω => analysisActiveRun q k f M (times ω) (coins ω) S) := by
  exact MeasurableAnalysisCore.select
    (fun cmp ω => analysisRunList q k f M (times ω) (coins ω)
      (S.toList.mergeSort (fun a b => cmp (a,b))))
    (fun _ => measurable_analysisRunList q k f M times coins ht hc _)
    (fun ω ij => decide (times ω ij.1 ≤ times ω ij.2)) (measurable_time_comparisons times ht)

theorem measurable_analysisBefore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) (u : Ω → ℝ) (hu : Measurable u) :
    MeasurableAnalysisCore (fun ω => analysisBefore q k f M (times ω) (coins ω) S (u ω)) := by
  have hbefore : Measurable (fun ω i => decide (times ω i < u ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (ht i) hu
  exact MeasurableAnalysisCore.select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) ω =>
      analysisRunList q k f M (times ω) (coins ω)
        ((S.toList.mergeSort (fun a b => choice.1 (a,b))).filter choice.2))
    (fun _ => measurable_analysisRunList q k f M times coins ht hc _)
    (fun ω => ((fun ij => decide (times ω ij.1 ≤ times ω ij.2)),
      (fun i => decide (times ω i < u ω))))
    ((measurable_time_comparisons times ht).prodMk hbefore)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonProbes.VoidLaw -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory Set PoissonPrices
open Beyond (unitProbeLaw probeProcessLaw ProbeProcess VoidEvent)
open scoped Classical

variable {n : ℕ}

noncomputable def coreMemory (s : AnalysisCore n) : Memory n := ⟨fun _ => 0, s.1, s.2⟩

theorem measurableHistory_const (h : List (ℝ × Snapshot n)) :
    PoissonPrices.MeasurableHistory (fun _ : ℝ => h) := by
  induction h with
  | nil => exact .nil
  | cons a h ih => exact .cons measurable_const (.const _) ih

def region (q : Parameters) (k : ℕ) (o : Observation n) (s : AnalysisCore n)
    (t : ℝ) : Set ℝ := Ico 0 t ∩ {u | PoissonPrices.eligible q k o (snapshot (coreMemory s) u) u}

theorem historicalEligible_measurable (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) :
    MeasurableSet {u | PoissonPrices.eligible q k o (snapshot (coreMemory s) u) u} :=
  ((measurableHistory_const s.2).lookup measurable_id (.const s.1)).eligible q k o measurable_id

theorem region_measurable (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) : MeasurableSet (region q k o s t) :=
  measurableSet_Ico.inter (historicalEligible_measurable q k o s)

/-- Exact identity with the retrospective PoissonPrices.exposure of the existing ideal policy. -/
theorem region_mass (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    unitProbeLaw.real (region q k o s t) = PoissonPrices.exposure q k o (coreMemory s) t := by
  have hE := historicalEligible_measurable q k o s
  have hR := region_measurable q k o s t
  have hsub : region q k o s t ⊆ Icc 0 1 := by
    intro u hu
    exact ⟨hu.1.1, hu.1.2.le.trans ht1⟩
  have hmass : unitProbeLaw.real (region q k o s t) = volume.real (region q k o s t) := by
    simp only [Beyond.unitProbeLaw, measureReal_def, Measure.restrict_apply hR,
      inter_eq_left.mpr hsub]
  rw [hmass]
  unfold PoissonPrices.exposure
  rw [intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc]
  have heq : (fun u => if PoissonPrices.eligible q k o (snapshot (coreMemory s) u) u then (1 : ℝ) else 0) =
      {u | PoissonPrices.eligible q k o (snapshot (coreMemory s) u) u}.indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp only [indicator_apply, mem_setOf_eq]
  rw [heq, integral_indicator hE]
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hE, region, inter_comm]

noncomputable def processPass (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) (r : ProbeProcess) : Bool :=
  decide (r ∈ VoidEvent (region q k o s t))

theorem measurable_processPass (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) : Measurable (processPass q k o s t) := by
  apply measurable_to_bool
  simpa only [processPass, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.setOf_mem_eq] using
    Beyond.voidEvent_measurable _ (region_measurable q k o s t)

/-- A fresh Poisson process has exactly the ideal coin's attenuation law,
for every fixed history, including the endpoint T=1. -/
theorem processPass_law (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    probeProcessLaw.map (processPass q k o s t) =
      unitProbeLaw.map (fun u => decide (u ≤ Real.exp (-PoissonPrices.exposure q k o (coreMemory s) t))) := by
  let p := Real.exp (-PoissonPrices.exposure q k o (coreMemory s) t)
  have hm := measurable_processPass q k o s t
  have hc : Measurable (fun u : ℝ => decide (u ≤ p)) := by
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using
      measurableSet_le measurable_id (measurable_const (a := p))
  have hp0 : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [← region_mass q k o s t ht ht1]
    exact neg_nonpos.mpr measureReal_nonneg
  apply Beyond.bool_law_eq_of_true
  rw [Measure.map_apply hm (measurableSet_singleton true),
    Measure.map_apply hc (measurableSet_singleton true)]
  simp only [processPass, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.setOf_mem_eq]
  change probeProcessLaw (VoidEvent (region q k o s t)) = unitProbeLaw {u | u ≤ p}
  rw [Beyond.probeProcessLaw, Beyond.poisson_void_probability _ (region_measurable q k o s t),
    region_mass q k o s t ht ht1, Beyond.uniform_coin_probability p hp0 hp1]

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.DecisionModel -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory Finset PoissonPrices
open Beyond (DecisionTree ProbeProcess probeProcessLaw unitProbeLaw decisionTape)
open scoped Classical
variable {n : ℕ}

noncomputable def coreAdvance (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) (pass : Bool) : AnalysisCore n :=
  if s.1.accepted.card < k then
    if raw < q.p then
      let a := {s.1 with scale := max s.1.scale (f {e})}
      (a, [(0,a)])
    else
      let t := (raw-q.p)/(1-q.p)
      if q.T < t then s
      else if PoissonPrices.eligible q k (analysisObservation f e) s.1 t ∧ pass = true then
        let a := {s.1 with
          accepted := insert e s.1.accepted
          count := s.1.count + (if isExempt q (analysisObservation f e) s.1 then 0 else 1)}
        (a, (t,a)::s.2)
      else s
  else s

def Window (q : Parameters) (k : ℕ) (raw : ℝ) (s : AnalysisCore n) : Prop :=
  s.1.accepted.card < k ∧ q.p ≤ raw ∧ (raw-q.p)/(1-q.p) ≤ q.T

noncomputable def processDecision (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) : ProbeProcess → Bool :=
  if Window q k raw s then
    processPass q k (analysisObservation f e) s ((raw-q.p)/(1-q.p))
  else fun _ => false

noncomputable def coinDecision (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) : ℝ → Bool :=
  if Window q k raw s then fun u =>
    decide (u ≤ Real.exp (-PoissonPrices.exposure q k (analysisObservation f e) (coreMemory s) ((raw-q.p)/(1-q.p))))
  else fun _ => false

theorem measurable_processDecision (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) : Measurable (processDecision q k f raw s e) := by
  unfold processDecision
  split
  · exact measurable_processPass _ _ _ _ _
  · exact measurable_const

theorem measurable_coinDecision (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) : Measurable (coinDecision q k f raw s e) := by
  unfold coinDecision
  split
  · apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using measurableSet_le measurable_id (measurable_const (a :=
      Real.exp (-PoissonPrices.exposure q k (analysisObservation f e) (coreMemory s) ((raw-q.p)/(1-q.p)))))
  · exact measurable_const

theorem decision_law (q : Parameters) (k : ℕ) (hq : q.Valid k) (f : Objective n)
    (raw : ℝ) (s : AnalysisCore n) (e : Fin n) :
    probeProcessLaw.map (processDecision q k f raw s e) =
      unitProbeLaw.map (coinDecision q k f raw s e) := by
  unfold processDecision coinDecision
  split
  · rename_i hw
    exact processPass_law q k _ _ _
      (div_nonneg (sub_nonneg.mpr hw.2.1) (by linarith [hq.2.1]))
      (hw.2.2.trans hq.2.2.2.1)
  · simp

noncomputable def processTree (q : Parameters) (k : ℕ) (f : Objective n) (times : Fin n → ℝ) :
    (l : List (Fin n)) → AnalysisCore n → DecisionTree ProbeProcess (Finset (Fin n)) l.length
  | [], s => .leaf s.1.accepted
  | e :: l, s => .node (processDecision q k f (times e) s e)
      (measurable_processDecision q k f (times e) s e)
      (processTree q k f times l (coreAdvance q k f (times e) s e true))
      (processTree q k f times l (coreAdvance q k f (times e) s e false))

noncomputable def coinTree (q : Parameters) (k : ℕ) (f : Objective n) (times : Fin n → ℝ) :
    (l : List (Fin n)) → AnalysisCore n → DecisionTree ℝ (Finset (Fin n)) l.length
  | [], s => .leaf s.1.accepted
  | e :: l, s => .node (coinDecision q k f (times e) s e)
      (measurable_coinDecision q k f (times e) s e)
      (coinTree q k f times l (coreAdvance q k f (times e) s e true))
      (coinTree q k f times l (coreAdvance q k f (times e) s e false))

theorem trees_sameLaw (q : Parameters) (k : ℕ) (hq : q.Valid k) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : AnalysisCore n) :
    DecisionTree.SameLaw probeProcessLaw unitProbeLaw
      (processTree q k f times l s) (coinTree q k f times l s) := by
  induction l generalizing s with
  | nil => exact .leaf _
  | cons e l ih => exact .node (decision_law q k hq f (times e) s e) (ih _) (ih _)

/-- Full adaptive decision law for arbitrary fixed timestamp vectors and
histories. Runner refinements are separate obligations. -/
theorem trees_expectation_eq (q : Parameters) (k : ℕ) (hq : q.Valid k) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : AnalysisCore n) :
    (processTree q k f times l s).expectation probeProcessLaw f =
      (coinTree q k f times l s).expectation unitProbeLaw f :=
  (trees_sameLaw q k hq f times l s).expectation_eq f

theorem coreAdvance_coin (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (e : Fin n) :
    coreAdvance q k f (times e) s e (coinDecision q k f (times e) s e (coins e)) =
      analysisStep q k f times coins s e := by
  unfold coreAdvance coinDecision analysisStep stepAt Window
  dsimp only
  by_cases hc : s.1.accepted.card < k
  · simp only [hc, ite_true, true_and]
    by_cases hp : times e < q.p
    · simp [hp, not_le.mpr hp, analysisObservation, Observation.value]
    · simp only [hp, ite_false, not_lt.mp hp, true_and]
      by_cases ht : q.T < (times e-q.p)/(1-q.p)
      · simp [ht]
      · simp only [ht, ite_false, not_lt.mp ht, ite_true]
        simp only [decide_eq_true_eq]
        split_ifs <;> first | rfl | (simp_all [coreMemory])
  · simp [hc]

theorem coinTree_eval (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (s : AnalysisCore n) :
    (coinTree q k f times l s).eval (decisionTape l coins) =
      (l.foldl (analysisStep q k f times coins) s).1.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [coinTree, DecisionTree.eval, Beyond.decisionTape_cons_zero,
      Beyond.decisionTape_cons_succ, List.foldl_cons]
    by_cases h : coinDecision q k f (times e) s e (coins e) = true
    · simp only [h, ite_true, ih]
      rw [← coreAdvance_coin, h]
    · simp only [h, ite_false, ih]
      rw [← coreAdvance_coin, Bool.eq_false_iff.mpr h]
      simp

noncomputable def processAdvance (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (processes : Fin n → ProbeProcess) (s : AnalysisCore n) (e : Fin n) :=
  coreAdvance q k f (times e) s e (processDecision q k f (times e) s e (processes e))

theorem processTree_eval (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (processes : Fin n → ProbeProcess) (l : List (Fin n)) (s : AnalysisCore n) :
    (processTree q k f times l s).eval (decisionTape l processes) =
      (l.foldl (processAdvance q k f times processes) s).1.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [processTree, DecisionTree.eval, Beyond.decisionTape_cons_zero,
      Beyond.decisionTape_cons_succ, List.foldl_cons, processAdvance]
    by_cases h : processDecision q k f (times e) s e (processes e) = true
    · simp only [h, ite_true, ih]
    · simp only [h, ite_false, ih, Bool.eq_false_iff.mpr h]
      simp

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.CacheSemantics -/
section
namespace SubmodularSecretary.PoissonProbes
open Finset PoissonPrices
open Beyond (VoidEvent)
open scoped Classical
variable {n : ℕ}

/-- Analysis-only embedding of a coherent oracle cache. The implementation
itself builds this cache using only the answers to its explicit queries. -/
noncomputable def encodeSnapshot (f : Objective n) (s : Snapshot n) : CachedSnapshot n :=
  ⟨s, f s.accepted⟩

noncomputable def encode (f : Objective n) (s : AnalysisCore n) : Cache n :=
  ⟨encodeSnapshot f s.1, s.2.map (fun a => (a.1, encodeSnapshot f a.2))⟩

theorem lookup_encode (f : Objective n) (s : AnalysisCore n) (u : ℝ) :
    lookup (encode f s) u = encodeSnapshot f (snapshot (coreMemory s) u) := by
  rcases s with ⟨a, h⟩
  induction h with
  | nil => rfl
  | cons b h ih =>
    by_cases hb : b.1 ≤ u
    · simp [lookup, encode, snapshot, coreMemory, hb]
    · simpa [lookup, encode, snapshot, coreMemory, hb] using ih

theorem cachedEligible_encode (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (e : Fin n) (u : ℝ) :
    cachedEligible q k (encodeSnapshot f s) (f {e}) (f (insert e s.accepted)) u ↔
      PoissonPrices.eligible q k (analysisObservation f e) s u := by
  simp only [cachedEligible, encodeSnapshot, PoissonPrices.eligible, isExempt, analysisObservation_value]
  rfl

theorem cachedEligible_uniform (q : Parameters) (hq : q.variant ≠ .exempt) (k : ℕ)
    (s : CachedSnapshot n) (singleton v u : ℝ) :
    cachedEligible q k s 0 v u ↔ cachedEligible q k s singleton v u := by
  simp [cachedEligible, hq]

theorem probeTest_pass_iff (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (e : Fin n) (t : ℝ) (us : List ℝ) (o : Observation n)
    (ho : Consistent o f) (he : o.current = e) (hs : CoreObserved s o.seen) :
    ((probeTest q k (encode f s) e (f {e}) t us).run o).1 = true ↔
      ∀ u ∈ us, u ∉ region q k (analysisObservation f e) s t := by
  have hi : e ∈ o.seen := he ▸ ho.1
  have hv (u : ℝ) : o.value (insert e (encodeSnapshot f (snapshot (coreMemory s) u)).state.accepted) =
      f (insert e (snapshot (coreMemory s) u).accepted) := by
    apply ho.2
    exact insert_subset hi (snapshot_observed (coreMemory s) o.seen hs.1 hs.2 u)
  induction us with
  | nil => simp [probeTest, QueryProgram.run]
  | cons u us ih =>
    rw [probeTest.eq_def]
    dsimp only
    by_cases hu : 0 ≤ u ∧ u < t
    · rw [if_pos hu]
      simp only [QueryProgram.run]
      rw [lookup_encode, hv u, cachedEligible_encode]
      by_cases hel : PoissonPrices.eligible q k (analysisObservation f e) (snapshot (coreMemory s) u) u
      · simp [hel, QueryProgram.run, region, hu]
      · simp only [hel, ite_false, ih]
        simp [region, hu, hel]
    · simp only [hu, ite_false, ih]
      have hr : u ∉ region q k (analysisObservation f e) s t := by
        intro h
        exact hu h.1
      simpa [hr]

theorem probeTest_processPass (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (e : Fin n) (t : ℝ) (r : Beyond.ProbeProcess) (o : Observation n)
    (ho : Consistent o f) (he : o.current = e) (hs : CoreObserved s o.seen) :
    ((probeTest q k (encode f s) e (f {e}) t
      (List.ofFn (fun j : Fin r.1 => r.2 j))).run o).1 =
        processPass q k (analysisObservation f e) s t r := by
  apply Bool.eq_iff_iff.mpr
  rw [probeTest_pass_iff q k f s e t _ o ho he hs]
  simp only [processPass, decide_eq_true_eq]
  change _ ↔ r.2 ∈ Prod.mk r.1 ⁻¹' VoidEvent _
  rw [Beyond.voidEvent_section]
  constructor
  · intro h j hj
    exact h (r.2 j) (List.mem_ofFn.mpr ⟨⟨j,hj⟩, rfl⟩)
  · intro h u hu
    rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩
    exact h j j.isLt

/-- Uniform prices never inspect the singleton during a historical test. -/
theorem probeTest_uniform (q : Parameters) (hq : q.variant ≠ .exempt) (k : ℕ)
    (s : Cache n) (e : Fin n) (singleton t : ℝ) (us : List ℝ) :
    probeTest q k s e 0 t us = probeTest q k s e singleton t us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [probeTest, cachedEligible, hq, false_and, ite_false, ih]

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.Statements -/
section
namespace SubmodularSecretary.PoissonProbes

/-- `ek:poisson` (using `prop:queries`): "This gives at most 5n+1 queries
for the uniform variant and 6n+1 for the exempt one"; `ek:lem-ledger`
uses "delta_n=(e^3/256)^n". This is exactly the existing W11 implementation
contract: observed-set queries, admissibility, and loss relative to the ideal
policy, without additional hypotheses or a change of parameters. -/
def PoissonProbeImplementation : Prop := PoissonPrices.PoissonProbeImplementation

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.QueryBound -/
section
namespace SubmodularSecretary.PoissonProbes
open Finset PoissonPrices
open scoped Classical
variable {n : ℕ}

theorem finish_randomness (q : Parameters) (s : ProbeMemory n) (e : Fin n)
    (singleton nextValue t : ℝ) (accept : Bool) :
    (finish q s e singleton nextValue t accept).1.processes = s.processes ∧
    (finish q s e singleton nextValue t accept).1.enabled = s.enabled := by
  cases accept <;> simp [finish]

theorem postStep_randomness (q : Parameters) (k : ℕ) (s : ProbeMemory n) (e : Fin n)
    (singleton t : ℝ) (o : Observation n) :
    ((postStep q k s e singleton t).run o).1.1.processes = s.processes ∧
    ((postStep q k s e singleton t).run o).1.1.enabled = s.enabled := by
  unfold postStep
  simp only [QueryProgram.run]
  split
  · simp only [run_bind, QueryProgram.run]
    exact finish_randomness _ _ _ _ _ _ _
  · exact ⟨rfl, rfl⟩

theorem step_randomness (q : Parameters) (k : ℕ) (s : ProbeMemory n) (raw : ℝ)
    (seen accepted : Finset (Fin n)) (e : Fin n) (o : Observation n) :
    ((step q k s raw seen accepted e).run o).1.1.processes = s.processes ∧
    ((step q k s raw seen accepted e).run o).1.1.enabled = s.enabled := by
  unfold step
  split
  · split
    · exact ⟨rfl, rfl⟩
    · dsimp only
      split
      · exact ⟨rfl, rfl⟩
      · split
        · exact postStep_randomness _ _ _ _ _ _ _
        · exact postStep_randomness _ _ _ _ _ _ _
  · exact ⟨rfl, rfl⟩

theorem advance_randomness (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (probePolicy q n k capped).compile) (e : Fin n) :
    (timedAdvance (probePolicy q n k capped).compile k f times s e).memory.1.processes =
      s.memory.1.processes ∧
    (timedAdvance (probePolicy q n k capped).compile k f times s e).memory.1.enabled =
      s.memory.1.enabled := by
  unfold timedAdvance
  split
  · exact step_randomness q k s.memory.1 (times e) (insert e s.seen) s.accepted e
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
  · exact ⟨rfl, rfl⟩

theorem advance_queries (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (probePolicy q n k capped).compile) (e : Fin n) :
    (timedAdvance (probePolicy q n k capped).compile k f times s e).memory.2 ≤
      s.memory.2 + ordinaryQueries q.variant + (s.memory.1.processes e).1 := by
  unfold timedAdvance
  split
  · have h := step_queries q k s.memory.1 (times e) (insert e s.seen) s.accepted e
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
    change s.memory.2 + ((step q k s.memory.1 (times e) (insert e s.seen) s.accepted e).run
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)).2 ≤ _
    omega
  · dsimp only
    omega

theorem fold_queries (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (probePolicy q n k capped).compile) :
    (l.foldl (timedAdvance (probePolicy q n k capped).compile k f times) s).memory.2 ≤
      s.memory.2 + ordinaryQueries q.variant*l.length +
        (l.map (fun i => (s.memory.1.processes i).1)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons]
    have h := ih (timedAdvance (probePolicy q n k capped).compile k f times s e)
    rw [(advance_randomness q k capped f times s e).1] at h
    have ha := advance_queries q k capped f times s e
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega

theorem fold_disabled (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (probePolicy q n k capped).compile) (hs : s.memory.1.enabled = false) :
    (l.foldl (timedAdvance (probePolicy q n k capped).compile k f times) s).memory = s.memory := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih _ ((advance_randomness q k capped f times s e).2.trans hs)]
    simp only [timedAdvance]
    split
    · simp [QueryPolicy.compile, probePolicy, step, hs, QueryProgram.run]
    · rfl

/-- Sure cap for every objective, every private seed, and all real timestamp
vectors (including ties and timestamps outside [0,1]). -/
theorem probePolicy_queryBound (q : Parameters) (n k : ℕ) :
    (probePolicy q n k true).QueryBound k (queryLimit q.variant n) := by
  intro f seed times
  let s : TimedState (probePolicy q n k true).compile :=
    ⟨(initial true seed (f ∅), 1), ∅, ∅⟩
  change ((timedArrivals univ times).foldl
    (timedAdvance (probePolicy q n k true).compile k f times) s).memory.2 ≤ _
  by_cases h : (∑ i, (seed i).1) ≤ 4*n
  · have hb := fold_queries q k true f times (timedArrivals univ times) s
    have hsum : ((timedArrivals univ times).map (fun i => (seed i).1)).sum = ∑ i, (seed i).1 := by
      unfold timedArrivals
      rw [List.Perm.sum_eq ((List.mergeSort_perm _ _).map _)]
      simp
    change ((timedArrivals univ times).foldl
      (timedAdvance (probePolicy q n k true).compile k f times) s).memory.2 ≤
        1 + ordinaryQueries q.variant*(timedArrivals univ times).length +
          ((timedArrivals univ times).map (fun i => (seed i).1)).sum at hb
    rw [hsum] at hb
    have hlen : (timedArrivals (univ : Finset (Fin n)) times).length = n := by
      simp [timedArrivals]
    rw [hlen] at hb
    cases hv : q.variant <;> simp [ordinaryQueries, hv] at hb <;>
      simp [queryLimit, hv] <;> omega
  · have hs : s.memory.1.enabled = false := by simp [s, initial, h]
    rw [fold_disabled q k true f times _ s hs]
    change 1 ≤ queryLimit q.variant n
    unfold queryLimit
    split <;> omega

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.Execution -/
section
namespace SubmodularSecretary.PoissonProbes
open Finset PoissonPrices
open scoped Classical
variable {n : ℕ}

theorem postStep_uniform (q : Parameters) (hq : q.variant ≠ .exempt) (k : ℕ)
    (s : ProbeMemory n) (e : Fin n) (singleton t : ℝ) :
    postStep q k s e 0 t = postStep q k s e singleton t := by
  unfold postStep
  congr 1
  funext v
  rw [cachedEligible_uniform q hq k _ singleton]
  rw [probeTest_uniform q hq k _ _ singleton]
  simp only [finish, hq, false_and, ite_false]

theorem postStep_run (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (seed : Seed n) (enabled : Bool) (e : Fin n) (t : ℝ)
    (o : Observation n) (ho : Consistent o f) (he : o.current = e)
    (hs : CoreObserved s o.seen) :
    ((postStep q k ⟨encode f s, seed, enabled⟩ e (f {e}) t).run o).1 =
      if PoissonPrices.eligible q k (analysisObservation f e) s.1 t then
        finish q ⟨encode f s, seed, enabled⟩ e (f {e}) (f (insert e s.1.accepted)) t
          (processPass q k (analysisObservation f e) s t (seed e))
      else (⟨encode f s, seed, enabled⟩, false) := by
  have hi : e ∈ o.seen := he ▸ ho.1
  have hv : o.value (insert e s.1.accepted) = f (insert e s.1.accepted) :=
    ho.2 _ (insert_subset hi hs.1)
  have hv' : o.value (insert e (encode f s).current.state.accepted) = f (insert e s.1.accepted) := hv
  have hel : cachedEligible q k (encode f s).current (f {e}) (f (insert e s.1.accepted)) t ↔
      PoissonPrices.eligible q k (analysisObservation f e) s.1 t := cachedEligible_encode q k f s.1 e t
  simp only [postStep, QueryProgram.run, hv', hel]
  split
  · simp only [run_bind, QueryProgram.run]
    rw [probeTest_processPass q k f s e t (seed e) o ho he hs]
  · rfl

/-- Exact cache refinement for every enabled arrival with consistent observed
oracle answers. No distributional or objective assumptions are used. -/
theorem step_cache (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (seed : Seed n) (e : Fin n) (raw : ℝ)
    (seen accepted : Finset (Fin n)) (o : Observation n)
    (ho : Consistent o f) (he : o.current = e) (hs : CoreObserved s o.seen)
    (hcap : s.1.accepted.card < k) :
    ((step q k ⟨encode f s, seed, true⟩ raw seen accepted e).run o).1.1.cache =
      encode f (coreAdvance q k f raw s e
        (processDecision q k f raw s e (seed e))) := by
  have hi : e ∈ o.seen := he ▸ ho.1
  have hv : o.value {e} = f {e} := ho.2 _ (singleton_subset_iff.mpr hi)
  unfold step coreAdvance processDecision Window
  simp only [Bool.true_eq, ite_true, hcap, true_and]
  by_cases hp : raw < q.p
  · simp [hp, QueryProgram.run, hv, encode, encodeSnapshot]
  · simp only [hp, ite_false, not_lt.mp hp, true_and]
    by_cases ht : q.T < (raw-q.p)/(1-q.p)
    · simp [ht, QueryProgram.run]
    · simp only [ht, ite_false, not_lt.mp ht, ite_true]
      have hpost := postStep_run q k f s seed true e ((raw-q.p)/(1-q.p)) o ho he hs
      by_cases hvar : q.variant = .exempt
      · simp only [hvar, ite_true, QueryProgram.run, hv]
        rw [hpost]
        split <;> simp_all only [finish, encode, encodeSnapshot, isExempt, analysisObservation_value]
        all_goals split <;> simp_all [encode, encodeSnapshot] <;> rfl
      · simp only [hvar, ite_false]
        rw [postStep_uniform q hvar k _ e (f {e}), hpost]
        split <;> simp_all only [finish, encode, encodeSnapshot, isExempt, analysisObservation_value]
        all_goals split <;> simp_all [encode, encodeSnapshot] <;> rfl


theorem finish_accepted (q : Parameters) (s : ProbeMemory n) (e : Fin n)
    (singleton nextValue t : ℝ) (accept : Bool) :
    (finish q s e singleton nextValue t accept).1.cache.current.state.accepted =
      if (finish q s e singleton nextValue t accept).2 then
        insert e s.cache.current.state.accepted else s.cache.current.state.accepted := by
  cases accept <;> rfl

theorem postStep_accepted (q : Parameters) (k : ℕ) (s : ProbeMemory n) (e : Fin n)
    (singleton t : ℝ) (o : Observation n) :
    ((postStep q k s e singleton t).run o).1.1.cache.current.state.accepted =
      if ((postStep q k s e singleton t).run o).1.2 then
        insert e s.cache.current.state.accepted else s.cache.current.state.accepted := by
  unfold postStep
  simp only [QueryProgram.run]
  split
  · simp only [run_bind, QueryProgram.run]
    exact finish_accepted _ _ _ _ _ _ _
  · rfl

theorem step_accepted (q : Parameters) (k : ℕ) (s : ProbeMemory n) (raw : ℝ)
    (seen accepted : Finset (Fin n)) (e : Fin n) (o : Observation n) :
    ((step q k s raw seen accepted e).run o).1.1.cache.current.state.accepted =
      if ((step q k s raw seen accepted e).run o).1.2 then
        insert e s.cache.current.state.accepted else s.cache.current.state.accepted := by
  unfold step
  split
  · split
    · rfl
    · dsimp only
      split
      · rfl
      · split
        · exact postStep_accepted _ _ _ _ _ _ _
        · exact postStep_accepted _ _ _ _ _ _ _
  · rfl

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.Regularity -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory Finset PoissonPrices
open Beyond (ProbeProcess)
open scoped Classical
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_processPass_joint (q : Parameters) (k : ℕ) (o : Observation n)
    (s : Ω → AnalysisCore n) (hs : MeasurableAnalysisCore s)
    (t : Ω → ℝ) (ht : Measurable t) (r : Ω → ProbeProcess) (hr : Measurable r) :
    Measurable (fun ω => processPass q k o (s ω) (t ω) (r ω)) := by
  classical
  have hpoint (j : ℕ) : Measurable (fun ω => (r ω).2 j) := (measurable_pi_apply j).comp hr.snd
  have hregion (j : ℕ) : MeasurableSet {ω | (r ω).2 j ∈ region q k o (s ω) (t ω)} :=
    ((measurableSet_le measurable_const (hpoint j)).inter
      (measurableSet_lt (hpoint j) ht)).inter
      ((hs.history.lookup (hpoint j) hs.current).eligible q k o (hpoint j))
  have hall : MeasurableSet {ω | ∀ j : ℕ, j < (r ω).1 →
      (r ω).2 j ∉ region q k o (s ω) (t ω)} := by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_lt measurable_const hr.fst).imp (hregion j).compl
  apply measurable_to_bool
  have he : (fun ω => processPass q k o (s ω) (t ω) (r ω)) ⁻¹' {true} =
      {ω | ∀ j : ℕ, j < (r ω).1 → (r ω).2 j ∉ region q k o (s ω) (t ω)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, processPass, decide_eq_true_eq]
    change (r ω).2 ∈ Prod.mk (r ω).1 ⁻¹' Beyond.VoidEvent (region q k o (s ω) (t ω)) ↔ _
    rw [Beyond.voidEvent_section]
    rfl
  rw [he]
  exact hall

theorem measurable_processDecision_joint (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : Ω → ℝ) (hraw : Measurable raw) (s : Ω → AnalysisCore n)
    (hs : MeasurableAnalysisCore s) (e : Fin n) (r : Ω → ProbeProcess) (hr : Measurable r) :
    Measurable (fun ω => processDecision q k f (raw ω) (s ω) e (r ω)) := by
  classical
  have ht : Measurable (fun ω => (raw ω-q.p)/(1-q.p)) :=
    (hraw.sub measurable_const).div_const _
  have hcard := (Measurable.of_discrete : Measurable (fun a : Finset (Fin n) => a.card)).comp
    hs.current.accepted
  have hw : MeasurableSet {ω | Window q k (raw ω) (s ω)} :=
    (measurableSet_lt hcard measurable_const).inter
      ((measurableSet_le measurable_const hraw).inter (measurableSet_le ht measurable_const))
  simp only [processDecision, ite_apply]
  exact Measurable.ite hw (measurable_processPass_joint q k (analysisObservation f e) s hs _ ht r hr) measurable_const

theorem measurable_coreAdvance (q : Parameters) (k : ℕ) (f : Objective n)
    (raw : Ω → ℝ) (hraw : Measurable raw) (s : Ω → AnalysisCore n)
    (hs : MeasurableAnalysisCore s) (e : Fin n) (pass : Ω → Bool) (hp : Measurable pass) :
    MeasurableAnalysisCore (fun ω => coreAdvance q k f (raw ω) (s ω) e (pass ω)) := by
  classical
  let t := fun ω => (raw ω-q.p)/(1-q.p)
  have ht : Measurable t := (hraw.sub measurable_const).div_const _
  have hcard := (Measurable.of_discrete : Measurable (fun a : Finset (Fin n) => a.card)).comp
    hs.current.accepted
  have hsample : PoissonPrices.MeasurableSnapshot (fun ω => {(s ω).1 with scale := max (s ω).1.scale (f {e})}) :=
    ⟨hs.current.accepted, hs.current.scale.max measurable_const, hs.current.count⟩
  have haccept : PoissonPrices.MeasurableSnapshot (fun ω => {(s ω).1 with
      accepted := insert e (s ω).1.accepted
      count := (s ω).1.count + (if isExempt q (analysisObservation f e) (s ω).1 then 0 else 1)}) :=
    ⟨(Measurable.of_discrete : Measurable (fun a : Finset (Fin n) => insert e a)).comp hs.current.accepted,
      hs.current.scale, hs.current.count.add
        (Measurable.ite (hs.current.exempt q _) measurable_const measurable_const)⟩
  exact MeasurableAnalysisCore.ite (measurableSet_lt hcard measurable_const)
    (.ite (measurableSet_lt hraw measurable_const)
      ⟨hsample, .cons measurable_const hsample .nil⟩
      (.ite (measurableSet_lt measurable_const ht) hs
        (.ite (p := fun ω => PoissonPrices.eligible q k (analysisObservation f e) (s ω).1 (t ω) ∧ pass ω = true)
          ((hs.current.eligible q k (analysisObservation f e) ht).inter (hp (measurableSet_singleton true)))
          ⟨haccept, .cons ht haccept hs.history⟩ hs))) hs

theorem measurable_processFold (q : Parameters) (k : ℕ) (f : Objective n)
    (times : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun ω => times ω i))
    (r : Ω → Fin n → ProbeProcess) (hr : ∀ i, Measurable (fun ω => r ω i))
    (l : List (Fin n)) (s : Ω → AnalysisCore n) (hs : MeasurableAnalysisCore s) :
    MeasurableAnalysisCore (fun ω => l.foldl (processAdvance q k f (times ω) (r ω)) (s ω)) := by
  classical
  induction l generalizing s with
  | nil => exact hs
  | cons e l ih =>
    exact ih _ (measurable_coreAdvance q k f _ (ht e) s hs e _
      (measurable_processDecision_joint q k f _ (ht e) s hs e _ (hr e)))

noncomputable def processOutput (q : Parameters) (n k : ℕ) (f : Objective n)
    (seed : (Fin n → ℝ) × (Fin n → ProbeProcess)) : Finset (Fin n) :=
  ((timedArrivals univ seed.1).foldl (processAdvance q k f seed.1 seed.2)
    (analysisInitial 0)).1.accepted

theorem measurable_processOutput (q : Parameters) (n k : ℕ) (f : Objective n) :
    Measurable (processOutput q n k f) := by
  classical
  let run (cmp : (Fin n × Fin n) → Bool) (seed : (Fin n → ℝ) × (Fin n → ProbeProcess)) :=
    (univ.toList.mergeSort (fun a b => cmp (a,b))).foldl
      (processAdvance q k f seed.1 seed.2) (analysisInitial 0)
  have hr (cmp) : MeasurableAnalysisCore (run cmp) :=
    measurable_processFold q k f Prod.fst (fun _ => by fun_prop) Prod.snd (fun _ => by fun_prop)
      _ _ ⟨.const _, .cons measurable_const (.const _) .nil⟩
  exact (MeasurableAnalysisCore.select run hr
    (fun seed ij => decide (seed.1 ij.1 ≤ seed.1 ij.2))
    (measurable_time_comparisons Prod.fst (fun _ => by fun_prop))).current.accepted

noncomputable def seedLaw (n : ℕ) : Measure (Fin n → ProbeProcess) :=
  Measure.pi (fun _ => Beyond.probeProcessLaw)

instance seedLaw_probability (n : ℕ) : IsProbabilityMeasure (seedLaw n) := by
  classical
  unfold seedLaw
  infer_instance

instance clocks_probability (n : ℕ) : IsProbabilityMeasure (uniformClocks n) := by
  classical
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => Beyond.unitProbeLaw))
  infer_instance

theorem integrable_finite_output {Ξ : Type*} [MeasurableSpace Ξ] (law : Measure Ξ)
    [IsProbabilityMeasure law] (f : Objective n) (out : Ξ → Finset (Fin n))
    (ho : Measurable out) : Integrable (fun ω => f (out ω)) law := by
  classical
  have hf : Integrable f (law.map out) := by
    have h : IntegrableOn f Set.univ (law.map out) := IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hf.aestronglyMeasurable ho.aemeasurable).mp hf

theorem processOutput_integrable (q : Parameters) (n k : ℕ) (f : Objective n) :
    Integrable (fun seed => f (processOutput q n k f seed)) ((uniformClocks n).prod (seedLaw n)) :=
  integrable_finite_output _ f _ (measurable_processOutput q n k f)

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.Runner -/
section
namespace SubmodularSecretary.PoissonProbes
open Finset PoissonPrices
open scoped Classical
variable {n : ℕ}

theorem coreAdvance_observed (q : Parameters) (k : ℕ) (f : Objective n) (raw : ℝ)
    (s : AnalysisCore n) (e : Fin n) (pass : Bool) (Q : Finset (Fin n))
    (hs : CoreObserved s Q) (he : e ∈ Q) :
    CoreObserved (coreAdvance q k f raw s e pass) Q := by
  unfold coreAdvance
  dsimp only
  split_ifs <;> simp_all [CoreObserved, Finset.insert_subset]
  all_goals exact hs.2

structure Corresponds (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n) (seed : Seed n)
    (s : TimedState (probePolicy q n k capped).compile) (r : AnalysisCore n) : Prop where
  cache : s.memory.1.cache = encode f r
  processes : s.memory.1.processes = seed
  enabled : s.memory.1.enabled = true
  accepted : r.1.accepted = s.accepted
  observed : CoreObserved r s.seen

theorem Corresponds.advance (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ)
    (s : TimedState (probePolicy q n k capped).compile) (r : AnalysisCore n)
    (h : Corresponds q k capped f seed s r) (e : Fin n) :
    Corresponds q k capped f seed
      (timedAdvance (probePolicy q n k capped).compile k f times s e)
      (processAdvance q k f times seed r e) := by
  let o : Observation n := ⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩
  have ho : Consistent o f := by
    refine ⟨mem_insert_self _ _, ?_⟩
    intro S hS
    exact congrArg f (inter_eq_left.mpr hS)
  have hobs : CoreObserved r o.seen :=
    ⟨h.observed.1.trans (subset_insert _ _),
      fun a ha => (h.observed.2 a ha).trans (subset_insert _ _)⟩
  have hm : s.memory.1 = (⟨encode f r, seed, true⟩ : ProbeMemory n) := by
    calc
      s.memory.1 = ⟨s.memory.1.cache, s.memory.1.processes, s.memory.1.enabled⟩ := rfl
      _ = _ := by rw [h.cache, h.processes, h.enabled]
  have hrand := advance_randomness q k capped f times s e
  have hobs' : CoreObserved (processAdvance q k f times seed r e) (insert e s.seen) :=
    coreAdvance_observed q k f _ _ _ _ _ hobs (mem_insert_self _ _)
  by_cases hc : s.accepted.card < k
  · have hcr : r.1.accepted.card < k := h.accepted ▸ hc
    have hcache := step_cache q k f r seed e (times e) o.seen s.accepted o ho rfl hobs hcr
    have hacc := step_accepted q k s.memory.1 (times e) o.seen s.accepted e o
    have hcurrent : s.memory.1.cache.current.state.accepted = s.accepted := by
      rw [h.cache]
      exact h.accepted
    refine ⟨?_, hrand.1.trans h.processes, hrand.2.trans h.enabled, ?_, ?_⟩
    · simpa only [timedAdvance, hc, ite_true, QueryPolicy.compile, probePolicy, hm, o, processAdvance] using hcache
    · have ht : ((step q k s.memory.1 (times e) o.seen s.accepted e).run o).1.1.cache =
          encode f (processAdvance q k f times seed r e) := by
        simpa only [hm, processAdvance] using hcache
      rw [ht, hcurrent] at hacc
      simp only [encode, encodeSnapshot] at hacc
      simp only [timedAdvance, hc, ite_true, QueryPolicy.compile, probePolicy]
      convert hacc using 1
      rfl
    · simpa only [timedAdvance, hc, ite_true] using hobs'
  · have hcr : ¬r.1.accepted.card < k := by simpa only [h.accepted] using hc
    have heq : processAdvance q k f times seed r e = r := by
      simp [processAdvance, coreAdvance, hcr]
    rw [heq]
    refine ⟨?_, hrand.1.trans h.processes, hrand.2.trans h.enabled, ?_, ?_⟩
    · simpa only [timedAdvance, hc, ite_false] using h.cache
    · simpa only [timedAdvance, hc, ite_false] using h.accepted
    · simpa only [timedAdvance, hc, ite_false, o] using hobs

theorem Corresponds.fold (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (probePolicy q n k capped).compile) (r : AnalysisCore n)
    (h : Corresponds q k capped f seed s r) :
    Corresponds q k capped f seed
      (l.foldl (timedAdvance (probePolicy q n k capped).compile k f times) s)
      (l.foldl (processAdvance q k f times seed) r) := by
  induction l generalizing s r with
  | nil => exact h
  | cons e l ih => exact ih _ _ (h.advance q k capped f seed times s r e)

/-- Pathwise equality between the actual counted implementation and the
analysis process execution, whenever the private precheck enables the policy. -/
theorem output_eq_processOutput (q : Parameters) (n k : ℕ) (capped : Bool)
    (f : Objective n) (seed : Seed n) (times : Fin n → ℝ)
    (hen : (initial capped seed (f ∅)).enabled = true) :
    (probePolicy q n k capped).output k f seed times = processOutput q n k f (times,seed) := by
  have hinit : Corresponds q k capped f seed
      (⟨((initial capped seed (f ∅)), 1), ∅, ∅⟩ : TimedState (probePolicy q n k capped).compile)
      (analysisInitial 0) := by
    refine ⟨rfl, rfl, hen, rfl, ?_⟩
    simp [CoreObserved, analysisInitial]
  exact (hinit.fold q k capped f seed times (timedArrivals univ times) _ _).accepted.symm

/-- Unlimited probes exactly implement the adaptive process core. -/
theorem unlimited_output (q : Parameters) (n k : ℕ) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) :
    (probePolicy q n k false).output k f seed times = processOutput q n k f (times,seed) :=
  output_eq_processOutput q n k false f seed times (by simp [initial])

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonPrices.Admissibility -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

structure MeasurableRunState {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {q : Parameters}
    (s : Ω → TimedState (policy q n k)) : Prop where
  memory : MeasurableMemory (fun ω => (s ω).memory)
  seen : Measurable (fun ω => (s ω).seen)
  accepted : Measurable (fun ω => (s ω).accepted)

theorem MeasurableRunState.ite {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {q : Parameters}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {s r : Ω → TimedState (policy q n k)} (hs : MeasurableRunState s) (hr : MeasurableRunState r) :
    MeasurableRunState (fun ω => if p ω then s ω else r ω) := by
  constructor
  · have heq : (fun ω => (if p ω then s ω else r ω).memory) =
        (fun ω => if p ω then (s ω).memory else (r ω).memory) := by
      funext ω
      split_ifs <;> rfl
    rw [heq]
    exact MeasurableMemory.ite hp hs.memory hr.memory
  · simpa only [apply_ite] using Measurable.ite hp hs.seen hr.seen
  · simpa only [apply_ite] using Measurable.ite hp hs.accepted hr.accepted

theorem MeasurableRunState.advance {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ} {q : Parameters}
    {s : Ω → TimedState (policy q n k)} (hs : MeasurableRunState s)
    (f : Objective n) (times : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun ω => times ω i))
    (e : Fin n) :
    MeasurableRunState (fun ω => timedAdvance (policy q n k) k f (times ω) (s ω) e) := by
  let obs (v : Finset (Fin n) × Finset (Fin n)) : Observation n :=
    ⟨insert e v.1, v.2, e, fun S => f S.val⟩
  let out (v : Finset (Fin n) × Finset (Fin n)) (ω : Ω) :=
    step q k (s ω).memory (times ω e) (obs v)
  let H (g : Ω → Memory n × Bool) : Prop :=
    MeasurableMemory (fun ω => (g ω).1) ∧ Measurable (fun ω => (g ω).2)
  have houts (v) : H (out v) := measurable_step q k (obs v) _ hs.memory _ (ht e)
  have hbranch : ∀ (p : Ω → Prop) [DecidablePred p], MeasurableSet {ω | p ω} →
      ∀ g h, H g → H h → H (fun ω => if p ω then g ω else h ω) := by
    intro p inst hp g h hg hh
    constructor
    · simpa only [apply_ite] using MeasurableMemory.ite hp hg.1 hh.1
    · simpa only [apply_ite] using Measurable.ite hp hg.2 hh.2
  let selected (ω : Ω) := out ((s ω).seen, (s ω).accepted) ω
  have hsel : H selected := finite_select H hbranch out houts (out (∅,∅)) (houts _)
    (fun ω => ((s ω).seen,(s ω).accepted)) (hs.seen.prodMk hs.accepted)
  have hcap : MeasurableSet {ω | (s ω).accepted.card < k} :=
    measurableSet_lt ((Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => A.card)).comp hs.accepted)
      measurable_const
  have haccept : MeasurableSet {ω | (selected ω).2 = true} := hsel.2 (measurableSet_singleton true)
  have hins : Measurable (fun ω => insert e (s ω).accepted) :=
    (Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => insert e A)).comp hs.accepted
  constructor
  · have heq : (fun ω => (timedAdvance (policy q n k) k f (times ω) (s ω) e).memory) =
        (fun ω => if (s ω).accepted.card < k then (selected ω).1 else (s ω).memory) := by
      funext ω
      simp only [timedAdvance, policy, selected, out, obs]
      split_ifs <;> rfl
    rw [heq]
    exact MeasurableMemory.ite hcap hsel.1 hs.memory
  · convert (Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => insert e A)).comp hs.seen using 1
    funext ω
    simp only [timedAdvance]
    split_ifs <;> rfl
  · convert Measurable.ite hcap (Measurable.ite haccept hins hs.accepted) hs.accepted using 1
    funext ω
    simp only [timedAdvance, policy, selected, out, obs]
    split_ifs <;> simp_all
    all_goals infer_instance

theorem measurable_runList (q : Parameters) (n k : ℕ) (f : Objective n) (l : List (Fin n)) :
    MeasurableRunState (fun seed : PricingSeed n =>
      timedRunList (policy q n k) k f seed.2 seed.1 l) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hcoins (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  have aux : ∀ (l : List (Fin n)) (s : PricingSeed n → TimedState (policy q n k)),
      MeasurableRunState s → MeasurableRunState
        (fun seed => l.foldl (timedAdvance (policy q n k) k f seed.1) (s seed)) := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons e l ih => intro s hs; exact ih _ (hs.advance f Prod.fst ht e)
  apply aux
  exact ⟨⟨hcoins, .const _, .cons measurable_const (.const _) .nil⟩,
    measurable_const, measurable_const⟩

/-- The actual restricted-oracle timestamp output is measurable for every
objective; no consistency or stochastic regularity assumptions are needed. -/
theorem measurable_output (q : Parameters) (n k : ℕ) (f : Objective n) :
    Measurable (output q n k f) := by
  let run (cmp : (Fin n × Fin n) → Bool) (seed : PricingSeed n) :=
    timedRunList (policy q n k) k f seed.2 seed.1
      (univ.toList.mergeSort (fun a b => cmp (a,b)))
  have hr (cmp) : MeasurableRunState (run cmp) := measurable_runList q n k f _
  have h := finite_select MeasurableRunState
    (fun p _ hp s r hs hr => MeasurableRunState.ite hp hs hr)
    run hr (run (fun _ => false)) (hr (fun _ => false))
    (fun seed : PricingSeed n => fun ij : Fin n × Fin n => decide (seed.1 ij.1 ≤ seed.1 ij.2))
    (measurable_time_comparisons Prod.fst (fun i => by fun_prop))
  exact h.accepted

/-- Admissibility of both ideal PoissonPrice variants, for all parameters and
all objectives. This is independent of the still-open performance guarantee. -/
theorem policy_admissible (q : Parameters) (n k : ℕ) : Admissible q n k := by
  haveI := pricingLaw_probability n
  intro f
  have hg : Integrable f ((pricingLaw n).map (output q n k f)) := by
    have h : IntegrableOn f Set.univ ((pricingLaw n).map (output q n k f)) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable (measurable_output q n k f).aemeasurable).mp hg

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonProbes.ExecutionLaw -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory Finset PoissonPrices
open Beyond (DecisionTree decisionTape)
open scoped Classical
variable {n : ℕ}

theorem fullTape_preserving {α : Type} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    MeasurePreserving (decisionTape l)
      (Measure.pi (fun _ : Fin n => μ)) (Measure.pi (fun _ : Fin l.length => μ)) := by
  let e : Fin l.length ≃ Fin n := Equiv.ofBijective l.get
    ⟨hl.injective_get, fun i => List.mem_iff_get.mp (hall i)⟩
  have h := measurePreserving_piCongrLeft (fun _ : Fin l.length => μ) e.symm
  convert h using 1
  funext seeds j
  simp [decisionTape, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  rfl

theorem fullTape_integral {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (l : List (Fin n)) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (tree : DecisionTree α (Finset (Fin n)) l.length) (f : Objective n) :
    (∫ seeds, f (tree.eval (decisionTape l seeds)) ∂Measure.pi (fun _ : Fin n => μ)) =
      tree.expectation μ f :=
  preserving_integral (fullTape_preserving μ l hl hall) _
    (tree.integrable_eval μ f).aestronglyMeasurable

theorem ideal_output_core (q : Parameters) (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    PoissonPrices.output q n k f seed =
      ((timedArrivals univ seed.1).foldl (analysisStep q k f seed.1 seed.2)
        (analysisInitial 0)).1.accepted := by
  have hc := runList_consistent q k f seed.1 seed.2 (timedArrivals univ seed.1)
  have he := runList_analysisCore q k f seed.1 seed.2 (timedArrivals univ seed.1)
  calc
    _ = (executionCore q k (timedRunList (policy q n k) k f seed.2 seed.1
        (timedArrivals univ seed.1))).1.accepted := hc.1.symm
    _ = _ := congrArg (fun s : AnalysisCore n => s.1.accepted) he

/-- Exact expectation equality for the unlimited process execution, including
all adaptive history dependence and the independent random arrival clocks. -/
theorem processOutput_value (q : Parameters) (n k : ℕ) (hq : q.Valid k) (f : Objective n) :
    (∫ seed, f (processOutput q n k f seed) ∂(uniformClocks n).prod (seedLaw n)) =
      value q n k f := by
  rw [integral_prod _ (processOutput_integrable q n k f)]
  unfold value
  rw [show pricingLaw n = (uniformClocks n).prod (uniformClocks n) from rfl,
    integral_prod _ (policy_admissible q n k f)]
  apply integral_congr_ae
  filter_upwards [] with times
  let l := timedArrivals (univ : Finset (Fin n)) times
  have hl : l.Nodup := timedArrivals_nodup _ _
  have hall : ∀ i, i ∈ l := fun i => (mem_timedArrivals _ _ _).mpr (mem_univ _)
  simp_rw [processOutput, ← processTree_eval, ideal_output_core, ← coinTree_eval]
  change (∫ r, f ((processTree q k f times l (analysisInitial 0)).eval (decisionTape l r))
      ∂Measure.pi (fun _ : Fin n => Beyond.probeProcessLaw)) =
    ∫ r, f ((coinTree q k f times l (analysisInitial 0)).eval (decisionTape l r))
      ∂Measure.pi (fun _ : Fin n => Beyond.unitProbeLaw)
  rw [fullTape_integral _ l hl hall, fullTape_integral _ l hl hall]
  exact trees_expectation_eq q k hq f times l _

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.CountTail -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory ProbabilityTheory Beyond
open scoped NNReal

/-- Generating function at four for a rate-one Poisson variable. -/
theorem poisson_four_hasSum :
    HasSum (fun m : ℕ => Real.exp (-1) / (m.factorial : ℝ) * 4^m)
      (Real.exp 3) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (4 : ℝ)).mul_left (Real.exp (-1))
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1 <;> first | (ext m; ring) | norm_num

theorem poisson_four_integrable :
    Integrable (fun m : ℕ => (4 : ℝ)^m) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)]
    using poisson_four_hasSum.summable

theorem poisson_four_integral :
    (∫ m : ℕ, (4 : ℝ)^m ∂poissonMeasure 1) = Real.exp 3 := by
  rw [integral_poissonMeasure]
  simpa using poisson_four_hasSum.tsum_eq

theorem totalProbes_four_integrable (n : ℕ) :
    Integrable (fun counts => (4 : ℝ)^(totalProbes counts)) (probeCountLaw n) := by
  simpa only [totalProbes, probeCountLaw, ← Finset.prod_pow_eq_pow_sum] using
    Integrable.fintype_prod (μ := fun _ : Fin n => poissonMeasure 1)
      (fun _ : Fin n => poisson_four_integrable)

theorem totalProbes_four_integral (n : ℕ) :
    (∫ counts, (4 : ℝ)^(totalProbes counts) ∂probeCountLaw n) = (Real.exp 3)^n := by
  simp only [probeCountLaw, totalProbes, ← Finset.prod_pow_eq_pow_sum]
  rw [integral_fintype_prod_eq_prod]
  simp only [poisson_four_integral, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exact loss coefficient needed by `ek:poisson`, for the actual
independent rate-one probe counts; no numerical or native evaluation. -/
theorem totalProbes_quadruple_tail (n : ℕ) :
    (probeCountLaw n).real {counts | 4*n < totalProbes counts} ≤
      PoissonPrices.probeLoss n := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := probeCountLaw n)
    (ae_of_all _ (fun counts => pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (totalProbes counts)))
    (totalProbes_four_integrable n) ((4 : ℝ)^(4*n))
  rw [totalProbes_four_integral] at h
  have hs : {counts : Fin n → ℕ | 4*n < totalProbes counts} ⊆
      {counts | (4 : ℝ)^(4*n) ≤ 4^(totalProbes counts)} := by
    intro counts hc
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_of_lt hc)
  have hm := measureReal_mono (μ := probeCountLaw n) hs
  have hp : 0 < (4 : ℝ)^(4*n) := by positivity
  have hb : (probeCountLaw n).real {counts | 4*n < totalProbes counts} ≤
      (Real.exp 3)^n / (4 : ℝ)^(4*n) := by
    apply (le_div_iff₀ hp).mpr
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hm hp.le).trans h
  apply hb.trans_eq
  simp only [PoissonPrices.probeLoss, div_pow, pow_mul]
  norm_num

end SubmodularSecretary.PoissonProbes
end

/-! ## PoissonProbes.Implementation -/
section
namespace SubmodularSecretary.PoissonProbes
open MeasureTheory Finset PoissonPrices
open scoped Classical
variable {n : ℕ}

def Good (seed : Seed n) : Prop := (∑ i, (seed i).1) ≤ 4*n

theorem measurable_good (n : ℕ) : MeasurableSet {seed : Seed n | Good seed} := by
  unfold Good
  exact measurableSet_le (by fun_prop) measurable_const

theorem disabled_accepted (q : Parameters) (k : ℕ) (capped : Bool) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (probePolicy q n k capped).compile) (hs : s.memory.1.enabled = false) :
    (l.foldl (timedAdvance (probePolicy q n k capped).compile k f times) s).accepted = s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih _ ((advance_randomness q k capped f times s e).2.trans hs)]
    simp only [timedAdvance]
    split
    · simp [QueryPolicy.compile, probePolicy, step, hs, QueryProgram.run]
    · rfl

theorem capped_output (q : Parameters) (n k : ℕ) (f : Objective n)
    (seed : Seed n) (times : Fin n → ℝ) :
    (probePolicy q n k true).output k f seed times =
      if Good seed then processOutput q n k f (times,seed) else ∅ := by
  by_cases hg : Good seed
  · rw [if_pos hg]
    exact output_eq_processOutput q n k true f seed times (by simpa [initial, Good] using hg)
  · rw [if_neg hg]
    exact disabled_accepted q k true f times _ _ (by simpa [QueryPolicy.compile, probePolicy, initial, Good] using hg)

/-- Integrability of the actual counted implementation for every objective. -/
theorem probePolicy_admissible (q : Parameters) (n k : ℕ) :
    (probePolicy q n k true).Admissible (seedLaw n) k := by
  intro f
  apply integrable_finite_output
  have he : (fun seed : (Fin n → ℝ) × Seed n => (probePolicy q n k true).output k f seed.2 seed.1) =
      (fun seed => if Good seed.2 then processOutput q n k f seed else ∅) := by
    funext seed
    exact capped_output q n k f seed.2 seed.1
  rw [he]
  exact Measurable.ite (measurable_snd (measurable_good n))
    (measurable_processOutput q n k f) measurable_const

theorem counts_preserving (n : ℕ) :
    MeasurePreserving (fun seed : Seed n => fun i => (seed i).1) (seedLaw n) (Beyond.probeCountLaw n) :=
  measurePreserving_pi (fun _ : Fin n => Beyond.probeProcessLaw)
    (fun _ => ProbabilityTheory.poissonMeasure 1) (fun _ => measurePreserving_fst)

theorem full_bad_tail (n : ℕ) :
    ((uniformClocks n).prod (seedLaw n)).real {seed | ¬Good seed.2} ≤ PoissonPrices.probeLoss n := by
  have hmap := (counts_preserving n).comp
    (measurePreserving_snd (μ := uniformClocks n) (ν := seedLaw n))
  have ht := totalProbes_quadruple_tail n
  rw [← hmap.map_eq, measureReal_def,
    Measure.map_apply hmap.measurable (Set.to_countable _).measurableSet] at ht
  simpa only [Good, not_le, Function.comp_apply, Beyond.totalProbes, Set.preimage, Set.mem_setOf_eq, measureReal_def] using ht

/-- Expected-value loss from the private probe precheck. The proof uses only
nonnegativity of f; it does not rely on monotonicity of accepted-set values. -/
theorem probePolicy_value (q : Parameters) (n k : ℕ) (hq : q.Valid k)
    (f : Objective n) (hf : Nonnegative f) :
    value q n k f - PoissonPrices.probeLoss n * optimum k f ≤
      (probePolicy q n k true).value (seedLaw n) k f := by
  let law := (uniformClocks n).prod (seedLaw n)
  let A := processOutput q n k f
  let B := fun seed : (Fin n → ℝ) × Seed n => (probePolicy q n k true).output k f seed.2 seed.1
  have hcap : ∀ seed, (A seed).card ≤ k := by
    intro seed
    rw [show A seed = (probePolicy q n k false).output k f seed.2 seed.1 from
      (unlimited_output q n k f seed.2 seed.1).symm]
    exact queryPolicy_cap _ _ _ _ _
  have hE : MeasurableSet {seed : (Fin n → ℝ) × Seed n | ¬Good seed.2} :=
    (measurable_snd (measurable_good n)).compl
  have ht := Beyond.truncation_expected_loss law k f hf A B hcap
    (processOutput_integrable q n k f) (probePolicy_admissible q n k f)
    {seed | ¬Good seed.2} hE (by
      intro seed hgood
      simp only [Set.mem_setOf_eq, not_not] at hgood
      exact ((capped_output q n k f seed.2 seed.1).trans (if_pos hgood)).symm)
  have hl := mul_le_mul_of_nonneg_right (full_bad_tail n) (optimum_nonnegative k f hf)
  have he := processOutput_value q n k hq f
  change (∫ seed, f (A seed) ∂law) = value q n k f at he
  change (∫ seed, f (A seed) ∂law) - _ ≤ (probePolicy q n k true).value (seedLaw n) k f at ht
  rw [he] at ht
  exact (sub_le_sub_left hl _).trans ht

/-- Exact discharge of W11's external implementation contract. The seed,
probability law, and finite-query policy are chosen before the objective.
The implementation prechecks all private counts and rejects every arrival when
their sum exceeds 4n; the paper instead stops at a running probe limit. Both
agree with the unlimited policy off the same tail event, so this operational
choice changes none of the requirements of the stated W11 contract. -/
theorem poissonProbeImplementation : PoissonProbeImplementation := by
  intro q n k hq _hkn
  refine ⟨Seed n, inferInstance, seedLaw n, inferInstance, probePolicy q n k true,
    probePolicy_admissible q n k, probePolicy_queryBound q n k, ?_⟩
  intro f hf _hs
  exact probePolicy_value q n k hq f hf

end SubmodularSecretary.PoissonProbes
end
