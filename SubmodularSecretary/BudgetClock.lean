import SubmodularSecretary.BudgetPolicy
import SubmodularSecretary.InsuredProof
import SubmodularSecretary.Record

/-! ## PaperFinal.QueryTransport -/
section
namespace SubmodularSecretary.PaperFinal
open MeasureTheory Finset

/-- Exact query-tree translation; each oracle request remains one request. -/
def treeToTimed {n : ℕ} {α : Type} : GeneralEveryK.QueryTree n α → PoissonPrices.QueryProgram n α
  | .pure a => .pure a
  | .ask S next => .ask S (fun x => treeToTimed (next x))

@[simp] theorem treeToTimed_run {n : ℕ} {α : Type} (o : Observation n)
    (t : GeneralEveryK.QueryTree n α) : (treeToTimed t).run o = t.eval o := by
  induction t with
  | pure a => rfl
  | ask S next ih => simp [treeToTimed, PoissonPrices.QueryProgram.run,
      GeneralEveryK.QueryTree.eval, ih]

noncomputable def queryUntimed {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n) :
    PoissonPrices.QueryPolicy Ω n where
  State := P.State
  initial := P.initial
  step := fun s _ seen accepted e => treeToTimed (P.step s seen accepted e)

def timedToState {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (s : TimedState (queryUntimed P).compile) : ExecutionState P.compile :=
  ⟨s.memory, s.seen, s.accepted⟩

theorem queryUntimed_step {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ)
    (s : TimedState (queryUntimed P).compile) (e : Fin n) (h : s.accepted.card < k) :
    timedToState P (timedAdvance (queryUntimed P).compile k f times s e) =
      advance P.compile k f (timedToState P s) e := by
  simp only [timedAdvance, h, if_pos, PoissonPrices.QueryPolicy.compile,
    queryUntimed, treeToTimed_run, advance, GeneralEveryK.QueryPolicy.compile, timedToState]
  simp only [h, and_true]

theorem query_counter_mono {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (l : List (Fin n)) (s : ExecutionState P.compile) :
    s.memory.2 ≤ (l.foldl (advance P.compile k f) s).memory.2 := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons e l ih =>
    apply le_trans (b := (advance P.compile k f s e).memory.2) _ (ih _)
    simp [advance, GeneralEveryK.QueryPolicy.compile]

theorem timed_fold_frozen {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState P) (h : k ≤ s.accepted.card) :
    (l.foldl (timedAdvance P k f times) s).memory = s.memory := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih => simpa [List.foldl_cons, timedAdvance, Nat.not_lt.mpr h] using ih ⟨s.memory, insert e s.seen, s.accepted⟩ h

theorem queryUntimed_fold {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (queryUntimed P).compile) :
    (l.foldl (timedAdvance (queryUntimed P).compile k f times) s).accepted =
      (l.foldl (advance P.compile k f) (timedToState P s)).accepted ∧
    (l.foldl (timedAdvance (queryUntimed P).compile k f times) s).memory.2 ≤
      (l.foldl (advance P.compile k f) (timedToState P s)).memory.2 := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons e l ih =>
    by_cases h : s.accepted.card < k
    · simpa only [List.foldl_cons, queryUntimed_step P k f times s e h] using
        ih (timedAdvance (queryUntimed P).compile k f times s e)
    · constructor
      · rw [timed_fold_full _ _ _ _ _ _ (by omega),
          policy_fold_full _ _ _ _ _ (by exact Nat.le_of_not_gt h)]
        rfl
      · rw [timed_fold_frozen _ _ _ _ _ _ (by omega)]
        exact query_counter_mono P k f (e::l) (timedToState P s)

theorem queryUntimed_output {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (queryUntimed P).output k f seed times = output P.compile k f seed (arrivalEquiv times) := by
  have h := (queryUntimed_fold P k f times (timedArrivals univ times)
    ⟨(queryUntimed P).compile.initial seed (f ∅), ∅, ∅⟩).1
  simpa only [PoissonPrices.QueryPolicy.output, timedOutput, timedRun, timedRunList,
    ← arrivalEquiv_ofFn, List.ofFn_eq_map, output, runList, timedToState,
    queryUntimed, PoissonPrices.QueryPolicy.compile, GeneralEveryK.QueryPolicy.compile] using h

theorem queryUntimed_bound {Ω : Type} {n : ℕ} (P : GeneralEveryK.QueryPolicy Ω n)
    (k Q : ℕ) (hP : P.QueryBound k Q) : (queryUntimed P).QueryBound k Q := by
  intro f seed times
  have h := (queryUntimed_fold P k f times (timedArrivals univ times)
    ⟨(queryUntimed P).compile.initial seed (f ∅), ∅, ∅⟩).2
  apply h.trans
  simpa only [GeneralEveryK.QueryPolicy.queries, ← arrivalEquiv_ofFn, List.ofFn_eq_map,
    timedToState, queryUntimed, PoissonPrices.QueryPolicy.compile,
    GeneralEveryK.QueryPolicy.compile, runList] using hP f seed (arrivalEquiv times)

theorem queryUntimed_admissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (hP : Admissible law P.compile k) : (queryUntimed P).Admissible law k := by
  intro f
  have h := (Paper.untimed_admissible law P.compile k hP f).swap
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, Paper.untimed_output,
    queryUntimed_output] using h

theorem queryUntimed_value {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : GeneralEveryK.QueryPolicy Ω n)
    (k : ℕ) (hP : Admissible law P.compile k) (f : Objective n) :
    (queryUntimed P).value law k f = expectedValue law P.compile k f := by
  rw [← Paper.untimed_expectedValue law P.compile k hP f]
  unfold PoissonPrices.QueryPolicy.value Transfer.timedExpectedValue
  simp_rw [queryUntimed_output, Paper.untimed_output]
  exact integral_prod_swap (μ := law) (ν := uniformClocks n)
    (fun z : Ω × (Fin n → ℝ) => f (output P.compile k f z.1 (arrivalEquiv z.2)))

end SubmodularSecretary.PaperFinal
end

/-! ## PaperFinal.CountedClock -/
section
namespace SubmodularSecretary.PaperFinal
open MeasureTheory Finset

/-- Query-preserving translation with a transformation of the return value. -/
def programToTree {n : ℕ} {α β : Type} (g : α → β) :
    PoissonPrices.QueryProgram n α → GeneralEveryK.QueryTree n β
  | .pure a => .pure (g a)
  | .ask S next => .ask S (fun x => programToTree g (next x))

@[simp] theorem programToTree_eval {n : ℕ} {α β : Type} (g : α → β)
    (p : PoissonPrices.QueryProgram n α) (o : Observation n) :
    (programToTree g p).eval o = (g (p.run o).1, (p.run o).2) := by
  induction p with
  | pure a => rfl
  | ask S next ih => simp [programToTree, GeneralEveryK.QueryTree.eval,
      PoissonPrices.QueryProgram.run, ih]

/-- Ties in privately generated clocks are a null event. Reject on that event
so that the transported query cap holds on every seed, as the specification requires. -/
noncomputable def queryClock {Ω : Type} {n : ℕ} (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) : GeneralEveryK.QueryPolicy ((Fin n → ℝ) × Ω) n := by
  classical
  exact {
    State := List ℝ × P.State × Bool
    initial := fun z b => (((List.finRange n).map z.1).mergeSort (· ≤ ·),
      P.initial z.2 b, decide (Function.Injective z.1))
    step := fun s seen accepted e =>
      if s.2.2 = true ∧ accepted.card < k then
        programToTree (fun out => ((s.1.tail, out.1, true), out.2))
          (P.step s.2.1 (s.1.headD 0) seen accepted e)
      else .pure (s, false) }

theorem queryClock_frozen {Ω : Type} {n : ℕ} (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (l : List (Fin n))
    (s : ExecutionState (queryClock P k).compile)
    (h : s.memory.1.2.2 = false ∨ k ≤ s.accepted.card) :
    (l.foldl (advance (queryClock P k).compile k f) s).memory = s.memory ∧
    (l.foldl (advance (queryClock P k).compile k f) s).accepted = s.accepted := by
  classical
  induction l generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    have hc : ¬(s.memory.1.2.2 = true ∧ s.accepted.card < k) := by
      rcases h with h | h
      · simp [h]
      · omega
    have he : (advance (queryClock P k).compile k f s e).memory = s.memory := by
      simp [advance, GeneralEveryK.QueryPolicy.compile, queryClock, hc,
        GeneralEveryK.QueryTree.eval]
    have ha : (advance (queryClock P k).compile k f s e).accepted = s.accepted := by
      simp [advance, GeneralEveryK.QueryPolicy.compile, queryClock, hc,
        GeneralEveryK.QueryTree.eval]
    have hh := ih (advance (queryClock P k).compile k f s e) (by simpa [he,ha] using h)
    simpa only [List.foldl_cons,he,ha] using hh

theorem queryClock_fold {Ω : Type} {n : ℕ} (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n))
    (s : ExecutionState (queryClock P k).compile) (t : TimedState P.compile)
    (hs : s.seen = t.seen) (ha : s.accepted = t.accepted)
    (hc : s.memory.1.1 = l.map times) (hm : s.memory.1.2.1 = t.memory.1)
    (hv : s.memory.1.2.2 = true) (hq : s.memory.2 = t.memory.2) :
    (l.foldl (advance (queryClock P k).compile k f) s).accepted =
      (l.foldl (timedAdvance P.compile k f times) t).accepted ∧
    (l.foldl (advance (queryClock P k).compile k f) s).memory.2 =
      (l.foldl (timedAdvance P.compile k f times) t).memory.2 := by
  classical
  induction l generalizing s t with
  | nil => exact ⟨ha,hq⟩
  | cons e l ih =>
    by_cases hcap : s.accepted.card < k
    · have htcap : t.accepted.card < k := ha ▸ hcap
      simp only [List.foldl_cons]
      apply ih
      all_goals simp only [advance, GeneralEveryK.QueryPolicy.compile, queryClock,
        hv, hcap, and_self, if_pos, programToTree_eval, timedAdvance,
        htcap, PoissonPrices.QueryPolicy.compile, hc, List.map_cons,
        List.headD_cons, List.tail_cons, hs,ha,hm,hq]
      all_goals simp only [← ha, hcap, and_true]
      all_goals try rfl
      all_goals cases s; cases t; dsimp only at hs; cases hs; rfl
    · have hh := queryClock_frozen P k f (e::l) s (Or.inr (by omega))
      rw [hh.2, timed_fold_full _ _ _ _ _ _ (by rw [← ha]; omega),
        hh.1, timed_fold_frozen _ _ _ _ _ _ (by rw [← ha]; omega)]
      exact ⟨ha,hq⟩

theorem queryClock_assigned {Ω : Type} {n : ℕ} (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (z : (Fin n → ℝ) × Ω)
    (hz : Function.Injective z.1) (π : Equiv.Perm (Fin n)) :
    output (queryClock P k).compile k f z π = P.output k f z.2 (assignedTimes z.1 π) ∧
    (queryClock P k).queries k f z π = P.queries k f z.2 (assignedTimes z.1 π) := by
  classical
  unfold output GeneralEveryK.QueryPolicy.queries runList
    PoissonPrices.QueryPolicy.output timedOutput PoissonPrices.QueryPolicy.queries timedRun timedRunList
  rw [assignedTimes_arrivals _ hz]
  apply queryClock_fold
  · rfl
  · rfl
  · exact assignedTimes_clock_match _ _
  · rfl
  · simp [GeneralEveryK.QueryPolicy.compile, queryClock, hz]
  · rfl

theorem queryClock_bound {Ω : Type} {n : ℕ} (P : PoissonPrices.QueryPolicy Ω n)
    (k Q : ℕ) (hQ : 1 ≤ Q) (hP : P.QueryBound k Q) :
    (queryClock P k).QueryBound k Q := by
  classical
  intro f z π
  by_cases hz : Function.Injective z.1
  · rw [(queryClock_assigned P k f z hz π).2]
    exact hP _ _ _
  · have h := (queryClock_frozen P k f ((List.finRange n).map π)
      ⟨(queryClock P k).compile.initial z (f ∅),∅,∅⟩
      (Or.inl (by simp [GeneralEveryK.QueryPolicy.compile,queryClock,hz]))).1
    exact (congrArg Prod.snd h).le.trans hQ

theorem queryClock_output_ae {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (f : Objective n) (π : Equiv.Perm (Fin n)) :
    (fun z => output (queryClock P k).compile k f z π) =ᵐ[(uniformClocks n).prod law]
      fun z => output (clockPolicy P.compile) k f z π := by
  filter_upwards [(measurePreserving_fst (μ := uniformClocks n) (ν := law)).quasiMeasurePreserving.ae
    (uniform_timestamps_distinct n)] with z hz
  rw [(queryClock_assigned P k f z hz π).1,
    clock_output_assigned P.compile k f z.2 z.1 hz π]
  rfl

theorem queryClock_admissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (hP : P.Admissible law k) :
    Admissible ((uniformClocks n).prod law) (queryClock P k).compile k := by
  intro f π
  apply (clockPolicy_admissible law P.compile k hP f π).congr
  filter_upwards [queryClock_output_ae law P k f π] with z hz
  rw [hz]

theorem queryClock_value {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : PoissonPrices.QueryPolicy Ω n)
    (k : ℕ) (hP : P.Admissible law k) (f : Objective n) :
    expectedValue ((uniformClocks n).prod law) (queryClock P k).compile k f = P.value law k f := by
  unfold PoissonPrices.QueryPolicy.value PoissonPrices.QueryPolicy.output
  rw [← clockPolicy_expectedValue law P.compile k hP f]
  unfold expectedValue
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  apply integral_congr_ae
  filter_upwards [queryClock_output_ae law P k f π] with z hz
  rw [hz]

end SubmodularSecretary.PaperFinal
end
