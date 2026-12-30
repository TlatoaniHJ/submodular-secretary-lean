import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.Pricing
import SubmodularSecretary.Record

/-! ## GeneralEveryK.VirtualElements -/
section
/-! The virtual-label extension used by `ek:small` and `ru:sec`. Virtual labels
cost no value queries: the extension is determined by the real part of a set. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Real labels in a set of n real labels followed by v virtual labels. -/
def realPart (n v : ℕ) (S : Finset (Fin (n+v))) : Finset (Fin n) :=
  univ.filter (fun i => Fin.castAdd v i ∈ S)

def virtualExtension {n : ℕ} (v : ℕ) (f : Objective n) : Objective (n+v) :=
  fun S => f (realPart n v S)

@[simp] theorem mem_realPart {n v : ℕ} (S : Finset (Fin (n+v))) (i : Fin n) :
    i ∈ realPart n v S ↔ Fin.castAdd v i ∈ S := by simp [realPart]

@[simp] theorem realPart_empty (n v : ℕ) : realPart n v ∅ = ∅ := by ext; simp
@[simp] theorem realPart_union {n v : ℕ} (S T : Finset (Fin (n+v))) :
    realPart n v (S ∪ T) = realPart n v S ∪ realPart n v T := by ext; simp
@[simp] theorem realPart_inter {n v : ℕ} (S T : Finset (Fin (n+v))) :
    realPart n v (S ∩ T) = realPart n v S ∩ realPart n v T := by ext; simp

@[simp] theorem realPart_real_insert {n v : ℕ} (S : Finset (Fin (n+v))) (i : Fin n) :
    realPart n v (insert (Fin.castAdd v i) S) = insert i (realPart n v S) := by
  ext j
  simp

@[simp] theorem realPart_virtual_insert {n v : ℕ} (S : Finset (Fin (n+v))) (i : Fin v) :
    realPart n v (insert (Fin.natAdd n i) S) = realPart n v S := by
  ext j
  have hne : Fin.castAdd v j ≠ Fin.natAdd n i := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp [hne]

theorem virtualExtension_nonnegative {n : ℕ} (v : ℕ) (f : Objective n)
    (h : Nonnegative f) : Nonnegative (virtualExtension v f) := fun S => h _

theorem virtualExtension_submodular {n : ℕ} (v : ℕ) (f : Objective n)
    (h : Submodular f) : Submodular (virtualExtension v f) := by
  intro S T
  simpa [virtualExtension] using h (realPart n v S) (realPart n v T)

theorem realPart_card_le {n v : ℕ} (S : Finset (Fin (n+v))) :
    (realPart n v S).card ≤ S.card := by
  have hinj : Function.Injective (Fin.castAdd v : Fin n → Fin (n+v)) := Fin.castAdd_injective n v
  rw [← card_image_of_injective _ hinj]
  apply card_le_card
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact (mem_realPart S i).mp hi

@[simp] theorem realPart_image {n : ℕ} (v : ℕ) (S : Finset (Fin n)) :
    realPart n v (S.image (Fin.castAdd v)) = S := by
  ext i
  simp [Fin.castAdd_injective n v]

/-- Adding ignored virtual labels leaves the constrained optimum unchanged. -/
theorem virtualExtension_optimum {n : ℕ} (v k : ℕ) (f : Objective n) :
    optimum k (virtualExtension v f) = optimum k f := by
  apply le_antisymm
  · unfold optimum
    apply sup'_le
    intro S hS
    exact le_optimum k f (realPart n v S)
      ((realPart_card_le S).trans (mem_filter.mp hS).2)
  · unfold optimum
    apply sup'_le
    intro S hS
    have hcard : (S.image (Fin.castAdd v)).card ≤ k :=
      (card_image_le).trans (mem_filter.mp hS).2
    change f S ≤ optimum k (virtualExtension v f)
    have h := le_optimum k (virtualExtension v f) (S.image (Fin.castAdd v)) hcard
    change f (realPart n v (S.image (Fin.castAdd v))) ≤ optimum k (virtualExtension v f) at h
    rwa [realPart_image] at h

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickPolicy -/
section
/-! The TwoPick oracle program in the augmented-label experiment of ek:small.
There are n real labels and 24 virtual labels. Sorted private clocks supply
times independently of the uniform augmented arrival permutation. Connecting
this experiment to a policy with only n external arrivals is a separate bridge;
no such bridge is assumed by the definitions below. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- Map a terminating query program without making additional queries. -/
def QueryTree.map {n : ℕ} {α β : Type} (g : α → β) : QueryTree n α → QueryTree n β
  | .pure a => .pure (g a)
  | .ask S next => .ask S (fun v => (next v).map g)

theorem QueryTree.map_eval {n : ℕ} {α β : Type} (g : α → β)
    (t : QueryTree n α) (o : Observation n) :
    (t.map g).eval o = (g (t.eval o).1, (t.eval o).2) := by
  induction t with
  | pure a => rfl
  | ask S next ih => simp [map, eval, ih]

theorem QueryTree.map_bounded {n : ℕ} {α β : Type} (g : α → β)
    (t : QueryTree n α) (b : ℕ) (h : t.Bounded b) : (t.map g).Bounded b := by
  induction t generalizing b with
  | pure a => trivial
  | ask S next ih =>
    intro v
    obtain ⟨c,hc,ht⟩ := h v
    exact ⟨c,hc,ih v c ht⟩

/-- Sequential composition with an adaptive continuation. -/
def QueryTree.bind {n : ℕ} {α β : Type} : QueryTree n α → (α → QueryTree n β) → QueryTree n β
  | .pure a, g => g a
  | .ask S next, g => .ask S (fun v => (next v).bind g)

theorem QueryTree.bind_eval {n : ℕ} {α β : Type} (t : QueryTree n α)
    (g : α → QueryTree n β) (o : Observation n) :
    (t.bind g).eval o =
      ((g (t.eval o).1).eval o |>.1, (t.eval o).2 + ((g (t.eval o).1).eval o).2) := by
  induction t with
  | pure a => simp [bind, eval]
  | ask S next ih => simp [bind, eval, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

abbrev FirstPriority (n : ℕ) := ℝ ×ₗ Fin (n+24)
abbrev SecondPriority (n : ℕ) := ℝ ×ₗ FirstPriority n

structure TwoPickMemory (n : ℕ) where
  emptyValue : ℝ
  clocks : List ℝ
  history : List (Fin (n+24) × ℝ)
  first : Option (Fin (n+24))
  base : Finset (Fin (n+24))
  baseValue : ℝ
  threshold : List (SecondPriority n)
  finished : Bool

/-- Singleton values of virtual labels are cached as f(∅), without queries. -/
def singletonQuery (n : ℕ) (b : ℝ) (e : Fin (n+24)) : QueryTree (n+24) ℝ :=
  if e.val < n then .ask {e} (fun v => .pure v) else .pure b

/-- Query the frozen marginal key of each earlier label. The first-pick set
is empty or a real singleton; virtual keys and empty-base keys need no queries. -/
noncomputable def priorMarginals (n : ℕ) (base : Finset (Fin (n+24))) (baseValue : ℝ) :
    List (Fin (n+24) × ℝ) → QueryTree (n+24) (List (SecondPriority n))
  | [] => .pure []
  | (e,v)::rest =>
    let nextKeys := fun w => (priorMarginals n base baseValue rest).map
      (fun keys => toLex (w, toLex (v,e)) :: keys)
    if e.val < n ∧ base.Nonempty then .ask (insert e base) (fun w => nextKeys (w-baseValue))
    else nextKeys (if e.val < n then v-baseValue else 0)

/-- The precise first/second-pick transition. It has no access to f except
through QueryTree.ask; all historical requests concern labels already seen. -/
noncomputable def twoPickStep (n : ℕ) (schedule : List ℝ)
    (st : TwoPickMemory n) (e : Fin (n+24)) :
    QueryTree (n+24) (TwoPickMemory n × Bool) :=
  let t := st.clocks.headD 0
  let advanceClock := { st with clocks := st.clocks.tail }
  if st.finished then .pure (advanceClock, false)
  else match st.first with
  | none =>
    (singletonQuery n st.emptyValue e).bind (fun v =>
      let key : FirstPriority n := toLex (v,e)
      let stage := (schedule.filter (fun a => a ≤ t)).length
      let rank := 1 + (st.history.filter (fun a => key < toLex (a.2,a.1))).length
      if rank ≤ stage then
        let proper := decide (e.val < n ∧ st.emptyValue < v)
        let base := if proper then {e} else ∅
        let baseValue := if proper then v else st.emptyValue
        (priorMarginals n base baseValue st.history).map (fun threshold =>
          ({ advanceClock with first := some e, base := base, baseValue := baseValue, threshold := threshold }, proper))
      else .pure ({ advanceClock with history := st.history ++ [(e,v)] }, false))
  | some _ =>
    if e.val < n then .ask {e} (fun v =>
      let finish := fun w =>
        let key : SecondPriority n := toLex (w, toLex (v,e))
        let accept := decide (0 < w ∧ ∀ h ∈ st.threshold, h < key)
        .pure ({ advanceClock with finished := accept }, accept)
      if st.base.Nonempty then .ask (insert e st.base) (fun w => finish (w-st.baseValue))
      else finish (v-st.emptyValue))
    else .pure (advanceClock, false)

/-- Augmented-label TwoPick. The seed contains only independently generated
clocks; the objective and random permutation are not inputs to initialization. -/
noncomputable def twoPickPolicy (n : ℕ) (schedule : List ℝ) :
    QueryPolicy (Fin (n+24) → ℝ) (n+24) where
  State := TwoPickMemory n
  initial := fun clocks b =>
    ⟨b, ((List.finRange (n+24)).map clocks).mergeSort (· ≤ ·), [], none, ∅, b, [], false⟩
  step := fun st _ _ e => twoPickStep n schedule st e

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickRealOutput -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Virtual labels can trigger the first-pick stopping rule but can never be
accepted, for any state and oracle observation. -/
theorem twoPickStep_virtual_reject (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (he : n ≤ e.val) (o : Observation (n+24)) :
    ((twoPickStep n theta st e).eval o).1.2 = false := by
  have hn : ¬ e.val < n := by omega
  cases st with
  | mk b clocks hist first base val thr done =>
    cases done <;> cases first <;>
      dsimp +instances only [twoPickStep]
    all_goals simp +instances [singletonQuery, hn, QueryTree.bind, QueryTree.eval,
      QueryTree.map_eval, apply_ite]

/-- Every accepted label in the augmented experiment is real. -/
theorem twoPick_output_real (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (seed : Fin (n+24) → ℝ) (π : Equiv.Perm (Fin (n+24))) :
    ∀ e ∈ output (twoPickPolicy n theta).compile k f seed π, e.val < n := by
  have step (s : ExecutionState (twoPickPolicy n theta).compile)
      (hs : ∀ e ∈ s.accepted, e.val < n) (e : Fin (n+24)) :
      ∀ x ∈ (advance (twoPickPolicy n theta).compile k f s e).accepted, x.val < n := by
    by_cases he : e.val < n
    · intro x hx
      have hsub := advance_no_recall (twoPickPolicy n theta).compile k f s e
      have hx' := Finset.mem_insert.mp (hsub hx)
      rcases hx' with rfl | hx'
      · exact he
      · exact hs x hx'
    · have hr := twoPickStep_virtual_reject n theta s.memory.1 e (by omega)
        (⟨insert e s.seen,s.accepted,e,fun S => f S.val⟩ : Observation (n+24))
      simpa only [advance, QueryPolicy.compile, twoPickPolicy, hr, Bool.false_eq_true,
        false_and, ite_false] using hs
  have fold (l : List (Fin (n+24))) (s : ExecutionState (twoPickPolicy n theta).compile)
      (hs : ∀ e ∈ s.accepted, e.val < n) :
      ∀ e ∈ (l.foldl (advance (twoPickPolicy n theta).compile k f) s).accepted, e.val < n := by
    induction l generalizing s with
    | nil => exact hs
    | cons e l ih => exact ih _ (step s hs e)
  exact fold _ _ (by simp)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.VirtualTransition -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Empty-base retrospective marginals need no oracle calls. -/
theorem priorMarginals_empty (n : ℕ) (b : ℝ) (hist : List (Fin (n+24) × ℝ)) :
    priorMarginals n ∅ b hist = QueryTree.pure
      (hist.map (fun p => toLex ((if p.1.val < n then p.2-b else 0), toLex (p.2,p.1)))) := by
  induction hist with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e,w⟩
    simp [priorMarginals, ih, QueryTree.map]

/-- Processing a virtual label is a deterministic private computation. -/
noncomputable def virtualAdvance (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) : TwoPickMemory n :=
  let adv := {st with clocks := st.clocks.tail}
  if st.finished then adv
  else match st.first with
  | some _ => adv
  | none =>
    let key : FirstPriority n := toLex (st.emptyValue,e)
    let stage := (theta.filter (fun a => a ≤ st.clocks.headD 0)).length
    let rank := 1+(st.history.filter (fun a => key < toLex (a.2,a.1))).length
    if rank ≤ stage then
      {adv with
        first := some e
        base := ∅
        baseValue := st.emptyValue
        threshold := st.history.map (fun p =>
          toLex ((if p.1.val < n then p.2-st.emptyValue else 0), toLex (p.2,p.1)))}
    else {adv with history := st.history ++ [(e,st.emptyValue)]}

/-- Virtual arrivals query nothing and accept nothing, for arbitrary memory.
This literal program identity permits internal virtual-event simulation. -/
theorem twoPickStep_virtual_pure (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (he : n ≤ e.val) :
    twoPickStep n theta st e = QueryTree.pure (virtualAdvance n theta st e, false) := by
  have hn : ¬e.val < n := by omega
  unfold twoPickStep virtualAdvance
  split
  · rfl
  · cases st.first with
    | some z => simp [hn]
    | none =>
      simp only [singletonQuery, if_neg hn, QueryTree.bind, Bool.decide_and,
        decide_eq_false_iff_not.mpr hn, Bool.false_and, Bool.false_eq_true, ite_false]
      split <;> simp [priorMarginals_empty, QueryTree.map]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.VirtualOracle -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Simulate an augmented oracle program using real-element queries only.
The augmented prefix is intersected before erasing virtual labels, so a
virtual event cannot query a real label not yet seen in the simulated run. -/
def QueryTree.eraseVirtual {n v : ℕ} {α : Type} (seen : Finset (Fin (n+v))) :
    QueryTree (n+v) α → QueryTree n α
  | .pure a => .pure a
  | .ask S next => .ask (realPart n v (S ∩ seen))
      (fun x => (next x).eraseVirtual seen)

theorem erased_query_observed {n v : ℕ} (S seen : Finset (Fin (n+v))) :
    realPart n v (S ∩ seen) ⊆ realPart n v seen := by
  rw [realPart_inter]
  exact inter_subset_right

/-- Every answer and exact query count is preserved by virtual-label erasure,
provided the real observation contains the real part of the simulated prefix. -/
theorem QueryTree.eraseVirtual_eval {n v : ℕ} {α : Type}
    (tree : QueryTree (n+v) α) (seen accepted : Finset (Fin (n+v))) (current : Fin (n+v))
    (realSeen realAccepted : Finset (Fin n)) (realCurrent : Fin n)
    (f : Objective n) (hs : realPart n v seen ⊆ realSeen) :
    (tree.eraseVirtual seen).eval
      (⟨realSeen,realAccepted,realCurrent,fun S => f S.val⟩ : Observation n) =
    tree.eval (⟨seen,accepted,current,fun S => virtualExtension v f S.val⟩ : Observation (n+v)) := by
  have hanswer (S : Finset (Fin (n+v))) :
      f (realPart n v (S ∩ seen) ∩ realSeen) = virtualExtension v f (S ∩ seen) := by
    rw [inter_eq_left.mpr ((erased_query_observed S seen).trans hs)]
    rfl
  induction tree with
  | pure a => rfl
  | ask S next ih =>
    simp only [eraseVirtual, eval, Observation.value, hanswer]
    rw [ih]

/-- Erasing virtual labels never adds query nodes. -/
theorem QueryTree.eraseVirtual_bounded {n v : ℕ} {α : Type}
    (tree : QueryTree (n+v) α) (seen : Finset (Fin (n+v))) (b : ℕ)
    (h : tree.Bounded b) : (tree.eraseVirtual seen).Bounded b := by
  induction tree generalizing b with
  | pure a => trivial
  | ask S next ih =>
    intro x
    obtain ⟨c,hc,hn⟩ := h x
    exact ⟨c,hc,ih x c hn⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickQueries -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem QueryTree.bounded_mono {n : ℕ} {α : Type} (t : QueryTree n α)
    (a b : ℕ) (ha : t.Bounded a) (hab : a ≤ b) : t.Bounded b := by
  induction t generalizing a b with
  | pure v => trivial
  | ask S next ih =>
    intro v
    obtain ⟨c,hc,ht⟩ := ha v
    exact ⟨c, lt_of_lt_of_le hc hab, ht⟩

def realHistoryCount (n : ℕ) (hist : List (Fin (n+24) × ℝ)) : ℕ :=
  (hist.filter (fun a => a.1.val < n)).length

theorem priorMarginals_bounded (n : ℕ) (base : Finset (Fin (n+24))) (v : ℝ)
    (hist : List (Fin (n+24) × ℝ)) :
    (priorMarginals n base v hist).Bounded (realHistoryCount n hist) := by
  induction hist with
  | nil => trivial
  | cons pair rest ih =>
    rcases pair with ⟨e,w⟩
    simp only [priorMarginals]
    split
    · rename_i h
      intro answer
      refine ⟨realHistoryCount n rest, ?_, QueryTree.map_bounded _ _ _ ih⟩
      simp [realHistoryCount, h.1]
    · rename_i h
      apply QueryTree.bounded_mono _ (realHistoryCount n rest) _ (QueryTree.map_bounded _ _ _ ih)
      by_cases he : e.val < n <;> simp [realHistoryCount, he]

/-- Retrospective queries charge at most once to each earlier real label. -/
theorem priorMarginals_queries (n : ℕ) (base : Finset (Fin (n+24))) (v : ℝ)
    (hist : List (Fin (n+24) × ℝ)) (o : Observation (n+24)) :
    ((priorMarginals n base v hist).eval o).2 ≤ realHistoryCount n hist :=
  QueryTree.eval_le o _ _ (priorMarginals_bounded n base v hist)

/-- Credit reserved for the first pick's retrospective real-label queries. -/
def twoPickCredit {n : ℕ} (st : TwoPickMemory n) : ℕ :=
  if st.first.isNone then realHistoryCount n st.history else 0

@[simp] theorem singletonQuery_eval (n : ℕ) (b : ℝ) (e : Fin (n+24))
    (o : Observation (n+24)) :
    (singletonQuery n b e).eval o = if e.val < n then (o.value {e},1) else (b,0) := by
  unfold singletonQuery
  split_ifs <;> rfl

/-- A local amortized query inequality. It is independent of the objective,
the schedule, and consistency assumptions on the retained memory. -/
theorem twoPickStep_amortized (n : ℕ) (schedule : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (o : Observation (n+24)) :
    ((twoPickStep n schedule st e).eval o).2 +
      twoPickCredit ((twoPickStep n schedule st e).eval o).1.1 ≤
        twoPickCredit st + 2 * (if e.val < n then 1 else 0) := by
  classical
  by_cases hf : st.finished = true
  · simp [twoPickStep, hf, QueryTree.eval, twoPickCredit]
  have hfalse : st.finished = false := Bool.eq_false_iff.mpr hf
  cases hfirst : st.first with
  | none =>
    simp only [twoPickStep, hfalse, Bool.false_eq_true, if_false, hfirst,
      QueryTree.bind_eval, singletonQuery_eval]
    by_cases he : e.val < n
    · simp only [if_pos he]
      split
      · rename_i hchoose
        simp only [QueryTree.map_eval, twoPickCredit, Option.isNone_some, Bool.false_eq_true,
          if_false, Nat.add_zero, hfirst, Option.isNone_none, ite_true]
        have h := priorMarginals_queries n
          (if decide (e.val < n ∧ st.emptyValue < o.value {e}) then {e} else ∅)
          (if decide (e.val < n ∧ st.emptyValue < o.value {e}) then o.value {e} else st.emptyValue)
          st.history o
        omega
      · simp [QueryTree.eval, twoPickCredit, hfirst, realHistoryCount, he, List.filter_append] <;> omega
    · simp only [if_neg he]
      split
      · rename_i hchoose
        simp only [QueryTree.map_eval, twoPickCredit, Option.isNone_some, Bool.false_eq_true,
          if_false, Nat.add_zero, hfirst, Option.isNone_none, ite_true]
        have h := priorMarginals_queries n
          (if decide (e.val < n ∧ st.emptyValue < st.emptyValue) then {e} else ∅)
          (if decide (e.val < n ∧ st.emptyValue < st.emptyValue) then st.emptyValue else st.emptyValue)
          st.history o
        omega
      · simp [QueryTree.eval, twoPickCredit, hfirst, realHistoryCount, he, List.filter_append] <;> omega
  | some z =>
    simp only [twoPickStep, hfalse, Bool.false_eq_true, if_false, hfirst]
    by_cases he : e.val < n
    · simp only [if_pos he, QueryTree.eval]
      split_ifs <;> simp [QueryTree.eval, twoPickCredit, hfirst]
    · simp [he, QueryTree.eval, twoPickCredit, hfirst]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealTwoPickPolicy -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

structure RealTwoPickMemory (n : ℕ) where
  augmented : TwoPickMemory n
  augmentedSeen : Finset (Fin (n+24))
  remaining : List (Fin (n+24))

/-- Execute the private virtual prefix up to the next real-arrival slot.
No value query is needed until that slot. -/
noncomputable def flushVirtual (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (seen : Finset (Fin (n+24))) : List (Fin (n+24)) → RealTwoPickMemory n
  | [] => ⟨st,seen,[]⟩
  | e::rest => if e.val < n then ⟨st,seen,e::rest⟩
      else flushVirtual n theta (virtualAdvance n theta st e) (insert e seen) rest

/-- TwoPick driven by n external real arrivals. Private randomness supplies an
augmented permutation pattern and independent sorted clocks. The original
real labels in the private pattern are ignored; each real slot is filled by
the current external arrival. -/
noncomputable def realTwoPickPolicy (n : ℕ) (theta : List ℝ) :
    QueryPolicy ((Equiv.Perm (Fin (n+24))) × (Fin (n+24) → ℝ)) n where
  State := RealTwoPickMemory n
  initial := fun seed b =>
    ⟨(twoPickPolicy n theta).initial seed.2 b, ∅, (List.finRange (n+24)).map seed.1⟩
  step := fun st _ _ current =>
    let ready := flushVirtual n theta st.augmented st.augmentedSeen st.remaining
    let e := Fin.castAdd 24 current
    ((twoPickStep n theta ready.augmented e).eraseVirtual (insert e ready.augmentedSeen)).map
      (fun result => (⟨result.1, insert e ready.augmentedSeen, ready.remaining.tail⟩, result.2))

theorem virtualAdvance_credit (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (he : n ≤ e.val) :
    twoPickCredit (virtualAdvance n theta st e) ≤ twoPickCredit st := by
  let o : Observation (n+24) := ⟨∅,∅,e,fun _ => 0⟩
  have h := twoPickStep_amortized n theta st e o
  rw [twoPickStep_virtual_pure n theta st e he] at h
  simpa only [QueryTree.eval, Nat.zero_add, show ¬e.val < n by omega, ite_false,
    Nat.mul_zero, Nat.add_zero] using h

theorem flushVirtual_credit (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (seen : Finset (Fin (n+24))) (pending : List (Fin (n+24))) :
    twoPickCredit (flushVirtual n theta st seen pending).augmented ≤ twoPickCredit st := by
  induction pending generalizing st seen with
  | nil => exact le_rfl
  | cons e rest ih =>
    simp only [flushVirtual]
    split
    · exact le_rfl
    · rename_i he
      exact (ih _ _).trans (virtualAdvance_credit n theta st e (by omega))

/-- Virtual-prefix processing preserves the set of observed real labels. -/
theorem flushVirtual_realPart (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (seen : Finset (Fin (n+24))) (pending : List (Fin (n+24))) :
    realPart n 24 (flushVirtual n theta st seen pending).augmentedSeen = realPart n 24 seen := by
  induction pending generalizing st seen with
  | nil => rfl
  | cons e rest ih =>
    simp only [flushVirtual]
    split
    · rfl
    · rename_i he
      rw [ih]
      ext i
      simp only [mem_realPart, mem_insert]
      have hne : Fin.castAdd 24 i ≠ e := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd] at hv
        omega
      simp only [hne, false_or]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealSeenInvariant -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem realTwoPick_advance_seen (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (realTwoPickPolicy n theta).compile) (e : Fin n)
    (hs : realPart n 24 st.memory.1.augmentedSeen = st.seen) :
    realPart n 24 (advance (realTwoPickPolicy n theta).compile k f st e).memory.1.augmentedSeen =
      (advance (realTwoPickPolicy n theta).compile k f st e).seen := by
  simp only [advance, QueryPolicy.compile, realTwoPickPolicy, QueryTree.map_eval]
  rw [realPart_real_insert, flushVirtual_realPart, hs]

/-- The simulated augmented prefix has exactly the observed real labels,
at every point of every run, including arbitrary private patterns. -/
theorem realTwoPick_seen_invariant (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (seed : Equiv.Perm (Fin (n+24)) × (Fin (n+24) → ℝ)) (l : List (Fin n)) :
    realPart n 24 (runList (realTwoPickPolicy n theta).compile k f seed l).memory.1.augmentedSeen =
      (runList (realTwoPickPolicy n theta).compile k f seed l).seen := by
  have aux (l : List (Fin n)) (st : ExecutionState (realTwoPickPolicy n theta).compile)
      (hs : realPart n 24 st.memory.1.augmentedSeen = st.seen) :
      realPart n 24 (l.foldl (advance (realTwoPickPolicy n theta).compile k f) st).memory.1.augmentedSeen =
        (l.foldl (advance (realTwoPickPolicy n theta).compile k f) st).seen := by
    induction l generalizing st with
    | nil => exact hs
    | cons e rest ih => exact ih _ (realTwoPick_advance_seen n k theta f st e hs)
  exact aux l _ (by simp [QueryPolicy.compile, realTwoPickPolicy])

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.VirtualRun -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- A virtual augmented arrival only changes private memory and the augmented
seen set. It leaves both the accepted set and query counter unchanged. -/
theorem twoPick_advance_virtual (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile) (e : Fin (n+24)) (he : n ≤ e.val) :
    advance (twoPickPolicy n theta).compile k f st e =
      {memory := (virtualAdvance n theta st.memory.1 e,st.memory.2),
        seen := insert e st.seen, accepted := st.accepted} := by
  simp only [advance, QueryPolicy.compile, twoPickPolicy,
    twoPickStep_virtual_pure n theta st.memory.1 e he, QueryTree.eval,
    Nat.add_zero, Bool.false_eq_true, false_and, ite_false]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SimulationState -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Augmented execution state represented by a real-arrival execution. -/
noncomputable def liftRealExecution (n : ℕ) (theta : List ℝ)
    (st : ExecutionState (realTwoPickPolicy n theta).compile) :
    ExecutionState (twoPickPolicy n theta).compile :=
  ⟨(st.memory.1.augmented,st.memory.2),st.memory.1.augmentedSeen,
    st.accepted.image (Fin.castAdd 24)⟩

/-- Process one pending virtual label internally. -/
noncomputable def consumeVirtual (n : ℕ) (theta : List ℝ)
    (st : ExecutionState (realTwoPickPolicy n theta).compile) (e : Fin (n+24)) :
    ExecutionState (realTwoPickPolicy n theta).compile :=
  {st with memory := (⟨virtualAdvance n theta st.memory.1.augmented e,
    insert e st.memory.1.augmentedSeen, st.memory.1.remaining.tail⟩,st.memory.2)}

theorem lift_consumeVirtual (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (realTwoPickPolicy n theta).compile) (e : Fin (n+24)) (he : n ≤ e.val) :
    liftRealExecution n theta (consumeVirtual n theta st e) =
      advance (twoPickPolicy n theta).compile k f (liftRealExecution n theta st) e := by
  rw [twoPick_advance_virtual n k theta f _ e he]
  rfl

/-- An internally consumed virtual head does not change the next observable
real transition, including its accepted set and exact query count. -/
theorem realAdvance_consumeVirtual (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (realTwoPickPolicy n theta).compile) (e : Fin (n+24))
    (rest : List (Fin (n+24))) (hp : st.memory.1.remaining = e::rest) (he : n ≤ e.val)
    (current : Fin n) :
    advance (realTwoPickPolicy n theta).compile k f st current =
      advance (realTwoPickPolicy n theta).compile k f (consumeVirtual n theta st e) current := by
  have hn : ¬e.val < n := by omega
  simp only [advance, QueryPolicy.compile, realTwoPickPolicy, consumeVirtual,
    hp, flushVirtual, hn, ite_false, List.tail_cons]

/-- Skipping an internal virtual head preserves the full real output, also
when no external arrivals remain. -/
theorem realFold_consumeVirtual (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (realTwoPickPolicy n theta).compile) (e : Fin (n+24))
    (rest : List (Fin (n+24))) (hp : st.memory.1.remaining = e::rest) (he : n ≤ e.val)
    (arrivals : List (Fin n)) :
    (arrivals.foldl (advance (realTwoPickPolicy n theta).compile k f) st).accepted =
      (arrivals.foldl (advance (realTwoPickPolicy n theta).compile k f)
        (consumeVirtual n theta st e)).accepted := by
  cases arrivals with
  | nil => rfl
  | cons x xs => rw [List.foldl_cons, List.foldl_cons, realAdvance_consumeVirtual n k theta f st e rest hp he x]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealTransition -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- A real step after the virtual prefix agrees exactly with the augmented
step, including memory, acceptance and query count. -/
theorem lift_real_advance (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (realTwoPickPolicy n theta).compile)
    (marker : Fin (n+24)) (rest : List (Fin (n+24)))
    (hp : st.memory.1.remaining = marker::rest) (hm : marker.val < n)
    (hs : realPart n 24 st.memory.1.augmentedSeen = st.seen) (current : Fin n) :
    liftRealExecution n theta (advance (realTwoPickPolicy n theta).compile k f st current) =
      advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)
        (liftRealExecution n theta st) (Fin.castAdd 24 current) := by
  let e := Fin.castAdd 24 current
  let augSeen := insert e st.memory.1.augmentedSeen
  let realObs : Observation n := ⟨insert current st.seen,st.accepted,current,fun S => f S.val⟩
  let augObs : Observation (n+24) :=
    ⟨augSeen,st.accepted.image (Fin.castAdd 24),e,fun S => virtualExtension 24 f S.val⟩
  have heval : ((twoPickStep n theta st.memory.1.augmented e).eraseVirtual augSeen).eval realObs =
      (twoPickStep n theta st.memory.1.augmented e).eval augObs := by
    apply QueryTree.eraseVirtual_eval
    simp only [augSeen, e, realPart_real_insert, hs]
    exact subset_refl _
  have hcard : (st.accepted.image (Fin.castAdd 24)).card = st.accepted.card :=
    card_image_of_injective _ (Fin.castAdd_injective n 24)
  simp only [advance, QueryPolicy.compile, realTwoPickPolicy, twoPickPolicy,
    liftRealExecution, hp, flushVirtual, hm, ite_true, QueryTree.map_eval]
  let outR := ((twoPickStep n theta st.memory.1.augmented e).eraseVirtual augSeen).eval realObs
  let outA := (twoPickStep n theta st.memory.1.augmented e).eval augObs
  change (⟨(outR.1.1, st.memory.2+outR.2), augSeen,
      (if outR.1.2 = true ∧ st.accepted.card < k then insert current st.accepted
       else st.accepted).image (Fin.castAdd 24)⟩ : ExecutionState (twoPickPolicy n theta).compile) =
    ⟨(outA.1.1, st.memory.2+outA.2), augSeen,
      if outA.1.2 = true ∧ (st.accepted.image (Fin.castAdd 24)).card < k then
        insert e (st.accepted.image (Fin.castAdd 24)) else st.accepted.image (Fin.castAdd 24)⟩
  have hout : outR = outA := heval
  rw [hout, hcard]
  split <;> simp_all only [ite_true, ite_false, image_insert, e]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealTrace -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Forget virtual arrivals and project every real arrival to its real label. -/
def realTrace (n v : ℕ) (l : List (Fin (n+v))) : List (Fin n) :=
  l.filterMap (fun e => if h : e.val < n then some ⟨e.val,h⟩ else none)

@[simp] theorem realTrace_nil (n v : ℕ) : realTrace n v [] = [] := rfl

theorem realTrace_real_cons (n v : ℕ) (e : Fin n) (l : List (Fin (n+v))) :
    realTrace n v (Fin.castAdd v e :: l) = e :: realTrace n v l := by
  simp [realTrace, e.isLt]

theorem realTrace_virtual_cons (n v : ℕ) (e : Fin (n+v)) (he : n ≤ e.val)
    (l : List (Fin (n+v))) : realTrace n v (e::l) = realTrace n v l := by
  simp [realTrace, show ¬e.val < n by omega]

@[simp] theorem mem_realTrace (n v : ℕ) (l : List (Fin (n+v))) (i : Fin n) :
    i ∈ realTrace n v l ↔ Fin.castAdd v i ∈ l := by
  simp only [realTrace, List.mem_filterMap]
  constructor
  · rintro ⟨e,he,h⟩
    split at h
    · simp only [Option.some.injEq] at h
      have heq : Fin.castAdd v i = e := by
        apply Fin.ext
        exact (congrArg Fin.val h).symm
      simpa only [heq] using he
    · cases h
  · intro hi
    refine ⟨Fin.castAdd v i,hi,?_⟩
    simp [i.isLt]

theorem realPart_insert_virtual_val (n v : ℕ) (seen : Finset (Fin (n+v)))
    (e : Fin (n+v)) (he : n ≤ e.val) :
    realPart n v (insert e seen) = realPart n v seen := by
  ext i
  simp only [mem_realPart, mem_insert]
  have hne : Fin.castAdd v i ≠ e := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd] at hv
    omega
  simp only [hne, false_or]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TraceSimulation -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem realAdvance_remaining (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (realTwoPickPolicy n theta).compile)
    (marker : Fin (n+24)) (rest : List (Fin (n+24)))
    (hp : st.memory.1.remaining = marker::rest) (hm : marker.val < n) (current : Fin n) :
    (advance (realTwoPickPolicy n theta).compile k f st current).memory.1.remaining = rest := by
  simp only [advance, QueryPolicy.compile, realTwoPickPolicy, QueryTree.map_eval,
    hp, flushVirtual, hm, ite_true, List.tail_cons]

/-- For every augmented trace, driving the real policy by its real subsequence
reproduces exactly the augmented accepted set. This proves full-run simulation
before imposing a probability law or an external permutation. -/
theorem realTrace_simulation (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (l : List (Fin (n+24))) (st : ExecutionState (realTwoPickPolicy n theta).compile)
    (hp : st.memory.1.remaining = l)
    (hs : realPart n 24 st.memory.1.augmentedSeen = st.seen) :
    ((realTrace n 24 l).foldl (advance (realTwoPickPolicy n theta).compile k f) st).accepted.image
      (Fin.castAdd 24) =
      (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f))
        (liftRealExecution n theta st)).accepted := by
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    by_cases he : e.val < n
    · let current : Fin n := ⟨e.val,he⟩
      have heq : Fin.castAdd 24 current = e := by rfl
      have htrace : realTrace n 24 (e::rest) = current::realTrace n 24 rest := by
        rw [← heq, realTrace_real_cons]
      rw [htrace, List.foldl_cons, List.foldl_cons]
      rw [ih _ (realAdvance_remaining n k theta f st e rest hp he current)
        (realTwoPick_advance_seen n k theta f st current hs)]
      rw [lift_real_advance n k theta f st e rest hp he hs current, heq]
    · have he' : n ≤ e.val := by omega
      rw [realTrace_virtual_cons n 24 e he' rest,
        realFold_consumeVirtual n k theta f st e rest hp he' (realTrace n 24 rest)]
      have hp' : (consumeVirtual n theta st e).memory.1.remaining = rest := by
        simp only [consumeVirtual, hp, List.tail_cons]
      have hs' : realPart n 24 (consumeVirtual n theta st e).memory.1.augmentedSeen =
          (consumeVirtual n theta st e).seen := by
        simpa only [consumeVirtual, realPart_insert_virtual_val n 24 _ e he'] using hs
      rw [ih _ hp' hs', List.foldl_cons, lift_consumeVirtual n k theta (virtualExtension 24 f) st e he']

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.InterleavingLaw -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Extend a permutation of real labels by fixing every virtual label. -/
def liftRealPermutation (n v : ℕ) (sigma : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+v)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr sigma (Equiv.refl (Fin v))).trans finSumFinEquiv)

@[simp] theorem liftRealPermutation_real (n v : ℕ) (sigma : Equiv.Perm (Fin n)) (i : Fin n) :
    liftRealPermutation n v sigma (Fin.castAdd v i) = Fin.castAdd v (sigma i) := by
  simp [liftRealPermutation]

@[simp] theorem liftRealPermutation_virtual (n v : ℕ) (sigma : Equiv.Perm (Fin n)) (i : Fin v) :
    liftRealPermutation n v sigma (Fin.natAdd n i) = Fin.natAdd n i := by
  simp [liftRealPermutation]

/-- Replace the old real-label order by an independent external order while
retaining virtual labels and all real/virtual positions. Correctness of the
old-order extractor is separate from this purely algebraic distribution law. -/
def replaceRealOrder (n v : ℕ) (oldOrder : Equiv.Perm (Fin (n+v)) → Equiv.Perm (Fin n))
    (tau : Equiv.Perm (Fin (n+v))) (pi : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+v)) :=
  tau.trans (liftRealPermutation n v ((oldOrder tau).symm.trans pi))

/-- Uniform averaging after replacement has exactly the augmented uniform
law. This holds for any extractor; no probability or independence hypothesis
is silently assumed. The two finite averages represent independent uniforms. -/
theorem replaceRealOrder_sum (n v : ℕ)
    (oldOrder : Equiv.Perm (Fin (n+v)) → Equiv.Perm (Fin n))
    (F : Equiv.Perm (Fin (n+v)) → ℝ) :
    (∑ tau : Equiv.Perm (Fin (n+v)), ∑ pi : Equiv.Perm (Fin n),
      F (replaceRealOrder n v oldOrder tau pi)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ tau : Equiv.Perm (Fin (n+v)), F tau := by
  have hinner (tau : Equiv.Perm (Fin (n+v))) :
      (∑ pi : Equiv.Perm (Fin n), F (replaceRealOrder n v oldOrder tau pi)) =
        ∑ sigma : Equiv.Perm (Fin n), F (tau.trans (liftRealPermutation n v sigma)) := by
    unfold replaceRealOrder
    exact Fintype.sum_equiv (Equiv.mulRight (oldOrder tau)⁻¹) _ _ (fun _ => rfl)
  simp_rw [hinner]
  rw [sum_comm]
  have houter (sigma : Equiv.Perm (Fin n)) :
      (∑ tau : Equiv.Perm (Fin (n+v)), F (tau.trans (liftRealPermutation n v sigma))) =
        ∑ tau : Equiv.Perm (Fin (n+v)), F tau := by
    exact Fintype.sum_equiv (Equiv.mulLeft (liftRealPermutation n v sigma)) _ _ (fun _ => rfl)
  simp_rw [houter]
  simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealArrivalOrder -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- The real labels ordered by their positions in an augmented permutation.
This depends only on private randomness, before external arrivals are observed. -/
noncomputable def realArrivalOrder (n v : ℕ) (tau : Equiv.Perm (Fin (n+v))) : Equiv.Perm (Fin n) :=
  arrivalEquiv (fun i : Fin n => ((tau.symm (Fin.castAdd v i)).val : ℝ))

theorem realArrivalOrder_strict (n v : ℕ) (tau : Equiv.Perm (Fin (n+v))) :
    StrictMono (fun i : Fin n => tau.symm (Fin.castAdd v (realArrivalOrder n v tau i))) := by
  have hm := arrivalEquiv_monotone (fun i : Fin n => ((tau.symm (Fin.castAdd v i)).val : ℝ))
  have hi : Function.Injective (fun i : Fin n => tau.symm (Fin.castAdd v (realArrivalOrder n v tau i))) :=
    tau.symm.injective.comp ((Fin.castAdd_injective n v).comp (realArrivalOrder n v tau).injective)
  apply Monotone.strictMono_of_injective _ hi
  intro i j hij
  have h := hm hij
  change (tau.symm (Fin.castAdd v (realArrivalOrder n v tau i))).val ≤
    (tau.symm (Fin.castAdd v (realArrivalOrder n v tau j))).val
  exact Nat.cast_le.mp (show ((tau.symm (Fin.castAdd v (realArrivalOrder n v tau i))).val : ℝ) ≤
    ((tau.symm (Fin.castAdd v (realArrivalOrder n v tau j))).val : ℝ) from h)

/-- Relabeling retains the private real-arrival slots, now filled in the
external permutation's order. -/
theorem replaceRealOrder_real_slot (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n)) (i : Fin n) :
    replaceRealOrder n v (realArrivalOrder n v) tau pi
      (tau.symm (Fin.castAdd v (realArrivalOrder n v tau i))) = Fin.castAdd v (pi i) := by
  simp [replaceRealOrder, Equiv.trans_apply]

theorem replaceRealOrder_real_position (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n)) (i : Fin n) :
    (replaceRealOrder n v (realArrivalOrder n v) tau pi).symm (Fin.castAdd v (pi i)) =
      tau.symm (Fin.castAdd v (realArrivalOrder n v tau i)) := by
  apply (replaceRealOrder n v (realArrivalOrder n v) tau pi).injective
  simp only [Equiv.apply_symm_apply, replaceRealOrder_real_slot]

theorem replaceRealOrder_virtual_position (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n)) (i : Fin v) :
    (replaceRealOrder n v (realArrivalOrder n v) tau pi).symm (Fin.natAdd n i) =
      tau.symm (Fin.natAdd n i) := by
  apply (replaceRealOrder n v (realArrivalOrder n v) tau pi).injective
  simp [replaceRealOrder, Equiv.trans_apply]

/-- All real arrivals in the reconstructed augmented run occur in precisely
the externally supplied order. -/
theorem replaceRealOrder_real_positions_strict (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n)) :
    StrictMono (fun i : Fin n =>
      (replaceRealOrder n v (realArrivalOrder n v) tau pi).symm (Fin.castAdd v (pi i))) := by
  simpa only [replaceRealOrder_real_position] using realArrivalOrder_strict n v tau

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TraceOrder -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Projection to real labels retains increasing augmented positions. -/
theorem realTrace_positions (n v : ℕ) (tau : Equiv.Perm (Fin (n+v))) :
    (realTrace n v ((List.finRange (n+v)).map tau)).Pairwise
      (fun a b => tau.symm (Fin.castAdd v a) < tau.symm (Fin.castAdd v b)) := by
  have hp : ((List.finRange (n+v)).map tau).Pairwise (fun a b => tau.symm a < tau.symm b) := by
    simpa only [List.pairwise_map, Equiv.symm_apply_apply] using List.pairwise_lt_finRange (n+v)
  unfold realTrace
  apply List.Pairwise.filterMap _ _ hp
  intro a b hab i hi j hj
  have heq (a : Fin (n+v)) (i : Fin n)
      (h : (if h : a.val < n then some (⟨a.val,h⟩ : Fin n) else none) = some i) :
      Fin.castAdd v i = a := by
    split at h
    · simp only [Option.some.injEq] at h
      apply Fin.ext
      exact (congrArg Fin.val h).symm
    · cases h
  simpa only [heq a i hi, heq b j hj] using hab

/-- An augmented permutation whose real positions increase in order pi has
exactly pi as its externally observable real trace. -/
theorem realTrace_eq_of_positions (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n))
    (hpos : StrictMono (fun i : Fin n => tau.symm (Fin.castAdd v (pi i)))) :
    realTrace n v ((List.finRange (n+v)).map tau) = (List.finRange n).map pi := by
  have hp := realTrace_positions n v tau
  have hn : (realTrace n v ((List.finRange (n+v)).map tau)).Nodup := by
    apply hp.imp
    intro a b hab heq
    subst b
    exact lt_irrefl _ hab
  have hp' : ((List.finRange n).map pi).Pairwise
      (fun a b => tau.symm (Fin.castAdd v a) < tau.symm (Fin.castAdd v b)) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp (fun hab => hpos hab)
  have hperm : List.Perm (realTrace n v ((List.finRange (n+v)).map tau)) ((List.finRange n).map pi) := by
    apply (List.perm_ext_iff_of_nodup hn ((List.nodup_finRange n).map pi.injective)).mpr
    intro a
    simp only [mem_realTrace, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ => pi.surjective a, fun _ => tau.surjective (Fin.castAdd v a)⟩
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => False.elim (lt_asymm hab hba)) hp hp' hperm

/-- The reconstructed uniform augmented permutation induces exactly the
external real permutation, not just a permutation with the same distribution. -/
theorem replaceRealOrder_trace (n v : ℕ) (tau : Equiv.Perm (Fin (n+v)))
    (pi : Equiv.Perm (Fin n)) :
    realTrace n v ((List.finRange (n+v)).map (replaceRealOrder n v (realArrivalOrder n v) tau pi)) =
      (List.finRange n).map pi :=
  realTrace_eq_of_positions n v _ pi (replaceRealOrder_real_positions_strict n v tau pi)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PatternRelabel -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem liftRealPermutation_virtual_val (n v : ℕ) (sigma : Equiv.Perm (Fin n))
    (e : Fin (n+v)) (he : n ≤ e.val) : liftRealPermutation n v sigma e = e := by
  let i : Fin v := ⟨e.val-n,by omega⟩
  have hi : Fin.natAdd n i = e := by apply Fin.ext; simp only [Fin.val_natAdd]; dsimp [i]; omega
  rw [← hi, liftRealPermutation_virtual]

theorem liftRealPermutation_isReal (n v : ℕ) (sigma : Equiv.Perm (Fin n))
    (e : Fin (n+v)) : (liftRealPermutation n v sigma e).val < n ↔ e.val < n := by
  by_cases he : e.val < n
  · let i : Fin n := ⟨e.val,he⟩
    have hi : Fin.castAdd v i = e := rfl
    rw [← hi, liftRealPermutation_real]
    simp only [Fin.val_castAdd, (sigma i).isLt, i.isLt]
  · rw [liftRealPermutation_virtual_val n v sigma e (by omega)]

/-- Virtual-prefix processing ignores every real marker's private identity. -/
theorem flushVirtual_relabel (n : ℕ) (theta : List ℝ) (sigma : Equiv.Perm (Fin n))
    (st : TwoPickMemory n) (seen : Finset (Fin (n+24))) (pending : List (Fin (n+24))) :
    flushVirtual n theta st seen (pending.map (liftRealPermutation n 24 sigma)) =
      {flushVirtual n theta st seen pending with
        remaining := (flushVirtual n theta st seen pending).remaining.map (liftRealPermutation n 24 sigma)} := by
  induction pending generalizing st seen with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.map_cons, flushVirtual, liftRealPermutation_isReal]
    split
    · rfl
    · rename_i he
      rw [liftRealPermutation_virtual_val n 24 sigma e (by omega), ih]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PatternExecution -/
section
namespace SubmodularSecretary.GeneralEveryK

noncomputable def relabelPatternState (n : ℕ) (theta : List ℝ) (sigma : Equiv.Perm (Fin n))
    (st : ExecutionState (realTwoPickPolicy n theta).compile) :
    ExecutionState (realTwoPickPolicy n theta).compile :=
  {st with memory := ({st.memory.1 with
    remaining := st.memory.1.remaining.map (liftRealPermutation n 24 sigma)},st.memory.2)}

/-- Real marker identities are ignored by every observable transition. -/
theorem realAdvance_relabelPattern (n k : ℕ) (theta : List ℝ) (sigma : Equiv.Perm (Fin n))
    (f : Objective n) (st : ExecutionState (realTwoPickPolicy n theta).compile) (current : Fin n) :
    advance (realTwoPickPolicy n theta).compile k f (relabelPatternState n theta sigma st) current =
      relabelPatternState n theta sigma (advance (realTwoPickPolicy n theta).compile k f st current) := by
  simp only [advance, QueryPolicy.compile, realTwoPickPolicy, relabelPatternState,
    flushVirtual_relabel, QueryTree.map_eval, List.map_tail]

theorem realFold_relabelPattern (n k : ℕ) (theta : List ℝ) (sigma : Equiv.Perm (Fin n))
    (f : Objective n) (st : ExecutionState (realTwoPickPolicy n theta).compile) (l : List (Fin n)) :
    l.foldl (advance (realTwoPickPolicy n theta).compile k f) (relabelPatternState n theta sigma st) =
      relabelPatternState n theta sigma (l.foldl (advance (realTwoPickPolicy n theta).compile k f) st) := by
  induction l generalizing st with
  | nil => rfl
  | cons e rest ih =>
    rw [List.foldl_cons, List.foldl_cons, realAdvance_relabelPattern, ih]

/-- Replacing the private pattern's real label names preserves the actual
real-policy output for every oracle, clock vector and external permutation. -/
theorem realOutput_relabelPattern (n k : ℕ) (theta : List ℝ) (sigma : Equiv.Perm (Fin n))
    (f : Objective n) (tau : Equiv.Perm (Fin (n+24))) (clocks : Fin (n+24) → ℝ)
    (pi : Equiv.Perm (Fin n)) :
    output (realTwoPickPolicy n theta).compile k f
      (tau.trans (liftRealPermutation n 24 sigma),clocks) pi =
    output (realTwoPickPolicy n theta).compile k f (tau,clocks) pi := by
  have hinit :
      (⟨(realTwoPickPolicy n theta).compile.initial
        (tau.trans (liftRealPermutation n 24 sigma),clocks) (f ∅), ∅, ∅⟩ :
        ExecutionState (realTwoPickPolicy n theta).compile) =
      relabelPatternState n theta sigma
        ⟨(realTwoPickPolicy n theta).compile.initial (tau,clocks) (f ∅), ∅, ∅⟩ := by
    simp only [QueryPolicy.compile, realTwoPickPolicy, relabelPatternState, List.map_map,
      Equiv.trans_apply, Function.comp_def]
    rfl
  unfold output runList
  rw [hinit, realFold_relabelPattern]
  rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealOutputSimulation -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem real_run_trace_eq (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (tau : Equiv.Perm (Fin (n+24))) (clocks : Fin (n+24) → ℝ) :
    (runList (realTwoPickPolicy n theta).compile k f (tau,clocks)
      (realTrace n 24 ((List.finRange (n+24)).map tau))).accepted.image (Fin.castAdd 24) =
      output (twoPickPolicy n theta).compile k (virtualExtension 24 f) clocks tau := by
  let st : ExecutionState (realTwoPickPolicy n theta).compile :=
    ⟨(realTwoPickPolicy n theta).compile.initial (tau,clocks) (f ∅),∅,∅⟩
  have h := realTrace_simulation n k theta f ((List.finRange (n+24)).map tau) st rfl
    (by simp [st, QueryPolicy.compile, realTwoPickPolicy])
  simpa only [st, runList, output, liftRealExecution, QueryPolicy.compile,
    realTwoPickPolicy, virtualExtension, realPart_empty, image_empty] using h

/-- Complete pathwise output simulation using only n external real arrivals.
The seed contains the augmented pattern and private clocks independently of
that external permutation and of the objective. -/
theorem realTwoPick_output_simulation (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (tau : Equiv.Perm (Fin (n+24))) (clocks : Fin (n+24) → ℝ) (pi : Equiv.Perm (Fin n)) :
    (output (realTwoPickPolicy n theta).compile k f (tau,clocks) pi).image (Fin.castAdd 24) =
      output (twoPickPolicy n theta).compile k (virtualExtension 24 f) clocks
        (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi) := by
  have h := real_run_trace_eq n k theta f (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi) clocks
  rw [replaceRealOrder_trace] at h
  change (output (realTwoPickPolicy n theta).compile k f
    (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi,clocks) pi).image (Fin.castAdd 24) = _ at h
  unfold replaceRealOrder at h
  rw [realOutput_relabelPattern] at h
  exact h

/-- The pathwise value identity used in the expectation transfer. -/
theorem realTwoPick_value_simulation (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (tau : Equiv.Perm (Fin (n+24))) (clocks : Fin (n+24) → ℝ) (pi : Equiv.Perm (Fin n)) :
    f (output (realTwoPickPolicy n theta).compile k f (tau,clocks) pi) =
      virtualExtension 24 f (output (twoPickPolicy n theta).compile k (virtualExtension 24 f) clocks
        (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi)) := by
  rw [← realTwoPick_output_simulation]
  simp only [virtualExtension, realPart_image]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ClockMeasurability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def clockComparison (n : ℕ) (t : Fin n → ℝ) : Fin n → Fin n → Bool :=
  fun i j => decide (t i ≤ t j)

theorem clockComparison_measurable (n : ℕ) : Measurable (clockComparison n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  apply measurable_to_bool
  change MeasurableSet {t : Fin n → ℝ | decide (t i ≤ t j) = true}
  simp only [decide_eq_true_eq]
  exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)


/-- A fixed coordinate of a sorted private clock vector is measurable,
including at ties and with the out-of-range default zero. The proof factors
sorting through the finite matrix of clock comparisons. -/
theorem sortedClock_measurable (n i : ℕ) : Measurable (fun t : Fin n → ℝ =>
    (((List.finRange n).map t).mergeSort (· ≤ ·)).getD i 0) := by
  let select : (Fin n → ℝ) × (Fin n → Fin n → Bool) → ℝ := fun p =>
    (((List.finRange n).mergeSort p.2).map p.1).getD i 0
  have hm : Measurable select := by
    apply measurable_from_prod_countable_left
    intro cmp
    change Measurable (fun t : Fin n → ℝ =>
      (((List.finRange n).mergeSort cmp).map t).getD i 0)
    let l := (List.finRange n).mergeSort cmp
    by_cases hi : i < l.length
    · have heq : (fun t : Fin n → ℝ => (l.map t).getD i 0) = fun t => t l[i] := by
        funext t
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simp only [List.getElem_map]
      rw [heq]
      exact measurable_pi_apply _
    · have heq : (fun t : Fin n → ℝ => (l.map t).getD i 0) = fun _ => 0 := by
        funext t
        exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hi)
      rw [heq]
      exact measurable_const
  have h := hm.comp (measurable_id.prodMk (clockComparison_measurable n))
  convert h using 1
  funext t
  dsimp only [select, Function.comp_def, Prod.mk.eta, id_eq]
  have heq := List.map_mergeSort (l := List.finRange n) (f := t)
    (r := clockComparison n t) (s := fun a b : ℝ => decide (a ≤ b)) (by intros; rfl)
  rw [heq]

/-- The stage index selected from a public threshold list is measurable. -/
theorem stageIndex_measurable (schedule : List ℝ) :
    Measurable (fun t : ℝ => (schedule.filter (fun a => a ≤ t)).length) := by
  induction schedule with
  | nil => exact measurable_const
  | cons a schedule ih =>
    have heq : (fun t : ℝ => ((a::schedule).filter (fun a => a ≤ t)).length) =
        fun t => if a ≤ t then (schedule.filter (fun a => a ≤ t)).length + 1
          else (schedule.filter (fun a => a ≤ t)).length := by
      funext t
      by_cases h : a ≤ t <;> simp [List.filter_cons, h]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      ((measurable_of_countable (fun x : ℕ => x+1)).comp ih) ih

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickClockTransition -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Apart from consuming the clock head, a transition cannot inspect the
remaining private clock list. This supports a finite measurable branching
proof of admissibility, without exposing the future arrival permutation. -/
theorem twoPickStep_clock_tail (n : ℕ) (schedule : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (o : Observation (n+24)) (clocks : List ℝ) :
    (twoPickStep n schedule {st with clocks := clocks} e).eval o =
      let v := (twoPickStep n schedule {st with clocks := [clocks.headD 0]} e).eval o
      (({v.1.1 with clocks := clocks.tail}, v.1.2), v.2) := by
  cases st with
  | mk b old hist first base val thr done =>
    cases done <;> cases first <;>
      simp only [twoPickStep, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
        List.headD_cons, List.tail_cons, QueryTree.bind_eval]
    all_goals try dsimp only
    all_goals (try split_ifs) <;> simp_all [QueryTree.eval, QueryTree.map_eval] <;> omega

/-- A one-clock transition depends on its clock only through the public stage. -/
theorem twoPickStep_clock_stage_eq (n : ℕ) (schedule : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (t u : ℝ)
    (hs : (schedule.filter (fun a => a ≤ t)).length =
      (schedule.filter (fun a => a ≤ u)).length) :
    twoPickStep n schedule {st with clocks := [t]} e =
      twoPickStep n schedule {st with clocks := [u]} e := by
  dsimp +instances only [twoPickStep, List.headD_cons, List.tail_cons]
  simp only [hs]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickClockEquivalence -/
section
namespace SubmodularSecretary.GeneralEveryK

noncomputable def clockStages (schedule : List ℝ) (clocks : List ℝ) : List ℕ :=
  clocks.map (fun t => (schedule.filter (fun a => a ≤ t)).length)

def eraseMemoryClock {n : ℕ} (st : TwoPickMemory n) : TwoPickMemory n :=
  {st with clocks := []}

theorem replaceClock_of_erase_eq {n : ℕ} (s t : TwoPickMemory n)
    (h : eraseMemoryClock s = eraseMemoryClock t) (clocks : List ℝ) :
    {s with clocks := clocks} = {t with clocks := clocks} := by
  exact congrArg (fun m : TwoPickMemory n => {m with clocks := clocks}) h

/-- Equality of all operational memory fields and of the remaining public
stage sequence; actual real clock values may differ. -/
def MemoryClockEq {n : ℕ} (schedule : List ℝ) (s t : TwoPickMemory n) : Prop :=
  eraseMemoryClock s = eraseMemoryClock t ∧ clockStages schedule s.clocks = clockStages schedule t.clocks

theorem clockStages_head (schedule : List ℝ) (l l' : List ℝ)
    (h : clockStages schedule l = clockStages schedule l') :
    (schedule.filter (fun a => a ≤ l.headD 0)).length =
      (schedule.filter (fun a => a ≤ l'.headD 0)).length := by
  have hh := congrArg (fun xs : List ℕ => xs.headD ((schedule.filter (fun a => a ≤ (0 : ℝ))).length)) h
  simpa only [clockStages, List.headD_map] using hh

theorem clockStages_tail (schedule : List ℝ) (l l' : List ℝ)
    (h : clockStages schedule l = clockStages schedule l') :
    clockStages schedule l.tail = clockStages schedule l'.tail := by
  have hh := congrArg List.tail h
  simpa only [clockStages, List.map_tail] using hh

/-- A complete one-step bisimulation for stage-equivalent clock lists,
including oracle answers, query counts, and the accept/reject bit. -/
theorem twoPickStep_clock_equivalent (n : ℕ) (schedule : List ℝ)
    (s t : TwoPickMemory n) (h : MemoryClockEq schedule s t)
    (e : Fin (n+24)) (o : Observation (n+24)) :
    let v := (twoPickStep n schedule s e).eval o
    let w := (twoPickStep n schedule t e).eval o
    MemoryClockEq schedule v.1.1 w.1.1 ∧ v.1.2 = w.1.2 ∧ v.2 = w.2 := by
  have hs := twoPickStep_clock_tail n schedule s e o s.clocks
  have ht := twoPickStep_clock_tail n schedule t e o t.clocks
  have hb := replaceClock_of_erase_eq s t h.1 [t.clocks.headD 0]
  have hstep := twoPickStep_clock_stage_eq n schedule s e _ _
    (clockStages_head schedule s.clocks t.clocks h.2)
  rw [hb] at hstep
  dsimp only
  rw [hs, ht, hstep]
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · rfl
  · exact clockStages_tail schedule s.clocks t.clocks h.2

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickRunEquivalence -/
section
namespace SubmodularSecretary.GeneralEveryK

abbrev TwoPickExec (n : ℕ) (schedule : List ℝ) :=
  ExecutionState (twoPickPolicy n schedule).compile

def ExecutionClockEq (n : ℕ) (schedule : List ℝ) (s t : TwoPickExec n schedule) : Prop :=
  s.seen = t.seen ∧ s.accepted = t.accepted ∧ s.memory.2 = t.memory.2 ∧
    MemoryClockEq schedule s.memory.1 t.memory.1

theorem advance_clock_equivalent (n : ℕ) (schedule : List ℝ) (k : ℕ)
    (f : Objective (n+24)) (s t : TwoPickExec n schedule)
    (h : ExecutionClockEq n schedule s t) (e : Fin (n+24)) :
    ExecutionClockEq n schedule
      (advance (twoPickPolicy n schedule).compile k f s e)
      (advance (twoPickPolicy n schedule).compile k f t e) := by
  rcases s with ⟨⟨sm,sq⟩,ss,sa⟩
  rcases t with ⟨⟨tm,tq⟩,ts,ta⟩
  rcases h with ⟨hseen,hacc,hq,hm⟩
  dsimp only at hseen hacc hq hm
  subst ts; subst ta; subst tq
  let o : Observation (n+24) := ⟨insert e ss,sa,e,fun S => f S.val⟩
  have he := twoPickStep_clock_equivalent n schedule sm tm hm e o
  dsimp only [ExecutionClockEq, advance, QueryPolicy.compile, twoPickPolicy]
  exact ⟨rfl, by rw [he.2.1], by rw [he.2.2], he.1⟩

theorem fold_clock_equivalent (n : ℕ) (schedule : List ℝ) (k : ℕ)
    (f : Objective (n+24)) (l : List (Fin (n+24))) (s t : TwoPickExec n schedule)
    (h : ExecutionClockEq n schedule s t) :
    ExecutionClockEq n schedule
      (l.foldl (advance (twoPickPolicy n schedule).compile k f) s)
      (l.foldl (advance (twoPickPolicy n schedule).compile k f) t) := by
  induction l generalizing s t with
  | nil => exact h
  | cons e l ih =>
    exact ih _ _ (advance_clock_equivalent n schedule k f s t h e)

/-- Full augmented TwoPick output is unchanged when every public stage in
the sorted private clock sequence is unchanged. -/
theorem output_eq_of_clockStages (n : ℕ) (schedule : List ℝ) (k : ℕ)
    (f : Objective (n+24)) (seed seed' : Fin (n+24) → ℝ)
    (π : Equiv.Perm (Fin (n+24)))
    (h : clockStages schedule (((List.finRange (n+24)).map seed).mergeSort (· ≤ ·)) =
      clockStages schedule (((List.finRange (n+24)).map seed').mergeSort (· ≤ ·))) :
    output (twoPickPolicy n schedule).compile k f seed π =
      output (twoPickPolicy n schedule).compile k f seed' π := by
  apply (fold_clock_equivalent n schedule k f ((List.finRange (n+24)).map π)
    (⟨(twoPickPolicy n schedule).compile.initial seed (f ∅),∅,∅⟩)
    (⟨(twoPickPolicy n schedule).compile.initial seed' (f ∅),∅,∅⟩) ?_).2.1
  exact ⟨rfl,rfl,rfl,rfl,h⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickAdmissibility -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory Finset

noncomputable def stageVector (n : ℕ) (schedule : List ℝ) (seed : Fin n → ℝ) : Fin n → ℕ :=
  fun i => (schedule.filter (fun a => a ≤
    (((List.finRange n).map seed).mergeSort (· ≤ ·)).getD i 0)).length

theorem stageVector_measurable (n : ℕ) (schedule : List ℝ) :
    Measurable (stageVector n schedule) := by
  apply Measurable.of_eval
  intro i
  exact (stageIndex_measurable schedule).comp (sortedClock_measurable n i)

theorem clockStages_eq_of_stageVector (n : ℕ) (schedule : List ℝ)
    (seed seed' : Fin n → ℝ) (h : stageVector n schedule seed = stageVector n schedule seed') :
    clockStages schedule (((List.finRange n).map seed).mergeSort (· ≤ ·)) =
      clockStages schedule (((List.finRange n).map seed').mergeSort (· ≤ ·)) := by
  apply List.ext_getElem (by simp [clockStages])
  intro i hi hi'
  have hin : i < n := by simpa [clockStages] using hi
  have hh := congrFun h ⟨i,hin⟩
  simp only [stageVector, Fin.val_mk] at hh
  rw [List.getD_eq_getElem _ _ (by simpa using hin),
    List.getD_eq_getElem _ _ (by simpa using hin)] at hh
  simpa only [clockStages, List.getElem_map] using hh

/-- The actual augmented TwoPick output value is measurable for every
objective and fixed arrival permutation, with no schedule regularity needed. -/
theorem twoPick_output_value_measurable (n : ℕ) (schedule : List ℝ) (k : ℕ)
    (f : Objective (n+24)) (π : Equiv.Perm (Fin (n+24))) :
    Measurable (fun seed => f (output (twoPickPolicy n schedule).compile k f seed π)) := by
  have hf : (fun seed => f (output (twoPickPolicy n schedule).compile k f seed π)).FactorsThrough
      (stageVector (n+24) schedule) := by
    intro seed seed' hs
    dsimp only
    rw [output_eq_of_clockStages n schedule k f seed seed' π
      (clockStages_eq_of_stageVector (n+24) schedule seed seed' hs)]
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp hf
  rw [hg]
  exact (measurable_of_countable g).comp (stageVector_measurable (n+24) schedule)

/-- TwoPick is admissible under every finite private-clock law. Its finite
output range supplies a uniform integrable bound for every objective. -/
theorem twoPick_admissible (n : ℕ) (schedule : List ℝ) (k : ℕ)
    (law : Measure (Fin (n+24) → ℝ)) [IsFiniteMeasure law] :
    Admissible law (twoPickPolicy n schedule).compile k := by
  intro f π
  apply Integrable.of_bound (twoPick_output_value_measurable n schedule k f π).aestronglyMeasurable
    (∑ A : Finset (Fin (n+24)), ‖f A‖)
  filter_upwards with seed
  exact single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealSeedLaw -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- Private finite permutations carry the discrete measurable structure. -/
instance permutationMeasurableSpace (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
instance permutationMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) :=
  ⟨fun _ => trivial⟩

noncomputable def finiteUniformLaw (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  (PMF.uniformOfFintype α).toMeasure

instance finiteUniformLaw_probability (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (finiteUniformLaw α) := by unfold finiteUniformLaw; infer_instance

theorem finiteUniformLaw_integral (α : Type) [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (g : α → ℝ) :
    (∫ x, g x ∂finiteUniformLaw α) = (Fintype.card α : ℝ)⁻¹ * ∑ x, g x := by
  have hi : Integrable g (finiteUniformLaw α) := by
    have h : IntegrableOn g Set.univ (finiteUniformLaw α) := IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  rw [integral_fintype hi, mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Measure.real, finiteUniformLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [PMF.uniformOfFintype_apply]

/-- The private pattern and clocks are independent, and both laws are fixed
before the objective and the external arrival permutation. -/
noncomputable def realTwoPickLaw (n : ℕ) :
    Measure (Equiv.Perm (Fin (n+24)) × (Fin (n+24) → ℝ)) :=
  (finiteUniformLaw (Equiv.Perm (Fin (n+24)))).prod (uniformClocks (n+24))

instance realTwoPickLaw_probability (n : ℕ) : IsProbabilityMeasure (realTwoPickLaw n) := by
  unfold realTwoPickLaw
  infer_instance

theorem realTwoPick_value_measurable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (pi : Equiv.Perm (Fin n)) :
    Measurable (fun seed => f (output (realTwoPickPolicy n theta).compile k f seed pi)) := by
  apply measurable_from_prod_countable_right
  intro tau
  simp_rw [realTwoPick_value_simulation]
  exact twoPick_output_value_measurable n theta k (virtualExtension 24 f) _

/-- The real-arrival implementation is admissible for every finite seed law,
including the independent uniform pattern/clock law. -/
theorem realTwoPick_admissible (n k : ℕ) (theta : List ℝ)
    (law : Measure (Equiv.Perm (Fin (n+24)) × (Fin (n+24) → ℝ))) [IsFiniteMeasure law] :
    Admissible law (realTwoPickPolicy n theta).compile k := by
  intro f pi
  apply Integrable.of_bound (realTwoPick_value_measurable n k theta f pi).aestronglyMeasurable
    (∑ A : Finset (Fin n), ‖f A‖)
  filter_upwards with seed
  exact single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealExpectation -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

theorem realTwoPick_seed_integral (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (pi : Equiv.Perm (Fin n)) :
    (∫ seed, f (output (realTwoPickPolicy n theta).compile k f seed pi) ∂realTwoPickLaw n) =
      (Fintype.card (Equiv.Perm (Fin (n+24))) : ℝ)⁻¹ *
        ∑ tau : Equiv.Perm (Fin (n+24)), ∫ clocks,
          virtualExtension 24 f (output (twoPickPolicy n theta).compile k (virtualExtension 24 f) clocks
            (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi)) ∂uniformClocks (n+24) := by
  have hi := realTwoPick_admissible n k theta (realTwoPickLaw n) f pi
  unfold realTwoPickLaw at hi ⊢
  rw [integral_prod _ hi, finiteUniformLaw_integral]
  simp_rw [realTwoPick_value_simulation]

/-- Exact expectation transfer from augmented TwoPick to the n-real-arrival
implementation. No objective assumptions, selection-probability bounds, or
competitive-ratio conclusions are used in this identity. -/
theorem realTwoPick_expectedValue (n k : ℕ) (theta : List ℝ) (f : Objective n) :
    expectedValue (realTwoPickLaw n) (realTwoPickPolicy n theta).compile k f =
      expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k (virtualExtension 24 f) := by
  unfold expectedValue
  simp_rw [realTwoPick_seed_integral]
  rw [← mul_sum, sum_comm]
  let F := fun tau : Equiv.Perm (Fin (n+24)) =>
    ∫ clocks, virtualExtension 24 f (output (twoPickPolicy n theta).compile k (virtualExtension 24 f)
      clocks tau) ∂uniformClocks (n+24)
  change (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ((Fintype.card (Equiv.Perm (Fin (n+24))) : ℝ)⁻¹ *
      ∑ tau : Equiv.Perm (Fin (n+24)), ∑ pi : Equiv.Perm (Fin n),
        F (replaceRealOrder n 24 (realArrivalOrder n 24) tau pi)) = _
  rw [replaceRealOrder_sum]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ = (Fintype.card (Equiv.Perm (Fin (n+24))) : ℝ)⁻¹ * ∑ tau, F tau
  field_simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ErasedObservation -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- An erased program can always be interpreted by an augmented observation,
even without a consistency invariant. This is useful for pathwise accounting. -/
theorem QueryTree.eraseVirtual_eval_observation {n v : ℕ} {α : Type}
    (tree : QueryTree (n+v) α) (seen accepted : Finset (Fin (n+v))) (current : Fin (n+v))
    (o : Observation n) :
    (tree.eraseVirtual seen).eval o =
      tree.eval (⟨seen,accepted,current,fun S => o.value (realPart n v S.val)⟩ : Observation (n+v)) := by
  induction tree with
  | pure a => rfl
  | ask S next ih =>
    simp only [eraseVirtual, eval, Observation.value]
    rw [ih]
    rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QueryCredit -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- A nonnegative stored credit amortizes all adaptive queries, uniformly over
all oracles, seeds and arrival permutations. The initial empty query is counted. -/
theorem QueryPolicy.queryBound_of_credit {Ω : Type} {n : ℕ}
    (P : QueryPolicy Ω n) (k b : ℕ) (credit : P.State → ℕ)
    (hinit : ∀ seed value, credit (P.initial seed value) = 0)
    (hstep : ∀ st seen accepted current (o : Observation n),
      ((P.step st seen accepted current).eval o).2 +
        credit ((P.step st seen accepted current).eval o).1.1 ≤ credit st+b) :
    P.QueryBound k (b*n+1) := by
  have step (f : Objective n) (st : ExecutionState P.compile) (e : Fin n) :
      (advance P.compile k f st e).memory.2 + credit (advance P.compile k f st e).memory.1 ≤
        st.memory.2 + credit st.memory.1 + b := by
    let o : Observation n := ⟨insert e st.seen,st.accepted,e,fun S => f S.val⟩
    let out := (P.step st.memory.1 (insert e st.seen) st.accepted e).eval o
    have h := hstep st.memory.1 (insert e st.seen) st.accepted e o
    change out.2 + credit out.1.1 ≤ credit st.memory.1+b at h
    change st.memory.2 + out.2 + credit out.1.1 ≤ st.memory.2+credit st.memory.1+b
    omega
  have aux (f : Objective n) (l : List (Fin n)) (st : ExecutionState P.compile) :
      (l.foldl (advance P.compile k f) st).memory.2 +
        credit (l.foldl (advance P.compile k f) st).memory.1 ≤
      st.memory.2 + credit st.memory.1 + b*l.length := by
    induction l generalizing st with
    | nil => simp
    | cons e l ih =>
      have hi := ih (advance P.compile k f st e)
      have hs := step f st e
      simp only [List.foldl_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  intro f seed pi
  have h := aux f ((List.finRange n).map pi)
    ⟨P.compile.initial seed (f ∅), ∅, ∅⟩
  simp only [List.length_map, List.length_finRange] at h
  change P.queries k f seed pi +
    credit (runList P.compile k f seed ((List.finRange n).map pi)).memory.1 ≤
    1 + credit (P.initial seed (f ∅)) + b*n at h
  rw [hinit] at h
  omega

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealTwoPickQueries -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- The n-real-arrival implementation uses at most 2n+1 value queries,
pathwise, for every objective, private pattern and external permutation. -/
theorem realTwoPick_queryBound (n k : ℕ) (theta : List ℝ) :
    (realTwoPickPolicy n theta).QueryBound k (2*n+1) := by
  apply QueryPolicy.queryBound_of_credit (realTwoPickPolicy n theta) k 2 (fun st => twoPickCredit st.augmented)
  · intro seed value
    simp [realTwoPickPolicy, twoPickPolicy, twoPickCredit, realHistoryCount]
  · intro st seen accepted current o
    let ready := flushVirtual n theta st.augmented st.augmentedSeen st.remaining
    let e := Fin.castAdd 24 current
    let augObs : Observation (n+24) :=
      ⟨insert e ready.augmentedSeen, ∅, e, fun S => o.value (realPart n 24 S.val)⟩
    have hc := flushVirtual_credit n theta st.augmented st.augmentedSeen st.remaining
    have hb := twoPickStep_amortized n theta ready.augmented e augObs
    simp only [e, Fin.val_castAdd, current.isLt, ite_true, Nat.mul_one] at hb
    simp only [realTwoPickPolicy, QueryTree.map_eval]
    change (((twoPickStep n theta ready.augmented e).eraseVirtual
      (insert e ready.augmentedSeen)).eval o).2 +
        twoPickCredit (((twoPickStep n theta ready.augmented e).eraseVirtual
          (insert e ready.augmentedSeen)).eval o).1.1 ≤ _
    rw [QueryTree.eraseVirtual_eval_observation _ _ ∅ e o]
    exact hb.trans (Nat.add_le_add_right hc 2)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LinearProgramming -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The weak-duality inequality used in `ek:prop-twopick-cert`.
It applies to any nonpositive dual vector, including one with nonzero residual.
This is an algebraic supporting result, not a two-pick policy guarantee. -/
theorem box_dual_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (b y : ι → ℝ) (c U x : κ → ℝ)
    (hy : ∀ i, y i ≤ 0) (hx0 : ∀ j, 0 ≤ x j) (hxU : ∀ j, x j ≤ U j)
    (hAx : ∀ i, ∑ j, A i j * x j ≤ b i) :
    (∑ i, b i * y i) +
      (∑ j, U j * min 0 (c j - ∑ i, A i j * y i)) ≤ ∑ j, c j * x j := by
  have hby : (∑ i, b i * y i) ≤ ∑ j, (∑ i, A i j * y i) * x j := by
    calc
      _ ≤ ∑ i, (∑ j, A i j * x j) * y i :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonpos_right (hAx i) (hy i))
      _ = _ := by
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        ring
  have hr (j : κ) : U j * min 0 (c j - ∑ i, A i j * y i) ≤
      (c j - ∑ i, A i j * y i) * x j := by
    by_cases h : 0 ≤ c j - ∑ i, A i j * y i
    · rw [min_eq_left h, mul_zero]
      exact mul_nonneg h (hx0 j)
    · rw [min_eq_right (not_le.mp h).le, mul_comm]
      exact mul_le_mul_of_nonpos_left (hxU j) (not_le.mp h).le
  calc
    _ ≤ (∑ j, (∑ i, A i j * y i) * x j) +
        ∑ j, (c j - ∑ i, A i j * y i) * x j :=
      add_le_add hby (sum_le_sum (fun j _ => hr j))
    _ = _ := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickLP -/
section
/-! The finite LP in `ek:thm-twopick-lp`. Four blocks of ten real variables
are t, y, X, Y. Indices are zero-based; this is only a reindexing. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

abbrev TwoPickPoint := Fin 40 → ℝ
abbrev TwoPickForm := Fin 40 → ℚ

def blockIndex (block : Fin 4) (r : Fin 10) : Fin 40 :=
  ⟨10*block.val+r.val, by omega⟩

def tvar (x : TwoPickPoint) (r : Fin 10) : ℝ := x (blockIndex 0 r)
def yvar (x : TwoPickPoint) (r : Fin 10) : ℝ := x (blockIndex 1 r)
def Xvar (x : TwoPickPoint) (r : Fin 10) : ℝ := x (blockIndex 2 r)
def Yvar (x : TwoPickPoint) (r : Fin 10) : ℝ := x (blockIndex 3 r)

/-- Exact feasibility constraints from `ek:thm-twopick-lp`.
The t-order is expressed by its nine adjacent inequalities. -/
structure TwoPickFeasible (k : ℕ) (I : Finset (Fin 10)) (x : TwoPickPoint) : Prop where
  t_nonneg : ∀ r, 0 ≤ tvar x r
  t_upper : ∀ r, tvar x r ≤ 1
  t_order : ∀ r : Fin 9, tvar x ⟨r.val+1, by omega⟩ ≤ tvar x ⟨r.val, by omega⟩
  cover : 1 ≤ (∑ r ∈ I, tvar x r) + (k-I.card)*tvar x 9
  y_nonneg : ∀ r, 0 ≤ yvar x r
  y_zero : ∀ r ∈ I, yvar x r = 0
  y_sum : (∑ r, yvar x r) ≤ 1
  X_nonneg : ∀ r, 0 ≤ Xvar x r
  X_upper : ∀ r, Xvar x r ≤ k
  Y_nonneg : ∀ r, 0 ≤ Yvar x r
  Y_upper : ∀ r, Yvar x r ≤ k
  gain : ∀ r, 1 ≤ Xvar x r + Yvar x r + tvar x r + yvar x r
  high : ∀ r, Xvar x r ≤ ∑ i ∈ I.filter (fun i => i < r), tvar x i
  low : ∀ r, Yvar x r ≤
    (∑ i ∈ I.filter (fun i => r < i), tvar x i) + (k-I.card)*tvar x 9

/-- The coefficient data are separate from their analytic lower-bound proofs. -/
def twoPickObjective (k : ℕ) (I : Finset (Fin 10))
    (p : Fin 10 → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ) (x : TwoPickPoint) : ℝ :=
  ∑ r : Fin 10, (p r*tvar x r +
    alpha r (k - if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card * Xvar x r +
    beta r (k - if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card * Yvar x r)

/-- The LP lower-bound premise of `ek:thm-twopick-lp`. This is not the
full theorem connecting the LP to TwoPick's expected value. -/
def TwoPickLPBounds (k : ℕ) (p : Fin 10 → ℝ)
    (alpha beta : Fin 10 → ℕ → ℕ → ℝ) (rho : ℝ) : Prop :=
  ∀ I : Finset (Fin 10), I.card ≤ k → ∀ x : TwoPickPoint,
    TwoPickFeasible k I x → rho ≤ twoPickObjective k I p alpha beta x

def basisForm (j : Fin 40) : TwoPickForm := fun i => if i = j then 1 else 0

def evalForm (a : TwoPickForm) (x : TwoPickPoint) : ℝ := ∑ j, (a j : ℝ)*x j

@[simp] theorem evalForm_basis (j : Fin 40) (x : TwoPickPoint) :
    evalForm (basisForm j) x = x j := by simp [evalForm, basisForm, apply_ite]
@[simp] theorem evalForm_add (a b : TwoPickForm) (x : TwoPickPoint) :
    evalForm (a+b) x = evalForm a x + evalForm b x := by
  simp [evalForm, add_mul, sum_add_distrib]
@[simp] theorem evalForm_sub (a b : TwoPickForm) (x : TwoPickPoint) :
    evalForm (a-b) x = evalForm a x - evalForm b x := by
  simp [evalForm, sub_mul, sum_sub_distrib]
@[simp] theorem evalForm_neg (a : TwoPickForm) (x : TwoPickPoint) :
    evalForm (-a) x = -evalForm a x := by simp [evalForm]
@[simp] theorem evalForm_smul (r : ℚ) (a : TwoPickForm) (x : TwoPickPoint) :
    evalForm (r • a) x = (r : ℝ)*evalForm a x := by
  simp [evalForm, mul_assoc, mul_sum]
@[simp] theorem evalForm_sum {ι : Type*} (S : Finset ι) (a : ι → TwoPickForm) (x : TwoPickPoint) :
    evalForm (∑ i ∈ S, a i) x = ∑ i ∈ S, evalForm (a i) x := by
  simp only [evalForm, Finset.sum_apply, Rat.cast_sum, sum_mul]
  rw [sum_comm]

inductive TwoPickRow where
  | order : Fin 9 → TwoPickRow
  | cover : TwoPickRow
  | ysum : TwoPickRow
  | gain : Fin 10 → TwoPickRow
  | low : Fin 10 → TwoPickRow
  | high : Fin 10 → TwoPickRow
  deriving DecidableEq

def TwoPickRow.form (k : ℕ) (I : Finset (Fin 10)) : TwoPickRow → TwoPickForm
  | .order r => basisForm (blockIndex 0 ⟨r.val+1, by omega⟩) - basisForm (blockIndex 0 ⟨r.val, by omega⟩)
  | .cover => -(∑ i ∈ I, basisForm (blockIndex 0 i)) - (k-I.card : ℚ) • basisForm (blockIndex 0 9)
  | .ysum => ∑ i ∈ univ.filter (fun i => i ∉ I), basisForm (blockIndex 1 i)
  | .gain r => -basisForm (blockIndex 0 r) - basisForm (blockIndex 1 r) -
      basisForm (blockIndex 2 r) - basisForm (blockIndex 3 r)
  | .low r => basisForm (blockIndex 3 r) -
      (∑ i ∈ I.filter (fun i => r < i), basisForm (blockIndex 0 i)) -
      (k-I.card : ℚ) • basisForm (blockIndex 0 9)
  | .high r => basisForm (blockIndex 2 r) -
      (∑ i ∈ I.filter (fun i => i < r), basisForm (blockIndex 0 i))

def TwoPickRow.rhs : TwoPickRow → ℚ
  | .cover | .gain _ => -1
  | .ysum => 1
  | _ => 0

/-- Every source-feasible point satisfies every row of the certificate matrix. -/
theorem TwoPickFeasible.row_bound (k : ℕ) (I : Finset (Fin 10))
    (x : TwoPickPoint) (hx : TwoPickFeasible k I x) (row : TwoPickRow) :
    evalForm (row.form k I) x ≤ (row.rhs : ℝ) := by
  cases row with
  | order r =>
    simpa [TwoPickRow.form, TwoPickRow.rhs, tvar, sub_nonpos] using hx.t_order r
  | cover =>
    simp only [TwoPickRow.form, TwoPickRow.rhs, evalForm_sub, evalForm_neg,
      evalForm_sum, evalForm_basis, evalForm_smul, Rat.cast_neg, Rat.cast_one]
    change -(∑ i ∈ I, tvar x i) - ((k-I.card : ℚ) : ℝ)*tvar x 9 ≤ -1
    have := hx.cover
    push_cast
    linarith
  | ysum =>
    simp only [TwoPickRow.form, TwoPickRow.rhs, evalForm_sum, evalForm_basis, Rat.cast_one]
    apply le_trans _ hx.y_sum
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hx.y_nonneg i)
  | gain r =>
    simp only [TwoPickRow.form, TwoPickRow.rhs, evalForm_sub, evalForm_neg,
      evalForm_basis, Rat.cast_neg, Rat.cast_one]
    have := hx.gain r
    change -tvar x r - yvar x r - Xvar x r - Yvar x r ≤ -1
    linarith
  | low r =>
    simp only [TwoPickRow.form, TwoPickRow.rhs, evalForm_sub, evalForm_sum,
      evalForm_basis, evalForm_smul, Rat.cast_zero]
    change Yvar x r - (∑ i ∈ I.filter (fun i => r < i), tvar x i) -
      ((k-I.card : ℚ) : ℝ)*tvar x 9 ≤ 0
    have := hx.low r
    push_cast
    linarith
  | high r =>
    simp only [TwoPickRow.form, TwoPickRow.rhs, evalForm_sub, evalForm_sum,
      evalForm_basis, Rat.cast_zero]
    exact sub_nonpos.mpr (hx.high r)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickStatements -/
section
/-! Source-faithful two-pick analytic targets, stated over the augmented-label
experiment. The separate simulation bridge to n real external arrivals is
proved in TwoPickAchievable.lean; these definitions do not assume that bridge. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

def ValidSchedule (theta : List ℝ) : Prop :=
  theta ≠ [] ∧ theta.Pairwise (· < ·) ∧ ∀ t ∈ theta, 0 < t ∧ t < 1

noncomputable def thresholdProduct (theta : List ℝ) (s : ℕ) : ℝ :=
  ∏ i ∈ range (s+1), theta.getD i 1

/-- P_{r+1} in `ek:lem-twopick-joint`; r is the number of better labels. -/
noncomputable def twoPickPKernel (theta : List ℝ) (r : ℕ) : ℝ :=
  ∑ s ∈ range theta.length, thresholdProduct theta s *
    ∑ a ∈ range (min r s + 1), (Nat.choose r a : ℝ) *
      ∫ u in theta.getD s 1..theta.getD (s+1) 1,
        u ^ ((a : ℤ) - (s : ℤ) - 1) * (1-u)^(r-a)

/-- Q_{h,j+1} in `ek:lem-twopick-joint`; both finite table indices are zero-based. -/
noncomputable def twoPickQKernel (theta : List ℝ) (h j : ℕ) : ℝ :=
  ∑ s ∈ range theta.length, thresholdProduct theta s *
    ∑ a ∈ range (min h s + 1), (Nat.choose h a : ℝ) *
      ∫ v in theta.getD s 1..1, ((1-v)^(h+j-a)/v) *
        ∫ u in theta.getD s 1..min v (theta.getD (s+1) 1), u ^ ((a : ℤ) - (s : ℤ))

noncomputable def realClassMass (q : ℕ → ℕ → ℝ) (r ell a : ℕ) : ℝ :=
  (∑ j ∈ range (ell-a), q r j) + ∑ i ∈ range a, q (r-i-1) (ell-a+i)

/-- Exactly the class conditions of `ek:lem-twopick-class`, including the tail. -/
def TwoPickClassHypotheses (k : ℕ) (q : ℕ → ℕ → ℝ)
    (alpha beta : Fin 10 → ℕ → ℕ → ℝ) : Prop :=
  ∀ r : Fin 10, ∀ m, m = k-1 ∨ m = k → ∀ H, H ≤ min r.val m →
    0 ≤ alpha r m H ∧ 0 ≤ beta r m H ∧
    (∀ d, 1 ≤ d → d ≤ m → ∀ a, d+H-m ≤ a → a ≤ min H d →
      ∀ ell, d ≤ ell → ell ≤ 20 →
        alpha r m H*a + beta r m H*(d-a) ≤ realClassMass q r ell a) ∧
    alpha r m H*H + beta r m H*(m-H) ≤ ∑ j ∈ range 20, q r j

/-- The paper's augmented experiment has n real labels and 24 independent
virtual labels. The seed law is fixed independently of f and the permutation. -/
def TwoPickRatio (theta : List ℝ) (k : ℕ) (rho : ℝ) : Prop :=
  ∀ n, k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
    rho * optimum k f ≤ expectedValue (uniformClocks (n+24))
      (twoPickPolicy n theta).compile k (virtualExtension 24 f)

/-- `ek:thm-twopick-lp`: “If every such program has value at least rho,
then E[f(A)] ≥ rho OPT for TwoPick(theta).” This states the complete LP-to-
expectation implication in the augmented experiment; it does not assume the
stochastic conclusion as a premise. Kernel lower bounds and class hypotheses
are exactly the source's assumptions. The real-arrival simulation bridge is
proved separately in TwoPickAchievable.lean. The theorem `twoPickLPTransport`
in TwoPickTransport.lean proves this proposition. -/
def TwoPickLPTransport : Prop :=
  ∀ k, k = 2 ∨ k = 3 → ∀ theta, ValidSchedule theta →
  ∀ (p : Fin 10 → ℝ) (q : ℕ → ℕ → ℝ)
    (alpha beta : Fin 10 → ℕ → ℕ → ℝ) (rho : ℝ),
    (∀ r, 0 ≤ p r ∧ p r ≤ twoPickPKernel theta r) →
    (∀ h : Fin 10, ∀ j : Fin 20, 0 ≤ q h j ∧ q h j ≤ twoPickQKernel theta h j) →
    TwoPickClassHypotheses k q alpha beta → TwoPickLPBounds k p alpha beta rho →
      TwoPickRatio theta k rho

/-- `ek:prop-twopick-cert`: “TwoPick(theta) achieves rho_2=0.3734 ... and
rho_3=0.3111 ... for every n ≥ k.” The schedule decimals are exact rationals.
This is the complete performance target in the augmented experiment, not the
finite LP certificate theorem. -/
def TwoPickCertifiedRatios : Prop :=
  TwoPickRatio [2825/10000,7224/10000] 2 (3734/10000) ∧
  TwoPickRatio [2758/10000,4704/10000,6663/10000,8222/10000] 3 (3111/10000)

/-- Additional execution obligation: 2n+1 queries, at most two picks, and
integrability, for both source schedules. The conversion from an augmented
oracle to an n-label real oracle is not contained in this proposition. -/
def TwoPickExecution : Prop :=
  ∀ k, k = 2 ∨ k = 3 → ∀ theta, ValidSchedule theta → ∀ n, k ≤ n →
    (twoPickPolicy n theta).QueryBound k (2*n+1) ∧
    Admissible (uniformClocks (n+24)) (twoPickPolicy n theta).compile k ∧
    ∀ f seed π, (output (twoPickPolicy n theta).compile k f seed π).card ≤ 2

end SubmodularSecretary.GeneralEveryK
end
