import SubmodularSecretary.Coverage
import SubmodularSecretary.Pricing
import SubmodularSecretary.TwoPickPolicy

/-! ## GeneralEveryK.PriorityRanking -/
section
namespace SubmodularSecretary.GeneralEveryK

noncomputable def priorityLabels {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α) : List (Fin n) :=
  (List.finRange n).mergeSort (fun a b => key b ≤ key a)

theorem priorityLabels_nodup {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α) :
    (priorityLabels n key).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange n)

theorem priorityLabels_sorted {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α) :
    (priorityLabels n key).Pairwise (fun a b => key b ≤ key a) := by
  letI : Std.Total (fun a b : Fin n => key b ≤ key a) := ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans (Fin n) (fun a b => key b ≤ key a) := ⟨fun _ _ _ h h' => le_trans h' h⟩
  exact List.pairwise_mergeSort' _ _

/-- Priority rankings are fixed before random arrival times. This retains the
algorithm's full tie-breaking key, rather than sorting only singleton values. -/
noncomputable def priorityRanking {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α) : Equiv.Perm (Fin n) :=
  let l := priorityLabels n key
  let hlen : l.length = n := by simp [l, priorityLabels]
  (finCongr hlen).symm.trans
    ((priorityLabels_nodup n key).getEquivOfForallMemList l (fun i => by
      change i ∈ (List.finRange n).mergeSort (fun a b => key b ≤ key a)
      rw [(List.mergeSort_perm _ _).mem_iff]
      exact List.mem_finRange i))

theorem priorityRanking_antitone {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α) :
    Antitone (fun i => key (priorityRanking n key i)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · subst j; rfl
  · exact (List.pairwise_iff_get.mp (priorityLabels_sorted n key)) _ _ hlt

theorem priorityRanking_strictAnti {α : Type} [LinearOrder α] (n : ℕ) (key : Fin n → α)
    (hk : Function.Injective key) : StrictAnti (fun i => key (priorityRanking n key i)) :=
  (priorityRanking_antitone n key).strictAnti_of_injective (hk.comp (priorityRanking n key).injective)

noncomputable def twoPickSingletonPriority (n : ℕ) (f : Objective (n+24)) (e : Fin (n+24)) : FirstPriority n :=
  toLex (f {e},e)

theorem twoPickSingletonPriority_injective (n : ℕ) (f : Objective (n+24)) :
    Function.Injective (twoPickSingletonPriority n f) := by
  intro e d h
  exact congrArg (fun x : FirstPriority n => (ofLex x).2) h

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickHistory -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Canonical memory before the first pick, retaining the true singleton
value of each previously observed label. -/
noncomputable def beforeFirstMemory (n : ℕ) (f : Objective n) (clocks : List ℝ)
    (history : List (Fin (n+24))) : TwoPickMemory n :=
  ⟨f ∅,clocks,history.map (fun e => (e,virtualExtension 24 f {e})),none,∅,f ∅,[],false⟩

/-- Correct singleton answer on an observed label, including query-free
virtual labels whose singleton value is the empty-set value. -/
theorem singletonQuery_true_value (n : ℕ) (f : Objective n) (seen accepted : Finset (Fin (n+24)))
    (e : Fin (n+24)) (he : e ∈ seen) :
    ((singletonQuery n (f ∅) e).eval
      (⟨seen,accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      virtualExtension 24 f {e} := by
  rw [singletonQuery_eval]
  by_cases hr : e.val < n
  · simp only [hr, ite_true, Observation.value]
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr he)]
  · simp only [hr, ite_false]
    unfold virtualExtension
    rw [show ({e} : Finset (Fin (n+24))) = insert e ∅ by rfl,
      realPart_insert_virtual_val n 24 ∅ e (by omega), realPart_empty]

noncomputable def firstHistoryRank (n : ℕ) (f : Objective n)
    (history : List (Fin (n+24))) (e : Fin (n+24)) : ℕ :=
  1+(history.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) e <
    twoPickSingletonPriority n (virtualExtension 24 f) d)).length

theorem beforeFirst_rank_eq (n : ℕ) (f : Objective n) (history : List (Fin (n+24)))
    (e : Fin (n+24)) :
    1+((history.map (fun d => (d,virtualExtension 24 f {d}))).filter
      (fun p => (toLex (virtualExtension 24 f {e},e) : FirstPriority n) < toLex (p.2,p.1))).length =
      firstHistoryRank n f history e := by
  simp [firstHistoryRank, twoPickSingletonPriority, List.filter_map, Function.comp_def]
  rfl

/-- A nonqualifying real or virtual arrival preserves the canonical
pre-first memory and appends exactly its true singleton value. -/
theorem beforeFirst_reject (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (e : Fin (n+24)) (he : e ∈ seen)
    (hr : ¬firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    ((twoPickStep n theta (beforeFirstMemory n f clocks history) e).eval
      (⟨seen,accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      (beforeFirstMemory n f clocks.tail (history++[e]),false) := by
  dsimp +instances only [twoPickStep, beforeFirstMemory]
  simp only [Bool.false_eq_true, ite_false, QueryTree.bind_eval]
  rw [singletonQuery_true_value n f seen accepted e he, beforeFirst_rank_eq]
  simp only [hr, ite_false, QueryTree.eval, List.map_append, List.map_cons, List.map_nil]

/-- A qualifying arrival becomes the retained first pick, irrespective of
whether it is proper and hence actually accepted. -/
theorem beforeFirst_choose (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (e : Fin (n+24)) (he : e ∈ seen)
    (hr : firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    (((twoPickStep n theta (beforeFirstMemory n f clocks history) e).eval
      (⟨seen,accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1).first = some e := by
  dsimp +instances only [twoPickStep, beforeFirstMemory]
  simp only [Bool.false_eq_true, ite_false, QueryTree.bind_eval]
  rw [singletonQuery_true_value n f seen accepted e he, beforeFirst_rank_eq]
  simp only [hr, ite_true, QueryTree.map_eval]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickPersistent -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem twoPickStep_first_persistent (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (z e : Fin (n+24)) (hz : st.first = some z) (o : Observation (n+24)) :
    (((twoPickStep n theta st e).eval o).1.1).first = some z := by
  by_cases hf : st.finished = true
  · simp [twoPickStep, hf, QueryTree.eval, hz]
  have hf' : st.finished = false := Bool.eq_false_iff.mpr hf
  simp only [twoPickStep, hf', Bool.false_eq_true, ite_false, hz]
  split_ifs <;> simp [QueryTree.eval, hz]

theorem twoPick_advance_first_persistent (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile) (z e : Fin (n+24))
    (hz : st.memory.1.first = some z) :
    (advance (twoPickPolicy n theta).compile k f st e).memory.1.first = some z := by
  exact twoPickStep_first_persistent n theta st.memory.1 z e hz
    ⟨insert e st.seen,st.accepted,e,fun S => f S.val⟩

/-- Once selected, the first-pick label remains identifiable at the end of
every continuation, even after the second acceptance or reaching capacity. -/
theorem twoPick_fold_first_persistent (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile) (z : Fin (n+24))
    (hz : st.memory.1.first = some z) (l : List (Fin (n+24))) :
    (l.foldl (advance (twoPickPolicy n theta).compile k f) st).memory.1.first = some z := by
  induction l generalizing st with
  | nil => exact hz
  | cons e rest ih => exact ih _ (twoPick_advance_first_persistent n k theta f st z e hz)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickExecution -/
section
namespace SubmodularSecretary.GeneralEveryK

def RejectFirstTrace (n : ℕ) (theta : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (clocks : List ℝ) : List (Fin (n+24)) → Prop
  | [] => True
  | e::rest =>
      ¬ firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length ∧
      RejectFirstTrace n theta f (history++[e]) clocks.tail rest

theorem beforeFirst_advance_reject (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (e : Fin (n+24))
    (hr : ¬firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e).memory.1 =
      beforeFirstMemory n f clocks.tail (history++[e]) := by
  have h := beforeFirst_reject n theta clocks f history (insert e st.seen) st.accepted e (by simp) hr
  change (((twoPickStep n theta st.memory.1 e).eval
    (⟨insert e st.seen,st.accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1) = _
  rw [hm]
  exact congrArg Prod.fst h

theorem beforeFirst_advance_choose (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (e : Fin (n+24))
    (hr : firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e).memory.1.first = some e := by
  change (((twoPickStep n theta st.memory.1 e).eval
    (⟨insert e st.seen,st.accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1).first = _
  rw [hm]
  exact beforeFirst_choose n theta clocks f history (insert e st.seen) st.accepted e (by simp) hr

theorem beforeFirst_fold_reject (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (l : List (Fin (n+24)))
    (hr : RejectFirstTrace n theta f history clocks l) :
    (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).memory.1 =
      beforeFirstMemory n f (clocks.drop l.length) (history++l) := by
  induction l generalizing history clocks st with
  | nil => simpa using hm
  | cons e rest ih =>
    have hh := ih clocks.tail (history++[e])
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e)
      (beforeFirst_advance_reject n k theta clocks f history st hm e hr.1) hr.2
    simpa only [List.foldl_cons, List.length_cons, List.drop_tail, List.append_assoc,
      List.singleton_append] using hh

/-- The actual query program selects the designated candidate after any
rejected prefix and retains it as the first pick through the entire suffix. -/
theorem firstPick_execution_sufficient (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history pre suf : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (e : Fin (n+24))
    (hp : RejectFirstTrace n theta f history clocks pre)
    (he : firstHistoryRank n f (history++pre) e ≤
      (theta.filter (fun a => a ≤ (clocks.drop pre.length).headD 0)).length) :
    ((pre++e::suf).foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).memory.1.first =
      some e := by
  rw [List.foldl_append, List.foldl_cons]
  apply twoPick_fold_first_persistent
  exact beforeFirst_advance_choose n k theta _ f _ _
    (beforeFirst_fold_reject n k theta clocks f history st hm pre hp) e he

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickSubmodularity -/
section
/-! Deterministic ingredients of the LP reduction in `ek:thm-twopick-lp`.
In particular, the total normalized harm constraint does not assume monotonicity
or normalization. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- A fixed-base upper bound using signed, rather than positive, marginals. -/
theorem union_gain_le_marginals {n : ℕ} {f : Objective n} (hf : Submodular f)
    (B C : Finset (Fin n)) :
    f (B ∪ C) - f B ≤ ∑ e ∈ C, (f (insert e B) - f B) := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert e C he ih =>
    rw [sum_insert he, union_insert]
    by_cases heB : e ∈ B
    · have heBC : e ∈ B ∪ C := mem_union_left _ heB
      simpa [insert_eq_of_mem heB, insert_eq_of_mem heBC] using ih
    · have hm := diminishing_returns hf (subset_union_left : B ⊆ B ∪ C)
        (show e ∉ B ∪ C by simp [heB, he])
      linarith

/-- The total damage of individually harmful insertions is at most the base
value. This proves the substantive submodular inequality behind Σ y_r ≤ 1. -/
theorem total_singleton_harm {n : ℕ} {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f) (B C : Finset (Fin n)) :
    (∑ e ∈ C, max (f B - f (insert e B)) 0) ≤ f B := by
  classical
  let D := C.filter (fun e => f (insert e B) < f B)
  have heq : (∑ e ∈ C, max (f B - f (insert e B)) 0) =
      ∑ e ∈ D, (f B - f (insert e B)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : f (insert e B) < f B
    · simp [h, max_eq_left (sub_nonneg.mpr h.le)]
    · simp [h, max_eq_right (sub_nonpos.mpr (not_lt.mp h))]
  have h := union_gain_le_marginals hf B D
  have hnon := hn (B ∪ D)
  have hsum : (∑ e ∈ D, (f B - f (insert e B))) =
      -(∑ e ∈ D, (f (insert e B) - f B)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [heq, hsum]
  linarith

/-- Positive singleton marginals are necessary for members of an
inclusion-minimal optimum, including for nonnormalized objectives. -/
theorem optimal_member_proper {n : ℕ} {f : Objective n} (hf : Submodular f)
    (O : Finset (Fin n)) (e : Fin n) (he : e ∈ O)
    (hminimal : f (O.erase e) < f O) : f ∅ < f {e} := by
  have h := diminishing_returns hf (empty_subset (O.erase e)) (show e ∉ O.erase e by simp)
  rw [insert_erase he] at h
  simp only [insert_empty_eq] at h
  linarith

/-- A positive marginal is bounded by its singleton value when f is
nonnegative; this is the box and high/low-sum ingredient of the LP. -/
theorem positive_marginal_le_singleton {n : ℕ} {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f) (A : Finset (Fin n)) (e : Fin n) :
    max (f (insert e A) - f A) 0 ≤ f {e} := by
  have h := positive_marginal_antitone hf (empty_subset A) e
  simp only [insert_empty_eq] at h
  exact h.trans (max_le (by linarith [hn ∅]) (hn {e}))

/-- Normalized damage is at most one, without requiring f(∅)=0. -/
theorem normalized_harm_sum {n : ℕ} {f : Objective n}
    (hf : Submodular f) (hn : Nonnegative f) (O C : Finset (Fin n))
    (hW : 0 < f O) :
    (∑ e ∈ C, max (f O - f (insert e O)) 0 / f O) ≤ 1 := by
  rw [← sum_div, div_le_one hW]
  exact total_singleton_harm hf hn O C

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickGeometry -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The empty set or proper singleton selected by the first-pick rule. -/
noncomputable def firstBase {N : ℕ} (f : Objective N) (e : Fin N) : Finset (Fin N) :=
  if f ∅ < f {e} then {e} else ∅

noncomputable def firstPhi {N : ℕ} (f : Objective N) (e : Fin N) : ℝ :=
  max (f {e}) (f ∅)

noncomputable def firstGain {N : ℕ} (f : Objective N) (e x : Fin N) : ℝ :=
  max (f (insert x (firstBase f e)) - firstPhi f e) 0

noncomputable def insertionHarm {N : ℕ} (f : Objective N) (O : Finset (Fin N)) (e : Fin N) : ℝ :=
  max (f O - f (insert e O)) 0

theorem firstBase_value {N : ℕ} (f : Objective N) (e : Fin N) :
    f (firstBase f e) = firstPhi f e := by
  unfold firstBase firstPhi
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.mp h)).symm

theorem firstPhi_nonnegative {N : ℕ} (f : Objective N) (hn : Nonnegative f) (e : Fin N) :
    0 ≤ firstPhi f e := (hn {e}).trans (le_max_left _ _)

theorem firstPhi_le_optimum {N : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective N) (e : Fin N) :
    firstPhi f e ≤ optimum k f := by
  exact max_le (le_optimum k f {e} (by simpa using hk))
    (le_optimum k f ∅ (by simp))

theorem firstPhi_antitone {N : ℕ} (f : Objective N)
    (hf : Antitone (fun e => f {e})) : Antitone (firstPhi f) := by
  intro i j hij
  exact max_le_max (hf hij) le_rfl

@[simp] theorem firstGain_self {N : ℕ} (f : Objective N) (e : Fin N) : firstGain f e e = 0 := by
  rw [firstGain, ← firstBase_value]
  unfold firstBase
  split_ifs with h
  · simp
  · simp only [insert_empty_eq]
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))

theorem firstGain_nonnegative {N : ℕ} (f : Objective N) (e x : Fin N) :
    0 ≤ firstGain f e x := le_max_right _ _

theorem firstGain_le_phi {N : ℕ} (f : Objective N)
    (hf : Submodular f) (hn : Nonnegative f) (e x : Fin N) :
    firstGain f e x ≤ firstPhi f x := by
  rw [firstGain, ← firstBase_value]
  exact (positive_marginal_le_singleton hf hn _ x).trans (le_max_left _ _)

theorem firstBase_union_lower {N : ℕ} (f : Objective N) (O : Finset (Fin N)) (e : Fin N) :
    f O - insertionHarm f O e ≤ f (firstBase f e ∪ O) := by
  unfold firstBase insertionHarm
  split_ifs
  · simp only [singleton_union]
    linarith [le_max_left (f O-f (insert e O)) (0 : ℝ)]
  · simp only [empty_union]
    linarith [le_max_right (f O-f (insert e O)) (0 : ℝ)]

/-- The complete unnormalized gain constraint, with harm charged for every
label. This harmless alternative witness also assigns harm to improper labels;
it still satisfies the source LP and simplifies the deterministic reduction. -/
theorem firstGain_constraint {N : ℕ} (f : Objective N) (hf : Submodular f)
    (O : Finset (Fin N)) (e : Fin N) :
    f O ≤ (∑ x ∈ O, firstGain f e x) + firstPhi f e + insertionHarm f O e := by
  have hg := union_gain_le_positive_marginals hf (firstBase f e) O
  have hb := firstBase_union_lower f O e
  simp only [firstBase_value] at hg
  change f (firstBase f e ∪ O) - firstPhi f e ≤ ∑ x ∈ O, firstGain f e x at hg
  linarith

@[simp] theorem insertionHarm_of_mem {N : ℕ} (f : Objective N)
    (O : Finset (Fin N)) (e : Fin N) (he : e ∈ O) : insertionHarm f O e = 0 := by
  simp [insertionHarm, insert_eq_of_mem he]

theorem insertionHarm_sum {N : ℕ} (f : Objective N) (hf : Submodular f) (hn : Nonnegative f)
    (O C : Finset (Fin N)) : (∑ e ∈ C, insertionHarm f O e) ≤ f O :=
  total_singleton_harm hf hn O C

/-- Any nonempty set's value is covered by the sum of the first-pick values
of its members, without assuming f(∅)=0. -/
theorem firstPhi_cover {N : ℕ} (f : Objective N) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin N)) (hO : O.Nonempty) : f O ≤ ∑ e ∈ O, firstPhi f e := by
  have hg := union_gain_le_marginals hf ∅ O
  simp only [empty_union, insert_empty_eq, sum_sub_distrib, sum_const, nsmul_eq_mul] at hg
  have hcard : (1 : ℝ) ≤ O.card := by exact_mod_cast hO.card_pos
  have hb := mul_le_mul_of_nonneg_right hcard (hn ∅)
  have hs : (∑ e ∈ O, f {e}) ≤ ∑ e ∈ O, firstPhi f e :=
    sum_le_sum (fun e _ => le_max_left _ _)
  linarith

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SecondPickGeometry -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The raw frozen marginal, before taking its positive part. -/
noncomputable def secondMarginal (n : ℕ) (f : Objective n) (z x : Fin (n+24)) : ℝ :=
  virtualExtension 24 f (insert x (firstBase (virtualExtension 24 f) z)) -
    firstPhi (virtualExtension 24 f) z

noncomputable def secondPriority (n : ℕ) (f : Objective n) (z x : Fin (n+24)) : SecondPriority n :=
  toLex (secondMarginal n f z x, twoPickSingletonPriority n (virtualExtension 24 f) x)

theorem secondPriority_injective (n : ℕ) (f : Objective n) (z : Fin (n+24)) :
    Function.Injective (secondPriority n f z) := by
  intro x y h
  exact twoPickSingletonPriority_injective n _ (congrArg (fun p : SecondPriority n => (ofLex p).2) h)

theorem virtualExtension_insert_virtual (n : ℕ) (f : Objective n) (S : Finset (Fin (n+24)))
    (x : Fin (n+24)) (hx : n ≤ x.val) :
    virtualExtension 24 f (insert x S) = virtualExtension 24 f S := by
  unfold virtualExtension
  rw [realPart_insert_virtual_val n 24 S x hx]

theorem secondMarginal_virtual (n : ℕ) (f : Objective n) (z x : Fin (n+24))
    (hx : n ≤ x.val) : secondMarginal n f z x = 0 := by
  unfold secondMarginal
  rw [virtualExtension_insert_virtual n f _ x hx, firstBase_value (virtualExtension 24 f) z, sub_self]

theorem secondMarginal_positive_real (n : ℕ) (f : Objective n) (z x : Fin (n+24))
    (hx : 0 < secondMarginal n f z x) : x.val < n := by
  by_contra! h
  rw [secondMarginal_virtual n f z x h] at hx
  exact lt_irrefl _ hx

theorem firstBase_proper_real (n : ℕ) (f : Objective n) (z : Fin (n+24))
    (hz : virtualExtension 24 f ∅ < virtualExtension 24 f {z}) : z.val < n := by
  by_contra! h
  have hh := virtualExtension_insert_virtual n f ∅ z h
  simp only [insert_empty_eq] at hh
  rw [hh] at hz
  exact lt_irrefl _ hz

theorem firstBase_policy (n : ℕ) (f : Objective n) (z : Fin (n+24)) :
    firstBase (virtualExtension 24 f) z =
      if decide (z.val < n ∧ f ∅ < virtualExtension 24 f {z}) then {z} else ∅ := by
  have hzero : virtualExtension 24 f ∅ = f ∅ := by simp [virtualExtension]
  unfold firstBase
  rw [hzero]
  by_cases hz : f ∅ < virtualExtension 24 f {z}
  · have hr := firstBase_proper_real n f z (hzero ▸ hz)
    simp [hz, hr]
  · simp [hz]

theorem firstPhi_policy (n : ℕ) (f : Objective n) (z : Fin (n+24)) :
    firstPhi (virtualExtension 24 f) z =
      if decide (z.val < n ∧ f ∅ < virtualExtension 24 f {z}) then virtualExtension 24 f {z} else f ∅ := by
  have hzero : virtualExtension 24 f ∅ = f ∅ := by simp [virtualExtension]
  unfold firstPhi
  rw [hzero]
  by_cases hz : f ∅ < virtualExtension 24 f {z}
  · have hr := firstBase_proper_real n f z (hzero ▸ hz)
    simp [hz, hr, max_eq_left hz.le]
  · simp [hz, max_eq_right (not_lt.mp hz)]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PriorMarginalsTruth -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Every retrospective marginal query returns the true frozen marginal;
the requested pair is contained in the observed set. -/
theorem priorMarginals_true (n : ℕ) (f : Objective n) (base seen accepted : Finset (Fin (n+24)))
    (current : Fin (n+24)) (hb : base ⊆ seen) (history : List (Fin (n+24)))
    (hh : ∀ x ∈ history, x ∈ seen) :
    ((priorMarginals n base (virtualExtension 24 f base)
      (history.map (fun x => (x,virtualExtension 24 f {x})))).eval
        (⟨seen,accepted,current,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      history.map (fun x => toLex (virtualExtension 24 f (insert x base)-virtualExtension 24 f base,
        twoPickSingletonPriority n (virtualExtension 24 f) x)) := by
  induction history with
  | nil => rfl
  | cons x rest ih =>
    have hx := hh x (by simp)
    have hi := ih (fun y hy => hh y (by simp [hy]))
    have hsub : insert x base ⊆ seen := insert_subset hx hb
    simp only [List.map_cons, priorMarginals]
    by_cases hr : x.val < n
    · by_cases hne : base.Nonempty
      · simp only [hr, hne, and_self, ite_true, QueryTree.eval, QueryTree.map_eval]
        rw [hi]
        simp only [Observation.value, inter_eq_left.mpr hsub, twoPickSingletonPriority]
      · have he : base = ∅ := not_nonempty_iff_eq_empty.mp hne
        simp only [hr, hne, and_false, ite_false, QueryTree.map_eval]
        rw [hi]
        simp only [he, insert_empty_eq, twoPickSingletonPriority, ite_true]
    · simp only [hr, false_and, ite_false, QueryTree.map_eval]
      rw [hi, virtualExtension_insert_virtual n f base x (by omega), sub_self]
      rfl

/-- The first-pick retrospective threshold is exactly the list of frozen
second-order keys of the preceding labels. -/
theorem priorMarginals_firstBase (n : ℕ) (f : Objective n) (seen accepted : Finset (Fin (n+24)))
    (z : Fin (n+24)) (hz : z ∈ seen) (history : List (Fin (n+24)))
    (hh : ∀ x ∈ history, x ∈ seen) :
    ((priorMarginals n (firstBase (virtualExtension 24 f) z) (firstPhi (virtualExtension 24 f) z)
      (history.map (fun x => (x,virtualExtension 24 f {x})))).eval
        (⟨seen,accepted,z,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      history.map (secondPriority n f z) := by
  have hb : firstBase (virtualExtension 24 f) z ⊆ seen := by
    unfold firstBase
    split <;> simp [hz]
  have h := priorMarginals_true n f (firstBase (virtualExtension 24 f) z) seen accepted z hb history hh
  simp only [firstBase_value] at h
  convert h using 1 <;> rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.AfterFirstMemory -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Exact memory after the first pick and before a second acceptance. The
marginal threshold remains frozen at the history preceding the first pick. -/
noncomputable def afterFirstMemory (n : ℕ) (f : Objective n) (clocks : List ℝ)
    (history : List (Fin (n+24))) (z : Fin (n+24)) : TwoPickMemory n :=
  ⟨f ∅,clocks,history.map (fun x => (x,virtualExtension 24 f {x})),some z,
    firstBase (virtualExtension 24 f) z,firstPhi (virtualExtension 24 f) z,
    history.map (secondPriority n f z),false⟩

theorem beforeFirst_choose_memory (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (z : Fin (n+24)) (hz : z ∈ seen) (hh : ∀ x ∈ history, x ∈ seen)
    (hr : firstHistoryRank n f history z ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    ((twoPickStep n theta (beforeFirstMemory n f clocks history) z).eval
      (⟨seen,accepted,z,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      (afterFirstMemory n f clocks.tail history z,
        decide (z.val < n ∧ f ∅ < virtualExtension 24 f {z})) := by
  dsimp +instances only [twoPickStep, beforeFirstMemory]
  simp only [Bool.false_eq_true, ite_false, QueryTree.bind_eval]
  rw [singletonQuery_true_value n f seen accepted z hz, beforeFirst_rank_eq]
  simp only [hr, ite_true, QueryTree.map_eval]
  rw [← firstBase_policy n f z, ← firstPhi_policy n f z,
    priorMarginals_firstBase n f seen accepted z hz history hh]
  rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickStateTransitions -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem fold_advance_seen {Ω : Type} {N : ℕ} (P : Policy Ω N) (k : ℕ) (f : Objective N)
    (l : List (Fin N)) (st : ExecutionState P) :
    (l.foldl (advance P k f) st).seen = st.seen ∪ l.toFinset := by
  induction l generalizing st with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih]
    change insert x st.seen ∪ rest.toFinset = st.seen ∪ (x::rest).toFinset
    ext y
    simp [or_left_comm]

theorem beforeFirst_advance_reject_accepted (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (e : Fin (n+24))
    (hr : ¬firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e).accepted = st.accepted := by
  have ho := beforeFirst_reject n theta clocks f history (insert e st.seen) st.accepted e (by simp) hr
  change (if ((twoPickStep n theta st.memory.1 e).eval
    (⟨insert e st.seen,st.accepted,e,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.2 = true ∧
    st.accepted.card < k then insert e st.accepted else st.accepted) = _
  rw [hm, ho]
  simp

theorem beforeFirst_fold_reject_accepted (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (l : List (Fin (n+24)))
    (hr : RejectFirstTrace n theta f history clocks l) :
    (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).accepted = st.accepted := by
  induction l generalizing history clocks st with
  | nil => rfl
  | cons e rest ih =>
    have hh := ih clocks.tail (history++[e])
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e)
      (beforeFirst_advance_reject n k theta clocks f history st hm e hr.1) hr.2
    exact hh.trans (beforeFirst_advance_reject_accepted n k theta clocks f history st hm e hr.1)

theorem beforeFirst_choose_state (n k : ℕ) (hk : 0 < k) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks history) (ha : st.accepted = ∅)
    (hh : ∀ x ∈ history, x ∈ st.seen) (z : Fin (n+24))
    (hr : firstHistoryRank n f history z ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st z).memory.1 =
        afterFirstMemory n f clocks.tail history z ∧
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st z).accepted =
        firstBase (virtualExtension 24 f) z := by
  have ho := beforeFirst_choose_memory n theta clocks f history (insert z st.seen) st.accepted z
    (mem_insert_self _ _) (fun x hx => mem_insert_of_mem (hh x hx)) hr
  constructor
  · change ((twoPickStep n theta st.memory.1 z).eval
      (⟨insert z st.seen,st.accepted,z,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1 = _
    rw [hm]
    exact congrArg Prod.fst ho
  · change (if ((twoPickStep n theta st.memory.1 z).eval
      (⟨insert z st.seen,st.accepted,z,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.2 = true ∧
      st.accepted.card < k then insert z st.accepted else st.accepted) = _
    rw [hm, ho, ha, firstBase_policy]
    simp [hk]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SecondPickTransition -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

noncomputable def secondAccept (n : ℕ) (f : Objective n) (history : List (Fin (n+24)))
    (z x : Fin (n+24)) : Bool :=
  decide (0 < secondMarginal n f z x ∧ ∀ y ∈ history, secondPriority n f z y < secondPriority n f z x)

/-- Exact second-pick transition with the true frozen threshold. This also
covers virtual labels, whose marginal is zero and which cannot be accepted. -/
theorem afterFirst_step (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (z x : Fin (n+24)) (hz : z ∈ seen) (hx : x ∈ seen) :
    ((twoPickStep n theta (afterFirstMemory n f clocks history z) x).eval
      (⟨seen,accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      ({afterFirstMemory n f clocks.tail history z with finished := secondAccept n f history z x},
        secondAccept n f history z x) := by
  have hb : firstBase (virtualExtension 24 f) z ⊆ seen := by
    unfold firstBase
    split <;> simp [hz]
  have hpair := insert_subset hx hb
  have hsingle : ({x} : Finset (Fin (n+24))) ⊆ seen := singleton_subset_iff.mpr hx
  dsimp +instances only [twoPickStep, afterFirstMemory]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hr : x.val < n
  · simp only [hr, ite_true, QueryTree.eval]
    by_cases hne : (firstBase (virtualExtension 24 f) z).Nonempty
    · simp only [hne, ite_true, QueryTree.eval]
      simp only [Observation.value, inter_eq_left.mpr hpair, inter_eq_left.mpr hsingle]
      simp only [secondAccept, secondMarginal, secondPriority, twoPickSingletonPriority,
        List.forall_mem_map]
      rfl
    · have he := not_nonempty_iff_eq_empty.mp hne
      have hphi : firstPhi (virtualExtension 24 f) z = f ∅ := by
        rw [← firstBase_value (virtualExtension 24 f) z, he]
        simp [virtualExtension]
      simp only [hne, ite_false, QueryTree.eval, Observation.value, inter_eq_left.mpr hsingle]
      simp only [secondAccept, secondMarginal, secondPriority, twoPickSingletonPriority,
        he, insert_empty_eq, List.forall_mem_map, hphi]
  · have hm := secondMarginal_virtual n f z x (by omega)
    simp only [hr, ite_false, QueryTree.eval]
    simp only [secondAccept, hm, lt_self_iff_false, false_and, decide_false]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SecondPickDecisions -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem secondAccept_blocked (n : ℕ) (f : Objective n) (history : List (Fin (n+24)))
    (z x y : Fin (n+24)) (hy : y ∈ history)
    (hkey : secondPriority n f z x ≤ secondPriority n f z y) :
    secondAccept n f history z x = false := by
  unfold secondAccept
  apply decide_eq_false
  intro h
  exact not_lt_of_ge hkey (h.2 y hy)

theorem secondAccept_dominates (n : ℕ) (f : Objective n) (history : List (Fin (n+24)))
    (z x : Fin (n+24)) (hp : 0 < secondMarginal n f z x)
    (hh : ∀ y ∈ history, secondPriority n f z y < secondPriority n f z x) :
    secondAccept n f history z x = true := by
  exact decide_eq_true ⟨hp,hh⟩

theorem afterFirst_reject (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (z x : Fin (n+24)) (hz : z ∈ seen) (hx : x ∈ seen)
    (hr : secondAccept n f history z x = false) :
    ((twoPickStep n theta (afterFirstMemory n f clocks history z) x).eval
      (⟨seen,accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      (afterFirstMemory n f clocks.tail history z,false) := by
  rw [afterFirst_step n theta clocks f history seen accepted z x hz hx, hr]
  rfl

theorem afterFirst_choose (n : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (seen accepted : Finset (Fin (n+24)))
    (z x : Fin (n+24)) (hz : z ∈ seen) (hx : x ∈ seen)
    (ha : secondAccept n f history z x = true) :
    ((twoPickStep n theta (afterFirstMemory n f clocks history z) x).eval
      (⟨seen,accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1 =
      ({afterFirstMemory n f clocks.tail history z with finished := true},true) := by
  rw [afterFirst_step n theta clocks f history seen accepted z x hz hx, ha]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SecondPickExecution -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem afterFirst_advance_reject (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (z x : Fin (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = afterFirstMemory n f clocks history z) (hz : z ∈ st.seen)
    (hr : secondAccept n f history z x = false) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x).memory.1 =
        afterFirstMemory n f clocks.tail history z ∧
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x).accepted = st.accepted := by
  have ho := afterFirst_reject n theta clocks f history (insert x st.seen) st.accepted z x
    (mem_insert_of_mem hz) (mem_insert_self _ _) hr
  constructor
  · change ((twoPickStep n theta st.memory.1 x).eval
      (⟨insert x st.seen,st.accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1 = _
    rw [hm]
    exact congrArg Prod.fst ho
  · change (if ((twoPickStep n theta st.memory.1 x).eval
      (⟨insert x st.seen,st.accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.2 = true ∧
      st.accepted.card < k then insert x st.accepted else st.accepted) = _
    rw [hm, ho]
    simp

theorem afterFirst_fold_reject (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (z : Fin (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = afterFirstMemory n f clocks history z) (hz : z ∈ st.seen)
    (l : List (Fin (n+24))) (hr : ∀ x ∈ l, secondAccept n f history z x = false) :
    (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).memory.1 =
        afterFirstMemory n f (clocks.drop l.length) history z ∧
      (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).accepted = st.accepted ∧
      z ∈ (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).seen := by
  induction l generalizing clocks st with
  | nil =>
    change st.memory.1 = afterFirstMemory n f clocks history z ∧
      st.accepted = st.accepted ∧ z ∈ st.seen
    exact ⟨hm,rfl,hz⟩
  | cons x rest ih =>
    have hstep := afterFirst_advance_reject n k theta clocks f history z x st hm hz (hr x (by simp))
    have hz' : z ∈ (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x).seen :=
      mem_insert_of_mem hz
    have hh := ih clocks.tail (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x)
      hstep.1 hz' (fun y hy => hr y (by simp [hy]))
    simpa only [List.foldl_cons, List.length_cons, List.drop_tail, hstep.2] using hh

theorem afterFirst_advance_choose (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history : List (Fin (n+24))) (z x : Fin (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = afterFirstMemory n f clocks history z) (hz : z ∈ st.seen)
    (ha : secondAccept n f history z x = true) (hcap : st.accepted.card < k) :
    (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x).memory.1.finished = true ∧
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st x).accepted = insert x st.accepted := by
  have ho := afterFirst_choose n theta clocks f history (insert x st.seen) st.accepted z x
    (mem_insert_of_mem hz) (mem_insert_self _ _) ha
  constructor
  · change (((twoPickStep n theta st.memory.1 x).eval
      (⟨insert x st.seen,st.accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.1).finished = _
    rw [hm, ho]
  · change (if ((twoPickStep n theta st.memory.1 x).eval
      (⟨insert x st.seen,st.accepted,x,fun S => virtualExtension 24 f S.val⟩ : Observation (n+24))).1.2 = true ∧
      st.accepted.card < k then insert x st.accepted else st.accepted) = _
    rw [hm, ho]
    simp [hcap]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SecondPickSufficient -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem twoPick_advance_finished (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile) (x : Fin (n+24))
    (hf : st.memory.1.finished = true) :
    (advance (twoPickPolicy n theta).compile k f st x).memory.1.finished = true ∧
      (advance (twoPickPolicy n theta).compile k f st x).accepted = st.accepted := by
  simp [advance, QueryPolicy.compile, twoPickPolicy, twoPickStep, hf, QueryTree.eval]

theorem twoPick_fold_finished (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (l : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
    (hf : st.memory.1.finished = true) :
    (l.foldl (advance (twoPickPolicy n theta).compile k f) st).memory.1.finished = true ∧
      (l.foldl (advance (twoPickPolicy n theta).compile k f) st).accepted = st.accepted := by
  induction l generalizing st with
  | nil => exact ⟨hf,rfl⟩
  | cons x rest ih =>
    have hs := twoPick_advance_finished n k theta f st x hf
    have hh := ih (advance (twoPickPolicy n theta).compile k f st x) hs.1
    exact ⟨hh.1,hh.2.trans hs.2⟩

/-- Once the first pick has frozen its threshold, a rejected middle segment
followed by a qualifying candidate yields exactly that candidate's insertion.
The algorithm then stops, so an arbitrary remaining suffix changes nothing. -/
theorem afterFirst_execution_sufficient (n k : ℕ) (theta clocks : List ℝ) (f : Objective n)
    (history pre suf : List (Fin (n+24))) (z x : Fin (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = afterFirstMemory n f clocks history z) (hz : z ∈ st.seen)
    (hr : ∀ y ∈ pre, secondAccept n f history z y = false)
    (ha : secondAccept n f history z x = true) (hcap : st.accepted.card < k) :
    ((pre++x::suf).foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).accepted =
      insert x st.accepted := by
  have hp := afterFirst_fold_reject n k theta clocks f history z st hm hz pre hr
  have hx := afterFirst_advance_choose n k theta _ f history z x _ hp.1 hp.2.2 ha
    (by rw [hp.2.1]; exact hcap)
  have hf := twoPick_fold_finished n k theta (virtualExtension 24 f) suf _ hx.1
  rw [List.foldl_append, List.foldl_cons]
  exact hf.2.trans (hx.2.trans (congrArg (insert x) hp.2.1))

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickValuePhase -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Exhaustive execution phases retaining enough information to identify the
actual objective value, including an improper first pick. -/
inductive TwoPickValuePhase (n : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (twoPickPolicy n theta).compile) : Prop
  | before (clocks : List ℝ) (history : List (Fin (n+24)))
      (memory : st.memory.1 = beforeFirstMemory n f clocks history)
      (accepted : st.accepted = ∅) (seen : ∀ y ∈ history, y ∈ st.seen)
  | after (clocks : List ℝ) (history : List (Fin (n+24))) (z : Fin (n+24))
      (memory : st.memory.1 = afterFirstMemory n f clocks history z)
      (accepted : st.accepted = firstBase (virtualExtension 24 f) z) (seen : z ∈ st.seen)
  | finished (z x : Fin (n+24)) (first : st.memory.1.first = some z)
      (done : st.memory.1.finished = true)
      (accepted : st.accepted = insert x (firstBase (virtualExtension 24 f) z))
      (positive : 0 < secondMarginal n f z x)

theorem twoPickValuePhase_advance (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (twoPickPolicy n theta).compile) (e : Fin (n+24))
    (h : TwoPickValuePhase n theta f st) :
    TwoPickValuePhase n theta f (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f) st e) := by
  cases h with
  | before clocks history hm ha hh =>
    by_cases hr : firstHistoryRank n f history e ≤ (theta.filter (fun a => a ≤ clocks.headD 0)).length
    · have hs := beforeFirst_choose_state n k (by omega) theta clocks f history st hm ha hh e hr
      exact .after clocks.tail history e hs.1 hs.2 (mem_insert_self _ _)
    · apply TwoPickValuePhase.before clocks.tail (history++[e])
      · exact beforeFirst_advance_reject n k theta clocks f history st hm e hr
      · exact (beforeFirst_advance_reject_accepted n k theta clocks f history st hm e hr).trans ha
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact mem_insert_of_mem (hh y hy)
        · have he : y = e := by simpa using hy
          subst y
          exact mem_insert_self _ _
  | after clocks history z hm ha hz =>
    by_cases hb : secondAccept n f history z e = true
    · have hcard : st.accepted.card < k := by
        rw [ha]
        unfold firstBase
        split <;> simp <;> omega
      have hs := afterFirst_advance_choose n k theta clocks f history z e st hm hz hb hcard
      apply TwoPickValuePhase.finished z e
      · apply twoPick_advance_first_persistent
        rw [hm]
        rfl
      · exact hs.1
      · exact hs.2.trans (congrArg (insert e) ha)
      · exact (of_decide_eq_true hb).1
    · have hs := afterFirst_advance_reject n k theta clocks f history z e st hm hz (Bool.eq_false_iff.mpr hb)
      exact .after clocks.tail history z hs.1 (hs.2.trans ha) (mem_insert_of_mem hz)
  | finished z x hf hd ha hp =>
    have hs := twoPick_advance_finished n k theta (virtualExtension 24 f) st e hd
    exact .finished z x (twoPick_advance_first_persistent n k theta (virtualExtension 24 f) st z e hf)
      hs.1 (hs.2.trans ha) hp

theorem twoPickValuePhase_run (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (seed : Fin (n+24) → ℝ) (l : List (Fin (n+24))) :
    TwoPickValuePhase n theta f (runList (twoPickPolicy n theta).compile k (virtualExtension 24 f) seed l) := by
  have aux (l : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
      (h : TwoPickValuePhase n theta f st) :
      TwoPickValuePhase n theta f (l.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st) := by
    induction l generalizing st with
    | nil => exact h
    | cons e rest ih => exact ih _ (twoPickValuePhase_advance n k hk theta f st e h)
  apply aux
  apply TwoPickValuePhase.before (((List.finRange (n+24)).map seed).mergeSort (· ≤ ·)) []
  · simp [QueryPolicy.compile, twoPickPolicy, beforeFirstMemory, virtualExtension]
  · rfl
  · simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ChronologicalRanks -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- A prefix of a complete strictly chronological trace consists exactly of
labels with smaller timestamps than the next arrival. -/
theorem chronological_prefix_membership {α : Type*} (times : α → ℝ)
    (pre suf : List α) (e : α)
    (hs : (pre++e::suf).Pairwise (fun x y => times x < times y))
    (hc : ∀ x, x ∈ pre++e::suf) :
    ∀ x, x ∈ pre ↔ times x < times e := by
  have hp := List.pairwise_append.mp hs
  intro x
  constructor
  · intro hx
    exact hp.2.2 x hx e (by simp)
  · intro hx
    rcases List.mem_append.mp (hc x) with h | h
    · exact h
    · rcases List.mem_cons.mp h with h | h
      · subst x
        exact (lt_irrefl _ hx).elim
      · have hh := (List.pairwise_cons.mp hp.2.1).1 x h
        exact (lt_asymm hx hh).elim

noncomputable def timestampFirstRank (n : ℕ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (e : Fin (n+24)) : ℕ :=
  1+(univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) e <
    twoPickSingletonPriority n (virtualExtension 24 f) d ∧ times d < times e)).card

/-- The program's history rank equals its timestamp-defined priority rank. -/
theorem firstHistoryRank_eq_timestamp (n : ℕ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (pre : List (Fin (n+24))) (e : Fin (n+24))
    (hn : pre.Nodup) (hm : ∀ d, d ∈ pre ↔ times d < times e) :
    firstHistoryRank n f pre e = timestampFirstRank n f times e := by
  classical
  unfold firstHistoryRank timestampFirstRank
  congr 1
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  congr 1
  ext d
  simp only [List.mem_toFinset, List.mem_filter, mem_filter, mem_univ, true_and,
    decide_eq_true_eq]
  rw [hm]
  exact and_comm

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ChronologicalFirstPick -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Timestamp nonqualification implies rejection by the actual recursive
program along every strictly chronological complete trace. -/
theorem rejectFirstTrace_of_timestamp (n : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (history pre suf : List (Fin (n+24)))
    (hn : (history++(pre++suf)).Nodup)
    (hs : (history++(pre++suf)).Pairwise (fun x y => times x < times y))
    (hc : ∀ x, x ∈ history++(pre++suf))
    (hr : ∀ e ∈ pre, ¬timestampFirstRank n f times e ≤
      (theta.filter (fun a => a ≤ times e)).length) :
    RejectFirstTrace n theta f history ((pre++suf).map times) pre := by
  induction pre generalizing history with
  | nil => trivial
  | cons e rest ih =>
    have hm := chronological_prefix_membership times history (rest++suf) e hs hc
    have hhist := (List.nodup_append.mp hn).1
    constructor
    · simpa only [List.cons_append, List.map_cons, List.headD_cons,
        firstHistoryRank_eq_timestamp n f times history e hhist hm] using hr e (by simp)
    · apply ih (history++[e])
      · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hn
      · simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hs
      · intro x
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hc x
      · intro d hd
        exact hr d (by simp [hd])

/-- Timestamp-based rejection and qualification conditions force the actual
oracle program's first selected label. No probability estimate is assumed. -/
theorem firstPick_chronological_sufficient (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (pre suf : List (Fin (n+24))) (e : Fin (n+24))
    (hn : (pre++e::suf).Nodup)
    (hs : (pre++e::suf).Pairwise (fun x y => times x < times y))
    (hc : ∀ x, x ∈ pre++e::suf)
    (hr : ∀ d ∈ pre, ¬timestampFirstRank n f times d ≤
      (theta.filter (fun a => a ≤ times d)).length)
    (he : timestampFirstRank n f times e ≤ (theta.filter (fun a => a ≤ times e)).length)
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f ((pre++e::suf).map times) []) :
    ((pre++e::suf).foldl (advance (twoPickPolicy n theta).compile k
      (virtualExtension 24 f)) st).memory.1.first = some e := by
  apply firstPick_execution_sufficient n k theta _ f [] pre suf st hm e
  · exact rejectFirstTrace_of_timestamp n theta f times [] pre (e::suf) hn hs hc hr
  · have hmem := chronological_prefix_membership times pre suf e hs hc
    have hhist := (List.nodup_append.mp hn).1
    simpa only [List.nil_append, firstHistoryRank_eq_timestamp n f times pre e hhist hmem,
      List.map_append, List.map_cons, List.drop_left', List.length_map, List.headD_cons] using he

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickQueryBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def realArrivalCount (n : ℕ) (l : List (Fin (n+24))) : ℕ :=
  (l.filter (fun e => e.val < n)).length

noncomputable def queryLedger {n : ℕ} {theta : List ℝ}
    (st : ExecutionState (twoPickPolicy n theta).compile) : ℕ :=
  st.memory.2 + twoPickCredit st.memory.1

theorem twoPick_advance_ledger (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) (st : ExecutionState (twoPickPolicy n theta).compile)
    (e : Fin (n+24)) :
    queryLedger (advance (twoPickPolicy n theta).compile k f st e) ≤
      queryLedger st + 2*(if e.val < n then 1 else 0) := by
  let o : Observation (n+24) := ⟨insert e st.seen, st.accepted, e, fun S => f S.val⟩
  have h := twoPickStep_amortized n theta st.memory.1 e o
  change (st.memory.2 + ((twoPickStep n theta st.memory.1 e).eval o).2) +
    twoPickCredit ((twoPickStep n theta st.memory.1 e).eval o).1.1 ≤
      (st.memory.2 + twoPickCredit st.memory.1) + 2*(if e.val < n then 1 else 0)
  omega

theorem twoPick_fold_ledger (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) (l : List (Fin (n+24)))
    (st : ExecutionState (twoPickPolicy n theta).compile) :
    queryLedger (l.foldl (advance (twoPickPolicy n theta).compile k f) st) ≤
      queryLedger st + 2*realArrivalCount n l := by
  induction l generalizing st with
  | nil => simp [realArrivalCount]
  | cons e l ih =>
    have h := twoPick_advance_ledger n k theta f st e
    have htail := ih (advance (twoPickPolicy n theta).compile k f st e)
    simp only [List.foldl_cons]
    by_cases he : e.val < n
    · simp only [if_pos he] at h
      simp only [realArrivalCount, List.filter_cons, he, decide_true, ite_true,
        List.length_cons, Nat.mul_add, Nat.mul_one]
      dsimp only [realArrivalCount] at htail
      omega
    · simp only [if_neg he] at h
      simp only [realArrivalCount, List.filter_cons, he, decide_false, Bool.false_eq_true,
        ite_false]
      dsimp only [realArrivalCount] at htail
      omega

theorem twoPick_run_queries (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (seed : Fin (n+24) → ℝ) (l : List (Fin (n+24))) :
    (runList (twoPickPolicy n theta).compile k f seed l).memory.2 ≤
      2*realArrivalCount n l + 1 := by
  have h := twoPick_fold_ledger n k theta f l
    ⟨(twoPickPolicy n theta).compile.initial seed (f ∅), ∅, ∅⟩
  have hinit : queryLedger
      (⟨(twoPickPolicy n theta).compile.initial seed (f ∅), ∅, ∅⟩ :
        ExecutionState (twoPickPolicy n theta).compile) = 1 := by
    simp [queryLedger, QueryPolicy.compile, twoPickPolicy, twoPickCredit, realHistoryCount]
  rw [hinit] at h
  change queryLedger (runList (twoPickPolicy n theta).compile k f seed l) ≤ _ at h
  unfold queryLedger at h
  omega

theorem realArrivalCount_permutation (n : ℕ) (pi : Equiv.Perm (Fin (n+24))) :
    realArrivalCount n ((List.finRange (n+24)).map pi) = n := by
  have hnodup := ((List.nodup_finRange (n+24)).map pi.injective).filter
    (fun e => decide (e.val < n))
  let cut : Fin (n+24) := ⟨n, by omega⟩
  have hset : (((List.finRange (n+24)).map pi).filter (fun e => e.val < n)).toFinset = Iio cut := by
    ext e
    have hmem : e ∈ (List.finRange (n+24)).map pi := by
      exact List.mem_map.mpr ⟨pi.symm e, by simp, pi.apply_symm_apply e⟩
    simp [hmem, cut, Fin.lt_def]
  unfold realArrivalCount
  rw [← List.toFinset_card_of_nodup hnodup, hset]
  simp [cut]

/-- The exact 2n+1 value-query bound in the augmented experiment, uniform over
all schedules, objectives, private clocks and permutations. Virtual labels
are not charged. There is no probabilistic premise or native evaluation. -/
theorem twoPick_queryBound (n k : ℕ) (theta : List ℝ) :
    (twoPickPolicy n theta).QueryBound k (2*n+1) := by
  intro f seed pi
  have h := twoPick_run_queries n k theta f seed ((List.finRange (n+24)).map pi)
  rw [realArrivalCount_permutation] at h
  exact h

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickCap -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Number of available acceptance opportunities already used or passed. -/
def twoPickStage {n : ℕ} (st : TwoPickMemory n) : ℕ :=
  if st.first.isNone then 0 else if st.finished then 2 else 1

theorem twoPickStage_le_two {n : ℕ} (st : TwoPickMemory n) : twoPickStage st ≤ 2 := by
  unfold twoPickStage
  split <;> (try split) <;> omega

theorem twoPickStep_stage (n : ℕ) (theta : List ℝ) (st : TwoPickMemory n)
    (e : Fin (n+24)) (o : Observation (n+24)) :
    twoPickStage st + (if ((twoPickStep n theta st e).eval o).1.2 then 1 else 0) ≤
      twoPickStage ((twoPickStep n theta st e).eval o).1.1 := by
  classical
  have stepBool (b : Bool) : 1 + (if b then 1 else 0 : ℕ) ≤ (if b then 2 else 1) := by
    cases b <;> decide
  by_cases hf : st.finished = true
  · simp [twoPickStep, hf, QueryTree.eval, twoPickStage]
  have hfalse : st.finished = false := Bool.eq_false_iff.mpr hf
  cases hfirst : st.first with
  | none =>
    simp only [twoPickStep, hfalse, Bool.false_eq_true, ite_false, hfirst,
      QueryTree.bind_eval]
    simp only [singletonQuery_eval]
    split <;> simp only
    all_goals
      split_ifs <;> simp_all [QueryTree.map_eval, QueryTree.eval, twoPickStage]

  | some z =>
    simp only [twoPickStep, hfalse, Bool.false_eq_true, ite_false, hfirst]
    split
    · simp only [QueryTree.eval]
      split <;> simp only [QueryTree.eval, twoPickStage, hfirst, Option.isNone_some,
        Bool.false_eq_true, ite_false, hfalse]
      all_goals exact stepBool _
    · simp [QueryTree.eval, twoPickStage, hfirst, hfalse]

theorem twoPick_advance_stage (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile) (e : Fin (n+24))
    (hs : st.accepted.card ≤ twoPickStage st.memory.1) :
    (advance (twoPickPolicy n theta).compile k f st e).accepted.card ≤
      twoPickStage (advance (twoPickPolicy n theta).compile k f st e).memory.1 := by
  let o : Observation (n+24) := ⟨insert e st.seen, st.accepted, e, fun S => f S.val⟩
  let out := (twoPickStep n theta st.memory.1 e).eval o
  have h := twoPickStep_stage n theta st.memory.1 e o
  change twoPickStage st.memory.1 + (if out.1.2 then 1 else 0) ≤ twoPickStage out.1.1 at h
  change (if out.1.2 = true ∧ st.accepted.card < k then insert e st.accepted else st.accepted).card ≤
    twoPickStage out.1.1
  split
  · rename_i ha
    have hi := card_insert_le e st.accepted
    simp only [ha.1, ite_true] at h
    omega
  · have hz : 0 ≤ (if out.1.2 then 1 else 0 : ℕ) := Nat.zero_le _
    omega

theorem twoPick_run_cap (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (seed : Fin (n+24) → ℝ) (l : List (Fin (n+24))) :
    (runList (twoPickPolicy n theta).compile k f seed l).accepted.card ≤ 2 := by
  have aux (l : List (Fin (n+24))) (st : ExecutionState (twoPickPolicy n theta).compile)
      (hs : st.accepted.card ≤ twoPickStage st.memory.1) :
      (l.foldl (advance (twoPickPolicy n theta).compile k f) st).accepted.card ≤
        twoPickStage (l.foldl (advance (twoPickPolicy n theta).compile k f) st).memory.1 := by
    induction l generalizing st with
    | nil => exact hs
    | cons e l ih => exact ih _ (twoPick_advance_stage n k theta f st e hs)
  exact (aux l _ (by simp [QueryPolicy.compile, twoPickPolicy, twoPickStage])).trans
    (twoPickStage_le_two _)

/-- At most two actual accepts, even when the runner's external cap is larger. -/
theorem twoPick_output_cap (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (seed : Fin (n+24) → ℝ) (pi : Equiv.Perm (Fin (n+24))) :
    (output (twoPickPolicy n theta).compile k f seed pi).card ≤ 2 :=
  twoPick_run_cap n k theta f seed _

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickExecution -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Complete augmented-experiment execution obligation: admissibility,
2n+1 queries and at most two accepted labels. Performance and simulation
with n external real arrivals remain separate obligations. -/
theorem twoPick_execution : TwoPickExecution := by
  intro k _ theta _ n _
  exact ⟨twoPick_queryBound n k theta,
    twoPick_admissible n theta k (uniformClocks (n+24)),
    twoPick_output_cap n k theta⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickTimestampLaw -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory Finset

/-- Run the same augmented program in the order of the labels' own iid
uniform timestamps. Its current sorted clock is the current label's timestamp.
The transition clock-locality lemmas ensure later clocks do not affect it. -/
noncomputable def twoPickTimestampValue (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) (times : Fin (n+24) → ℝ) : ℝ :=
  f (output (twoPickPolicy n theta).compile k f times (arrivalEquiv times))

theorem arrivalEquiv_assignedTimes {N : ℕ} (times : Fin N → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin N)) :
    arrivalEquiv (assignedTimes times π) = π := by
  have h := arrivalEquiv_ofFn (assignedTimes times π)
  rw [assignedTimes_arrivals times ht π, ← List.ofFn_eq_map] at h
  apply Equiv.ext
  intro i
  exact congrFun (List.ofFn_inj.mp h) i

theorem sorted_assignedTimes {N : ℕ} (times : Fin N → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin N)) :
    ((List.finRange N).map (assignedTimes times π)).mergeSort (· ≤ ·) =
      ((List.finRange N).map times).mergeSort (· ≤ ·) := by
  rw [sorted_clocks_eq_rank, arrivalEquiv_assignedTimes times ht π,
    sorted_clocks_eq_rank]
  congr 1
  funext i
  simp [assignedTimes, Function.comp_def]

/-- Pathwise identification used in finite permutation symmetrization. -/
theorem twoPick_value_eq_assigned (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) (times : Fin (n+24) → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin (n+24))) :
    f (output (twoPickPolicy n theta).compile k f times π) =
      twoPickTimestampValue n k theta f (assignedTimes times π) := by
  unfold twoPickTimestampValue
  rw [arrivalEquiv_assignedTimes times ht π]
  apply congrArg f
  apply output_eq_of_clockStages
  rw [sorted_assignedTimes times ht π]

/-- The finite arrival-rank permutation is measurable with its discrete sigma algebra. -/
theorem arrivalEquiv_discrete_measurable (N : ℕ) :
    @Measurable (Fin N → ℝ) (Equiv.Perm (Fin N)) inferInstance ⊤ arrivalEquiv := by
  letI : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  apply measurable_to_countable'
  intro π
  have heq : {times : Fin N → ℝ | arrivalEquiv times = π} =
      ⋂ i : Fin N, {times : Fin N → ℝ | arrivalEquiv times i = π i} := by
    ext times
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact Equiv.ext_iff
  change MeasurableSet {times : Fin N → ℝ | arrivalEquiv times = π}
  rw [heq]
  exact MeasurableSet.iInter (fun i =>
    measurableSet_eq_fun (measurable_arrivalEquiv_apply i) measurable_const)

theorem twoPickTimestampValue_measurable (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) : Measurable (twoPickTimestampValue n k theta f) := by
  letI : MeasurableSpace (Equiv.Perm (Fin (n+24))) := ⊤
  have hF : Measurable (fun p : (Fin (n+24) → ℝ) × Equiv.Perm (Fin (n+24)) =>
      f (output (twoPickPolicy n theta).compile k f p.1 p.2)) :=
    measurable_from_prod_countable_left (fun π => twoPick_output_value_measurable n theta k f π)
  exact hF.comp (measurable_id.prodMk (arrivalEquiv_discrete_measurable (n+24)))

theorem twoPickTimestampValue_integrable (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) :
    Integrable (twoPickTimestampValue n k theta f) (uniformClocks (n+24)) := by
  apply Integrable.of_bound (twoPickTimestampValue_measurable n k theta f).aestronglyMeasurable
    (∑ A : Finset (Fin (n+24)), ‖f A‖)
  filter_upwards with times
  exact single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)

/-- Exact equality between the uniform-permutation/private-clock expectation
and the iid fixed-label timestamp experiment, with ties discarded only on a
proved null event. This proves the law conversion, not the selection bounds. -/
theorem twoPick_expectedValue_timestamps (n k : ℕ) (theta : List ℝ)
    (f : Objective (n+24)) :
    expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k f =
      ∫ times, twoPickTimestampValue n k theta f times ∂uniformClocks (n+24) := by
  have had := twoPick_admissible n theta k (uniformClocks (n+24)) f
  have hs : (∫ times, ∑ π : Equiv.Perm (Fin (n+24)),
      f (output (twoPickPolicy n theta).compile k f times π) ∂uniformClocks (n+24)) =
      ∫ times, ∑ ρ : Equiv.Perm (Fin (n+24)),
        twoPickTimestampValue n k theta f (times ∘ ρ) ∂uniformClocks (n+24) := by
    apply integral_congr_ae
    filter_upwards [uniform_timestamps_distinct (n+24)] with times ht
    simp_rw [twoPick_value_eq_assigned n k theta f times ht]
    exact assignedTimes_sum times (twoPickTimestampValue n k theta f)
  have hri (ρ : Equiv.Perm (Fin (n+24))) :
      Integrable (fun times => twoPickTimestampValue n k theta f (times ∘ ρ))
        (uniformClocks (n+24)) :=
    (uniform_reindex_preserving ρ).integrable_comp_of_integrable
      (twoPickTimestampValue_integrable n k theta f)
  rw [integral_finset_sum _ (fun π _ => had π), integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [uniform_integral_reindex] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin (n+24))) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TimestampFirstPick -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The actual timestamp experiment's first selected label. This records a
first pick even when its singleton is improper and is therefore not accepted. -/
noncomputable def timestampFirstPick (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) : Option (Fin (n+24)) :=
  (runList (twoPickPolicy n theta).compile k (virtualExtension 24 f) times
    (List.ofFn (arrivalEquiv times))).memory.1.first

/-- Sufficient timestamp conditions for the real query program to choose a
specified first label, including the program's total-order tie-breaker. -/
theorem timestampFirstPick_sufficient (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (e : Fin (n+24))
    (hr : ∀ d, times d < times e → ¬timestampFirstRank n f times d ≤
      (theta.filter (fun a => a ≤ times d)).length)
    (he : timestampFirstRank n f times e ≤ (theta.filter (fun a => a ≤ times e)).length) :
    timestampFirstPick n k theta f times = some e := by
  classical
  have hc : ∀ d, d ∈ List.ofFn (arrivalEquiv times) := by
    intro d
    simp only [List.mem_ofFn]
    exact ⟨(arrivalEquiv times).symm d, (arrivalEquiv times).apply_symm_apply d⟩
  have hs : (List.ofFn (arrivalEquiv times)).Pairwise (fun x y => times x < times y) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact lt_of_le_of_ne (arrivalEquiv_monotone times hij.le)
      (fun h => (ne_of_lt hij) ((arrivalEquiv times).injective (ht h)))
  have hn : (List.ofFn (arrivalEquiv times)).Nodup :=
    List.nodup_ofFn.mpr (arrivalEquiv times).injective
  obtain ⟨pre,suf,hl⟩ := List.mem_iff_append.mp (hc e)
  have hmem := chronological_prefix_membership times pre suf e (hl ▸ hs) (fun d => hl ▸ hc d)
  unfold timestampFirstPick runList
  rw [hl]
  apply firstPick_chronological_sufficient n k theta f times pre suf e (hl ▸ hn) (hl ▸ hs)
    (fun d => hl ▸ hc d) (fun d hd => hr d ((hmem d).mp hd)) he
  change (twoPickPolicy n theta).initial times (virtualExtension 24 f ∅) = _
  simp only [twoPickPolicy, beforeFirstMemory, virtualExtension, realPart_empty,
    sorted_clocks_eq_rank, List.map_nil]
  congr 1
  rw [← hl, List.map_ofFn]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickMeasurability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory Finset

theorem firstPick_eq_of_clockStages (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (seed seed' : Fin (n+24) → ℝ) (l : List (Fin (n+24)))
    (h : clockStages theta (((List.finRange (n+24)).map seed).mergeSort (· ≤ ·)) =
      clockStages theta (((List.finRange (n+24)).map seed').mergeSort (· ≤ ·))) :
    (runList (twoPickPolicy n theta).compile k f seed l).memory.1.first =
      (runList (twoPickPolicy n theta).compile k f seed' l).memory.1.first := by
  have hh := fold_clock_equivalent n theta k f l
    (⟨(twoPickPolicy n theta).compile.initial seed (f ∅),∅,∅⟩)
    (⟨(twoPickPolicy n theta).compile.initial seed' (f ∅),∅,∅⟩)
    (show ExecutionClockEq n theta _ _ from ⟨rfl,rfl,rfl,rfl,h⟩)
  have hf := congrArg TwoPickMemory.first hh.2.2.2.1
  exact hf

theorem firstPick_score_measurable (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (w : Option (Fin (n+24)) → ℝ) (l : List (Fin (n+24))) :
    Measurable (fun seed => w (runList (twoPickPolicy n theta).compile k f seed l).memory.1.first) := by
  have hf : (fun seed => w (runList (twoPickPolicy n theta).compile k f seed l).memory.1.first).FactorsThrough
      (stageVector (n+24) theta) := by
    intro seed seed' hs
    dsimp only
    rw [firstPick_eq_of_clockStages n k theta f seed seed' l
      (clockStages_eq_of_stageVector (n+24) theta seed seed' hs)]
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp hf
  rw [hg]
  exact (measurable_of_countable g).comp (stageVector_measurable (n+24) theta)

/-- Indicator of the actual first-pick event in the iid timestamp experiment. -/
noncomputable def timestampFirstIndicator (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (e : Fin (n+24)) (times : Fin (n+24) → ℝ) : ℝ :=
  if timestampFirstPick n k theta f times = some e then 1 else 0

theorem timestampFirstIndicator_measurable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (e : Fin (n+24)) : Measurable (timestampFirstIndicator n k theta f e) := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin (n+24))) := ⊤
  have hm : Measurable (fun p : (Fin (n+24) → ℝ) × Equiv.Perm (Fin (n+24)) =>
      if (runList (twoPickPolicy n theta).compile k (virtualExtension 24 f) p.1
        (List.ofFn p.2)).memory.1.first = some e then (1 : ℝ) else 0) :=
    measurable_from_prod_countable_left (fun π =>
      firstPick_score_measurable n k theta (virtualExtension 24 f)
        (fun z => if z = some e then 1 else 0) (List.ofFn π))
  exact hm.comp (measurable_id.prodMk (arrivalEquiv_discrete_measurable (n+24)))

theorem timestampFirstIndicator_bounds (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (e : Fin (n+24)) (times : Fin (n+24) → ℝ) :
    0 ≤ timestampFirstIndicator n k theta f e times ∧
      timestampFirstIndicator n k theta f e times ≤ 1 := by
  unfold timestampFirstIndicator
  split <;> norm_num

theorem timestampFirstIndicator_integrable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (e : Fin (n+24)) : Integrable (timestampFirstIndicator n k theta f e) (uniformClocks (n+24)) := by
  apply Integrable.of_bound (timestampFirstIndicator_measurable n k theta f e).aestronglyMeasurable 1
  filter_upwards with times
  have h := timestampFirstIndicator_bounds n k theta f e times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointPickMeasurability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory Finset
set_option maxHeartbeats 400000

theorem twoPick_output_score_measurable (n k : ℕ) (theta : List ℝ) (f : Objective (n+24))
    (g : Finset (Fin (n+24)) → ℝ) (π : Equiv.Perm (Fin (n+24))) :
    Measurable (fun seed => g (output (twoPickPolicy n theta).compile k f seed π)) := by
  have hf : (fun seed => g (output (twoPickPolicy n theta).compile k f seed π)).FactorsThrough
      (stageVector (n+24) theta) := by
    intro seed seed' hs
    dsimp only
    rw [output_eq_of_clockStages n theta k f seed seed' π
      (clockStages_eq_of_stageVector (n+24) theta seed seed' hs)]
  obtain ⟨h,hh⟩ := (Function.factorsThrough_iff _).mp hf
  rw [hh]
  exact (measurable_of_countable h).comp (stageVector_measurable (n+24) theta)

def setMembershipIndicator {N : ℕ} (x : Fin N) (A : Finset (Fin N)) : ℝ :=
  if x ∈ A then 1 else 0

noncomputable def timestampMembershipIndicator (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (x : Fin (n+24)) (times : Fin (n+24) → ℝ) : ℝ :=
  setMembershipIndicator x
    (output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times))

theorem timestampMembershipIndicator_measurable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (x : Fin (n+24)) : Measurable (timestampMembershipIndicator n k theta f x) := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin (n+24))) := ⊤
  have hm : Measurable (fun p : (Fin (n+24) → ℝ) × Equiv.Perm (Fin (n+24)) =>
      setMembershipIndicator x (output (twoPickPolicy n theta).compile k
        (virtualExtension 24 f) p.1 p.2)) :=
    measurable_from_prod_countable_left (fun π => twoPick_output_score_measurable n k theta
      (virtualExtension 24 f) (setMembershipIndicator x) π)
  convert hm.comp (measurable_id.prodMk (arrivalEquiv_discrete_measurable (n+24))) using 1
  funext times
  rfl

/-- Actual joint event: z is the first selected label and x is accepted.
For a positive frozen marginal at x, x cannot coincide with z and therefore
its acceptance occurs at the second pick. -/
noncomputable def timestampJointIndicator (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (times : Fin (n+24) → ℝ) : ℝ :=
  timestampFirstIndicator n k theta f z times * timestampMembershipIndicator n k theta f x times

theorem timestampJointIndicator_measurable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) : Measurable (timestampJointIndicator n k theta f z x) :=
  (timestampFirstIndicator_measurable n k theta f z).mul (timestampMembershipIndicator_measurable n k theta f x)

theorem timestampJointIndicator_bounds (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (times : Fin (n+24) → ℝ) :
    0 ≤ timestampJointIndicator n k theta f z x times ∧ timestampJointIndicator n k theta f z x times ≤ 1 := by
  unfold timestampJointIndicator timestampMembershipIndicator setMembershipIndicator
  split
  · simpa using timestampFirstIndicator_bounds n k theta f z times
  · simp

theorem timestampJointIndicator_integrable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) : Integrable (timestampJointIndicator n k theta f z x) (uniformClocks (n+24)) := by
  apply Integrable.of_bound (timestampJointIndicator_measurable n k theta f z x).aestronglyMeasurable 1
  filter_upwards with times
  have h := timestampJointIndicator_bounds n k theta f z x times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickOutputValue -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem firstGain_sum_base {N : ℕ} (f : Objective N) (z : Fin N) :
    (∑ x ∈ firstBase f z, firstGain f z x) = 0 := by
  unfold firstBase
  split <;> simp

theorem firstGain_sum_insert {N : ℕ} (f : Objective N) (z x : Fin N) :
    (∑ y ∈ insert x (firstBase f z), firstGain f z y) = firstGain f z x := by
  by_cases hx : x ∈ firstBase f z
  · have he : x = z := by
      unfold firstBase at hx
      split_ifs at hx <;> simpa using hx
    subst x
    rw [insert_eq_of_mem hx, firstGain_sum_base, firstGain_self]
  · rw [sum_insert hx, firstGain_sum_base, add_zero]

theorem twoPickValuePhase_value (n : ℕ) (theta : List ℝ) (f : Objective n)
    (st : ExecutionState (twoPickPolicy n theta).compile) (h : TwoPickValuePhase n theta f st)
    (z : Fin (n+24)) (hz : st.memory.1.first = some z) :
    virtualExtension 24 f st.accepted = firstPhi (virtualExtension 24 f) z +
      ∑ x ∈ st.accepted, firstGain (virtualExtension 24 f) z x := by
  cases h with
  | before clocks history hm ha hh =>
    rw [hm] at hz
    simp [beforeFirstMemory] at hz
  | after clocks history w hm ha hw =>
    have he : w = z := by simpa [hm, afterFirstMemory] using hz
    subst w
    rw [ha, firstBase_value (virtualExtension 24 f) z, firstGain_sum_base, add_zero]
  | finished w x hf hd ha hp =>
    have he : w = z := Option.some.inj (hf.symm.trans hz)
    subst w
    rw [ha, firstGain_sum_insert]
    change virtualExtension 24 f (insert x (firstBase (virtualExtension 24 f) z)) =
      firstPhi (virtualExtension 24 f) z + max (secondMarginal n f z x) 0
    rw [max_eq_left hp.le]
    unfold secondMarginal
    ring

theorem setMembershipIndicator_sum {N : ℕ} (S : Finset (Fin N)) (g : Fin N → ℝ) :
    (∑ x : Fin N, setMembershipIndicator x S * g x) = ∑ x ∈ S, g x := by
  simp [setMembershipIndicator, ite_mul]

/-- Exact objective decomposition on every actual first-pick event. -/
theorem timestampFirst_value (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (z : Fin (n+24))
    (hz : timestampFirstPick n k theta f times = some z) :
    virtualExtension 24 f (output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times)) =
      firstPhi (virtualExtension 24 f) z +
        ∑ x : Fin (n+24), timestampMembershipIndicator n k theta f x times *
          firstGain (virtualExtension 24 f) z x := by
  rw [show (∑ x : Fin (n+24), timestampMembershipIndicator n k theta f x times *
      firstGain (virtualExtension 24 f) z x) =
      ∑ x ∈ output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times),
        firstGain (virtualExtension 24 f) z x from setMembershipIndicator_sum _ _]
  apply twoPickValuePhase_value n theta f _ (twoPickValuePhase_run n k hk theta f times _) z
  simpa only [timestampFirstPick, List.ofFn_eq_map] using hz

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickPathwiseGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Sum of the first value and frozen second gain, weighted by the actual
first and joint event indicators. The omitted no-first event is nonnegative. -/
theorem twoPick_pathwise_gain_lower (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (hn : Nonnegative f) (times : Fin (n+24) → ℝ) :
    (∑ z : Fin (n+24), (timestampFirstIndicator n k theta f z times * firstPhi (virtualExtension 24 f) z +
      ∑ x : Fin (n+24), timestampJointIndicator n k theta f z x times * firstGain (virtualExtension 24 f) z x)) ≤
    virtualExtension 24 f (output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times)) := by
  cases hf : timestampFirstPick n k theta f times with
  | none =>
    simp only [timestampJointIndicator, timestampFirstIndicator, hf, reduceCtorEq, ite_false,
      zero_mul, sum_const_zero, add_zero]
    exact hn _
  | some z =>
    rw [sum_eq_single z]
    · rw [timestampFirst_value n k hk theta f times z hf]
      simp only [timestampJointIndicator, timestampFirstIndicator, hf, ite_true, one_mul, le_refl]
    · intro b hb hne
      have hne' : some z ≠ some b := by simpa using Ne.symm hne
      simp only [timestampJointIndicator, timestampFirstIndicator, hf, hne', ite_false,
        zero_mul, sum_const_zero, add_zero]
    · simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickExpectedGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory Finset

/-- The full finite expected-gain decomposition, proved for the actual query
program. No independence among selection events is assumed. -/
theorem twoPick_expected_gain_lower (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (hn : Nonnegative f) :
    (∑ z : Fin (n+24), (
      (∫ times, timestampFirstIndicator n k theta f z times ∂uniformClocks (n+24)) *
        firstPhi (virtualExtension 24 f) z +
      ∑ x : Fin (n+24), (∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24)) *
        firstGain (virtualExtension 24 f) z x)) ≤
    expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k (virtualExtension 24 f) := by
  let G := fun z times => timestampFirstIndicator n k theta f z times * firstPhi (virtualExtension 24 f) z +
    ∑ x : Fin (n+24), timestampJointIndicator n k theta f z x times * firstGain (virtualExtension 24 f) z x
  have hJ (z x : Fin (n+24)) := (timestampJointIndicator_integrable n k theta f z x).mul_const
    (firstGain (virtualExtension 24 f) z x)
  have hG (z : Fin (n+24)) : Integrable (G z) (uniformClocks (n+24)) :=
    ((timestampFirstIndicator_integrable n k theta f z).mul_const _).add
      (integrable_finsetSum _ (fun x _ => hJ z x))
  have heq : (∫ times, ∑ z : Fin (n+24), G z times ∂uniformClocks (n+24)) =
      ∑ z : Fin (n+24), (
        (∫ times, timestampFirstIndicator n k theta f z times ∂uniformClocks (n+24)) *
          firstPhi (virtualExtension 24 f) z +
        ∑ x : Fin (n+24), (∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24)) *
          firstGain (virtualExtension 24 f) z x) := by
    rw [integral_finsetSum _ (fun z _ => hG z)]
    apply sum_congr rfl
    intro z hz
    rw [show G z = _ from rfl, integral_add ((timestampFirstIndicator_integrable n k theta f z).mul_const _)
      (integrable_finsetSum _ (fun x _ => hJ z x)), integral_mul_const,
      integral_finsetSum _ (fun x _ => hJ z x)]
    simp only [integral_mul_const]
  rw [← heq, twoPick_expectedValue_timestamps]
  apply integral_mono (integrable_finsetSum _ (fun z _ => hG z))
    (twoPickTimestampValue_integrable n k theta (virtualExtension 24 f))
  intro times
  exact twoPick_pathwise_gain_lower n k hk theta f hn times

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ExcludedPriorityRank -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Reindex the priority rank after excluding a candidate that has not yet
arrived. The remaining labels retain their complete priority ordering. -/
theorem excluded_priority_rank {α β : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] (N : ℕ) (key : α → β) (times : α → ℝ)
    (e : α) (labels : Fin N → α) (hinj : Function.Injective labels)
    (hcover : ∀ d, d ≠ e → ∃ i, labels i = d)
    (horder : StrictAnti (key ∘ labels)) (i : Fin N)
    (ht : times (labels i) < times e) :
    (univ.filter (fun d => key (labels i) < key d ∧ times d < times (labels i))).card =
      (univ.filter (fun j => j < i ∧ times (labels j) < times (labels i))).card := by
  classical
  symm
  apply card_bij (fun j _ => labels j)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨horder hj.1,hj.2⟩
  · intro a ha b hb h
    exact hinj h
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    have hde : d ≠ e := by
      intro h
      subst d
      exact lt_asymm ht hd.2
    obtain ⟨j,rfl⟩ := hcover d hde
    refine ⟨j,?_,rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_,hd.2⟩
    by_contra! h
    exact (not_lt_of_ge (horder.antitone h)) hd.1

/-- Count an arbitrary timestamp predicate on a fixed block of labels. -/
theorem ofFn_filter_length (r : ℕ) (high : Fin r → ℝ) (u : ℝ) :
    ((List.ofFn high).filter (fun t => t ≤ u)).length =
      (univ.filter (fun i => high i ≤ u)).card := by
  classical
  rw [← List.countP_eq_length_filter, List.ofFn_eq_map, List.countP_map]
  simpa [Function.comp_def] using ((List.nodup_finRange r).card_eq_countP (P := fun i => high i ≤ u)).symm

/-- The candidate rank is one plus the number of already arrived labels in
its complete higher-priority block. -/
theorem candidate_priority_rank {α β : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] (r : ℕ) (key : α → β) (times : α → ℝ)
    (ht : Function.Injective times) (e : α) (labels : Fin r → α)
    (hinj : Function.Injective labels)
    (hhigh : ∀ d, key e < key d ↔ ∃ i, labels i = d) :
    (univ.filter (fun d => key e < key d ∧ times d < times e)).card =
      ((List.ofFn (times ∘ labels)).filter (fun t => t ≤ times e)).length := by
  classical
  rw [ofFn_filter_length]
  symm
  apply card_bij (fun i _ => labels i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hk := (hhigh (labels i)).mpr ⟨i,rfl⟩
    refine ⟨hk,lt_of_le_of_ne hi ?_⟩
    intro h
    have hh := ht h
    rw [hh] at hk
    exact lt_irrefl _ hk
  · intro a ha b hb h
    exact hinj h
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    obtain ⟨i,rfl⟩ := (hhigh d).mp hd.1
    exact ⟨i,by simpa only [mem_filter, mem_univ, true_and, Function.comp_apply] using hd.2.le,rfl⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.UniformTwoCutoffs -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem uniform_two_cutoffs (a u A B : ℝ) (ha : 0 ≤ a) (hau : a ≤ u) (hu : u ≤ 1) :
    (∫ t, if t ≤ u then (if t ≤ a then A else 0) else B ∂unitLaw) = a*A+(1-u)*B := by
  have heq : (fun t : ℝ => if t ≤ u then (if t ≤ a then A else 0) else B) =
      (fun t => (if t ≤ a then A else 0) + (if t ≤ u then 0 else B)) := by
    funext t
    split_ifs <;> simp_all <;> linarith
  have hi (p x y : ℝ) : Integrable (fun t : ℝ => if t ≤ p then x else y) unitLaw := by
    apply Integrable.of_bound
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable (‖x‖+‖y‖)
    filter_upwards with t
    split_ifs <;> nlinarith [norm_nonneg x, norm_nonneg y]
  rw [heq, integral_add (hi a A 0) (hi u 0 B),
    uniform_binary_average a ha (hau.trans hu), uniform_binary_average u (ha.trans hau) hu]
  ring

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThresholdTest -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Scan labels in priority order. Among timestamps at most u, the first
labels must meet successive thresholds; missing labels remove constraints.
This is the lower-priority survival event in ek:lem-twopick-joint. -/
noncomputable def thresholdTest : (n : ℕ) → List ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 1
  | _+1, [], _, _ => 1
  | n+1, a::theta, u, times =>
    if times 0 ≤ u then
      if times 0 ≤ a then thresholdTest n theta u (Fin.tail times) else 0
    else thresholdTest n (a::theta) u (Fin.tail times)

noncomputable def thresholdMass : ℕ → List ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | _+1, [], _ => 1
  | n+1, a::theta, u => a*thresholdMass n theta u + (1-u)*thresholdMass n (a::theta) u

theorem thresholdTest_bounds (n : ℕ) (theta : List ℝ) (u : ℝ) (times : Fin n → ℝ) :
    0 ≤ thresholdTest n theta u times ∧ thresholdTest n theta u times ≤ 1 := by
  induction n generalizing theta with
  | zero => norm_num [thresholdTest]
  | succ n ih =>
    cases theta with
    | nil => norm_num [thresholdTest]
    | cons a theta =>
      simp only [thresholdTest]
      split
      · split
        · exact ih theta (Fin.tail times)
        · norm_num
      · exact ih (a::theta) (Fin.tail times)

theorem thresholdTest_measurable (n : ℕ) (theta : List ℝ) (u : ℝ) :
    Measurable (thresholdTest n theta u) := by
  induction n generalizing theta with
  | zero => exact measurable_const
  | succ n ih =>
    cases theta with
    | nil => exact measurable_const
    | cons a theta =>
      have ht : Measurable (fun times : Fin (n+1) → ℝ => Fin.tail times) := by fun_prop
      exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
        (Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
          ((ih theta).comp ht) measurable_const) ((ih (a::theta)).comp ht)

theorem thresholdTest_integrable (n : ℕ) (theta : List ℝ) (u : ℝ) :
    Integrable (thresholdTest n theta u) (uniformClocks n) := by
  apply Integrable.of_bound (thresholdTest_measurable n theta u).aestronglyMeasurable 1
  filter_upwards with times
  rw [Real.norm_eq_abs, abs_of_nonneg (thresholdTest_bounds n theta u times).1]
  exact (thresholdTest_bounds n theta u times).2

/-- Exact probability recursion for the priority-ordered threshold event.
All measurability and Fubini integrability premises are discharged. -/
theorem thresholdTest_integral (n : ℕ) (theta : List ℝ) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (∫ times, thresholdTest n theta u times ∂uniformClocks n) = thresholdMass n theta u := by
  induction n generalizing theta with
  | zero => simp [thresholdTest, thresholdMass]
  | succ n ih =>
    cases theta with
    | nil => simp [thresholdTest, thresholdMass]
    | cons a theta =>
      obtain ⟨ha, hau⟩ := ht a (by simp)
      have ht' : ∀ b ∈ theta, 0 ≤ b ∧ b ≤ u := fun b hb => ht b (by simp [hb])
      rw [uniform_integral_cons n _ (thresholdTest_integrable _ _ _)]
      have hinn (t : ℝ) :
          (∫ rest, thresholdTest (n+1) (a::theta) u (Fin.cons t rest) ∂uniformClocks n) =
          if t ≤ u then (if t ≤ a then thresholdMass n theta u else 0)
          else thresholdMass n (a::theta) u := by
        simp only [thresholdTest, Fin.cons_zero, Fin.tail_cons]
        split_ifs <;> simp only [ih theta ht', ih (a::theta) ht, integral_zero]
      simp_rw [hinn]
      exact uniform_two_cutoffs a u _ _ ha hau hu1

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThresholdMassBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def thresholdFraction (theta : List ℝ) (u : ℝ) : ℝ :=
  (theta.map (fun a => a/u)).prod

theorem thresholdFraction_bounds (theta : List ℝ) (u : ℝ) (hu : 0 < u)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    0 ≤ thresholdFraction theta u ∧ thresholdFraction theta u ≤ 1 := by
  induction theta with
  | nil => norm_num [thresholdFraction]
  | cons a theta ih =>
    have ha := ht a (by simp)
    have htail := ih (fun b hb => ht b (by simp [hb]))
    change 0 ≤ (a/u)*thresholdFraction theta u ∧ (a/u)*thresholdFraction theta u ≤ 1
    have hdiv : 0 ≤ a/u := div_nonneg ha.1 hu.le
    have hdiv1 : a/u ≤ 1 := (div_le_one hu).mpr ha.2
    exact ⟨mul_nonneg hdiv htail.1, mul_le_one₀ hdiv1 htail.1 htail.2⟩

theorem thresholdFraction_eq (theta : List ℝ) (u : ℝ) :
    thresholdFraction theta u = theta.prod/u^theta.length := by
  induction theta with
  | nil => simp [thresholdFraction]
  | cons a theta ih =>
    change (a/u)*thresholdFraction theta u = (a*theta.prod)/u^(theta.length+1)
    rw [ih, pow_succ]
    ring

/-- Missing lower-priority labels can only improve the survival factor.
This proves the product-of-thresholds lower bound without assuming that
there are enough labels to fill every prescribed threshold position. -/
theorem thresholdMass_lower (n : ℕ) (theta : List ℝ) (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u ≤ thresholdMass n theta u := by
  induction n generalizing theta with
  | zero => exact (thresholdFraction_bounds theta u hu ht).2
  | succ n ih =>
    cases theta with
    | nil => simp [thresholdFraction, thresholdMass]
    | cons a theta =>
      have ha := ht a (by simp)
      have htail := ih theta (fun b hb => ht b (by simp [hb]))
      have hfull := ih (a::theta) ht
      have hid : thresholdFraction (a::theta) u =
          a*thresholdFraction theta u + (1-u)*thresholdFraction (a::theta) u := by
        change (a/u)*thresholdFraction theta u = a*thresholdFraction theta u +
          (1-u)*((a/u)*thresholdFraction theta u)
        field_simp
        ring
      rw [hid]
      exact add_le_add (mul_le_mul_of_nonneg_left htail ha.1)
        (mul_le_mul_of_nonneg_left hfull (by linarith))

/-- The exact lower-priority survival event has probability at least
prod(theta)/u^length(theta), uniformly in the number of available labels. -/
theorem thresholdTest_probability_lower (n : ℕ) (theta : List ℝ) (u : ℝ)
    (hu : 0 < u) (hu1 : u ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    theta.prod/u^theta.length ≤ ∫ times, thresholdTest n theta u times ∂uniformClocks n := by
  rw [thresholdTest_integral n theta u hu.le hu1 ht, ← thresholdFraction_eq]
  exact thresholdMass_lower n theta u hu hu1 ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- The first-pick witness with r higher-priority and m lower-priority labels.
Higher-priority labels consume thresholds when they arrive before u, but at
least one threshold is reserved for the distinguished first candidate.
Lower-priority labels obey the remaining priority-ordered threshold test.
This defines the probabilistic witness; its implication for actual selection
is a separate deterministic obligation. -/
noncomputable def firstWitnessTest : (r m : ℕ) → List ℝ → ℝ → (Fin r → ℝ) → (Fin m → ℝ) → ℝ
  | 0, _, [], _, _, _ => 0
  | 0, m, a::theta, u, _, low => thresholdTest m (a::theta) u low
  | _+1, _, [], _, _, _ => 0
  | r+1, m, a::theta, u, high, low =>
    if high 0 ≤ u then
      if high 0 ≤ a then firstWitnessTest r m theta u (Fin.tail high) low else 0
    else firstWitnessTest r m (a::theta) u (Fin.tail high) low

noncomputable def firstWitnessMass : ℕ → ℕ → List ℝ → ℝ → ℝ
  | 0, _, [], _ => 0
  | 0, m, a::theta, u => thresholdMass m (a::theta) u
  | _+1, _, [], _ => 0
  | r+1, m, a::theta, u =>
    a*firstWitnessMass r m theta u + (1-u)*firstWitnessMass r m (a::theta) u

theorem firstWitnessTest_bounds (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (high : Fin r → ℝ) (low : Fin m → ℝ) :
    0 ≤ firstWitnessTest r m theta u high low ∧ firstWitnessTest r m theta u high low ≤ 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => norm_num [firstWitnessTest]
    | cons a theta => exact thresholdTest_bounds m (a::theta) u low
  | succ r ih =>
    cases theta with
    | nil => norm_num [firstWitnessTest]
    | cons a theta =>
      simp only [firstWitnessTest]
      split
      · split
        · exact ih theta (Fin.tail high)
        · norm_num
      · exact ih (a::theta) (Fin.tail high)

theorem firstWitnessTest_measurable (r m : ℕ) (theta : List ℝ) (u : ℝ) :
    Measurable (fun x : (Fin r → ℝ) × (Fin m → ℝ) => firstWitnessTest r m theta u x.1 x.2) := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => exact measurable_const
    | cons a theta => exact (thresholdTest_measurable m (a::theta) u).comp measurable_snd
  | succ r ih =>
    cases theta with
    | nil => exact measurable_const
    | cons a theta =>
      have ht : Measurable (fun x : (Fin (r+1) → ℝ) × (Fin m → ℝ) => (Fin.tail x.1,x.2)) := by fun_prop
      have hx : Measurable (fun x : (Fin (r+1) → ℝ) × (Fin m → ℝ) => x.1 0) := by fun_prop
      exact Measurable.ite (measurableSet_le hx measurable_const)
        (Measurable.ite (measurableSet_le hx measurable_const)
          ((ih theta).comp ht) measurable_const) ((ih (a::theta)).comp ht)

theorem firstWitnessTest_integrable (r m : ℕ) (theta : List ℝ) (u : ℝ) :
    Integrable (fun x : (Fin r → ℝ) × (Fin m → ℝ) => firstWitnessTest r m theta u x.1 x.2)
      ((uniformClocks r).prod (uniformClocks m)) := by
  apply Integrable.of_bound (firstWitnessTest_measurable r m theta u).aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (firstWitnessTest_bounds r m theta u x.1 x.2).1]
  exact (firstWitnessTest_bounds r m theta u x.1 x.2).2

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThresholdList -/
section
namespace SubmodularSecretary.GeneralEveryK

noncomputable def thresholdListTest : List ℝ → ℝ → List ℝ → ℝ
  | _, _, [] => 1
  | [], _, _::_ => 1
  | a::theta, u, t::rest => if t ≤ u then
      if t ≤ a then thresholdListTest theta u rest else 0
    else thresholdListTest (a::theta) u rest

theorem thresholdTest_eq_list (n : ℕ) (theta : List ℝ) (u : ℝ) (times : Fin n → ℝ) :
    thresholdTest n theta u times = thresholdListTest theta u (List.ofFn times) := by
  induction n generalizing theta with
  | zero => simp [thresholdTest, thresholdListTest]
  | succ n ih =>
    cases theta with
    | nil => simp [thresholdTest, thresholdListTest, List.ofFn_succ]
    | cons a theta =>
      simp only [thresholdTest, List.ofFn_succ, thresholdListTest]
      split_ifs
      · convert ih theta (Fin.tail times) using 1 <;> rfl
      · rfl
      · convert ih (a::theta) (Fin.tail times) using 1 <;> rfl

/-- The first-pick witness enforces all prescribed past-label thresholds,
including the lower-priority continuation. -/
theorem firstWitness_controls_thresholds (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (high : Fin r → ℝ) (low : Fin m → ℝ)
    (hw : firstWitnessTest r m theta u high low = 1) :
    thresholdListTest theta u (List.ofFn high ++ List.ofFn low) = 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [firstWitnessTest] at hw
    | cons a theta =>
      simpa only [firstWitnessTest, List.ofFn_zero, List.nil_append, ← thresholdTest_eq_list] using hw
  | succ r ih =>
    cases theta with
    | nil => simp [firstWitnessTest] at hw
    | cons a theta =>
      simp only [List.ofFn_succ, List.cons_append, thresholdListTest]
      by_cases hu : high 0 ≤ u
      · by_cases ha : high 0 ≤ a
        · have ht : firstWitnessTest r m theta u (Fin.tail high) low = 1 := by
            simpa only [firstWitnessTest, hu, ha, ite_true] using hw
          simp only [hu, ha, ite_true]
          convert ih theta (Fin.tail high) ht using 1 <;> rfl
        · simp [firstWitnessTest, hu, ha] at hw
      · have ht : firstWitnessTest r m (a::theta) u (Fin.tail high) low = 1 := by
          simpa only [firstWitnessTest, hu, ite_false] using hw
        simp only [hu, ite_false]
        convert ih (a::theta) (Fin.tail high) ht using 1 <;> rfl

/-- Fewer than length(theta) higher-priority labels are present before the
candidate, exactly the rank condition for its first-pick stage. -/
theorem firstWitness_controls_rank (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (high : Fin r → ℝ) (low : Fin m → ℝ)
    (hw : firstWitnessTest r m theta u high low = 1) :
    ((List.ofFn high).filter (fun t => t ≤ u)).length < theta.length := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [firstWitnessTest] at hw
    | cons a theta => simp
  | succ r ih =>
    cases theta with
    | nil => simp [firstWitnessTest] at hw
    | cons a theta =>
      by_cases hu : high 0 ≤ u
      · by_cases ha : high 0 ≤ a
        · have ht : firstWitnessTest r m theta u (Fin.tail high) low = 1 := by
            simpa only [firstWitnessTest, hu, ha, ite_true] using hw
          have hh := ih theta (Fin.tail high) ht
          simp only [List.ofFn_succ, List.filter_cons, hu, decide_true, ite_true, List.length_cons]
          convert Nat.add_lt_add_right hh 1 using 1 <;> rfl
        · simp [firstWitnessTest, hu, ha] at hw
      · have ht : firstWitnessTest r m (a::theta) u (Fin.tail high) low = 1 := by
          simpa only [firstWitnessTest, hu, ite_false] using hw
        have hh := ih (a::theta) (Fin.tail high) ht
        simp only [List.ofFn_succ, List.filter_cons, hu, decide_false, Bool.false_eq_true, ite_false]
        convert hh using 1 <;> rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThresholdRank -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Number of higher-priority labels arriving by u. Priority is indexed in
increasing Fin order; this does not refer to arrival order. -/
noncomputable def pastRank {n : ℕ} (times : Fin n → ℝ) (u : ℝ) (i : Fin n) : ℕ :=
  (((List.ofFn times).take i.val).filter (fun t => t ≤ u)).length

@[simp] theorem pastRank_zero {n : ℕ} (times : Fin (n+1) → ℝ) (u : ℝ) :
    pastRank times u 0 = 0 := by simp [pastRank]

theorem pastRank_succ {n : ℕ} (times : Fin (n+1) → ℝ) (u : ℝ) (i : Fin n) :
    pastRank times u i.succ = (if times 0 ≤ u then 1 else 0) + pastRank (Fin.tail times) u i := by
  by_cases h : times 0 ≤ u <;> simp [pastRank, List.ofFn_succ, h, Nat.add_comm] <;> rfl

/-- Every selected prefix label at a constrained priority rank obeys its
assigned threshold. This is the deterministic content of the survival test. -/
theorem thresholdTest_controls_rank (n : ℕ) (theta : List ℝ) (u : ℝ) (times : Fin n → ℝ)
    (htest : thresholdTest n theta u times = 1) :
    ∀ i : Fin n, times i ≤ u → pastRank times u i < theta.length →
      times i ≤ theta.getD (pastRank times u i) 1 := by
  induction n generalizing theta with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    cases theta with
    | nil => intro i hi hr; simp at hr
    | cons a theta =>
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi _
        simp only [pastRank_zero, List.getD_cons_zero]
        by_contra hn
        simp [thresholdTest, hi, hn] at htest
      · intro hi hr
        by_cases h0 : times 0 ≤ u
        · have ha : times 0 ≤ a := by
            by_contra hn
            simp [thresholdTest, h0, hn] at htest
          have ht : thresholdTest n theta u (Fin.tail times) = 1 := by
            simpa only [thresholdTest, h0, ha, ite_true] using htest
          have hr' : pastRank (Fin.tail times) u j < theta.length := by
            rw [pastRank_succ] at hr
            simp only [h0, ite_true, List.length_cons] at hr
            omega
          have hh := ih theta (Fin.tail times) ht j hi hr'
          simpa only [pastRank_succ, h0, ite_true, Nat.add_comm 1,
            List.getD_cons_succ, Fin.tail] using hh
        · have ht : thresholdTest n (a::theta) u (Fin.tail times) = 1 := by
            simpa only [thresholdTest, h0, ite_false] using htest
          have hr' : pastRank (Fin.tail times) u j < (a::theta).length := by
            simpa only [pastRank_succ, h0, ite_false, Nat.zero_add] using hr
          have hh := ih (a::theta) (Fin.tail times) ht j hi hr'
          simpa only [pastRank_succ, h0, ite_false, Nat.zero_add, Fin.tail] using hh

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThresholdNoRecord -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem thresholdStage_zero_of_head (a v : ℝ) (theta : List ℝ)
    (hs : (a::theta).Pairwise (· ≤ ·)) (hv : v < a) :
    ((a::theta).filter (fun t => t ≤ v)).length = 0 := by
  have hn : (a::theta).filter (fun t => t ≤ v) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    simp only [Bool.not_eq_true, decide_eq_false_iff_not]
    have hat : a ≤ t := by
      rcases List.mem_cons.mp ht with h | h
      · simpa [h]
      · exact (List.pairwise_cons.mp hs).1 t h
    exact not_le.mpr (hv.trans_le hat)
  rw [hn]
  rfl

/-- On the priority-threshold survival event, every earlier arriving label has
at least its current stage count of better labels already present. Timestamp
threshold equalities are excluded explicitly; they form a finite null set in
the stochastic argument. Thus none of these labels can be the first pick. -/
theorem thresholdTest_no_record (n : ℕ) (theta : List ℝ) (u : ℝ) (times : Fin n → ℝ)
    (hsort : theta.Pairwise (· ≤ ·)) (htest : thresholdTest n theta u times = 1)
    (havoid : ∀ i : Fin n, ∀ a ∈ theta, times i ≠ a) :
    ∀ i : Fin n, times i ≤ u →
      (theta.filter (fun a => a ≤ times i)).length ≤ pastRank times (times i) i := by
  induction n generalizing theta with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    cases theta with
    | nil => intro i _; simp
    | cons a theta =>
      have hsTail := (List.pairwise_cons.mp hsort).2
      have havTail : ∀ i : Fin n, ∀ b ∈ theta, Fin.tail times i ≠ b :=
        fun i b hb => havoid i.succ b (by simp [hb])
      have havFull : ∀ i : Fin n, ∀ b ∈ a::theta, Fin.tail times i ≠ b :=
        fun i b hb => havoid i.succ b hb
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        have ha : times 0 ≤ a := by
          by_contra hn
          simp [thresholdTest, hi, hn] at htest
        have hlt : times 0 < a := lt_of_le_of_ne ha (havoid 0 a (by simp))
        rw [thresholdStage_zero_of_head a (times 0) theta hsort hlt]
        exact Nat.zero_le _
      · intro hi
        by_cases hav : a ≤ times j.succ
        · by_cases h0 : times 0 ≤ u
          · have ha : times 0 ≤ a := by
              by_contra hn
              simp [thresholdTest, h0, hn] at htest
            have ht : thresholdTest n theta u (Fin.tail times) = 1 := by
              simpa only [thresholdTest, h0, ha, ite_true] using htest
            have hh := ih theta (Fin.tail times) hsTail ht havTail j hi
            have h0v : times 0 ≤ times j.succ := ha.trans hav
            rw [pastRank_succ]
            simp only [List.filter_cons, hav, decide_true, ite_true, List.length_cons, h0v, Nat.add_comm 1]
            convert Nat.add_le_add_right hh 1 using 1 <;> rfl
          · have ht : thresholdTest n (a::theta) u (Fin.tail times) = 1 := by
              simpa only [thresholdTest, h0, ite_false] using htest
            have hh := ih (a::theta) (Fin.tail times) hsort ht havFull j hi
            have h0v : ¬times 0 ≤ times j.succ := fun h => h0 (h.trans hi)
            rw [pastRank_succ]
            simp only [h0v, ite_false, Nat.zero_add]
            convert hh using 1 <;> rfl
        · rw [thresholdStage_zero_of_head a (times j.succ) theta hsort (lt_of_not_ge hav)]
          exact Nat.zero_le _

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PastRankCard -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The recursive priority rank is exactly the cardinality used by the
online record test. -/
theorem pastRank_eq_card (n : ℕ) (times : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    pastRank times u i = (univ.filter (fun j => j < i ∧ times j ≤ u)).card := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [pastRank_succ]
      have hc : (univ.filter (fun x : Fin (n+1) => x < j.succ ∧ times x ≤ u)).card =
          ∑ x : Fin (n+1), if x < j.succ ∧ times x ≤ u then 1 else 0 := by simp
      rw [hc, Fin.sum_univ_succ, ih (Fin.tail times) j]
      simp only [Fin.succ_lt_succ_iff, Fin.succ_pos, true_and]
      congr 1
      change (univ.filter (fun x : Fin n => x < j ∧ times x.succ ≤ u)).card =
        ∑ x : Fin n, if x < j ∧ times x.succ ≤ u then 1 else 0
      simp

theorem pastRank_at_self_strict (n : ℕ) (times : Fin n → ℝ)
    (hi : Function.Injective times) (i : Fin n) :
    pastRank times (times i) i = (univ.filter (fun j => j < i ∧ times j < times i)).card := by
  rw [pastRank_eq_card]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hj,ht⟩
    exact ⟨hj,lt_of_le_of_ne ht (fun h => (ne_of_lt hj) (hi h))⟩
  · exact fun h => ⟨h.1,h.2.le⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstWitnessSelectionConditions -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The explicit first-pick witness satisfies both combinatorial selection
conditions: the candidate's rank fits the stage and no earlier remaining
label qualifies. Connecting these conditions to the oracle program is separate. -/
theorem firstWitness_selection_conditions (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (high : Fin r → ℝ) (low : Fin m → ℝ)
    (hw : firstWitnessTest r m theta u high low = 1)
    (hsort : theta.Pairwise (· ≤ ·))
    (hinj : Function.Injective (Fin.append high low))
    (havoid : ∀ i : Fin (r+m), ∀ a ∈ theta, Fin.append high low i ≠ a) :
    1+((List.ofFn high).filter (fun t => t ≤ u)).length ≤ theta.length ∧
      ∀ i : Fin (r+m), Fin.append high low i ≤ u →
        ¬ (1+(univ.filter (fun j => j < i ∧ Fin.append high low j < Fin.append high low i)).card ≤
          (theta.filter (fun a => a ≤ Fin.append high low i)).length) := by
  have hr := firstWitness_controls_rank r m theta u high low hw
  have ht : thresholdTest (r+m) theta u (Fin.append high low) = 1 := by
    rw [thresholdTest_eq_list, List.ofFn_fin_append]
    exact firstWitness_controls_thresholds r m theta u high low hw
  refine ⟨by omega, ?_⟩
  intro i hi
  have hb := thresholdTest_no_record (r+m) theta u (Fin.append high low) hsort ht havoid i hi
  rw [pastRank_at_self_strict _ _ hinj i] at hb
  omega

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstWitnessExecution -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem active_threshold_filter (theta : List ℝ) (u v : ℝ) (hv : v ≤ u) :
    ((theta.filter (fun a => a ≤ u)).filter (fun a => a ≤ v)) =
      theta.filter (fun a => a ≤ v) := by
  rw [List.filter_filter]
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact and_iff_left_of_imp (fun h => h.trans hv)

/-- The explicit first-pick witness forces selection in the actual timestamp
experiment, for any complete enumeration of the other labels in priority order.
The high block is exactly the labels outranking the candidate. -/
theorem firstWitness_execution (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (e : Fin (n+24))
    (labels : Fin (r+m) → Fin (n+24)) (hinj : Function.Injective labels)
    (hcover : ∀ d, d ≠ e → ∃ i, labels i = d)
    (horder : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ labels))
    (hhigh : ∀ d, twoPickSingletonPriority n (virtualExtension 24 f) e <
      twoPickSingletonPriority n (virtualExtension 24 f) d ↔
        ∃ i : Fin r, labels (Fin.castAdd m i) = d)
    (hsort : theta.Pairwise (· ≤ ·))
    (havoid : ∀ d, ∀ a ∈ theta, times d ≠ a)
    (hw : firstWitnessTest r m (theta.filter (fun a => a ≤ times e)) (times e)
      (fun i => times (labels (Fin.castAdd m i)))
      (fun i => times (labels (Fin.natAdd r i))) = 1) :
    timestampFirstPick n k theta f times = some e := by
  classical
  let high : Fin r → ℝ := fun i => times (labels (Fin.castAdd m i))
  let low : Fin m → ℝ := fun i => times (labels (Fin.natAdd r i))
  have ha : Fin.append high low = times ∘ labels := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [high, low]
  have hsel := firstWitness_selection_conditions r m
    (theta.filter (fun a => a ≤ times e)) (times e) high low hw
    (hsort.filter _)
    (by rw [ha]; exact ht.comp hinj)
    (by intro i a ha'; rw [ha]; exact havoid (labels i) a (List.mem_filter.mp ha').1)
  apply timestampFirstPick_sufficient n k theta f times ht e
  · intro d hd
    obtain ⟨i,rfl⟩ := hcover d (fun h => by subst d; exact lt_irrefl _ hd)
    have hh := hsel.2 i (by simpa only [ha, Function.comp_apply] using hd.le)
    rw [ha] at hh
    dsimp +instances only [Function.comp_apply] at hh
    rw [active_threshold_filter theta (times e) (times (labels i)) hd.le] at hh
    unfold timestampFirstRank
    rw [excluded_priority_rank (r+m) _ times e labels hinj hcover horder i hd]
    exact hh
  · unfold timestampFirstRank
    rw [candidate_priority_rank r _ times ht e (fun i => labels (Fin.castAdd m i))
      (hinj.comp (Fin.castAdd_injective r m)) hhigh]
    exact hsel.1

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstWitnessIntegral -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem firstWitness_iterated_integral (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (∫ high, ∫ low, firstWitnessTest r m theta u high low ∂uniformClocks m ∂uniformClocks r) =
      firstWitnessMass r m theta u := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [firstWitnessTest, firstWitnessMass]
    | cons a theta =>
      simp only [firstWitnessTest, thresholdTest_integral m (a::theta) u hu0 hu1 ht,
        integral_const, probReal_univ, one_smul, firstWitnessMass]
  | succ r ih =>
    cases theta with
    | nil => simp [firstWitnessTest, firstWitnessMass]
    | cons a theta =>
      obtain ⟨ha,hau⟩ := ht a (by simp)
      have ht' : ∀ b ∈ theta, 0 ≤ b ∧ b ≤ u := fun b hb => ht b (by simp [hb])
      rw [uniform_integral_cons r _ (firstWitnessTest_integrable (r+1) m (a::theta) u).integral_prod_left]
      have hinn (t : ℝ) :
          (∫ rest, ∫ low, firstWitnessTest (r+1) m (a::theta) u (Fin.cons t rest) low
            ∂uniformClocks m ∂uniformClocks r) =
          if t ≤ u then (if t ≤ a then firstWitnessMass r m theta u else 0)
          else firstWitnessMass r m (a::theta) u := by
        simp only [firstWitnessTest, Fin.cons_zero, Fin.tail_cons]
        split_ifs <;> simp only [ih theta ht', ih (a::theta) ht, integral_zero]
      simp_rw [hinn]
      exact uniform_two_cutoffs a u _ _ ha hau hu1

/-- Exact joint product-law probability of the explicit first-pick witness.
The implication from this witness to actual selection is not assumed here. -/
theorem firstWitness_integral (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (∫ x : (Fin r → ℝ) × (Fin m → ℝ), firstWitnessTest r m theta u x.1 x.2
      ∂(uniformClocks r).prod (uniformClocks m)) = firstWitnessMass r m theta u := by
  rw [integral_prod _ (firstWitnessTest_integrable r m theta u)]
  exact firstWitness_iterated_integral r m theta u hu0 hu1 ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LogEnclosure -/
section
/-! A proved rational logarithm enclosure for the analytic kernel certificates.
The remainder is slightly wider than the Python source's, avoiding any reliance
on unchecked analytic code: Mathlib's artanh-series error bound supplies it. -/
namespace SubmodularSecretary.GeneralEveryK
open Finset

def logSeries (x : ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ range m, ((x-1)/(x+1))^(2*i+1) / (2*i+1)

def logError (x : ℚ) (m : ℕ) : ℚ :=
  |(x-1)/(x+1)|^(2*m+1) / (1-((x-1)/(x+1))^2)

def logLower (x : ℚ) (m : ℕ) : ℚ := 2*(logSeries x m - logError x m)
def logUpper (x : ℚ) (m : ℕ) : ℚ := 2*(logSeries x m + logError x m)

/-- Exact analytic soundness of the rational artanh enclosure. There is no
native evaluation and no assumption about the Python certificate generator. -/
theorem log_enclosure (x : ℚ) (hx : 0 < x) (m : ℕ) :
    (logLower x m : ℝ) ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ (logUpper x m : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  let y : ℝ := ((x : ℝ)-1)/(x+1)
  have hd : (0 : ℝ) < x+1 := by linarith
  have hy : |y| < 1 := by
    apply abs_lt.mpr
    constructor
    · exact (lt_div_iff₀ hd).mpr (by linarith)
    · exact (div_lt_iff₀ hd).mpr (by linarith)
  have he : (1+y)/(1-y) = (x : ℝ) := by
    apply (div_eq_iff (by have := (abs_lt.mp hy).2; linarith)).mpr
    dsimp [y]
    field_simp
    ring
  have h := Real.sum_range_sub_log_div_le hy m
  rw [he] at h
  have hs : (logSeries x m : ℝ) = ∑ i ∈ range m, y^(2*i+1)/(2*i+1) := by
    simp [logSeries, y]
  have herr : (logError x m : ℝ) = |y|^(2*m+1)/(1-y^2) := by
    simp [logError, y]
  rw [← hs, ← herr] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  simp only [logLower, logUpper, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_add, Rat.cast_sub]
  constructor <;> linarith

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RationalIntervals -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Rational closed intervals, interpreted as enclosures of real values. -/
structure RationalInterval where
  lo : ℚ
  hi : ℚ
  deriving Inhabited, DecidableEq

def RationalInterval.Contains (a : RationalInterval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def RationalInterval.point (x : ℚ) : RationalInterval := ⟨x,x⟩
def RationalInterval.add (a b : RationalInterval) : RationalInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RationalInterval.neg (a : RationalInterval) : RationalInterval := ⟨-a.hi,-a.lo⟩
def RationalInterval.mul (a b : RationalInterval) : RationalInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def RationalInterval.log (x : ℚ) (m : ℕ) : RationalInterval := ⟨logLower x m,logUpper x m⟩

@[simp] theorem RationalInterval.contains_point (x : ℚ) : (point x).Contains x := ⟨le_rfl,le_rfl⟩

theorem RationalInterval.contains_add (a b : RationalInterval) (x y : ℝ)
    (hx : a.Contains x) (hy : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [Contains, add, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem RationalInterval.contains_neg (a : RationalInterval) (x : ℝ)
    (hx : a.Contains x) : a.neg.Contains (-x) := by
  simp only [Contains, neg, Rat.cast_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem mul_between (a b x y : ℝ) (h : a ≤ x ∧ x ≤ b) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  by_cases hy : 0 ≤ y
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hy),
      (mul_le_mul_of_nonneg_right h.2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 (not_le.mp hy).le),
      (mul_le_mul_of_nonpos_right h.1 (not_le.mp hy).le).trans (le_max_left _ _)⟩

theorem mul_interval_bounds (a b c d x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h := mul_between a b x y hx
  have ha : min (a*c) (a*d) ≤ a*y ∧ a*y ≤ max (a*c) (a*d) := by
    simpa [mul_comm] using mul_between c d y a hy
  have hb : min (b*c) (b*d) ≤ b*y ∧ b*y ≤ max (b*c) (b*d) := by
    simpa [mul_comm] using mul_between c d y b hy
  constructor
  · exact (le_min ((min_le_left _ _).trans ha.1) ((min_le_right _ _).trans hb.1)).trans h.1
  · exact h.2.trans (max_le (ha.2.trans (le_max_left _ _)) (hb.2.trans (le_max_right _ _)))

theorem RationalInterval.contains_mul (a b : RationalInterval) (x y : ℝ)
    (hx : a.Contains x) (hy : b.Contains y) : (a.mul b).Contains (x*y) := by
  simpa [Contains, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul] using
    mul_interval_bounds a.lo a.hi b.lo b.hi x y hx hy

theorem RationalInterval.contains_log (x : ℚ) (hx : 0 < x) (m : ℕ) :
    (log x m).Contains (Real.log (x : ℝ)) := log_enclosure x hx m

/-- Syntax for the rational/logarithmic closed forms of the two-pick kernels. -/
inductive KernelExpression where
  | rat : ℚ → KernelExpression
  | log : ℚ → KernelExpression
  | add : KernelExpression → KernelExpression → KernelExpression
  | neg : KernelExpression → KernelExpression
  | mul : KernelExpression → KernelExpression → KernelExpression
  deriving Inhabited

noncomputable def KernelExpression.value : KernelExpression → ℝ
  | .rat x => x
  | .log x => Real.log x
  | .add a b => a.value+b.value
  | .neg a => -a.value
  | .mul a b => a.value*b.value

def KernelExpression.Safe : KernelExpression → Prop
  | .rat _ => True
  | .log x => 0 < x
  | .add a b | .mul a b => a.Safe ∧ b.Safe
  | .neg a => a.Safe

def KernelExpression.decSafe : (a : KernelExpression) → Decidable a.Safe
  | .rat _ => isTrue trivial
  | .log x => inferInstanceAs (Decidable (0 < x))
  | .add a b => @instDecidableAnd _ _ (a.decSafe) (b.decSafe)
  | .neg a => a.decSafe
  | .mul a b => @instDecidableAnd _ _ (a.decSafe) (b.decSafe)

instance (a : KernelExpression) : Decidable a.Safe := a.decSafe

def KernelExpression.enclose (m : ℕ) : KernelExpression → RationalInterval
  | .rat x => .point x
  | .log x => .log x m
  | .add a b => (a.enclose m).add (b.enclose m)
  | .neg a => (a.enclose m).neg
  | .mul a b => (a.enclose m).mul (b.enclose m)

/-- Sound interval evaluation of every safe expression, including nonpositive
factors and squared logarithms. No generated arithmetic is trusted here. -/
theorem KernelExpression.enclose_sound (a : KernelExpression) (h : a.Safe) (m : ℕ) :
    (a.enclose m).Contains a.value := by
  induction a with
  | rat x => exact RationalInterval.contains_point x
  | log x => exact RationalInterval.contains_log x h m
  | add a b ih₁ ih₂ => exact RationalInterval.contains_add _ _ _ _ (ih₁ h.1) (ih₂ h.2)
  | neg a ih => exact RationalInterval.contains_neg _ _ (ih h)
  | mul a b ih₁ ih₂ => exact RationalInterval.contains_mul _ _ _ _ (ih₁ h.1) (ih₂ h.2)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.KernelPrimitives -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

def powerExpression (q : ℤ) (a b : ℚ) : KernelExpression :=
  if q = -1 then .log (b/a)
  else .rat ((b^(q+1)-a^(q+1))/(q+1))

theorem powerExpression_safe (q : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (powerExpression q a b).Safe := by
  unfold powerExpression
  split
  · exact div_pos hb ha
  · trivial

/-- The exact signed-power primitive used by the source's P and Q computation.
It is valid for every integer exponent, including -1, on positive endpoints. -/
theorem powerExpression_integral (q : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (powerExpression q a b).value = ∫ x in (a : ℝ)..(b : ℝ), x^q := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hzero : (0 : ℝ) ∉ [[(a : ℝ), (b : ℝ)]] := by
    intro hz
    exact (not_le_of_gt (lt_min haR hbR)) hz.1
  by_cases hq : q = -1
  · subst q
    simp only [powerExpression, ite_true, KernelExpression.value, Rat.cast_div, zpow_neg_one]
    exact (integral_inv_of_pos haR hbR).symm
  · rw [powerExpression, if_neg hq]
    simp only [KernelExpression.value]
    rw [integral_zpow (Or.inr ⟨hq,hzero⟩)]
    push_cast
    rfl

/-- A proved rational enclosure of the signed-power integral. -/
theorem powerExpression_encloses (q : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    ((powerExpression q a b).enclose m).Contains (∫ x in (a : ℝ)..(b : ℝ), x^q) := by
  rw [← powerExpression_integral q a b ha hb]
  exact KernelExpression.enclose_sound _ (powerExpression_safe q a b ha hb) m

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LogPowerPrimitive -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory
open scoped Interval

noncomputable def logPowerAntiderivative (q : ℤ) (c x : ℝ) : ℝ :=
  if q = -1 then (Real.log (x/c))^2/2
  else x^(q+1)*(Real.log (x/c)/(q+1) - 1/(q+1)^2)

theorem hasDerivAt_log_div (c x : ℝ) (hc : c ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (fun x => Real.log (x/c)) x⁻¹ x := by
  have h := ((hasDerivAt_id x).div_const c).log (div_ne_zero hx hc)
  convert h using 1
  · rfl
  · simp only [id_eq]
    field_simp

theorem logPowerAntiderivative_derivative (q : ℤ) (c x : ℝ) (hc : c ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (logPowerAntiderivative q c) (x^q*Real.log (x/c)) x := by
  have hlog := hasDerivAt_log_div c x hc hx
  by_cases hq : q = -1
  · subst q
    have h := (hlog.pow 2).div_const 2
    convert h using 1
    · ext y; simp [logPowerAntiderivative]
    · simp only [zpow_neg_one, Nat.cast_ofNat, pow_one]
      ring
  · have hd : (q : ℝ)+1 ≠ 0 := by
      have hi : q+1 ≠ 0 := by omega
      exact_mod_cast hi
    have hpow := hasDerivAt_zpow (q+1) x (Or.inl hx)
    have h := hpow.mul ((hlog.div_const ((q : ℝ)+1)).sub_const (1/((q : ℝ)+1)^2))
    convert h using 1
    · ext y; simp [logPowerAntiderivative, hq]
    · rw [show q+1-1 = q by omega, zpow_add₀ hx q 1, zpow_one]
      push_cast
      field_simp
      ring

theorem integral_zpow_log_div (q : ℤ) (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∫ x in a..b, x^q*Real.log (x/c)) =
      logPowerAntiderivative q c b - logPowerAntiderivative q c a := by
  have hn (x : ℝ) (hx : x ∈ [[a,b]]) : x ≠ 0 :=
    ne_of_gt ((lt_min ha hb).trans_le hx.1)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => logPowerAntiderivative_derivative q c x hc.ne' (hn x hx))
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · exact continuousOn_id.zpow₀ q (fun x hx => Or.inl (hn x hx))
  · exact (continuousOn_id.div_const c).log (fun x hx => div_ne_zero (hn x hx) hc.ne')

def powerLogExpression (q : ℤ) (a b c : ℚ) : KernelExpression :=
  let logA := KernelExpression.log (a/c)
  let logB := KernelExpression.log (b/c)
  if q = -1 then .mul (.rat (1/2)) (.add (.mul logB logB) (.neg (.mul logA logA)))
  else
    let endpoint := fun x logX => KernelExpression.mul (.rat (x^(q+1)))
      (.add (.mul (.rat (1/(q+1))) logX) (.rat (-1/(q+1)^2)))
    .add (endpoint b logB) (.neg (endpoint a logA))

theorem powerLogExpression_safe (q : ℤ) (a b c : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (powerLogExpression q a b c).Safe := by
  have hA : 0 < a/c := div_pos ha hc
  have hB : 0 < b/c := div_pos hb hc
  unfold powerLogExpression
  split <;> simp_all [KernelExpression.Safe]

/-- Exact power-times-log primitive, including the logarithm-squared case,
used by the double-integral Q-kernel certificate. -/
theorem powerLogExpression_integral (q : ℤ) (a b c : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (powerLogExpression q a b c).value =
      ∫ x in (a : ℝ)..(b : ℝ), x^q*Real.log (x/(c : ℝ)) := by
  rw [integral_zpow_log_div q _ _ _ (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hc)]
  by_cases hq : q = -1
  · simp [powerLogExpression, logPowerAntiderivative, hq, KernelExpression.value, pow_two]
    ring
  · simp [powerLogExpression, logPowerAntiderivative, hq, KernelExpression.value]
    ring

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QKernelPrimitive -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory
open scoped Interval

/-- Main part of a signed-power Q integral, before the upper endpoint of the
inner integral becomes constant. -/
def qMainExpression (q z : ℤ) (a b : ℚ) : KernelExpression :=
  if q = -1 then powerLogExpression z a b a
  else .mul (.rat (1/(q+1)))
    (.add (powerExpression (z+q+1) a b)
      (.neg (.mul (.rat (a^(q+1))) (powerExpression z a b))))

theorem qMainExpression_safe (q z : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (qMainExpression q z a b).Safe := by
  unfold qMainExpression
  split
  · exact powerLogExpression_safe z a b a ha hb ha
  · exact ⟨trivial, powerExpression_safe _ _ _ ha hb,
      trivial, powerExpression_safe _ _ _ ha hb⟩

theorem positive_zpow_integrable (q : ℤ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x => x^q) volume a b := by
  apply intervalIntegral.intervalIntegrable_zpow
  right
  intro hx
  exact (not_le_of_gt (lt_min ha hb)) hx.1

theorem inner_power_formula (q : ℤ) (a v : ℝ) (ha : 0 < a) (hv : 0 < v) :
    (∫ u in a..v, u^q) =
      if q = -1 then Real.log (v/a) else (v^(q+1)-a^(q+1))/(q+1) := by
  split_ifs with hq
  · subst q
    simpa only [zpow_neg_one] using integral_inv_of_pos ha hv
  · apply integral_zpow
    right
    refine ⟨hq, ?_⟩
    intro hx
    exact (not_le_of_gt (lt_min ha hv)) hx.1

/-- Exact evaluation of the nonconstant-inner part of a Q monomial. -/
theorem qMainExpression_integral (q z : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (qMainExpression q z a b).value =
      ∫ v in (a : ℝ)..(b : ℝ), v^z * ∫ u in (a : ℝ)..v, u^q := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have heq : (∫ v in (a : ℝ)..(b : ℝ), v^z * ∫ u in (a : ℝ)..v, u^q) =
      ∫ v in (a : ℝ)..(b : ℝ), v^z *
        (if q = -1 then Real.log (v/(a : ℝ)) else
          (v^(q+1)-(a : ℝ)^(q+1))/(q+1)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [inner_power_formula q _ v haR ((lt_min haR hbR).trans_le hv.1)]
  rw [heq]
  by_cases hq : q = -1
  · simp only [qMainExpression, hq, ite_true]
    exact powerLogExpression_integral z a b a ha hb ha
  · simp only [qMainExpression, hq, ite_false, KernelExpression.value]
    have hf : (∫ v in (a : ℝ)..(b : ℝ),
        v^z * ((v^(q+1)-(a : ℝ)^(q+1))/(q+1))) =
        ∫ v in (a : ℝ)..(b : ℝ),
          (v^(z+q+1) - (a : ℝ)^(q+1)*v^z)/(q+1) := by
      apply intervalIntegral.integral_congr
      intro v hv
      dsimp only
      have hn : v ≠ 0 := ne_of_gt ((lt_min haR hbR).trans_le hv.1)
      rw [show z+q+1 = z+(q+1) by omega, zpow_add₀ hn z (q+1)]
      ring
    rw [hf, intervalIntegral.integral_div,
      intervalIntegral.integral_sub (positive_zpow_integrable _ _ _ haR hbR)
        ((positive_zpow_integrable z _ _ haR hbR).const_mul _),
      intervalIntegral.integral_const_mul,
      ← powerExpression_integral _ a b ha hb, ← powerExpression_integral z a b ha hb]
    push_cast
    ring

/-- Continuity of the inner integral away from zero, including q=-1. -/
theorem continuousOn_inner_power (q : ℤ) (a l r : ℝ)
    (ha : 0 < a) (hl : 0 < l) (hr : 0 < r) :
    ContinuousOn (fun v => ∫ u in a..v, u^q) [[l,r]] := by
  have hn (v : ℝ) (hv : v ∈ [[l,r]]) : v ≠ 0 :=
    ne_of_gt ((lt_min hl hr).trans_le hv.1)
  have hc : ContinuousOn (fun v : ℝ => if q = -1 then Real.log (v/a)
      else (v^(q+1)-a^(q+1))/(q+1)) [[l,r]] := by
    split_ifs
    · exact (continuousOn_id.div_const a).log (fun v hv => div_ne_zero (hn v hv) ha.ne')
    · exact ((continuousOn_id.zpow₀ _ (fun v hv => Or.inl (hn v hv))).sub
        continuousOn_const).div_const _
  apply hc.congr
  intro v hv
  exact inner_power_formula q a v ha ((lt_min hl hr).trans_le hv.1)

def qMonomialExpression (q z : ℤ) (a b : ℚ) : KernelExpression :=
  .add (qMainExpression q z a b)
    (.mul (powerExpression q a b) (powerExpression z b 1))

theorem qMonomialExpression_safe (q z : ℤ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (qMonomialExpression q z a b).Safe :=
  ⟨qMainExpression_safe q z a b ha hb,
    powerExpression_safe q a b ha hb, powerExpression_safe z b 1 hb (by norm_num)⟩

/-- Splitting the outer integral where min(v,b) becomes b yields the exact
finite expression used in the Q certificate. -/
theorem qMonomialExpression_integral (q z : ℤ) (a b : ℚ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (qMonomialExpression q z a b).value =
      ∫ v in (a : ℝ)..1, v^z * ∫ u in (a : ℝ)..min v (b : ℝ), u^q := by
  have hb : 0 < b := ha.trans_le hab
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hfirst : Set.EqOn (fun v : ℝ => v^z * ∫ u in (a : ℝ)..v, u^q)
      (fun v => v^z * ∫ u in (a : ℝ)..min v (b : ℝ), u^q) [[(a : ℝ),(b : ℝ)]] := by
    intro v hv
    dsimp only
    rw [Set.uIcc_of_le habR] at hv
    rw [min_eq_left hv.2]
  have htail : Set.EqOn (fun v : ℝ => (∫ u in (a : ℝ)..(b : ℝ), u^q)*v^z)
      (fun v => v^z * ∫ u in (a : ℝ)..min v (b : ℝ), u^q) [[(b : ℝ),1]] := by
    intro v hv
    dsimp only
    rw [Set.uIcc_of_le hb1R] at hv
    rw [min_eq_right hv.1, mul_comm]
  have hi : IntervalIntegrable (fun v : ℝ => v^z * ∫ u in (a : ℝ)..v, u^q)
      volume (a : ℝ) (b : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_id.zpow₀ z (fun v hv =>
      Or.inl (ne_of_gt ((lt_min haR hbR).trans_le hv.1)))).mul
      (continuousOn_inner_power q _ _ _ haR haR hbR)
  have ht := (positive_zpow_integrable z (b : ℝ) 1 hbR zero_lt_one).const_mul
    (∫ u in (a : ℝ)..(b : ℝ), u^q)
  rw [qMonomialExpression, KernelExpression.value,
    qMainExpression_integral q z a b ha hb, KernelExpression.value,
    powerExpression_integral q a b ha hb,
    powerExpression_integral z b 1 hb (by norm_num),
    Rat.cast_one, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr hfirst, intervalIntegral.integral_congr htail]
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact hi.congr (fun v hv => hfirst (Set.uIoc_subset_uIcc hv))
  · exact ht.congr (fun v hv => htail (Set.uIoc_subset_uIcc hv))

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.KernelExpansion -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

theorem signed_binomial_expansion (u : ℝ) (m : ℕ) :
    (1-u)^m = ∑ z ∈ range (m+1), (Nat.choose m z : ℝ)*(-1)^z*u^z := by
  have h := add_pow (-u) (1 : ℝ) m
  rw [show -u+1 = 1-u by ring] at h
  rw [h]
  apply sum_congr rfl
  intro z _
  simp only [one_pow, mul_one]
  rw [neg_pow]
  ring

theorem zpow_binomial_expansion (u : ℝ) (hu : u ≠ 0) (q : ℤ) (m : ℕ) :
    u^q*(1-u)^m =
      ∑ z ∈ range (m+1), ((Nat.choose m z : ℝ)*(-1)^z) * u^(q+(z : ℤ)) := by
  rw [signed_binomial_expansion, mul_sum]
  apply sum_congr rfl
  intro z _
  rw [zpow_add₀ hu, zpow_natCast]
  ring

/-- Exact conversion of every P-kernel integrand to the signed-power
primitives. Finite binomial expansion is proved over the reals. -/
theorem integral_zpow_binomial (a b : ℚ) (ha : 0 < a) (hb : 0 < b)
    (q : ℤ) (m : ℕ) :
    (∫ u in (a : ℝ)..(b : ℝ), u^q*(1-u)^m) =
      ∑ z ∈ range (m+1), ((Nat.choose m z : ℝ)*(-1)^z) *
        (powerExpression (q+(z : ℤ)) a b).value := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hzero : (0 : ℝ) ∉ [[(a : ℝ),(b : ℝ)]] := by
    intro h
    exact (not_le_of_gt (lt_min haR hbR)) h.1
  rw [intervalIntegral.integral_congr (fun u hu =>
    zpow_binomial_expansion u (by intro h; subst u; exact hzero hu) q m)]
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro z _
    rw [intervalIntegral.integral_const_mul, powerExpression_integral _ a b ha hb]
  · intro z _
    exact (intervalIntegral.intervalIntegrable_zpow (Or.inr hzero)).const_mul _

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PKernelExpression -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def expressionSum : ℕ → (ℕ → KernelExpression) → KernelExpression
  | 0, _ => .rat 0
  | n+1, f => .add (expressionSum n f) (f n)

@[simp] theorem expressionSum_value (n : ℕ) (f : ℕ → KernelExpression) :
    (expressionSum n f).value = ∑ i ∈ range n, (f i).value := by
  induction n with
  | zero => simp [expressionSum, KernelExpression.value]
  | succ n ih => simp [expressionSum, KernelExpression.value, sum_range_succ, ih]

theorem expressionSum_safe (n : ℕ) (f : ℕ → KernelExpression)
    (h : ∀ i, i < n → (f i).Safe) : (expressionSum n f).Safe := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih (fun i hi => h i (by omega)), h n (by omega)⟩

def pKernelExpression (theta : List ℚ) (r : ℕ) : KernelExpression :=
  expressionSum theta.length (fun s =>
    .mul (.rat (∏ i ∈ range (s+1), theta.getD i 1))
      (expressionSum (min r s + 1) (fun a =>
        .mul (.rat (Nat.choose r a))
          (expressionSum (r-a+1) (fun z =>
            .mul (.rat ((Nat.choose (r-a) z : ℚ)*(-1)^z))
              (powerExpression ((a : ℤ)-(s : ℤ)-1+(z : ℤ))
                (theta.getD s 1) (theta.getD (s+1) 1)))))))

theorem positive_getD (theta : List ℚ) (ht : ∀ a ∈ theta, 0 < a) (i : ℕ) :
    0 < theta.getD i 1 := by
  by_cases hi : i < theta.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact ht _ (List.getElem_mem _)
  · simp [List.getD_eq_default, not_lt.mp hi]

theorem pKernelExpression_safe (theta : List ℚ) (ht : ∀ a ∈ theta, 0 < a) (r : ℕ) :
    (pKernelExpression theta r).Safe := by
  apply expressionSum_safe
  intro s _
  refine ⟨trivial, expressionSum_safe _ _ ?_⟩
  intro a _
  refine ⟨trivial, expressionSum_safe _ _ ?_⟩
  intro z _
  exact ⟨trivial, powerExpression_safe _ _ _ (positive_getD theta ht s)
    (positive_getD theta ht (s+1))⟩

@[simp] theorem rationalMap_getD (theta : List ℚ) (i : ℕ) :
    (theta.map (fun a : ℚ => (a : ℝ))).getD i 1 = (theta.getD i 1 : ℝ) := by
  have h := List.getD_map theta (1 : ℚ) (fun a : ℚ => (a : ℝ)) (n := i)
  simpa only [Rat.cast_one] using h

/-- The full analytic P kernel equals the finite rational/logarithmic
expression evaluated by the certificate. This is an equality over the reals,
not a numeric sampling test. -/
theorem pKernelExpression_value (theta : List ℚ) (ht : ∀ a ∈ theta, 0 < a) (r : ℕ) :
    (pKernelExpression theta r).value = twoPickPKernel (theta.map (fun a : ℚ => (a : ℝ))) r := by
  simp only [pKernelExpression, expressionSum_value, KernelExpression.value,
    twoPickPKernel, List.length_map]
  apply sum_congr rfl
  intro s _
  have hprod : ((∏ i ∈ range (s+1), theta.getD i 1 : ℚ) : ℝ) =
      thresholdProduct (theta.map (fun a : ℚ => (a : ℝ))) s := by
    simp only [thresholdProduct, Rat.cast_prod, rationalMap_getD]
  rw [hprod]
  congr 1
  apply sum_congr rfl
  intro a _
  congr 1
  simp only [rationalMap_getD, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one]
  exact (integral_zpow_binomial _ _ (positive_getD theta ht s)
    (positive_getD theta ht (s+1)) ((a : ℤ)-(s : ℤ)-1) (r-a)).symm

/-- Sound enclosure of every P kernel for a positive rational schedule. -/
theorem pKernelExpression_encloses (theta : List ℚ) (ht : ∀ a ∈ theta, 0 < a)
    (r m : ℕ) :
    ((pKernelExpression theta r).enclose m).Contains
      (twoPickPKernel (theta.map (fun a : ℚ => (a : ℝ))) r) := by
  rw [← pKernelExpression_value theta ht r]
  exact KernelExpression.enclose_sound _ (pKernelExpression_safe theta ht r) m

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QKernelExpansion -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

theorem continuousOn_inner_power_min (q : ℤ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ContinuousOn (fun v => ∫ u in a..min v b, u^q) [[a,1]] := by
  have ha1 : a ≤ 1 := hab.trans hb1
  apply (continuousOn_inner_power q a a 1 ha ha zero_lt_one).comp
    (continuousOn_id.inf continuousOn_const)
  intro v hv
  rw [Set.uIcc_of_le ha1] at hv ⊢
  exact ⟨le_min hv.1 hab, (min_le_left _ _).trans hv.2⟩

def qBlockExpression (q : ℤ) (e : ℕ) (a b : ℚ) : KernelExpression :=
  expressionSum (e+1) (fun z => .mul (.rat ((Nat.choose e z : ℚ)*(-1)^z))
    (qMonomialExpression q (-1+(z : ℤ)) a b))

theorem qBlockExpression_safe (q : ℤ) (e : ℕ) (a b : ℚ) (ha : 0 < a) (hb : 0 < b) :
    (qBlockExpression q e a b).Safe := by
  apply expressionSum_safe
  intro z _
  exact ⟨trivial, qMonomialExpression_safe q _ a b ha hb⟩

/-- Binomial expansion of the complete double integral Q block. -/
theorem qBlockExpression_integral (q : ℤ) (e : ℕ) (a b : ℚ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (qBlockExpression q e a b).value =
      ∫ v in (a : ℝ)..1, ((1-v)^e/v) * ∫ u in (a : ℝ)..min v (b : ℝ), u^q := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have hn (v : ℝ) (hv : v ∈ [[(a : ℝ),1]]) : v ≠ 0 :=
    ne_of_gt ((lt_min haR zero_lt_one).trans_le hv.1)
  have heq : (∫ v in (a : ℝ)..1, ((1-v)^e/v) * ∫ u in (a : ℝ)..min v (b : ℝ), u^q) =
      ∫ v in (a : ℝ)..1, ∑ z ∈ range (e+1),
        ((Nat.choose e z : ℝ)*(-1)^z) *
          (v^(-1+(z : ℤ)) * ∫ u in (a : ℝ)..min v (b : ℝ), u^q) := by
    apply intervalIntegral.integral_congr
    intro v hv
    dsimp only
    rw [show (1-v)^e/v = v^(-1 : ℤ)*(1-v)^e by simp [div_eq_mul_inv, mul_comm],
      zpow_binomial_expansion v (hn v hv) (-1) e, sum_mul]
    apply sum_congr rfl
    intro z _
    ring
  rw [heq, intervalIntegral.integral_finset_sum]
  · simp only [qBlockExpression, expressionSum_value, KernelExpression.value,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
    apply sum_congr rfl
    intro z _
    rw [intervalIntegral.integral_const_mul, qMonomialExpression_integral q _ a b ha hab hb1]
  · intro z _
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_id.zpow₀ _ (fun v hv => Or.inl (hn v hv))).mul
      (continuousOn_inner_power_min q _ _ haR habR hb1R)).const_mul _

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QKernelExpression -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def qKernelExpression (theta : List ℚ) (h j : ℕ) : KernelExpression :=
  expressionSum theta.length (fun s =>
    .mul (.rat (∏ i ∈ range (s+1), theta.getD i 1))
      (expressionSum (min h s + 1) (fun a =>
        .mul (.rat (Nat.choose h a))
          (qBlockExpression ((a : ℤ)-(s : ℤ)) (h+j-a)
            (theta.getD s 1) (theta.getD (s+1) 1)))))

def RationalScheduleIntervals (theta : List ℚ) : Prop :=
  ∀ s, s < theta.length →
    0 < theta.getD s 1 ∧ theta.getD s 1 ≤ theta.getD (s+1) 1 ∧
      theta.getD (s+1) 1 ≤ 1

theorem qKernelExpression_safe (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h j : ℕ) : (qKernelExpression theta h j).Safe := by
  apply expressionSum_safe
  intro s hs
  refine ⟨trivial, expressionSum_safe _ _ ?_⟩
  intro a _
  exact ⟨trivial, qBlockExpression_safe _ _ _ _ (ht s hs).1
    ((ht s hs).1.trans_le (ht s hs).2.1)⟩

/-- Exact evaluation of the full real Q kernel, including the inner integral
and its moving upper endpoint. -/
theorem qKernelExpression_value (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h j : ℕ) :
    (qKernelExpression theta h j).value =
      twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j := by
  simp only [qKernelExpression, expressionSum_value, KernelExpression.value,
    twoPickQKernel, List.length_map]
  apply sum_congr rfl
  intro s hs
  have hs' : s < theta.length := mem_range.mp hs
  have hprod : ((∏ i ∈ range (s+1), theta.getD i 1 : ℚ) : ℝ) =
      thresholdProduct (theta.map (fun a : ℚ => (a : ℝ))) s := by
    simp only [thresholdProduct, Rat.cast_prod, rationalMap_getD]
  rw [hprod]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [Rat.cast_natCast, rationalMap_getD]
  congr 1
  exact qBlockExpression_integral _ _ _ _ (ht s hs').1 (ht s hs').2.1 (ht s hs').2.2

theorem qKernelExpression_encloses (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h j m : ℕ) :
    ((qKernelExpression theta h j).enclose m).Contains
      (twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j) := by
  rw [← qKernelExpression_value theta ht h j]
  exact KernelExpression.enclose_sound _ (qKernelExpression_safe theta ht h j) m

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QKernelOrder -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

noncomputable def qBlock (q : ℤ) (e : ℕ) (a b : ℝ) : ℝ :=
  ∫ v in a..1, ((1-v)^e/v) * ∫ u in a..min v b, u^q

theorem qBlock_integrable (q : ℤ) (e : ℕ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable
      (fun v => ((1-v)^e/v) * ∫ u in a..min v b, u^q) volume a 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · exact ((continuousOn_const.sub continuousOn_id).pow e).div continuousOn_id
      (fun v hv => ne_of_gt ((lt_min ha zero_lt_one).trans_le hv.1))
  · exact continuousOn_inner_power_min q a b ha hab hb1

theorem qBlock_nonnegative (q : ℤ) (e : ℕ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) : 0 ≤ qBlock q e a b := by
  apply intervalIntegral.integral_nonneg (hab.trans hb1)
  intro v hv
  apply mul_nonneg
  · exact div_nonneg (pow_nonneg (by linarith [hv.2]) _) (ha.le.trans hv.1)
  · apply intervalIntegral.integral_nonneg (le_min hv.1 hab)
    intro u hu
    exact zpow_nonneg (ha.le.trans hu.1) q

/-- Increasing the second-rank exponent can only decrease a Q block. -/
theorem qBlock_antitone_exponent (q : ℤ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    Antitone (fun e => qBlock q e a b) := by
  intro e f hef
  apply intervalIntegral.integral_mono_on (hab.trans hb1)
    (qBlock_integrable q f a b ha hab hb1) (qBlock_integrable q e a b ha hab hb1)
  intro v hv
  have hv0 : 0 ≤ v := ha.le.trans hv.1
  have hinn : 0 ≤ ∫ u in a..min v b, u^q := by
    apply intervalIntegral.integral_nonneg (le_min hv.1 hab)
    intro u hu
    exact zpow_nonneg (ha.le.trans hu.1) q
  apply mul_le_mul_of_nonneg_right _ hinn
  apply div_le_div_of_nonneg_right _ hv0
  exact pow_le_pow_of_le_one (by linarith [hv.2]) (by linarith) hef

/-- Nonnegativity of every Q coefficient for a valid rational schedule. -/
theorem qKernel_nonnegative (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h j : ℕ) : 0 ≤ twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j := by
  unfold twoPickQKernel
  simp only [List.length_map, rationalMap_getD]
  apply sum_nonneg
  intro s hs
  have hs' := mem_range.mp hs
  apply mul_nonneg
  · unfold thresholdProduct
    apply prod_nonneg
    intro i hi
    have hi' : i ≤ s := by have := mem_range.mp hi; omega
    rw [rationalMap_getD]
    have hp := (ht i (by omega)).1
    exact_mod_cast hp.le
  · apply sum_nonneg
    intro a _
    apply mul_nonneg (Nat.cast_nonneg _)
    exact qBlock_nonnegative _ _ _ _ (by exact_mod_cast (ht s hs').1)
      (by exact_mod_cast (ht s hs').2.1) (by exact_mod_cast (ht s hs').2.2)

/-- The j-monotonicity assertion in ek:lem-twopick-joint, proved directly
for the actual integral kernels (all ranks, not just the finite table). -/
theorem qKernel_antitone_second (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h : ℕ) : Antitone (fun j => twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j) := by
  intro j l hjl
  unfold twoPickQKernel
  simp only [List.length_map, rationalMap_getD]
  apply sum_le_sum
  intro s hs
  have hs' := mem_range.mp hs
  have hp : 0 ≤ thresholdProduct (theta.map (fun a : ℚ => (a : ℝ))) s := by
    unfold thresholdProduct
    apply prod_nonneg
    intro i hi
    have hi' : i ≤ s := by have := mem_range.mp hi; omega
    rw [rationalMap_getD]
    have hi0 := (ht i (by omega)).1
    exact_mod_cast hi0.le
  apply mul_le_mul_of_nonneg_left _ hp
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact qBlock_antitone_exponent _ _ _ (by exact_mod_cast (ht s hs').1)
    (by exact_mod_cast (ht s hs').2.1) (by exact_mod_cast (ht s hs').2.2)
    (Nat.sub_le_sub_right (Nat.add_le_add_left hjl h) a)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.BinomialPrefix -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def binomialTerm (h a : ℕ) (u y : ℝ) : ℝ := (Nat.choose h a : ℝ)*y^(h-a)*u^a

def binomialPrefix (h s : ℕ) (u y : ℝ) : ℝ := ∑ a ∈ range (s+1), binomialTerm h a u y

theorem binomialTerm_nonnegative (h a : ℕ) (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    0 ≤ binomialTerm h a u y := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)) (pow_nonneg hu _)

theorem binomialPrefix_nonnegative (h s : ℕ) (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    0 ≤ binomialPrefix h s u y := sum_nonneg (fun a _ => binomialTerm_nonnegative h a u y hu hy)

theorem binomialTerm_pascal (h a : ℕ) (u y : ℝ) :
    binomialTerm (h+1) (a+1) u y =
      y*binomialTerm h (a+1) u y + u*binomialTerm h a u y := by
  have hp : (Nat.choose h (a+1) : ℝ)*y^(h-a) =
      y*((Nat.choose h (a+1) : ℝ)*y^(h-(a+1))) := by
    by_cases ha : a < h
    · rw [show h-a = h-(a+1)+1 by omega, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : h < a+1)]
      simp
  simp only [binomialTerm, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
  linear_combination (u^a*u)*hp

theorem binomialPrefix_pascal (h s : ℕ) (u y : ℝ) :
    binomialPrefix (h+1) (s+1) u y =
      y*binomialPrefix h (s+1) u y + u*binomialPrefix h s u y := by
  unfold binomialPrefix
  rw [sum_range_succ' (fun a => binomialTerm (h+1) a u y) (s+1),
    sum_range_succ' (fun a => binomialTerm h a u y) (s+1)]
  simp_rw [binomialTerm_pascal]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [binomialTerm, Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one, one_mul, pow_succ]
  ring

theorem binomialPrefix_succ_cutoff (h s : ℕ) (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    binomialPrefix h s u y ≤ binomialPrefix h (s+1) u y := by
  unfold binomialPrefix
  rw [sum_range_succ (fun a => binomialTerm h a u y) (s+1)]
  exact le_add_of_nonneg_right (binomialTerm_nonnegative h (s+1) u y hu hy)

theorem binomialPrefix_succ_bound (h s : ℕ) (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    binomialPrefix (h+1) s u y ≤ (y+u)*binomialPrefix h s u y := by
  cases s with
  | zero =>
    simp only [binomialPrefix, Nat.zero_add, sum_range_one, binomialTerm, Nat.choose_zero_right,
      Nat.sub_zero, pow_zero, mul_one, one_mul, pow_succ]
    nlinarith [mul_nonneg hu (pow_nonneg hy h)]
  | succ s =>
    rw [binomialPrefix_pascal]
    have hh := mul_le_mul_of_nonneg_left (binomialPrefix_succ_cutoff h s u y hu hy) hu
    nlinarith

/-- The truncated binomial factor in the Q integrand decreases with the
number of better singleton labels whenever u+(1-v)≤1. -/
theorem binomialPrefix_antitone (s : ℕ) (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) (huy : y+u ≤ 1) :
    Antitone (fun h => binomialPrefix h s u y) := by
  apply antitone_nat_of_succ_le
  intro h
  have hb := binomialPrefix_succ_bound h s u y hu hy
  have hm := mul_le_mul_of_nonneg_right huy (binomialPrefix_nonnegative h s u y hu hy)
  exact hb.trans (by simpa only [one_mul] using hm)

theorem binomialPrefix_eq_min (h s : ℕ) (u y : ℝ) :
    (∑ a ∈ range (min h s+1), binomialTerm h a u y) = binomialPrefix h s u y := by
  unfold binomialPrefix
  apply sum_subset (range_mono (by omega))
  intro a ha han
  simp only [mem_range] at ha han
  have hh : h < a := by omega
  simp [binomialTerm, Nat.choose_eq_zero_of_lt hh]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstWitnessBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

@[simp] theorem firstWitnessMass_nil (r m : ℕ) (u : ℝ) : firstWitnessMass r m [] u = 0 := by
  cases r <;> rfl

theorem binomialPrefix_zero_rank (s : ℕ) (u y : ℝ) : binomialPrefix 0 s u y = 1 := by
  rw [← binomialPrefix_eq_min]
  simp [binomialTerm]

/-- The source's first-pick binomial density lower-bounds the explicit
witness probability, for every number of lower-priority labels. -/
theorem firstWitnessMass_lower (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (hne : theta ≠ []) (hu : 0 < u) (hu1 : u ≤ 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u * binomialPrefix r (theta.length-1) u (1-u) ≤
      firstWitnessMass r m theta u := by
  induction r generalizing theta with
  | zero =>
    rw [binomialPrefix_zero_rank, mul_one]
    cases theta with
    | nil => exact False.elim (hne rfl)
    | cons a theta => exact thresholdMass_lower m (a::theta) u hu hu1 ht
  | succ r ih =>
    cases theta with
    | nil => exact False.elim (hne rfl)
    | cons a theta =>
      have ha := ht a (by simp)
      have hfull := ih (a::theta) (by simp) ht
      have hy : 0 ≤ 1-u := by linarith
      cases theta with
      | nil =>
        have hb := mul_le_mul_of_nonneg_left hfull hy
        simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
          binomialPrefix, sum_range_one, binomialTerm, Nat.choose_zero_right, Nat.cast_one,
          Nat.sub_zero, pow_zero, mul_one, one_mul, pow_succ, firstWitnessMass,
          firstWitnessMass_nil, mul_zero, zero_add, mul_assoc, mul_comm, mul_left_comm] using hb
      | cons b rest =>
        have htail := ih (b::rest) (by simp) (fun x hx => ht x (by simp [hx]))
        simp only [List.length_cons, Nat.add_sub_cancel] at hfull htail ⊢
        have hid : thresholdFraction (a::b::rest) u * binomialPrefix (r+1) (rest.length+1) u (1-u) =
            a*(thresholdFraction (b::rest) u * binomialPrefix r rest.length u (1-u)) +
            (1-u)*(thresholdFraction (a::b::rest) u * binomialPrefix r (rest.length+1) u (1-u)) := by
          rw [binomialPrefix_pascal]
          rw [show thresholdFraction (a::b::rest) u = (a/u)*thresholdFraction (b::rest) u by rfl]
          field_simp
          ring
        rw [hid]
        exact add_le_add (mul_le_mul_of_nonneg_left htail ha.1)
          (mul_le_mul_of_nonneg_left hfull hy)

/-- Probability lower bound for the explicit first-pick witness. The remaining
selection proof must show that this event forces the distinguished label to
be picked first; no such implication is hidden in this theorem. -/
theorem firstWitness_probability_lower (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (hne : theta ≠ []) (hu : 0 < u) (hu1 : u ≤ 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    theta.prod/u^theta.length * binomialPrefix r (theta.length-1) u (1-u) ≤
      ∫ x : (Fin r → ℝ) × (Fin m → ℝ), firstWitnessTest r m theta u x.1 x.2
        ∂(uniformClocks r).prod (uniformClocks m) := by
  rw [firstWitness_integral r m theta u hu.le hu1 ht, ← thresholdFraction_eq]
  exact firstWitnessMass_lower r m theta u hne hu hu1 ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.BinaryWitness -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem thresholdTest_binary (n : ℕ) (theta : List ℝ) (u : ℝ) (times : Fin n → ℝ) :
    thresholdTest n theta u times = 0 ∨ thresholdTest n theta u times = 1 := by
  induction n generalizing theta with
  | zero => simp [thresholdTest]
  | succ n ih =>
    cases theta with
    | nil => simp [thresholdTest]
    | cons a theta =>
      simp only [thresholdTest]
      split
      · split
        · exact ih theta (Fin.tail times)
        · exact Or.inl rfl
      · exact ih (a::theta) (Fin.tail times)

theorem firstWitnessTest_binary (r m : ℕ) (theta : List ℝ) (u : ℝ)
    (high : Fin r → ℝ) (low : Fin m → ℝ) :
    firstWitnessTest r m theta u high low = 0 ∨ firstWitnessTest r m theta u high low = 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [firstWitnessTest]
    | cons a theta => exact thresholdTest_binary m (a::theta) u low
  | succ r ih =>
    cases theta with
    | nil => simp [firstWitnessTest]
    | cons a theta =>
      simp only [firstWitnessTest]
      split
      · split
        · exact ih theta (Fin.tail high)
        · exact Or.inl rfl
      · exact ih (a::theta) (Fin.tail high)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SplitPriorityOrder -/
section
namespace SubmodularSecretary.GeneralEveryK

def splitCandidate (r m : ℕ) : Fin (r+m+1) := ⟨r,by omega⟩

def splitOthers {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α) : Fin (r+m) → α :=
  ranking ∘ (splitCandidate r m).succAbove

theorem splitOthers_injective {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α) :
    Function.Injective (splitOthers r m ranking) :=
  ranking.injective.comp Fin.succAbove_right_injective

theorem splitOthers_cover {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (d : α) (hd : d ≠ ranking (splitCandidate r m)) :
    ∃ i, splitOthers r m ranking i = d := by
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (show ranking.symm d ≠ splitCandidate r m from
    fun h => hd (by simpa using congrArg ranking h))
  exact ⟨i,by simp [splitOthers, hi]⟩

theorem splitOthers_strictAnti {α β : Type*} [LinearOrder β] (r m : ℕ)
    (ranking : Fin (r+m+1) ≃ α) (key : α → β) (hs : StrictAnti (key ∘ ranking)) :
    StrictAnti (key ∘ splitOthers r m ranking) :=
  hs.comp_strictMono (Fin.strictMono_succAbove _)

theorem splitOthers_high {α β : Type*} [LinearOrder β] (r m : ℕ)
    (ranking : Fin (r+m+1) ≃ α) (key : α → β) (hs : StrictAnti (key ∘ ranking))
    (d : α) :
    key (ranking (splitCandidate r m)) < key d ↔
      ∃ i : Fin r, splitOthers r m ranking (Fin.castAdd m i) = d := by
  constructor
  · intro hd
    have hj : ranking.symm d < splitCandidate r m := by
      by_contra! h
      have hh := hs.antitone h
      apply not_lt_of_ge hh
      simpa only [Function.comp_apply, ranking.apply_symm_apply] using hd
    have hjr : (ranking.symm d).val < r := hj
    let i : Fin r := ⟨(ranking.symm d).val,hjr⟩
    refine ⟨i,?_⟩
    have hlt : (Fin.castAdd m i).castSucc < splitCandidate r m := by
      change (ranking.symm d).val < r
      exact hjr
    simp only [splitOthers, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hi : (Fin.castAdd m i).castSucc = ranking.symm d := by ext; rfl
    rw [hi, ranking.apply_symm_apply]
  · rintro ⟨i,rfl⟩
    apply hs
    apply (Fin.succAbove_lt_iff_castSucc_lt _ _).mpr
    exact i.isLt

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.UniformThresholdAvoidance -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Every finite set of public thresholds is avoided almost surely, for all
labels simultaneously. -/
theorem uniform_avoids_thresholds (n : ℕ) (theta : List ℝ) :
    ∀ᵐ times ∂uniformClocks n, ∀ i : Fin n, ∀ a ∈ theta, times i ≠ a := by
  have h (i : Fin n) (j : Fin theta.length) :
      ∀ᵐ times ∂uniformClocks n, times i ≠ theta.get j :=
    (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae
      (unitLaw.ae_ne (theta.get j))
  have hall : ∀ᵐ times ∂uniformClocks n, ∀ i : Fin n, ∀ j : Fin theta.length,
      times i ≠ theta.get j :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (h i))
  filter_upwards [hall] with times ht
  intro i a ha
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  simpa only [hj] using ht i j

/-- Appending independent finite uniform vectors preserves their joint iid
law. This supplies the two priority blocks in the first-pick witness. -/
theorem uniform_append_preserving (r m : ℕ) :
    MeasurePreserving (fun x : (Fin r → ℝ) × (Fin m → ℝ) => Fin.append x.1 x.2)
      ((uniformClocks r).prod (uniformClocks m)) (uniformClocks (r+m)) := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (r+m) => unitLaw)
    (finSumFinEquiv : Fin r ⊕ Fin m ≃ Fin (r+m))).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin r ⊕ Fin m => unitLaw))
  convert h using 1
  funext x i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  all_goals first | rfl | simp [Function.comp_def, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Fin.append]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PriorityTimes -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def priorityTimes {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (u : ℝ) (rest : Fin (r+m) → ℝ) : α → ℝ :=
  (splitCandidate r m).insertNth u rest ∘ ranking.symm

@[simp] theorem priorityTimes_candidate {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (u : ℝ) (rest : Fin (r+m) → ℝ) :
    priorityTimes r m ranking u rest (ranking (splitCandidate r m)) = u := by
  simp [priorityTimes]

@[simp] theorem priorityTimes_other {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (u : ℝ) (rest : Fin (r+m) → ℝ) (i : Fin (r+m)) :
    priorityTimes r m ranking u rest (splitOthers r m ranking i) = rest i := by
  simp [priorityTimes, splitOthers]

theorem priorityTimes_measurable {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α) (u : ℝ) :
    Measurable (priorityTimes r m ranking u) := by
  apply Measurable.of_eval
  intro d
  by_cases hd : d = ranking (splitCandidate r m)
  · subst d
    simpa only [priorityTimes_candidate] using (measurable_const : Measurable (fun _ : Fin (r+m) → ℝ => u))
  · obtain ⟨i,rfl⟩ := splitOthers_cover r m ranking d hd
    simpa only [priorityTimes_other] using (measurable_pi_apply i : Measurable (fun rest : Fin (r+m) → ℝ => rest i))

theorem priorityTimes_injective {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (u : ℝ) (rest : Fin (r+m) → ℝ) (hi : Function.Injective rest)
    (hu : ∀ i, rest i ≠ u) : Function.Injective (priorityTimes r m ranking u rest) := by
  intro d b h
  by_cases hd : d = ranking (splitCandidate r m)
  · subst d
    by_cases hb : b = ranking (splitCandidate r m)
    · exact hb.symm
    · obtain ⟨i,rfl⟩ := splitOthers_cover r m ranking b hb
      simp only [priorityTimes_candidate, priorityTimes_other] at h
      exact (hu i h.symm).elim
  · obtain ⟨i,rfl⟩ := splitOthers_cover r m ranking d hd
    by_cases hb : b = ranking (splitCandidate r m)
    · subst b
      simp only [priorityTimes_candidate, priorityTimes_other] at h
      exact (hu i h).elim
    · obtain ⟨j,rfl⟩ := splitOthers_cover r m ranking b hb
      simp only [priorityTimes_other] at h
      rw [hi h]

/-- At every fixed candidate time avoiding the thresholds, the remaining iid
timestamps yield a distinct full vector avoiding every threshold almost surely. -/
theorem priorityTimes_good_ae {α : Type*} (r m : ℕ) (ranking : Fin (r+m+1) ≃ α)
    (u : ℝ) (theta : List ℝ) (hu : ∀ a ∈ theta, u ≠ a) :
    ∀ᵐ rest ∂uniformClocks (r+m),
      Function.Injective (priorityTimes r m ranking u rest) ∧
      ∀ d, ∀ a ∈ theta, priorityTimes r m ranking u rest d ≠ a := by
  filter_upwards [uniform_timestamps_distinct (r+m), uniform_avoids_thresholds (r+m) (u::theta)] with rest hi hv
  refine ⟨priorityTimes_injective r m ranking u rest hi (fun i => hv i u (by simp)),?_⟩
  intro d a ha
  by_cases hd : d = ranking (splitCandidate r m)
  · subst d
    simpa using hu a ha
  · obtain ⟨i,rfl⟩ := splitOthers_cover r m ranking d hd
    simpa using hv i a (by simp [ha])

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickConditionalProbability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Conditional first-pick probability with candidate timestamp fixed at u.
The other labels are independent uniforms in complete priority order. This is
the paper's binomial density lower bound for the actual query program. -/
theorem firstPick_conditional_probability (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24))
    (hs : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ ranking))
    (hsort : theta.Pairwise (· ≤ ·)) (hpos : ∀ a ∈ theta, 0 ≤ a)
    (u : ℝ) (hu : 0 < u) (hu1 : u ≤ 1) (havoid : ∀ a ∈ theta, u ≠ a)
    (hne : theta.filter (fun a => a ≤ u) ≠ []) :
    (theta.filter (fun a => a ≤ u)).prod / u^(theta.filter (fun a => a ≤ u)).length *
      binomialPrefix r ((theta.filter (fun a => a ≤ u)).length-1) u (1-u) ≤
      ∫ x : (Fin r → ℝ) × (Fin m → ℝ),
        timestampFirstIndicator n k theta f (ranking (splitCandidate r m))
          (priorityTimes r m ranking u (Fin.append x.1 x.2))
        ∂(uniformClocks r).prod (uniformClocks m) := by
  classical
  let active := theta.filter (fun a => a ≤ u)
  let F := fun x : (Fin r → ℝ) × (Fin m → ℝ) =>
    timestampFirstIndicator n k theta f (ranking (splitCandidate r m))
      (priorityTimes r m ranking u (Fin.append x.1 x.2))
  have hm : Measurable F := (timestampFirstIndicator_measurable n k theta f _).comp
    ((priorityTimes_measurable r m ranking u).comp (uniform_append_preserving r m).measurable)
  have hi : Integrable F ((uniformClocks r).prod (uniformClocks m)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    have h := timestampFirstIndicator_bounds n k theta f (ranking (splitCandidate r m))
      (priorityTimes r m ranking u (Fin.append x.1 x.2))
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hgood := (uniform_append_preserving r m).quasiMeasurePreserving.ae
    (priorityTimes_good_ae r m ranking u theta havoid)
  have hle : ∀ᵐ x ∂(uniformClocks r).prod (uniformClocks m),
      firstWitnessTest r m active u x.1 x.2 ≤ F x := by
    filter_upwards [hgood] with x hx
    rcases firstWitnessTest_binary r m active u x.1 x.2 with hz | ho
    · rw [hz]
      exact (timestampFirstIndicator_bounds n k theta f _ _).1
    · have hchoose := firstWitness_execution n k r m theta f
        (priorityTimes r m ranking u (Fin.append x.1 x.2)) hx.1
        (ranking (splitCandidate r m)) (splitOthers r m ranking)
        (splitOthers_injective r m ranking) (splitOthers_cover r m ranking)
        (splitOthers_strictAnti r m ranking _ hs) (splitOthers_high r m ranking _ hs)
        hsort hx.2
        (by simpa [active] using ho)
      simp only [F, timestampFirstIndicator, hchoose, ite_true, ho, le_refl]
  exact (firstWitness_probability_lower r m active u hne hu hu1
    (by intro a ha; exact ⟨hpos a (List.mem_filter.mp ha).1, by simpa using (List.mem_filter.mp ha).2⟩)).trans
      (integral_mono_ae (firstWitnessTest_integrable r m active u) hi hle)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PriorityFubini -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def priorityTimesEquiv (r m N : ℕ) (ranking : Fin (r+m+1) ≃ Fin N) :
    (ℝ × (Fin (r+m) → ℝ)) ≃ᵐ (Fin N → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+m+1) => ℝ) (splitCandidate r m)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) ranking)

theorem priorityTimesEquiv_apply (r m N : ℕ) (ranking : Fin (r+m+1) ≃ Fin N)
    (x : ℝ × (Fin (r+m) → ℝ)) :
    priorityTimesEquiv r m N ranking x = priorityTimes r m ranking x.1 x.2 := by
  funext i
  simp [priorityTimesEquiv, priorityTimes, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

theorem priorityTimes_preserving (r m N : ℕ) (ranking : Fin (r+m+1) ≃ Fin N) :
    MeasurePreserving (priorityTimesEquiv r m N ranking)
      (unitLaw.prod (uniformClocks (r+m))) (uniformClocks N) :=
  (measurePreserving_piCongrLeft (fun _ : Fin N => unitLaw) ranking).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (r+m+1) => unitLaw) (splitCandidate r m)).symm

theorem uniform_append_integral (r m : ℕ) (F : (Fin (r+m) → ℝ) → ℝ) (hm : Measurable F) :
    (∫ x : (Fin r → ℝ) × (Fin m → ℝ), F (Fin.append x.1 x.2)
      ∂(uniformClocks r).prod (uniformClocks m)) = ∫ rest, F rest ∂uniformClocks (r+m) := by
  have hp := uniform_append_preserving r m
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm

/-- Exact Fubini decomposition into the candidate's timestamp and the two
independent priority blocks, for any fixed complete priority ranking. -/
theorem priorityTimes_integral (r m N : ℕ) (ranking : Fin (r+m+1) ≃ Fin N)
    (F : (Fin N → ℝ) → ℝ) (hm : Measurable F) (hi : Integrable F (uniformClocks N)) :
    (∫ times, F times ∂uniformClocks N) =
      ∫ u, ∫ x : (Fin r → ℝ) × (Fin m → ℝ),
        F (priorityTimes r m ranking u (Fin.append x.1 x.2))
          ∂(uniformClocks r).prod (uniformClocks m) ∂unitLaw := by
  have hp := priorityTimes_preserving r m N ranking
  have hf := hp.integral_comp' F
  have hj := hp.integrable_comp_of_integrable hi
  dsimp only [Function.comp_def] at hj
  rw [integral_prod _ hj] at hf
  rw [← hf]
  apply integral_congr_ae
  filter_upwards with u
  simp only [priorityTimesEquiv_apply]
  exact (uniform_append_integral r m (fun rest => F (priorityTimes r m ranking u rest))
    (hm.comp (priorityTimes_measurable r m ranking u))).symm

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickAverage -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def firstPickAverage (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24)) (u : ℝ) : ℝ :=
  ∫ x : (Fin r → ℝ) × (Fin m → ℝ),
    timestampFirstIndicator n k theta f (ranking (splitCandidate r m))
      (priorityTimes r m ranking u (Fin.append x.1 x.2))
      ∂(uniformClocks r).prod (uniformClocks m)

theorem firstPickAverage_integrable (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24)) :
    Integrable (firstPickAverage n k r m theta f ranking) unitLaw := by
  let F := timestampFirstIndicator n k theta f (ranking (splitCandidate r m))
  have hi := (priorityTimes_preserving r m (n+24) ranking).integrable_comp_of_integrable
    (timestampFirstIndicator_integrable n k theta f (ranking (splitCandidate r m)))
  have hh := hi.integral_prod_left
  have heq : firstPickAverage n k r m theta f ranking =
      fun u => ∫ rest, F (priorityTimesEquiv r m (n+24) ranking (u,rest)) ∂uniformClocks (r+m) := by
    funext u
    unfold firstPickAverage
    simp only [priorityTimesEquiv_apply]
    exact uniform_append_integral r m _
      ((timestampFirstIndicator_measurable n k theta f _).comp (priorityTimes_measurable r m ranking u))
  rw [heq]
  exact hh

theorem firstPickAverage_bounds (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24)) (u : ℝ) :
    0 ≤ firstPickAverage n k r m theta f ranking u ∧
      firstPickAverage n k r m theta f ranking u ≤ 1 := by
  let F := fun x : (Fin r → ℝ) × (Fin m → ℝ) =>
    timestampFirstIndicator n k theta f (ranking (splitCandidate r m))
      (priorityTimes r m ranking u (Fin.append x.1 x.2))
  have hm : Measurable F := (timestampFirstIndicator_measurable n k theta f _).comp
    ((priorityTimes_measurable r m ranking u).comp (uniform_append_preserving r m).measurable)
  have hi : Integrable F ((uniformClocks r).prod (uniformClocks m)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    have h := timestampFirstIndicator_bounds n k theta f (ranking (splitCandidate r m))
      (priorityTimes r m ranking u (Fin.append x.1 x.2))
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  constructor
  · exact integral_nonneg (fun x => (timestampFirstIndicator_bounds n k theta f _ _).1)
  · have h := integral_mono hi (integrable_const (1 : ℝ))
      (fun x => (timestampFirstIndicator_bounds n k theta f _
        (priorityTimes r m ranking u (Fin.append x.1 x.2))).2)
    simpa [firstPickAverage, F] using h

theorem firstPickAverage_integral (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24)) :
    (∫ u, firstPickAverage n k r m theta f ranking u ∂unitLaw) =
      ∫ times, timestampFirstIndicator n k theta f (ranking (splitCandidate r m)) times
        ∂uniformClocks (n+24) := by
  exact (priorityTimes_integral r m (n+24) ranking _
    (timestampFirstIndicator_measurable n k theta f _) (timestampFirstIndicator_integrable n k theta f _)).symm

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QStageIntegrand -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

noncomputable def qStageIntegrand (h s j : ℕ) (u v : ℝ) : ℝ :=
  ∑ a ∈ range (min h s+1), ((Nat.choose h a : ℝ)*((1-v)^(h+j-a)/v)*u^((a : ℤ)-(s : ℤ)))

/-- The binomial factorization in the monotonicity proof of ek:lem-twopick-joint. -/
theorem qStageIntegrand_factor (h s j : ℕ) (u v : ℝ) (hu : u ≠ 0) :
    qStageIntegrand h s j u v =
      ((1-v)^j/v)*u^(-(s : ℤ))*binomialPrefix h s u (1-v) := by
  rw [← binomialPrefix_eq_min h s u (1-v)]
  unfold qStageIntegrand
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  have hah : a ≤ h := by have hh := mem_range.mp ha; omega
  simp only [binomialTerm]
  rw [show h+j-a = h-a+j by omega, pow_add,
    show (a : ℤ)-(s : ℤ) = (a : ℤ)+(-(s : ℤ)) by ring,
    zpow_add₀ hu, zpow_natCast]
  ring

/-- First-rank monotonicity holds pointwise inside the double integral. -/
theorem qStageIntegrand_antitone (s j : ℕ) (u v : ℝ)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    Antitone (fun h => qStageIntegrand h s j u v) := by
  intro h h' hhh
  change qStageIntegrand h' s j u v ≤ qStageIntegrand h s j u v
  rw [qStageIntegrand_factor h' s j u v hu.ne', qStageIntegrand_factor h s j u v hu.ne']
  apply mul_le_mul_of_nonneg_left
    (binomialPrefix_antitone s u (1-v) hu.le (by linarith) (by linarith) hhh)
  exact mul_nonneg (div_nonneg (pow_nonneg (by linarith) _) (hu.le.trans huv))
    (zpow_nonneg hu.le _)

theorem qStageIntegrand_inner_integrable (h s j : ℕ) (v A B : ℝ)
    (hA : 0 < A) (hB : 0 < B) :
    IntervalIntegrable (fun u => qStageIntegrand h s j u v) volume A B := by
  unfold qStageIntegrand
  convert (IntervalIntegrable.sum (range (min h s+1)) (f := fun a u => (Nat.choose h a : ℝ)*((1-v)^(h+j-a)/v)*u^((a : ℤ)-(s : ℤ))) (by
    intro a _
    exact (positive_zpow_integrable _ A B hA hB).const_mul _)) using 1
  ext u
  simp only [Finset.sum_apply]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QStageIntegral -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

noncomputable def qStageBlock (h s j : ℕ) (A B : ℝ) : ℝ :=
  ∫ v in A..1, ∫ u in A..min v B, qStageIntegrand h s j u v

theorem qStage_inner_eq (h s j : ℕ) (A B v : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hv : 0 < v) :
    (∫ u in A..min v B, qStageIntegrand h s j u v) =
      ∑ a ∈ range (min h s+1), (Nat.choose h a : ℝ)*
        (((1-v)^(h+j-a)/v) * ∫ u in A..min v B, u^((a : ℤ)-(s : ℤ))) := by
  unfold qStageIntegrand
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro a _
    exact (positive_zpow_integrable _ A (min v B) hA (lt_min hv hB)).const_mul _

theorem qStage_outer_integrable (h s j : ℕ) (A B : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hB1 : B ≤ 1) :
    IntervalIntegrable (fun v => ∫ u in A..min v B, qStageIntegrand h s j u v) volume A 1 := by
  have hB : 0 < B := hA.trans_le hAB
  have hi : IntervalIntegrable
      (fun v => ∑ a ∈ range (min h s+1), (Nat.choose h a : ℝ)*
        (((1-v)^(h+j-a)/v) * ∫ u in A..min v B, u^((a : ℤ)-(s : ℤ)))) volume A 1 := by
    convert (IntervalIntegrable.sum (range (min h s+1))
      (f := fun a v => (Nat.choose h a : ℝ)*(((1-v)^(h+j-a)/v) *
        ∫ u in A..min v B, u^((a : ℤ)-(s : ℤ)))) (by
      intro a _
      exact (qBlock_integrable _ _ A B hA hAB hB1).const_mul _)) using 1
    ext v
    simp only [Finset.sum_apply]
  apply hi.congr
  intro v hv
  have hv' := Set.uIoc_subset_uIcc hv
  exact (qStage_inner_eq h s j A B v hA hB ((lt_min hA zero_lt_one).trans_le hv'.1)).symm

/-- Interchanging only finite sums with the two integrals recovers the
original Q-stage formula. Every required integrability condition is proved. -/
theorem qStageBlock_eq_sum (h s j : ℕ) (A B : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hB1 : B ≤ 1) :
    qStageBlock h s j A B = ∑ a ∈ range (min h s+1),
      (Nat.choose h a : ℝ)*qBlock ((a : ℤ)-(s : ℤ)) (h+j-a) A B := by
  unfold qStageBlock
  rw [intervalIntegral.integral_congr (fun v hv =>
    qStage_inner_eq h s j A B v hA (hA.trans_le hAB) ((lt_min hA zero_lt_one).trans_le hv.1))]
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro a _
    rw [intervalIntegral.integral_const_mul]
    rfl
  · intro a _
    exact (qBlock_integrable _ _ A B hA hAB hB1).const_mul _

/-- Integration preserves the first-rank monotonicity of the Q-stage integrand. -/
theorem qStageBlock_antitone (s j : ℕ) (A B : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hB1 : B ≤ 1) :
    Antitone (fun h => qStageBlock h s j A B) := by
  intro h h' hh
  apply intervalIntegral.integral_mono_on (hAB.trans hB1)
    (qStage_outer_integrable h' s j A B hA hAB hB1)
    (qStage_outer_integrable h s j A B hA hAB hB1)
  intro v hv
  have hv0 : 0 < v := hA.trans_le hv.1
  have hm : 0 < min v B := lt_min hv0 (hA.trans_le hAB)
  apply intervalIntegral.integral_mono_on (le_min hv.1 hAB)
    (qStageIntegrand_inner_integrable h' s j v A (min v B) hA hm)
    (qStageIntegrand_inner_integrable h s j v A (min v B) hA hm)
  intro u hu
  exact qStageIntegrand_antitone s j u v (hA.trans_le hu.1)
    (hu.2.trans (min_le_left _ _)) hv.2 hh

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QFirstOrder -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

theorem qKernel_eq_stage_sum (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (h j : ℕ) : twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j =
      ∑ s ∈ range theta.length, thresholdProduct (theta.map (fun a : ℚ => (a : ℝ))) s *
        qStageBlock h s j (theta.getD s 1 : ℝ) (theta.getD (s+1) 1 : ℝ) := by
  unfold twoPickQKernel
  simp only [List.length_map, rationalMap_getD]
  apply sum_congr rfl
  intro s hs
  have hs' := mem_range.mp hs
  rw [qStageBlock_eq_sum h s j _ _ (by exact_mod_cast (ht s hs').1)
    (by exact_mod_cast (ht s hs').2.1) (by exact_mod_cast (ht s hs').2.2)]
  rfl

/-- The first-rank monotonicity assertion of ek:lem-twopick-joint, for all
ranks of the actual integral kernel at any valid rational schedule. -/
theorem qKernel_antitone_first (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (j : ℕ) : Antitone (fun h => twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j) := by
  intro h h' hh
  change twoPickQKernel _ h' j ≤ twoPickQKernel _ h j
  rw [qKernel_eq_stage_sum theta ht h' j, qKernel_eq_stage_sum theta ht h j]
  apply sum_le_sum
  intro s hs
  have hs' := mem_range.mp hs
  have hp : 0 ≤ thresholdProduct (theta.map (fun a : ℚ => (a : ℝ))) s := by
    unfold thresholdProduct
    apply prod_nonneg
    intro i hi
    have hi' : i ≤ s := by have := mem_range.mp hi; omega
    rw [rationalMap_getD]
    have hi0 := (ht i (by omega)).1
    exact_mod_cast hi0.le
  apply mul_le_mul_of_nonneg_left _ hp
  exact qStageBlock_antitone s j _ _ (by exact_mod_cast (ht s hs').1)
    (by exact_mod_cast (ht s hs').2.1) (by exact_mod_cast (ht s hs').2.2) hh

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RealSchedule -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def ScheduleIntervals (theta : List ℝ) : Prop :=
  ∀ s, s < theta.length → 0 < theta.getD s 1 ∧
    theta.getD s 1 ≤ theta.getD (s+1) 1 ∧ theta.getD (s+1) 1 ≤ 1

theorem validSchedule_intervals (theta : List ℝ) (ht : ValidSchedule theta) :
    ScheduleIntervals theta := by
  intro s hs
  have hm := List.getElem_mem hs
  have hv := ht.2.2 _ hm
  rw [List.getD_eq_getElem theta 1 hs]
  refine ⟨hv.1, ?_⟩
  by_cases hs' : s+1 < theta.length
  · rw [List.getD_eq_getElem theta 1 hs']
    exact ⟨(List.pairwise_iff_getElem.mp ht.2.1 s (s+1) hs hs' (by omega)).le,
      (ht.2.2 _ (List.getElem_mem hs')).2.le⟩
  · rw [List.getD_eq_default theta 1 (by omega)]
    exact ⟨hv.2.le, le_rfl⟩

theorem rationalSchedule_intervals (theta : List ℚ) (ht : RationalScheduleIntervals theta) :
    ScheduleIntervals (theta.map (fun a : ℚ => (a : ℝ))) := by
  intro s hs
  simp only [List.length_map] at hs
  simp only [rationalMap_getD]
  exact ⟨by exact_mod_cast (ht s hs).1,
    by exact_mod_cast (ht s hs).2.1, by exact_mod_cast (ht s hs).2.2⟩

theorem thresholdProduct_nonnegative (theta : List ℝ) (ht : ScheduleIntervals theta)
    (s : ℕ) (hs : s < theta.length) : 0 ≤ thresholdProduct theta s := by
  unfold thresholdProduct
  apply prod_nonneg
  intro i hi
  exact (ht i (by have := mem_range.mp hi; omega)).1.le

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ScheduleStage -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem schedule_get_mono (theta : List ℝ) (ht : ValidSchedule theta)
    (i j : ℕ) (hi : i < theta.length) (hj : j < theta.length) (hij : i ≤ j) :
    theta.getD i 1 ≤ theta.getD j 1 := by
  rw [List.getD_eq_getElem theta 1 hi, List.getD_eq_getElem theta 1 hj]
  rcases eq_or_lt_of_le hij with h | h
  · subst j; rfl
  · exact (List.pairwise_iff_getElem.mp ht.2.1 i j hi hj h).le

theorem schedule_stage_filter (theta : List ℝ) (ht : ValidSchedule theta)
    (s : ℕ) (hs : s < theta.length) (u : ℝ)
    (hu : theta.getD s 1 < u) (hu' : u < theta.getD (s+1) 1) :
    theta.filter (fun a => a ≤ u) = theta.take (s+1) := by
  have htake : (theta.take (s+1)).filter (fun a => a ≤ u) = theta.take (s+1) := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨i,hi,hai⟩ := List.mem_take_iff_getElem.mp ha
    have hil : i < theta.length := by omega
    have hh := schedule_get_mono theta ht i s hil hs (by omega)
    rw [List.getD_eq_getElem theta 1 hil] at hh
    simp only [decide_eq_true_eq]
    exact (hai ▸ hh).trans hu.le
  have hdrop : (theta.drop (s+1)).filter (fun a => a ≤ u) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    obtain ⟨i,hi,hai⟩ := List.mem_drop_iff_getElem.mp ha
    have hidx : s+1+i < theta.length := by omega
    have hh := schedule_get_mono theta ht (s+1) (s+1+i) (by omega) hidx (by omega)
    rw [List.getD_eq_getElem theta 1 hidx, hai] at hh
    simpa only [decide_eq_true_eq, not_le] using hu'.trans_le hh
  calc
    theta.filter (fun a => a ≤ u) =
      (theta.take (s+1) ++ theta.drop (s+1)).filter (fun a => a ≤ u) := by rw [List.take_append_drop]
    _ = theta.take (s+1) := by rw [List.filter_append, htake, hdrop, List.append_nil]

theorem schedule_stage_avoids (theta : List ℝ) (ht : ValidSchedule theta)
    (s : ℕ) (hs : s < theta.length) (u : ℝ)
    (hu : theta.getD s 1 < u) (hu' : u < theta.getD (s+1) 1) :
    ∀ a ∈ theta, u ≠ a := by
  intro a ha
  obtain ⟨i,hi,hai⟩ := List.mem_iff_getElem.mp ha
  by_cases his : i ≤ s
  · have hh := schedule_get_mono theta ht i s hi hs his
    rw [List.getD_eq_getElem theta 1 hi, hai] at hh
    exact ne_of_gt (hh.trans_lt hu)
  · have hh := schedule_get_mono theta ht (s+1) i (by omega) hi (by omega)
    rw [List.getD_eq_getElem theta 1 hi, hai] at hh
    exact ne_of_lt (hu'.trans_le hh)

theorem schedule_take_prod (theta : List ℝ) (s : ℕ) (hs : s ≤ theta.length) :
    (theta.take s).prod = ∏ i ∈ range s, theta.getD i 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.prod_take_succ theta s (by omega), prod_range_succ, ih (by omega),
      List.getD_eq_getElem theta 1 (by omega)]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PStageIntegrand -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

noncomputable def pStageIntegrand (r s : ℕ) (u : ℝ) : ℝ :=
  ∑ a ∈ range (min r s+1), (Nat.choose r a : ℝ) *
    u^((a : ℤ)-(s : ℤ)-1) * (1-u)^(r-a)

theorem pStageIntegrand_factor (r s : ℕ) (u : ℝ) (hu : u ≠ 0) :
    pStageIntegrand r s u = binomialPrefix r s u (1-u) / u^(s+1) := by
  rw [← binomialPrefix_eq_min r s u (1-u)]
  unfold pStageIntegrand
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  rw [show (a : ℤ)-(s : ℤ)-1 = (a : ℤ)-((s+1 : ℕ) : ℤ) by omega,
    zpow_sub₀ hu, zpow_natCast, zpow_natCast]
  unfold binomialTerm
  ring

theorem pStageIntegrand_integrable (r s : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    IntervalIntegrable (pStageIntegrand r s) volume A B := by
  unfold pStageIntegrand
  convert (IntervalIntegrable.sum (range (min r s+1))
    (f := fun a u => (Nat.choose r a : ℝ) * u^((a : ℤ)-(s : ℤ)-1) * (1-u)^(r-a)) (by
      intro a ha
      exact ((positive_zpow_integrable _ A B hA hB).const_mul _).mul_continuousOn
        (((continuous_const.sub continuous_id).pow (r-a)).continuousOn))) using 1
  ext u
  simp only [Finset.sum_apply]

theorem pStageIntegrand_integral (r s : ℕ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ u in A..B, pStageIntegrand r s u) =
      ∑ a ∈ range (min r s+1), (Nat.choose r a : ℝ) *
        ∫ u in A..B, u^((a : ℤ)-(s : ℤ)-1) * (1-u)^(r-a) := by
  unfold pStageIntegrand
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro a ha
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  · intro a ha
    exact ((positive_zpow_integrable _ A B hA hB).const_mul _).mul_continuousOn
      (((continuous_const.sub continuous_id).pow (r-a)).continuousOn)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickKernelBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

theorem firstPick_stage_bound (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24))
    (hr : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ ranking))
    (ht : ValidSchedule theta) (s : ℕ) (hs : s < theta.length) (u : ℝ)
    (hu : theta.getD s 1 < u) (hu' : u < theta.getD (s+1) 1) :
    thresholdProduct theta s * pStageIntegrand r s u ≤ firstPickAverage n k r m theta f ranking u := by
  have hv := validSchedule_intervals theta ht s hs
  have h0 : 0 < u := hv.1.trans hu
  have hfilter := schedule_stage_filter theta ht s hs u hu hu'
  have hlen : (theta.take (s+1)).length = s+1 := by simp; omega
  have hne : theta.filter (fun a => a ≤ u) ≠ [] := by
    rw [hfilter]
    intro h
    have hh := congrArg List.length h
    simp only [hlen, List.length_nil] at hh
    omega
  have hprod : (theta.take (s+1)).prod = thresholdProduct theta s :=
    schedule_take_prod theta (s+1) (by omega)
  have hh := firstPick_conditional_probability n k r m theta f ranking hr
    (ht.2.1.imp (fun h => h.le)) (fun a ha => (ht.2.2 a ha).1.le)
    u h0 (hu'.le.trans hv.2.2) (schedule_stage_avoids theta ht s hs u hu hu') hne
  rw [hfilter, hlen, hprod, Nat.add_sub_cancel] at hh
  rw [pStageIntegrand_factor r s u h0.ne']
  convert hh using 1 <;> first | rfl | ring

/-- The source first-pick kernel P_{r+1} bounds the actual first-selection
probability. This theorem is uniform in the number of lower-priority labels,
uses the full tie-breaking priority, and applies to every valid real schedule. -/
theorem firstPick_probability_lower (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (ranking : Fin (r+m+1) ≃ Fin (n+24))
    (hr : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ ranking))
    (ht : ValidSchedule theta) :
    twoPickPKernel theta r ≤
      ∫ times, timestampFirstIndicator n k theta f (ranking (splitCandidate r m)) times
        ∂uniformClocks (n+24) := by
  let C := firstPickAverage n k r m theta f ranking
  have hC : IntervalIntegrable C volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
      (firstPickAverage_integrable n k r m theta f ranking)
  have hsC (s : ℕ) (hs : s < theta.length) :
      IntervalIntegrable C volume (theta.getD s 1) (theta.getD (s+1) 1) := by
    have hv := validSchedule_intervals theta ht s hs
    apply hC.mono_set
    rw [Set.uIcc_of_le hv.2.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc hv.1.le hv.2.2
  have hstage (s : ℕ) (hs : s < theta.length) :
      thresholdProduct theta s *
        (∑ a ∈ range (min r s+1), (Nat.choose r a : ℝ) *
          ∫ u in theta.getD s 1..theta.getD (s+1) 1,
            u^((a : ℤ)-(s : ℤ)-1) * (1-u)^(r-a)) ≤
      ∫ u in theta.getD s 1..theta.getD (s+1) 1, C u := by
    have hv := validSchedule_intervals theta ht s hs
    rw [← pStageIntegrand_integral r s _ _ hv.1 (hv.1.trans_le hv.2.1),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hv.2.1
      ((pStageIntegrand_integrable r s _ _ hv.1 (hv.1.trans_le hv.2.1)).const_mul _) (hsC s hs)
    intro u hu
    exact firstPick_stage_bound n k r m theta f ranking hr ht s hs u hu.1 hu.2
  have hlen : 0 < theta.length := List.length_pos_iff.mpr ht.1
  have hfirst := validSchedule_intervals theta ht 0 hlen
  calc
    twoPickPKernel theta r ≤ ∑ s ∈ range theta.length,
        ∫ u in theta.getD s 1..theta.getD (s+1) 1, C u :=
      sum_le_sum (fun s hs => hstage s (mem_range.mp hs))
    _ = ∫ u in theta.getD 0 1..1, C u := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hsC]
      simp
    _ ≤ ∫ u in (0 : ℝ)..1, C u :=
      intervalIntegral.integral_mono_interval hfirst.1.le
        (hfirst.2.1.trans hfirst.2.2) le_rfl
        (Filter.Eventually.of_forall (fun u => (firstPickAverage_bounds n k r m theta f ranking u).1)) hC
    _ = ∫ u, C u ∂unitLaw := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_Icc_eq_integral_Ioc.symm
    _ = _ := firstPickAverage_integral n k r m theta f ranking

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FirstPickRankedBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- `ek:lem-twopick-joint`, first assertion, with the complete priority ranking
constructed from the objective and the algorithm's fixed label tie-breaker.
The rank argument is zero-based, so the bound is the source P_{r+1}. -/
theorem firstPick_ranked_probability_lower (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (ht : ValidSchedule theta) (r : Fin (n+24)) :
    twoPickPKernel theta r.val ≤
      ∫ times, timestampFirstIndicator n k theta f
        (priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f)) r) times
          ∂uniformClocks (n+24) := by
  let m := n+23-r.val
  have hsize : r.val+m+1 = n+24 := by dsimp [m]; omega
  let ranking : Fin (r.val+m+1) ≃ Fin (n+24) :=
    (finCongr hsize).trans (priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f)))
  have hs : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ ranking) := by
    intro i j hij
    exact priorityRanking_strictAnti (n+24) _ (twoPickSingletonPriority_injective n _) hij
  have he : ranking (splitCandidate r.val m) =
      priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f)) r := by
    apply congrArg (priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f)))
    apply Fin.ext
    rfl
  have h := firstPick_probability_lower n k r.val m theta f ranking hs ht
  rwa [he] at h

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.SubsetPriorityRanking -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Enumerate a fixed finite subset by the complete priority key. -/
noncomputable def subsetPriorityRanking {α β : Type} [DecidableEq α] [LinearOrder β]
    (s : Finset α) (key : α → β) : Fin s.card ≃ s :=
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  (priorityRanking s.card (fun i => key (e i))).trans e

theorem subsetPriorityRanking_strictAnti {α β : Type} [DecidableEq α] [LinearOrder β]
    (s : Finset α) (key : α → β) (hk : Function.Injective key) :
    StrictAnti (fun i => key (subsetPriorityRanking s key i)) := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  exact priorityRanking_strictAnti s.card (fun i => key (e i))
    (hk.comp (Subtype.val_injective.comp e.injective))

/-- A descending finite sequence crosses any fixed threshold exactly at the
cardinality of its strict upper level set. -/
theorem strictAnti_above_iff {β : Type} [LinearOrder β] {N : ℕ}
    (key : Fin N → β) (hk : StrictAnti key) (b : β) (i : Fin N) :
    b < key i ↔ i.val < (univ.filter (fun j => b < key j)).card := by
  classical
  constructor
  · intro hi
    have hs : Iic i ⊆ univ.filter (fun j => b < key j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hi.trans_le (hk.antitone (mem_Iic.mp hj))⟩
    have hc := card_le_card hs
    rw [Fin.card_Iic] at hc
    omega
  · intro hi
    by_contra hn
    have hs : univ.filter (fun j => b < key j) ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! hji
      exact hn ((mem_filter.mp hj).2.trans_le (hk.antitone hji))
    have hc := card_le_card hs
    rw [Fin.card_Iio] at hc
    omega


theorem subsetPriorityRanking_above_iff {α β : Type} [DecidableEq α] [LinearOrder β]
    (s : Finset α) (key : α → β) (hk : Function.Injective key) (b : β) (i : Fin s.card) :
    b < key (subsetPriorityRanking s key i) ↔ i.val < (s.filter (fun d => b < key d)).card := by
  classical
  let e := subsetPriorityRanking s key
  have hc : (univ.filter (fun j : Fin s.card => b < key (e j))).card =
      (s.filter (fun d => b < key d)).card := by
    apply card_bij (fun j _ => (e j).val)
    · intro j hj
      exact mem_filter.mpr ⟨(e j).property, (mem_filter.mp hj).2⟩
    · intro a ha c hc he
      exact e.injective (Subtype.ext he)
    · intro d hd
      let d' : s := ⟨d, (mem_filter.mp hd).1⟩
      refine ⟨e.symm d', ?_, ?_⟩
      · simpa only [e.apply_symm_apply, mem_filter, mem_univ, true_and] using (mem_filter.mp hd).2
      · exact congrArg Subtype.val (e.apply_symm_apply d')
  rw [← hc]
  exact strictAnti_above_iff (fun j => key (e j)) (subsetPriorityRanking_strictAnti s key hk) b i

/-- Split the sorted enumeration at a fixed priority threshold. -/
theorem exists_split_subset_priority {α β : Type} [DecidableEq α] [LinearOrder β]
    (s : Finset α) (key : α → β) (hk : Function.Injective key) (b : β) :
    ∃ r m : ℕ, ∃ labels : Fin (r+m) ≃ s,
      r = (s.filter (fun d => b < key d)).card ∧
      StrictAnti (fun i => key (labels i)) ∧
      (∀ i : Fin r, b < key (labels (Fin.castAdd m i))) ∧
      (∀ i : Fin m, key (labels (Fin.natAdd r i)) ≤ b) := by
  classical
  let r := (s.filter (fun d => b < key d)).card
  let m := s.card-r
  have hr : r ≤ s.card := card_filter_le s _
  have hsize : r+m = s.card := by dsimp [m]; omega
  let e : Fin (r+m) ≃ s := (finCongr hsize).trans (subsetPriorityRanking s key)
  refine ⟨r,m,e,rfl,?_,?_,?_⟩
  · intro i j hij
    exact subsetPriorityRanking_strictAnti s key hk hij
  · intro i
    exact (subsetPriorityRanking_above_iff s key hk b _).mpr i.isLt
  · intro i
    apply le_of_not_gt
    intro hi
    have hh := (subsetPriorityRanking_above_iff s key hk b _).mp hi
    change r+i.val < r at hh
    omega

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointLabelPartition -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem secondMarginal_self_nonpositive (n : ℕ) (f : Objective n) (z : Fin (n+24)) :
    secondMarginal n f z z ≤ 0 := by
  have h := le_max_left (secondMarginal n f z z) 0
  change _ ≤ firstGain (virtualExtension 24 f) z z at h
  simpa using h

theorem secondPriority_self_lt (n : ℕ) (f : Objective n) (z x : Fin (n+24))
    (hp : 0 < secondMarginal n f z x) : secondPriority n f z z < secondPriority n f z x := by
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact Or.inl ((secondMarginal_self_nonpositive n f z).trans_lt hp)

/-- Labels strictly above the second candidate in frozen marginal priority. -/
noncomputable def jointForbidden (n : ℕ) (f : Objective n) (z x : Fin (n+24)) : Finset (Fin (n+24)) :=
  univ.filter (fun d => secondPriority n f z x < secondPriority n f z d)

/-- All remaining labels, excluding both distinguished candidates. This is the
high/low block, sorted below by singleton priority. -/
noncomputable def jointAllowed (n : ℕ) (f : Objective n) (z x : Fin (n+24)) : Finset (Fin (n+24)) :=
  univ.filter (fun d => d ≠ z ∧ secondPriority n f z d < secondPriority n f z x)

theorem jointPartition_cover (n : ℕ) (f : Objective n) (z x d : Fin (n+24)) :
    d = z ∨ d = x ∨ d ∈ jointAllowed n f z x ∨ d ∈ jointForbidden n f z x := by
  by_cases hz : d = z
  · exact Or.inl hz
  by_cases hx : d = x
  · exact Or.inr (Or.inl hx)
  rcases lt_or_gt_of_ne (fun h => hx (secondPriority_injective n f z h)) with h | h
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,hz,h⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_univ _,h⟩)))

theorem jointPartition_disjoint (n : ℕ) (f : Objective n) (z x : Fin (n+24)) :
    Disjoint (jointAllowed n f z x) (jointForbidden n f z x) := by
  apply disjoint_left.mpr
  intro d hd hf
  exact lt_asymm (mem_filter.mp hd).2.2 (mem_filter.mp hf).2

theorem jointAllowed_excludes (n : ℕ) (f : Objective n) (z x : Fin (n+24)) :
    z ∉ jointAllowed n f z x ∧ x ∉ jointAllowed n f z x := by
  simp [jointAllowed]

theorem jointForbidden_excludes (n : ℕ) (f : Objective n) (z x : Fin (n+24))
    (hp : 0 < secondMarginal n f z x) :
    z ∉ jointForbidden n f z x ∧ x ∉ jointForbidden n f z x := by
  have hz := secondPriority_self_lt n f z x hp
  simp [jointForbidden, not_lt.mpr hz.le]

/-- The number of forbidden labels is exactly the zero-based marginal rank,
using the complete tie-breaking priority. Positive-gain candidates precede z,
so including z in this ranking does not shift any positive-gain rank. -/
theorem jointForbidden_card_rank (n : ℕ) (f : Objective n) (z : Fin (n+24))
    (i : Fin (n+24)) :
    (jointForbidden n f z (priorityRanking (n+24) (secondPriority n f z) i)).card = i.val := by
  let e := priorityRanking (n+24) (secondPriority n f z)
  have hs := priorityRanking_strictAnti (n+24) (secondPriority n f z) (secondPriority_injective n f z)
  have he : (jointForbidden n f z (e i)).card = (Iio i).card := by
    apply card_bij (fun d _ => e.symm d)
    · intro d hd
      apply mem_Iio.mpr
      have hlt := (mem_filter.mp hd).2
      by_contra! h
      have hle := hs.antitone h
      simp only [e, Equiv.apply_symm_apply] at hle
      exact not_lt_of_ge hle hlt
    · intro a ha b hb h
      exact e.symm.injective h
    · intro a ha
      refine ⟨e a, ?_, by simp⟩
      exact mem_filter.mpr ⟨mem_univ _, hs (mem_Iio.mp ha)⟩
  exact he.trans (Fin.card_Iio i)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.MaskedThreshold -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Survival test after fixing which labels lie before the first timestamp.
The residual coordinates are independent uniforms inside that interval. -/
noncomputable def maskedThresholdTest : (n : ℕ) → List ℝ → ℝ →
    (Fin n → Bool) → (Fin n → ℝ) → ℝ
  | 0, _, _, _, _ => 1
  | _+1, [], _, _, _ => 1
  | n+1, a::theta, u, mask, times =>
      if mask 0 then
        if times 0 ≤ a/u then maskedThresholdTest n theta u (Fin.tail mask) (Fin.tail times) else 0
      else maskedThresholdTest n (a::theta) u (Fin.tail mask) (Fin.tail times)

noncomputable def maskedThresholdMass : (n : ℕ) → List ℝ → ℝ → (Fin n → Bool) → ℝ
  | 0, _, _, _ => 1
  | _+1, [], _, _ => 1
  | n+1, a::theta, u, mask =>
      if mask 0 then (a/u)*maskedThresholdMass n theta u (Fin.tail mask)
      else maskedThresholdMass n (a::theta) u (Fin.tail mask)

theorem maskedThresholdTest_bounds (n : ℕ) (theta : List ℝ) (u : ℝ)
    (mask : Fin n → Bool) (times : Fin n → ℝ) :
    0 ≤ maskedThresholdTest n theta u mask times ∧ maskedThresholdTest n theta u mask times ≤ 1 := by
  induction n generalizing theta with
  | zero => norm_num [maskedThresholdTest]
  | succ n ih =>
    cases theta with
    | nil => norm_num [maskedThresholdTest]
    | cons a theta =>
      simp only [maskedThresholdTest]
      split
      · split
        · exact ih theta (Fin.tail mask) (Fin.tail times)
        · norm_num
      · exact ih (a::theta) (Fin.tail mask) (Fin.tail times)

theorem maskedThresholdTest_measurable (n : ℕ) (theta : List ℝ) (u : ℝ)
    (mask : Fin n → Bool) : Measurable (maskedThresholdTest n theta u mask) := by
  induction n generalizing theta with
  | zero => exact measurable_const
  | succ n ih =>
    have htail : Measurable (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
      Measurable.of_eval (fun i => measurable_pi_apply i.succ)
    cases theta with
    | nil => exact measurable_const
    | cons a theta =>
      by_cases hm : mask 0 = true
      · simp only [maskedThresholdTest, hm, ite_true]
        exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
          ((ih theta (Fin.tail mask)).comp htail) measurable_const
      · simp only [maskedThresholdTest, hm, Bool.false_eq_true, ite_false]
        exact (ih (a::theta) (Fin.tail mask)).comp htail

theorem maskedThresholdTest_integrable (n : ℕ) (theta : List ℝ) (u : ℝ) (mask : Fin n → Bool) :
    Integrable (maskedThresholdTest n theta u mask) (uniformClocks n) := by
  apply Integrable.of_bound (maskedThresholdTest_measurable n theta u mask).aestronglyMeasurable 1
  filter_upwards with times
  have h := maskedThresholdTest_bounds n theta u mask times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem maskedThresholdTest_integral (n : ℕ) (theta : List ℝ) (u : ℝ) (mask : Fin n → Bool)
    (hu : 0 < u) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (∫ times, maskedThresholdTest n theta u mask times ∂uniformClocks n) =
      maskedThresholdMass n theta u mask := by
  induction n generalizing theta with
  | zero => simp [maskedThresholdTest, maskedThresholdMass]
  | succ n ih =>
    cases theta with
    | nil => simp [maskedThresholdTest, maskedThresholdMass]
    | cons a theta =>
      have ha := ht a (by simp)
      have htail := ih theta (Fin.tail mask) (fun b hb => ht b (by simp [hb]))
      have hfull := ih (a::theta) (Fin.tail mask) ht
      rw [uniform_integral_cons n _ (maskedThresholdTest_integrable (n+1) (a::theta) u mask)]
      simp only [maskedThresholdTest, Fin.cons_zero, Fin.tail_cons]
      by_cases hm : mask 0 = true
      · simp only [hm, ite_true]
        have heq (t : ℝ) : (∫ rest : Fin n → ℝ,
            (if t ≤ a/u then maskedThresholdTest n theta u (Fin.tail mask) rest else 0)
              ∂uniformClocks n) =
            if t ≤ a/u then maskedThresholdMass n theta u (Fin.tail mask) else 0 := by
          split_ifs <;> simp [htail]
        simp_rw [heq]
        rw [uniform_binary_average (a/u) (div_nonneg ha.1 hu.le) ((div_le_one hu).mpr ha.2)]
        simp [maskedThresholdMass, hm]
      · simp [hm, hfull, maskedThresholdMass]

theorem maskedThresholdMass_lower (n : ℕ) (theta : List ℝ) (u : ℝ) (mask : Fin n → Bool)
    (hu : 0 < u) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u ≤ maskedThresholdMass n theta u mask := by
  induction n generalizing theta with
  | zero => exact (thresholdFraction_bounds theta u hu ht).2
  | succ n ih =>
    cases theta with
    | nil => simp [thresholdFraction, maskedThresholdMass]
    | cons a theta =>
      by_cases hm : mask 0 = true
      · change (a/u)*thresholdFraction theta u ≤ _
        simp only [maskedThresholdMass, hm, ite_true]
        exact mul_le_mul_of_nonneg_left (ih theta (Fin.tail mask) (fun b hb => ht b (by simp [hb])))
          (div_nonneg (ht a (by simp)).1 hu.le)
      · simpa only [maskedThresholdMass, hm, Bool.false_eq_true, ite_false] using ih (a::theta) (Fin.tail mask) ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.MaskedThresholdIdentity -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- After fixing the before-u labels, the survival constraint depends only on
their independent residual coordinates in [0,u]. -/
theorem thresholdTest_eq_masked (n : ℕ) (theta : List ℝ) (u : ℝ) (hu : 0 < u)
    (mask : Fin n → Bool) (times residual : Fin n → ℝ)
    (hm : ∀ i, times i ≤ u ↔ mask i = true)
    (ht : ∀ i, mask i = true → times i = u*residual i) :
    thresholdTest n theta u times = maskedThresholdTest n theta u mask residual := by
  induction n generalizing theta with
  | zero => rfl
  | succ n ih =>
    have htailm : ∀ i, Fin.tail times i ≤ u ↔ Fin.tail mask i = true := fun i => hm i.succ
    have htailt : ∀ i, Fin.tail mask i = true → Fin.tail times i = u*Fin.tail residual i := fun i => ht i.succ
    cases theta with
    | nil => rfl
    | cons a theta =>
      by_cases h0 : mask 0 = true
      · have hbefore := (hm 0).mpr h0
        have hcut : times 0 ≤ a ↔ residual 0 ≤ a/u := by
          rw [ht 0 h0, le_div_iff₀ hu, mul_comm u]
        simp only [thresholdTest, maskedThresholdTest, hbefore, h0, ite_true, hcut]
        rw [ih theta (Fin.tail mask) (Fin.tail times) (Fin.tail residual) htailm htailt]
      · have hbefore : ¬times 0 ≤ u := fun h => h0 ((hm 0).mp h)
        simp only [thresholdTest, maskedThresholdTest, hbefore, h0, Bool.false_eq_true, ite_false]
        exact ih (a::theta) (Fin.tail mask) (Fin.tail times) (Fin.tail residual) htailm htailt

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ThreeIntervalSplice -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def threeIntervalTimes {n : ℕ} (u v : ℝ)
    (beforeV beforeU residual : Fin n → ℝ) : Fin n → ℝ :=
  spliceTimes v beforeV (spliceTimes (u/v) beforeU residual)

/-- Two independent membership flags and a residual position reproduce the
original iid timestamps, without conditioning on a zero-probability event. -/
theorem threeIntervalTimes_preserving (n : ℕ) (u v : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : 0 < v) (hv1 : v ≤ 1) :
    MeasurePreserving (fun x : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      threeIntervalTimes u v x.1 x.2.1 x.2.2)
      ((uniformClocks n).prod ((uniformClocks n).prod (uniformClocks n))) (uniformClocks n) :=
  (spliceTimes_preserving n v hv.le hv1).comp
    ((MeasurePreserving.id (uniformClocks n)).prod
      (spliceTimes_preserving n (u/v) (div_nonneg hu hv.le) ((div_le_one hv).mpr huv)))

theorem uniformSplice_interior_cut (p flag t : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (ht : 0 < t ∧ t < 1) :
    0 < uniformSplice p (flag,t) ∧ uniformSplice p (flag,t) < 1 ∧
      (uniformSplice p (flag,t) ≤ p ↔ flag ≤ p) ∧
      (flag ≤ p → uniformSplice p (flag,t) = p*t) := by
  by_cases hf : flag ≤ p
  · simp only [uniformSplice, hf, ite_true, iff_true, true_implies]
    exact ⟨mul_pos hp0 ht.1, by nlinarith, by nlinarith, trivial⟩
  · simp only [uniformSplice, hf, ite_false, iff_false, not_le, false_implies, and_true]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem threeInterval_coordinate (u v b c t : ℝ) (hu : 0 < u) (huv : u < v)
    (hv1 : v < 1) (ht : 0 < t ∧ t < 1) :
    let w := uniformSplice v (b,uniformSplice (u/v) (c,t))
    (w ≤ v ↔ b ≤ v) ∧ (w ≤ u ↔ b ≤ v ∧ c ≤ u/v) ∧
      (b ≤ v ∧ c ≤ u/v → w = u*t) := by
  dsimp only
  have hv : 0 < v := hu.trans huv
  have hp : 0 < u/v := div_pos hu hv
  have hp1 : u/v < 1 := (div_lt_one hv).mpr huv
  have hi := uniformSplice_interior_cut (u/v) c t hp hp1 ht
  have ho := uniformSplice_interior_cut v b (uniformSplice (u/v) (c,t)) hv hv1 ⟨hi.1,hi.2.1⟩
  refine ⟨ho.2.2.1,?_,?_⟩
  · constructor
    · intro h
      have hb := ho.2.2.1.mp (h.trans huv.le)
      refine ⟨hb,hi.2.2.1.mp ?_⟩
      rw [ho.2.2.2 hb] at h
      exact (le_div_iff₀ hv).mpr (by simpa only [mul_comm] using h)
    · rintro ⟨hb,hc⟩
      rw [ho.2.2.2 hb]
      have h := (le_div_iff₀ hv).mp (hi.2.2.1.mpr hc)
      simpa only [mul_comm] using h
  · rintro ⟨hb,hc⟩
    rw [ho.2.2.2 hb, hi.2.2.2 hc]
    field_simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.MaskedBlocker -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Given the labels present by v, the highest marginal-priority member must
have its independent before-u flag set. -/
noncomputable def maskedBlockerTest : (n : ℕ) → (Fin n → Bool) → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 1
  | n+1, mask, p, flags =>
      if mask 0 then (if flags 0 ≤ p then 1 else 0)
      else maskedBlockerTest n (Fin.tail mask) p (Fin.tail flags)

theorem maskedBlockerTest_bounds (n : ℕ) (mask : Fin n → Bool) (p : ℝ) (flags : Fin n → ℝ) :
    0 ≤ maskedBlockerTest n mask p flags ∧ maskedBlockerTest n mask p flags ≤ 1 := by
  induction n with
  | zero => norm_num [maskedBlockerTest]
  | succ n ih =>
    simp only [maskedBlockerTest]
    split
    · split <;> norm_num
    · exact ih (Fin.tail mask) (Fin.tail flags)

theorem maskedBlockerTest_measurable (n : ℕ) (mask : Fin n → Bool) (p : ℝ) :
    Measurable (maskedBlockerTest n mask p) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hm : mask 0 = true
    · simp only [maskedBlockerTest, hm, ite_true]
      exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const
    · simp only [maskedBlockerTest, hm, Bool.false_eq_true, ite_false]
      exact (ih (Fin.tail mask)).comp (Measurable.of_eval (fun i => measurable_pi_apply i.succ))

theorem maskedBlockerTest_integrable (n : ℕ) (mask : Fin n → Bool) (p : ℝ) :
    Integrable (maskedBlockerTest n mask p) (uniformClocks n) := by
  apply Integrable.of_bound (maskedBlockerTest_measurable n mask p).aestronglyMeasurable 1
  filter_upwards with flags
  have h := maskedBlockerTest_bounds n mask p flags
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem maskedBlockerTest_probability_lower (n : ℕ) (mask : Fin n → Bool) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p ≤ ∫ flags, maskedBlockerTest n mask p flags ∂uniformClocks n := by
  induction n with
  | zero => simpa [maskedBlockerTest] using hp1
  | succ n ih =>
    rw [uniform_integral_cons n _ (maskedBlockerTest_integrable (n+1) mask p)]
    simp only [maskedBlockerTest, Fin.cons_zero, Fin.tail_cons]
    by_cases hm : mask 0 = true
    · simp only [hm, ite_true, integral_const, probReal_univ, one_smul]
      rw [uniform_binary_average p hp0 hp1]
      simp
    · simpa only [hm, Bool.false_eq_true, ite_false, integral_const, probReal_univ, one_smul] using ih (Fin.tail mask)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.BlockerWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Scan labels in decreasing marginal priority. The best label arriving by v,
if one exists, must already be present by u. -/
noncomputable def blockerTest : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, _, _ => 1
  | n+1, u, v, times =>
      if times 0 ≤ v then (if times 0 ≤ u then 1 else 0)
      else blockerTest n u v (Fin.tail times)

noncomputable def blockerMass : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | n+1, u, v => u+(1-v)*blockerMass n u v

theorem blockerTest_bounds (n : ℕ) (u v : ℝ) (times : Fin n → ℝ) :
    0 ≤ blockerTest n u v times ∧ blockerTest n u v times ≤ 1 := by
  induction n with
  | zero => norm_num [blockerTest]
  | succ n ih =>
    simp only [blockerTest]
    split
    · split <;> norm_num
    · exact ih (Fin.tail times)

theorem blockerTest_measurable (n : ℕ) (u v : ℝ) : Measurable (blockerTest n u v) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
    · exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const
    · apply ih.comp
      apply Measurable.of_eval
      intro i
      exact measurable_pi_apply i.succ

theorem blockerTest_integrable (n : ℕ) (u v : ℝ) :
    Integrable (blockerTest n u v) (uniformClocks n) := by
  apply Integrable.of_bound (blockerTest_measurable n u v).aestronglyMeasurable 1
  filter_upwards with times
  have h := blockerTest_bounds n u v times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem blockerTest_integral (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∫ times, blockerTest n u v times ∂uniformClocks n) = blockerMass n u v := by
  induction n with
  | zero => simp [blockerTest, blockerMass]
  | succ n ih =>
    rw [uniform_integral_cons n _ (blockerTest_integrable (n+1) u v)]
    simp only [blockerTest, Fin.cons_zero, Fin.tail_cons]
    have houter : (∫ t, ∫ rest : Fin n → ℝ,
        (if t ≤ v then (if t ≤ u then (1 : ℝ) else 0) else blockerTest n u v rest)
          ∂uniformClocks n ∂unitLaw) = u+(1-v)*blockerMass n u v := by
      have heq (t : ℝ) : (∫ rest : Fin n → ℝ,
          (if t ≤ v then (if t ≤ u then (1 : ℝ) else 0) else blockerTest n u v rest)
            ∂uniformClocks n) =
          if t ≤ v then (if t ≤ u then 1 else 0) else blockerMass n u v := by
        split_ifs <;> simp [ih]
      simp_rw [heq]
      simpa using uniform_two_cutoffs u v 1 (blockerMass n u v) hu huv hv
    exact houter

theorem blockerMass_lower (n : ℕ) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : 0 < v) (hv1 : v ≤ 1) : u/v ≤ blockerMass n u v := by
  induction n with
  | zero => exact (div_le_one hv).mpr huv
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hv1)
    have heq : u+(1-v)*(u/v) = u/v := by field_simp; ring
    dsimp only [blockerMass]
    linarith

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.MaskedBlockerIdentity -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem blockerTest_eq_masked (n : ℕ) (u v p : ℝ)
    (times : Fin n → ℝ) (mask : Fin n → Bool) (flags : Fin n → ℝ)
    (hv : ∀ i, times i ≤ v ↔ mask i = true)
    (hu : ∀ i, mask i = true → (times i ≤ u ↔ flags i ≤ p)) :
    blockerTest n u v times = maskedBlockerTest n mask p flags := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hm : mask 0 = true
    · have ht := (hv 0).mpr hm
      simp only [blockerTest, maskedBlockerTest, hm, ht, ite_true, hu 0 hm]
    · have ht : ¬times 0 ≤ v := fun h => hm ((hv 0).mp h)
      simp only [blockerTest, maskedBlockerTest, hm, ht, Bool.false_eq_true, ite_false]
      exact ih (Fin.tail times) (Fin.tail mask) (Fin.tail flags)
        (fun i => hv i.succ) (fun i => hu i.succ)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LowJointWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Lower-priority joint witness. Its survival test uses singleton priority;
its blocker test uses an arbitrary, independently fixed marginal ranking. -/
noncomputable def lowJointTest (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (times : Fin n → ℝ) : ℝ :=
  thresholdTest n theta u times * blockerTest n u v (times ∘ order)

theorem lowJointTest_bounds (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (times : Fin n → ℝ) :
    0 ≤ lowJointTest n theta u v order times ∧ lowJointTest n theta u v order times ≤ 1 := by
  have h := thresholdTest_bounds n theta u times
  have hb := blockerTest_bounds n u v (times ∘ order)
  exact ⟨mul_nonneg h.1 hb.1, mul_le_one₀ h.2 hb.1 hb.2⟩

theorem lowJointTest_measurable (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) : Measurable (lowJointTest n theta u v order) :=
  (thresholdTest_measurable n theta u).mul
    ((blockerTest_measurable n u v).comp (Measurable.of_eval (fun i => measurable_pi_apply (order i))))

theorem lowJointTest_integrable (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) : Integrable (lowJointTest n theta u v order) (uniformClocks n) := by
  apply Integrable.of_bound (lowJointTest_measurable n theta u v order).aestronglyMeasurable 1
  filter_upwards with times
  have h := lowJointTest_bounds n theta u v order times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

/-- Fixing the two membership flags separates the residual survival
constraints from the marginal blocker, despite their different rankings. -/
theorem lowJointTest_splice (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (B S residual : Fin n → ℝ)
    (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (ht : ∀ i, 0 < residual i ∧ residual i < 1) :
    lowJointTest n theta u v order (threeIntervalTimes u v B S residual) =
      maskedThresholdTest n theta u (fun i => decide (B i ≤ v ∧ S i ≤ u/v)) residual *
        maskedBlockerTest n (fun i => decide (B (order i) ≤ v)) (u/v) (S ∘ order) := by
  have hc (i : Fin n) := threeInterval_coordinate u v (B i) (S i) (residual i) hu huv hv1 (ht i)
  unfold lowJointTest
  congr 1
  · apply thresholdTest_eq_masked n theta u hu
    · intro i
      simpa only [decide_eq_true_eq, threeIntervalTimes, spliceTimes, Function.comp_apply] using (hc i).2.1
    · intro i hi
      exact (hc i).2.2 (by simpa using hi)
  · apply blockerTest_eq_masked n u v (u/v)
    · intro i
      simpa only [decide_eq_true_eq, threeIntervalTimes, spliceTimes, Function.comp_apply] using (hc (order i)).1
    · intro i hi
      have hb : B (order i) ≤ v := by simpa using hi
      simpa only [hb, true_and, threeIntervalTimes, spliceTimes, Function.comp_apply] using (hc (order i)).2.1

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LowJointResidual -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem uniform_timestamps_strict_interior (n : ℕ) :
    ∀ᵐ times ∂uniformClocks n, ∀ i, 0 < times i ∧ times i < 1 := by
  filter_upwards [uniform_timestamps_interior n, uniform_avoids_thresholds n [0]] with times hi hn
  intro i
  exact ⟨lt_of_le_of_ne (hi i).1 (hn i 0 (by simp)).symm, (hi i).2⟩

/-- Exact residual-coordinate integral of the joint event after both
membership patterns are fixed. -/
theorem lowJoint_residual_integral (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (B S : Fin n → ℝ)
    (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (htheta : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (∫ residual, lowJointTest n theta u v order (threeIntervalTimes u v B S residual)
      ∂uniformClocks n) =
      maskedThresholdMass n theta u (fun i => decide (B i ≤ v ∧ S i ≤ u/v)) *
        maskedBlockerTest n (fun i => decide (B (order i) ≤ v)) (u/v) (S ∘ order) := by
  calc
    _ = ∫ residual,
        maskedThresholdTest n theta u (fun i => decide (B i ≤ v ∧ S i ≤ u/v)) residual *
          maskedBlockerTest n (fun i => decide (B (order i) ≤ v)) (u/v) (S ∘ order)
        ∂uniformClocks n := by
      apply integral_congr_ae
      filter_upwards [uniform_timestamps_strict_interior n] with residual hr
      exact lowJointTest_splice n theta u v order B S residual hu huv hv1 hr
    _ = _ := by
      rw [integral_mul_const, maskedThresholdTest_integral n theta u _ hu htheta]

theorem lowJoint_residual_lower (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (B S : Fin n → ℝ)
    (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (htheta : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u *
        maskedBlockerTest n (fun i => decide (B (order i) ≤ v)) (u/v) (S ∘ order) ≤
      ∫ residual, lowJointTest n theta u v order (threeIntervalTimes u v B S residual)
        ∂uniformClocks n := by
  rw [lowJoint_residual_integral n theta u v order B S hu huv hv1 htheta]
  exact mul_le_mul_of_nonneg_right (maskedThresholdMass_lower n theta u _ hu htheta)
    (maskedBlockerTest_bounds n _ (u/v) (S ∘ order)).1

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.LowJointProbability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem lowJoint_flags_lower (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (B : Fin n → ℝ)
    (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (htheta : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u * (u/v) ≤
      ∫ x : (Fin n → ℝ) × (Fin n → ℝ),
        lowJointTest n theta u v order (threeIntervalTimes u v B x.1 x.2)
          ∂(uniformClocks n).prod (uniformClocks n) := by
  let G := fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
    lowJointTest n theta u v order (threeIntervalTimes u v B x.1 x.2)
  have hp := threeIntervalTimes_preserving n u v hu.le huv.le (hu.trans huv) hv1.le
  have hm : Measurable G := (lowJointTest_measurable n theta u v order).comp
    (hp.measurable.comp (measurable_const.prodMk measurable_id))
  have hi : Integrable G ((uniformClocks n).prod (uniformClocks n)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    have hh := lowJointTest_bounds n theta u v order (threeIntervalTimes u v B x.1 x.2)
    simpa only [G, Real.norm_eq_abs, abs_of_nonneg hh.1] using hh.2
  let mask := fun i => decide (B (order i) ≤ v)
  have hj := ((uniform_reindex_preserving order).integrable_comp_of_integrable
    (maskedBlockerTest_integrable n mask (u/v))).const_mul (thresholdFraction theta u)
  dsimp only [Function.comp_def] at hj
  have hle := integral_mono_ae hj hi.integral_prod_left
    (Filter.Eventually.of_forall (fun S => lowJoint_residual_lower n theta u v order B S hu huv hv1 htheta))
  rw [integral_const_mul] at hle
  have hreindex := uniform_integral_reindex order (maskedBlockerTest n mask (u/v))
  dsimp only [Function.comp_def] at hreindex
  rw [hreindex] at hle
  have hl := mul_le_mul_of_nonneg_left
    (maskedBlockerTest_probability_lower n mask (u/v) (div_nonneg hu.le (hu.trans huv).le)
      ((div_le_one (hu.trans huv)).mpr huv.le)) (thresholdFraction_bounds theta u hu htheta).1
  change thresholdFraction theta u * (u/v) ≤ ∫ x, G x ∂(uniformClocks n).prod (uniformClocks n)
  rw [integral_prod _ hi]
  exact hl.trans hle

/-- Joint lower-priority survival/blocker bound, valid for arbitrary distinct
singleton and marginal priority orders. This proves their dependence is handled
by conditioning on membership patterns rather than multiplying marginals. -/
theorem lowJoint_probability_lower (n : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin n)) (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (htheta : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u * (u/v) ≤
      ∫ times, lowJointTest n theta u v order times ∂uniformClocks n := by
  have hp := threeIntervalTimes_preserving n u v hu.le huv.le (hu.trans huv) hv1.le
  have hi := hp.integrable_comp_of_integrable (lowJointTest_integrable n theta u v order)
  dsimp only [Function.comp_def] at hi
  have heq := preserving_integral hp _ (lowJointTest_measurable n theta u v order).aestronglyMeasurable
  rw [integral_prod _ hi] at heq
  rw [← heq]
  have hh := integral_mono_ae (integrable_const (thresholdFraction theta u * (u/v))) hi.integral_prod_left
    (Filter.Eventually.of_forall (fun B => lowJoint_flags_lower n theta u v order B hu huv hv1 htheta))
  simpa only [integral_const, probReal_univ, one_smul] using hh

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Joint witness after removing the designated first and second labels and
the forbidden labels outranking the second. Higher singleton-priority labels
must meet successive thresholds or arrive after v. -/
noncomputable def jointWitnessTest : (r m : ℕ) → List ℝ → ℝ → ℝ → Equiv.Perm (Fin m) →
    (Fin r → ℝ) → (Fin m → ℝ) → ℝ
  | 0, _, [], _, _, _, _, _ => 0
  | 0, m, a::theta, u, v, order, _, low => lowJointTest m (a::theta) u v order low
  | _+1, _, [], _, _, _, _, _ => 0
  | r+1, m, a::theta, u, v, order, high, low =>
      if high 0 ≤ v then
        if high 0 ≤ a then jointWitnessTest r m theta u v order (Fin.tail high) low else 0
      else jointWitnessTest r m (a::theta) u v order (Fin.tail high) low

noncomputable def jointWitnessMass : (r m : ℕ) → List ℝ → ℝ → ℝ → Equiv.Perm (Fin m) → ℝ
  | 0, _, [], _, _, _ => 0
  | 0, m, a::theta, u, v, order => ∫ low, lowJointTest m (a::theta) u v order low ∂uniformClocks m
  | _+1, _, [], _, _, _ => 0
  | r+1, m, a::theta, u, v, order =>
      a*jointWitnessMass r m theta u v order + (1-v)*jointWitnessMass r m (a::theta) u v order

theorem jointWitnessTest_bounds (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m))
    (high : Fin r → ℝ) (low : Fin m → ℝ) :
    0 ≤ jointWitnessTest r m theta u v order high low ∧
      jointWitnessTest r m theta u v order high low ≤ 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => norm_num [jointWitnessTest]
    | cons a theta => exact lowJointTest_bounds m (a::theta) u v order low
  | succ r ih =>
    cases theta with
    | nil => norm_num [jointWitnessTest]
    | cons a theta =>
      simp only [jointWitnessTest]
      split
      · split
        · exact ih theta (Fin.tail high)
        · norm_num
      · exact ih (a::theta) (Fin.tail high)

theorem jointWitnessTest_measurable (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m)) :
    Measurable (fun x : (Fin r → ℝ) × (Fin m → ℝ) => jointWitnessTest r m theta u v order x.1 x.2) := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => exact measurable_const
    | cons a theta => exact (lowJointTest_measurable m (a::theta) u v order).comp measurable_snd
  | succ r ih =>
    cases theta with
    | nil => exact measurable_const
    | cons a theta =>
      have ht : Measurable (fun x : (Fin (r+1) → ℝ) × (Fin m → ℝ) => (Fin.tail x.1,x.2)) := by fun_prop
      have hx : Measurable (fun x : (Fin (r+1) → ℝ) × (Fin m → ℝ) => x.1 0) := by fun_prop
      exact Measurable.ite (measurableSet_le hx measurable_const)
        (Measurable.ite (measurableSet_le hx measurable_const)
          ((ih theta).comp ht) measurable_const) ((ih (a::theta)).comp ht)

theorem jointWitnessTest_integrable (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m)) :
    Integrable (fun x : (Fin r → ℝ) × (Fin m → ℝ) => jointWitnessTest r m theta u v order x.1 x.2)
      ((uniformClocks r).prod (uniformClocks m)) := by
  apply Integrable.of_bound (jointWitnessTest_measurable r m theta u v order).aestronglyMeasurable 1
  filter_upwards with x
  have h := jointWitnessTest_bounds r m theta u v order x.1 x.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem jointWitness_iterated_integral (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m))
    (hv1 : v ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ v) :
    (∫ high, ∫ low, jointWitnessTest r m theta u v order high low ∂uniformClocks m ∂uniformClocks r) =
      jointWitnessMass r m theta u v order := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [jointWitnessTest, jointWitnessMass]
    | cons a theta => simp [jointWitnessTest, jointWitnessMass]
  | succ r ih =>
    cases theta with
    | nil => simp [jointWitnessTest, jointWitnessMass]
    | cons a theta =>
      obtain ⟨ha,hav⟩ := ht a (by simp)
      have ht' : ∀ b ∈ theta, 0 ≤ b ∧ b ≤ v := fun b hb => ht b (by simp [hb])
      rw [uniform_integral_cons r _ (jointWitnessTest_integrable (r+1) m (a::theta) u v order).integral_prod_left]
      have hinn (t : ℝ) :
          (∫ rest, ∫ low, jointWitnessTest (r+1) m (a::theta) u v order (Fin.cons t rest) low
            ∂uniformClocks m ∂uniformClocks r) =
          if t ≤ v then (if t ≤ a then jointWitnessMass r m theta u v order else 0)
          else jointWitnessMass r m (a::theta) u v order := by
        simp only [jointWitnessTest, Fin.cons_zero, Fin.tail_cons]
        split_ifs <;> simp only [ih theta ht', ih (a::theta) ht, integral_zero]
      simp_rw [hinn]
      exact uniform_two_cutoffs a v _ _ ha hav hv1

theorem jointWitness_integral (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m))
    (hv1 : v ≤ 1) (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ v) :
    (∫ x : (Fin r → ℝ) × (Fin m → ℝ), jointWitnessTest r m theta u v order x.1 x.2
      ∂(uniformClocks r).prod (uniformClocks m)) = jointWitnessMass r m theta u v order := by
  rw [integral_prod _ (jointWitnessTest_integrable r m theta u v order)]
  exact jointWitness_iterated_integral r m theta u v order hv1 ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointWitnessControls -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- A successful joint witness supplies both the first-pick survival witness
and the marginal-priority blocker, without assuming independence. -/
theorem jointWitness_controls (r m : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin m)) (high : Fin r → ℝ) (low : Fin m → ℝ)
    (huv : u ≤ v) (ht : ∀ a ∈ theta, a ≤ u)
    (hw : jointWitnessTest r m theta u v order high low = 1) :
    firstWitnessTest r m theta u high low = 1 ∧ blockerTest m u v (low ∘ order) = 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [jointWitnessTest] at hw
    | cons a theta =>
      have ha := thresholdTest_bounds m (a::theta) u low
      have hb := blockerTest_bounds m u v (low ∘ order)
      change thresholdTest m (a::theta) u low * blockerTest m u v (low ∘ order) = 1 at hw
      constructor
      · change thresholdTest m (a::theta) u low = 1
        apply le_antisymm ha.2
        rw [← hw]
        exact mul_le_of_le_one_right ha.1 hb.2
      · apply le_antisymm hb.2
        rw [← hw]
        exact mul_le_of_le_one_left hb.1 ha.2
  | succ r ih =>
    cases theta with
    | nil => simp [jointWitnessTest] at hw
    | cons a theta =>
      by_cases h0 : high 0 ≤ v
      · have ha : high 0 ≤ a := by
          by_contra hn
          simp [jointWitnessTest, h0, hn] at hw
        have hwu : jointWitnessTest r m theta u v order (Fin.tail high) low = 1 := by
          simpa only [jointWitnessTest, h0, ha, ite_true] using hw
        have hh := ih theta (Fin.tail high) (fun b hb => ht b (by simp [hb])) hwu
        refine ⟨?_,hh.2⟩
        simp only [firstWitnessTest, ha.trans (ht a (by simp)), ha, ite_true]
        exact hh.1
      · have hnot : ¬high 0 ≤ u := fun h => h0 (h.trans huv)
        have hwu : jointWitnessTest r m (a::theta) u v order (Fin.tail high) low = 1 := by
          simpa only [jointWitnessTest, h0, ite_false] using hw
        have hh := ih (a::theta) (Fin.tail high) ht hwu
        simpa only [firstWitnessTest, hnot, ite_false] using hh

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointHighTimes -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- No higher-priority witness label lies between the two distinguished
arrivals: it either meets an early threshold or arrives after the second. -/
theorem jointWitness_high_times (r m : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin m)) (high : Fin r → ℝ) (low : Fin m → ℝ)
    (ht : ∀ a ∈ theta, a ≤ u)
    (hw : jointWitnessTest r m theta u v order high low = 1) :
    ∀ i, high i ≤ u ∨ v < high i := by
  induction r generalizing theta with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    cases theta with
    | nil => simp [jointWitnessTest] at hw
    | cons a theta =>
      by_cases h0 : high 0 ≤ v
      · have ha : high 0 ≤ a := by
          by_contra hn
          simp [jointWitnessTest, h0, hn] at hw
        have htail : jointWitnessTest r m theta u v order (Fin.tail high) low = 1 := by
          simpa only [jointWitnessTest, h0, ha, ite_true] using hw
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inl (ha.trans (ht a (by simp)))
        · exact ih theta (Fin.tail high) (fun b hb => ht b (by simp [hb])) htail j
      · have htail : jointWitnessTest r m (a::theta) u v order (Fin.tail high) low = 1 := by
          simpa only [jointWitnessTest, h0, ite_false] using hw
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Or.inr (not_le.mp h0)
        · exact ih (a::theta) (Fin.tail high) ht htail j

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PartialPriorityRank -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Priority ranks may omit labels known to arrive after the candidate. -/
theorem excluded_priority_rank_before {α β : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] (N : ℕ) (key : α → β) (times : α → ℝ)
    (e : α) (labels : Fin N → α) (hinj : Function.Injective labels)
    (hcover : ∀ d, d ≠ e → times d < times e → ∃ i, labels i = d)
    (horder : StrictAnti (key ∘ labels)) (i : Fin N)
    (ht : times (labels i) < times e) :
    (univ.filter (fun d => key (labels i) < key d ∧ times d < times (labels i))).card =
      (univ.filter (fun j => j < i ∧ times (labels j) < times (labels i))).card := by
  classical
  symm
  apply card_bij (fun j _ => labels j)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨horder hj.1,hj.2⟩
  · intro a ha b hb h
    exact hinj h
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    have hde : d ≠ e := by
      intro h
      subst d
      exact lt_asymm ht hd.2
    obtain ⟨j,rfl⟩ := hcover d hde (hd.2.trans ht)
    refine ⟨j,?_,rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_,hd.2⟩
    by_contra! h
    exact (not_lt_of_ge (horder.antitone h)) hd.1


/-- The high block need cover only higher-priority labels already present. -/
theorem candidate_priority_rank_before {α β : Type*} [Fintype α] [DecidableEq α]
    [LinearOrder β] (r : ℕ) (key : α → β) (times : α → ℝ)
    (ht : Function.Injective times) (e : α) (labels : Fin r → α)
    (hinj : Function.Injective labels)
    (hhigh : ∀ i, key e < key (labels i))
    (hcover : ∀ d, key e < key d → times d < times e → ∃ i, labels i = d) :
    (univ.filter (fun d => key e < key d ∧ times d < times e)).card =
      ((List.ofFn (times ∘ labels)).filter (fun t => t ≤ times e)).length := by
  classical
  rw [ofFn_filter_length]
  symm
  apply card_bij (fun i _ => labels i)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    have hk := hhigh i
    refine ⟨hk,lt_of_le_of_ne hi ?_⟩
    intro h
    have hh := ht h
    rw [hh] at hk
    exact lt_irrefl _ hk
  · intro a ha b hb h
    exact hinj h
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    obtain ⟨i,rfl⟩ := hcover d hd.1 hd.2
    exact ⟨i,by simpa only [mem_filter, mem_univ, true_and, Function.comp_apply] using hd.2.le,rfl⟩


end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PartialFirstConditions -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The explicit first-pick witness supplies all timestamp rank conditions, for a partial priority enumeration covering all labels before the candidate.
Future labels may be omitted; the high block covers the earlier better labels. -/
theorem firstWitness_partial_conditions (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (e : Fin (n+24))
    (labels : Fin (r+m) → Fin (n+24)) (hinj : Function.Injective labels)
    (hcover : ∀ d, d ≠ e → times d < times e → ∃ i, labels i = d)
    (horder : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ labels))
    (hhigh : ∀ i : Fin r, twoPickSingletonPriority n (virtualExtension 24 f) e <
      twoPickSingletonPriority n (virtualExtension 24 f) (labels (Fin.castAdd m i)))
    (hhighcover : ∀ d, twoPickSingletonPriority n (virtualExtension 24 f) e <
      twoPickSingletonPriority n (virtualExtension 24 f) d → times d < times e →
        ∃ i : Fin r, labels (Fin.castAdd m i) = d)
    (hsort : theta.Pairwise (· ≤ ·))
    (havoid : ∀ d, ∀ a ∈ theta, times d ≠ a)
    (hw : firstWitnessTest r m (theta.filter (fun a => a ≤ times e)) (times e)
      (fun i => times (labels (Fin.castAdd m i)))
      (fun i => times (labels (Fin.natAdd r i))) = 1) :
    (∀ d, times d < times e → ¬timestampFirstRank n f times d ≤
      (theta.filter (fun a => a ≤ times d)).length) ∧
      timestampFirstRank n f times e ≤ (theta.filter (fun a => a ≤ times e)).length := by
  classical
  let high : Fin r → ℝ := fun i => times (labels (Fin.castAdd m i))
  let low : Fin m → ℝ := fun i => times (labels (Fin.natAdd r i))
  have ha : Fin.append high low = times ∘ labels := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [high, low]
  have hsel := firstWitness_selection_conditions r m
    (theta.filter (fun a => a ≤ times e)) (times e) high low hw
    (hsort.filter _)
    (by rw [ha]; exact ht.comp hinj)
    (by intro i a ha'; rw [ha]; exact havoid (labels i) a (List.mem_filter.mp ha').1)
  constructor
  · intro d hd
    obtain ⟨i,rfl⟩ := hcover d (fun h => by subst d; exact lt_irrefl _ hd) hd
    have hh := hsel.2 i (by simpa only [ha, Function.comp_apply] using hd.le)
    rw [ha] at hh
    dsimp +instances only [Function.comp_apply] at hh
    rw [active_threshold_filter theta (times e) (times (labels i)) hd.le] at hh
    unfold timestampFirstRank
    rw [excluded_priority_rank_before (r+m) _ times e labels hinj hcover horder i hd]
    exact hh
  · unfold timestampFirstRank
    rw [candidate_priority_rank_before r _ times ht e (fun i => labels (Fin.castAdd m i))
      (hinj.comp (Fin.castAdd_injective r m)) hhigh hhighcover]
    exact hsel.1


end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PartialFirstWitnessExecution -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The explicit first-pick witness forces selection in the actual timestamp
experiment, for a partial priority enumeration covering all labels before the candidate.
Future labels may be omitted; the high block covers the earlier better labels. -/
theorem firstWitness_partial_execution (n k r m : ℕ) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (e : Fin (n+24))
    (labels : Fin (r+m) → Fin (n+24)) (hinj : Function.Injective labels)
    (hcover : ∀ d, d ≠ e → times d < times e → ∃ i, labels i = d)
    (horder : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ labels))
    (hhigh : ∀ i : Fin r, twoPickSingletonPriority n (virtualExtension 24 f) e <
      twoPickSingletonPriority n (virtualExtension 24 f) (labels (Fin.castAdd m i)))
    (hhighcover : ∀ d, twoPickSingletonPriority n (virtualExtension 24 f) e <
      twoPickSingletonPriority n (virtualExtension 24 f) d → times d < times e →
        ∃ i : Fin r, labels (Fin.castAdd m i) = d)
    (hsort : theta.Pairwise (· ≤ ·))
    (havoid : ∀ d, ∀ a ∈ theta, times d ≠ a)
    (hw : firstWitnessTest r m (theta.filter (fun a => a ≤ times e)) (times e)
      (fun i => times (labels (Fin.castAdd m i)))
      (fun i => times (labels (Fin.natAdd r i))) = 1) :
    timestampFirstPick n k theta f times = some e := by
  classical
  let high : Fin r → ℝ := fun i => times (labels (Fin.castAdd m i))
  let low : Fin m → ℝ := fun i => times (labels (Fin.natAdd r i))
  have ha : Fin.append high low = times ∘ labels := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [high, low]
  have hsel := firstWitness_selection_conditions r m
    (theta.filter (fun a => a ≤ times e)) (times e) high low hw
    (hsort.filter _)
    (by rw [ha]; exact ht.comp hinj)
    (by intro i a ha'; rw [ha]; exact havoid (labels i) a (List.mem_filter.mp ha').1)
  apply timestampFirstPick_sufficient n k theta f times ht e
  · intro d hd
    obtain ⟨i,rfl⟩ := hcover d (fun h => by subst d; exact lt_irrefl _ hd) hd
    have hh := hsel.2 i (by simpa only [ha, Function.comp_apply] using hd.le)
    rw [ha] at hh
    dsimp +instances only [Function.comp_apply] at hh
    rw [active_threshold_filter theta (times e) (times (labels i)) hd.le] at hh
    unfold timestampFirstRank
    rw [excluded_priority_rank_before (r+m) _ times e labels hinj hcover horder i hd]
    exact hh
  · unfold timestampFirstRank
    rw [candidate_priority_rank_before r _ times ht e (fun i => labels (Fin.castAdd m i))
      (hinj.comp (Fin.castAdd_injective r m)) hhigh hhighcover]
    exact hsel.1


end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickTraceSufficient -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Complete deterministic two-pick execution: reject the initial prefix,
choose z, reject the intervening segment, accept x, then stop. -/
theorem twoPick_trace_sufficient (n k : ℕ) (hk : 2 ≤ k) (theta clocks : List ℝ) (f : Objective n)
    (pre middle suf : List (Fin (n+24))) (z x : Fin (n+24))
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f clocks []) (ha : st.accepted = ∅)
    (hpre : RejectFirstTrace n theta f [] clocks pre)
    (hz : firstHistoryRank n f pre z ≤
      (theta.filter (fun a => a ≤ (clocks.drop pre.length).headD 0)).length)
    (hmid : ∀ y ∈ middle, secondAccept n f pre z y = false)
    (hx : secondAccept n f pre z x = true) :
    ((pre++z::(middle++x::suf)).foldl
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).accepted =
        insert x (firstBase (virtualExtension 24 f) z) := by
  have hmem := beforeFirst_fold_reject n k theta clocks f [] st hm pre hpre
  simp only [List.nil_append] at hmem
  have hacc := beforeFirst_fold_reject_accepted n k theta clocks f [] st hm pre hpre
  have hseen : ∀ y ∈ pre, y ∈
      (pre.foldl (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).seen := by
    intro y hy
    rw [fold_advance_seen]
    exact mem_union_right _ (List.mem_toFinset.mpr hy)
  have hfirst := beforeFirst_choose_state n k (by omega) theta _ f pre _ hmem (hacc.trans ha) hseen z hz
  have hcap : (firstBase (virtualExtension 24 f) z).card < k := by
    unfold firstBase
    split <;> simp only [card_singleton, card_empty] <;> omega
  rw [List.foldl_append, List.foldl_cons]
  have hh := afterFirst_execution_sufficient n k theta _ f pre middle suf z x _ hfirst.1
    (mem_insert_self _ _) hmid hx (by rw [hfirst.2]; exact hcap)
  exact hh.trans (congrArg (insert x) hfirst.2)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickChronological -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Timestamp rank and blocker conditions force both actual picks on a
complete chronological trace. -/
theorem twoPick_chronological_sufficient (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (pre middle suf : List (Fin (n+24))) (z x : Fin (n+24))
    (hn : (pre++z::(middle++x::suf)).Nodup)
    (hs : (pre++z::(middle++x::suf)).Pairwise (fun a b => times a < times b))
    (hc : ∀ d, d ∈ pre++z::(middle++x::suf))
    (hr : ∀ d, times d < times z → ¬timestampFirstRank n f times d ≤
      (theta.filter (fun a => a ≤ times d)).length)
    (hz : timestampFirstRank n f times z ≤ (theta.filter (fun a => a ≤ times z)).length)
    (hblock : ∀ y, times z < times y → times y < times x →
      ∃ w, times w < times z ∧ secondPriority n f z y ≤ secondPriority n f z w)
    (hdom : ∀ w, times w < times z → secondPriority n f z w < secondPriority n f z x)
    (hp : 0 < secondMarginal n f z x)
    (st : ExecutionState (twoPickPolicy n theta).compile)
    (hm : st.memory.1 = beforeFirstMemory n f ((pre++z::(middle++x::suf)).map times) [])
    (ha : st.accepted = ∅) :
    ((pre++z::(middle++x::suf)).foldl
      (advance (twoPickPolicy n theta).compile k (virtualExtension 24 f)) st).accepted =
        insert x (firstBase (virtualExtension 24 f) z) := by
  have hmem := chronological_prefix_membership times pre (middle++x::suf) z hs hc
  have hhist := (List.nodup_append.mp hn).1
  have htail := (List.pairwise_append.mp hs).2.1
  have hmiddle := (List.pairwise_cons.mp htail).2
  apply twoPick_trace_sufficient n k hk theta _ f pre middle suf z x st hm ha
  · exact rejectFirstTrace_of_timestamp n theta f times [] pre (z::(middle++x::suf)) hn hs hc
      (fun d hd => hr d ((hmem d).mp hd))
  · simpa only [firstHistoryRank_eq_timestamp n f times pre z hhist hmem,
      List.map_append, List.map_cons, List.drop_left', List.length_map, List.headD_cons] using hz
  · intro y hy
    have hzy := (List.pairwise_cons.mp htail).1 y (List.mem_append_left _ hy)
    have hyx := (List.pairwise_append.mp hmiddle).2.2 y hy x (by simp)
    obtain ⟨w,hw,hkey⟩ := hblock y hzy hyx
    exact secondAccept_blocked n f pre z y w ((hmem w).mpr hw) hkey
  · exact secondAccept_dominates n f pre z x hp (fun w hw => hdom w ((hmem w).mp hw))

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickTimestampSufficient -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Complete sufficient conditions for the actual iid timestamp experiment to
return exactly the proper first singleton together with the second candidate. -/
theorem twoPick_timestamp_output_sufficient (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (z x : Fin (n+24))
    (hzx : times z < times x)
    (hr : ∀ d, times d < times z → ¬timestampFirstRank n f times d ≤
      (theta.filter (fun a => a ≤ times d)).length)
    (hz : timestampFirstRank n f times z ≤ (theta.filter (fun a => a ≤ times z)).length)
    (hblock : ∀ y, times z < times y → times y < times x →
      ∃ w, times w < times z ∧ secondPriority n f z y ≤ secondPriority n f z w)
    (hdom : ∀ w, times w < times z → secondPriority n f z w < secondPriority n f z x)
    (hp : 0 < secondMarginal n f z x) :
    output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times) =
      insert x (firstBase (virtualExtension 24 f) z) := by
  classical
  have hc : ∀ d, d ∈ List.ofFn (arrivalEquiv times) := by
    intro d
    simp only [List.mem_ofFn]
    exact ⟨(arrivalEquiv times).symm d, (arrivalEquiv times).apply_symm_apply d⟩
  have hs : (List.ofFn (arrivalEquiv times)).Pairwise (fun a b => times a < times b) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact lt_of_le_of_ne (arrivalEquiv_monotone times hij.le)
      (fun h => (ne_of_lt hij) ((arrivalEquiv times).injective (ht h)))
  have hn : (List.ofFn (arrivalEquiv times)).Nodup :=
    List.nodup_ofFn.mpr (arrivalEquiv times).injective
  obtain ⟨pre,tail,hl⟩ := List.mem_iff_append.mp (hc z)
  have hmem := chronological_prefix_membership times pre tail z (hl ▸ hs) (fun d => hl ▸ hc d)
  have hx : x ∈ tail := by
    rcases List.mem_append.mp (show x ∈ pre++z::tail from hl ▸ hc x) with h | h
    · exact (lt_asymm hzx ((hmem x).mp h)).elim
    · rcases List.mem_cons.mp h with h | h
      · subst x
        exact (lt_irrefl _ hzx).elim
      · exact h
  obtain ⟨middle,suf,htail⟩ := List.mem_iff_append.mp hx
  subst tail
  unfold output
  rw [← List.ofFn_eq_map]
  unfold runList
  rw [hl]
  apply twoPick_chronological_sufficient n k hk theta f times pre middle suf z x
    (hl ▸ hn) (hl ▸ hs) (fun d => hl ▸ hc d) hr hz hblock hdom hp
  · change (twoPickPolicy n theta).initial times (virtualExtension 24 f ∅) = _
    simp only [twoPickPolicy, beforeFirstMemory, virtualExtension, realPart_empty,
      sorted_clocks_eq_rank, List.map_nil]
    congr 1
    rw [← hl, List.map_ofFn]
  · rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.BlockerControls -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Every intervening arrival has a strictly higher marginal-priority label
already present before the first pick. It therefore fails the frozen threshold. -/
theorem blockerTest_blocks (n : ℕ) (u v : ℝ) (times : Fin n → ℝ)
    (hw : blockerTest n u v times = 1) :
    ∀ i, u < times i → times i ≤ v → ∃ j, j < i ∧ times j ≤ u := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    by_cases h0 : times 0 ≤ v
    · have hu : times 0 ≤ u := by
        by_contra h
        simp [blockerTest, h0, h] at hw
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact fun hi _ => (not_lt_of_ge hu hi).elim
      · intro hj hjv
        exact ⟨0,Fin.succ_pos _,hu⟩
    · have ht : blockerTest n u v (Fin.tail times) = 1 := by
        simpa only [blockerTest, h0, ite_false] using hw
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi hiv
        exact (h0 hiv).elim
      · intro hj hjv
        obtain ⟨a,ha,hat⟩ := ih (Fin.tail times) ht j hj hjv
        exact ⟨a.succ,Fin.succ_lt_succ_iff.mpr ha,hat⟩

theorem blockerTest_probability_lower (n : ℕ) (u v : ℝ) (hu : 0 ≤ u)
    (huv : u ≤ v) (hv : 0 < v) (hv1 : v ≤ 1) :
    u/v ≤ ∫ times, blockerTest n u v times ∂uniformClocks n := by
  rw [blockerTest_integral n u v hu huv hv1]
  exact blockerMass_lower n u v hu huv hv hv1

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointWitnessSelection -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The complete joint witness forces the actual first pick and the exact
second-pick output. Labels outside the high/low enumeration must be the two
candidates or arrive after the second; the enumerated labels lie below the
second candidate in marginal priority. -/
theorem jointWitness_selection (n k r m : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (times : Fin (n+24) → ℝ) (ht : Function.Injective times) (z x : Fin (n+24))
    (hzx : times z < times x) (labels : Fin (r+m) → Fin (n+24))
    (hinj : Function.Injective labels) (hne : ∀ i, labels i ≠ z)
    (hcover : ∀ d, d ≠ z → d ≠ x → times d < times x → ∃ i, labels i = d)
    (horder : StrictAnti (twoPickSingletonPriority n (virtualExtension 24 f) ∘ labels))
    (hhigh : ∀ i : Fin r, twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) (labels (Fin.castAdd m i)))
    (hhighcover : ∀ d, twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d → times d < times z →
        ∃ i : Fin r, labels (Fin.castAdd m i) = d)
    (order : Equiv.Perm (Fin m))
    (hloworder : StrictAnti (fun i => secondPriority n f z (labels (Fin.natAdd r (order i)))))
    (hbelow : ∀ i, secondPriority n f z (labels i) < secondPriority n f z x)
    (hsort : theta.Pairwise (· ≤ ·)) (havoid : ∀ d, ∀ a ∈ theta, times d ≠ a)
    (hp : 0 < secondMarginal n f z x)
    (hw : jointWitnessTest r m (theta.filter (fun a => a ≤ times z)) (times z) (times x) order
      (fun i => times (labels (Fin.castAdd m i))) (fun i => times (labels (Fin.natAdd r i))) = 1) :
    timestampFirstPick n k theta f times = some z ∧
      output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times) =
        insert x (firstBase (virtualExtension 24 f) z) := by
  have hactive : ∀ a ∈ theta.filter (fun a => a ≤ times z), a ≤ times z := by
    intro a ha
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp ha).2
  have hfirst := jointWitness_controls r m _ (times z) (times x) order _ _ hzx.le hactive hw
  have htimes := jointWitness_high_times r m _ (times z) (times x) order _ _ hactive hw
  have hcoverFirst : ∀ d, d ≠ z → times d < times z → ∃ i, labels i = d := by
    intro d hdz hd
    exact hcover d hdz (fun h => by subst d; exact lt_asymm hzx hd) (hd.trans hzx)
  have hconds := firstWitness_partial_conditions n k r m theta f times ht z labels hinj hcoverFirst
    horder hhigh hhighcover hsort havoid hfirst.1
  refine ⟨firstWitness_partial_execution n k r m theta f times ht z labels hinj hcoverFirst
    horder hhigh hhighcover hsort havoid hfirst.1,?_⟩
  apply twoPick_timestamp_output_sufficient n k hk theta f times ht z x hzx hconds.1 hconds.2
  · intro y hzy hyx
    obtain ⟨i,rfl⟩ := hcover y (fun h => by subst y; exact lt_irrefl _ hzy)
      (fun h => by subst y; exact lt_irrefl _ hyx) hyx
    have hsplit : (∃ a, Fin.castAdd m a = i) ∨ (∃ b, Fin.natAdd r b = i) :=
      Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i
    rcases hsplit with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · rcases htimes a with ha | ha
      · exact (not_lt_of_ge ha hzy).elim
      · exact (lt_asymm ha hyx).elim
    · have hb := blockerTest_blocks m (times z) (times x)
        ((fun j => times (labels (Fin.natAdd r j))) ∘ order) hfirst.2 (order.symm b)
        (by simpa using hzy) (by simpa using hyx.le)
      obtain ⟨a,ha,hat⟩ := hb
      refine ⟨labels (Fin.natAdd r (order a)),?_,?_⟩
      · exact lt_of_le_of_ne hat (fun he => hne _ (ht he))
      · have hh := hloworder ha
        simpa only [order.apply_symm_apply] using hh.le
  · intro w hwz
    obtain ⟨i,rfl⟩ := hcoverFirst w (fun h => by subst w; exact lt_irrefl _ hwz) hwz
    exact hbelow i
  · exact hp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointCanonicalWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem timestampJointIndicator_eq_one_of_selection (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (times : Fin (n+24) → ℝ)
    (hf : timestampFirstPick n k theta f times = some z)
    (ho : output (twoPickPolicy n theta).compile k (virtualExtension 24 f) times (arrivalEquiv times) =
      insert x (firstBase (virtualExtension 24 f) z)) :
    timestampJointIndicator n k theta f z x times = 1 := by
  unfold timestampJointIndicator timestampFirstIndicator timestampMembershipIndicator
  rw [hf, ho]
  simp [setMembershipIndicator]

/-- A canonical partition and two priority orders, fixed before timestamps are
sampled, supply every combinatorial premise of the actual selection theorem. -/
theorem exists_joint_selection_witness (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ)
    (f : Objective n) (z x : Fin (n+24)) (hp : 0 < secondMarginal n f z x) :
    ∃ r m : ℕ, ∃ labels : Fin (r+m) ≃ jointAllowed n f z x,
      ∃ order : Equiv.Perm (Fin m),
      r = ((jointAllowed n f z x).filter (fun d =>
        twoPickSingletonPriority n (virtualExtension 24 f) z <
          twoPickSingletonPriority n (virtualExtension 24 f) d)).card ∧
      ∀ (times : Fin (n+24) → ℝ), Function.Injective times → times z < times x →
        theta.Pairwise (· ≤ ·) → (∀ d, ∀ a ∈ theta, times d ≠ a) →
        (∀ d ∈ jointForbidden n f z x, times x < times d) →
        jointWitnessTest r m (theta.filter (fun a => a ≤ times z)) (times z) (times x) order
          (fun i => times (labels (Fin.castAdd m i)))
          (fun i => times (labels (Fin.natAdd r i))) = 1 →
        timestampJointIndicator n k theta f z x times = 1 := by
  classical
  let p := twoPickSingletonPriority n (virtualExtension 24 f)
  obtain ⟨r,m,labels,hr,horder,hhigh,hlow⟩ := exists_split_subset_priority
    (jointAllowed n f z x) p (twoPickSingletonPriority_injective n _) (p z)
  let q : Fin m → SecondPriority n := fun i => secondPriority n f z (labels (Fin.natAdd r i))
  have hqi : Function.Injective q :=
    (secondPriority_injective n f z).comp
      (Subtype.val_injective.comp (labels.injective.comp (Fin.natAdd_injective _ _)))
  let order := priorityRanking m q
  refine ⟨r,m,labels,order,hr,?_⟩
  intro times ht hzx hsort havoid hlate hw
  have hcover : ∀ d, d ≠ z → d ≠ x → times d < times x →
      ∃ i, (labels i).val = d := by
    intro d hdz hdx hd
    rcases jointPartition_cover n f z x d with hz | hx | ha | hf
    · exact (hdz hz).elim
    · exact (hdx hx).elim
    · exact ⟨labels.symm ⟨d,ha⟩, congrArg Subtype.val (labels.apply_symm_apply _)⟩
    · exact (lt_asymm hd (hlate d hf)).elim
  have hhighcover : ∀ d, p z < p d → times d < times z →
      ∃ i : Fin r, (labels (Fin.castAdd m i)).val = d := by
    intro d hd hdz
    obtain ⟨i, hi⟩ := hcover d (fun h => by subst d; exact lt_irrefl _ hd)
      (fun h => by subst d; exact lt_asymm hzx hdz) (hdz.trans hzx)
    have hsplit : (∃ a, Fin.castAdd m a = i) ∨ (∃ b, Fin.natAdd r b = i) :=
      Fin.addCases (fun a => Or.inl ⟨a,rfl⟩) (fun b => Or.inr ⟨b,rfl⟩) i
    rcases hsplit with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact ⟨a, by simpa only [ha] using hi⟩
    · have hh := hlow b
      rw [hb, hi] at hh
      exact (not_lt_of_ge hh hd).elim
  have hsel := jointWitness_selection n k r m hk theta f times ht z x hzx
    (fun i => (labels i).val) (Subtype.val_injective.comp labels.injective)
    (fun i => (mem_filter.mp (labels i).property).2.1) hcover horder hhigh hhighcover order
    (priorityRanking_strictAnti m q hqi)
    (fun i => (mem_filter.mp (labels i).property).2.2) hsort havoid hp hw
  exact timestampJointIndicator_eq_one_of_selection n k theta f z x times hsel.1 hsel.2

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FinitePartitionOrder -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Place two distinguished labels first, followed by two disjoint exhaustive
blocks. No cardinality equation is assumed: bijectivity proves it. -/
theorem exists_two_block_ranking {α : Type} [DecidableEq α]
    (A B : Finset α) (z x : α) (hzx : z ≠ x)
    (hzA : z ∉ A) (hxA : x ∉ A) (hzB : z ∉ B) (hxB : x ∉ B)
    (hd : Disjoint A B) (hc : ∀ d, d = z ∨ d = x ∨ d ∈ A ∨ d ∈ B)
    (r m : ℕ) (a : Fin r ≃ A) (b : Fin m ≃ B) :
    ∃ e : Fin (r+m+2) ≃ α, e 0 = z ∧ e 1 = x ∧
      (∀ i : Fin r, e (Fin.castAdd m i).succ.succ = a i) ∧
      (∀ i : Fin m, e (Fin.natAdd r i).succ.succ = b i) := by
  let rest : Fin (r+m) → α := Fin.append (fun i => (a i).val) (fun i => (b i).val)
  have hrest : ∀ i, rest i ∈ A ∨ rest i ∈ B := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · left; simpa [rest] using (a j).property
    · right; simpa [rest] using (b j).property
  have hi : Function.Injective rest := by
    apply Fin.append_injective_iff.mpr
    refine ⟨Subtype.val_injective.comp a.injective,Subtype.val_injective.comp b.injective,?_⟩
    intro i j h
    exact disjoint_left.mp hd (a i).property (h.symm ▸ (b j).property)
  have hxrest : x ∉ Set.range rest := by
    rintro ⟨i,hi⟩
    rcases hi ▸ hrest i with h | h
    · exact hxA h
    · exact hxB h
  have hzrest : z ∉ Set.range (Fin.cons x rest) := by
    rintro ⟨i,hi⟩
    refine Fin.cases (fun h => hzx h.symm) (fun j h => ?_) i hi
    change rest j = z at h
    rcases h ▸ hrest j with hA | hB
    · exact hzA hA
    · exact hzB hB
  let f : Fin (r+m+2) → α := Fin.cons z (Fin.cons x rest)
  have hfi : Function.Injective f := Fin.cons_injective_of_injective hzrest
    (Fin.cons_injective_of_injective hxrest hi)
  have hfs : Function.Surjective f := by
    intro d
    rcases hc d with h | h | h | h
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · refine ⟨(Fin.castAdd m (a.symm ⟨d,h⟩)).succ.succ, ?_⟩
      simp [f, rest]
    · refine ⟨(Fin.natAdd r (b.symm ⟨d,h⟩)).succ.succ, ?_⟩
      simp [f, rest]
  refine ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,rfl,rfl,?_,?_⟩
  · intro i
    simp [Equiv.ofBijective, f, rest]
  · intro i
    simp [Equiv.ofBijective, f, rest]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointWitnessBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

@[simp] theorem jointWitnessMass_nil (r m : ℕ) (u v : ℝ) (order : Equiv.Perm (Fin m)) :
    jointWitnessMass r m [] u v order = 0 := by cases r <;> rfl

/-- The higher-priority recursion contributes the source binomial factor;
the lower-priority joint event contributes the additional u/v blocker factor. -/
theorem jointWitnessMass_lower (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m))
    (hne : theta ≠ []) (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    thresholdFraction theta u * binomialPrefix r (theta.length-1) u (1-v) * (u/v) ≤
      jointWitnessMass r m theta u v order := by
  induction r generalizing theta with
  | zero =>
    rw [binomialPrefix_zero_rank, mul_one]
    cases theta with
    | nil => exact False.elim (hne rfl)
    | cons a theta => exact lowJoint_probability_lower m (a::theta) u v order hu huv hv1 ht
  | succ r ih =>
    cases theta with
    | nil => exact False.elim (hne rfl)
    | cons a theta =>
      have ha := ht a (by simp)
      have hfull := ih (a::theta) (by simp) ht
      have hy : 0 ≤ 1-v := by linarith
      cases theta with
      | nil =>
        have hb := mul_le_mul_of_nonneg_left hfull hy
        simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.sub_self,
          binomialPrefix, sum_range_one, binomialTerm, Nat.choose_zero_right, Nat.cast_one,
          Nat.sub_zero, pow_zero, mul_one, one_mul, pow_succ, jointWitnessMass,
          jointWitnessMass_nil, mul_zero, zero_add, mul_assoc, mul_comm, mul_left_comm] using hb
      | cons b rest =>
        have htail := ih (b::rest) (by simp) (fun x hx => ht x (by simp [hx]))
        simp only [List.length_cons, Nat.add_sub_cancel] at hfull htail ⊢
        have hid : thresholdFraction (a::b::rest) u * binomialPrefix (r+1) (rest.length+1) u (1-v) * (u/v) =
            a*(thresholdFraction (b::rest) u * binomialPrefix r rest.length u (1-v) * (u/v)) +
            (1-v)*(thresholdFraction (a::b::rest) u * binomialPrefix r (rest.length+1) u (1-v) * (u/v)) := by
          rw [binomialPrefix_pascal]
          rw [show thresholdFraction (a::b::rest) u = (a/u)*thresholdFraction (b::rest) u by rfl]
          field_simp
          ring
        rw [hid]
        exact add_le_add (mul_le_mul_of_nonneg_left htail ha.1)
          (mul_le_mul_of_nonneg_left hfull hy)

/-- Full independent high/low-block joint witness probability. The remaining
forbidden labels contribute a separate factor (1-v)^j in the final joint event. -/
theorem jointWitness_probability_lower (r m : ℕ) (theta : List ℝ) (u v : ℝ) (order : Equiv.Perm (Fin m))
    (hne : theta ≠ []) (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    theta.prod/u^theta.length * binomialPrefix r (theta.length-1) u (1-v) * (u/v) ≤
      ∫ x : (Fin r → ℝ) × (Fin m → ℝ), jointWitnessTest r m theta u v order x.1 x.2
        ∂(uniformClocks r).prod (uniformClocks m) := by
  rw [jointWitness_integral r m theta u v order hv1.le
    (fun a ha => ⟨(ht a ha).1, (ht a ha).2.trans huv.le⟩), ← thresholdFraction_eq]
  exact jointWitnessMass_lower r m theta u v order hne hu huv hv1 ht

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ForbiddenWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

noncomputable def allLateTest (j : ℕ) (v : ℝ) (times : Fin j → ℝ) : ℝ :=
  ∏ i, if times i ≤ v then 0 else 1

theorem allLateTest_bounds (j : ℕ) (v : ℝ) (times : Fin j → ℝ) :
    0 ≤ allLateTest j v times ∧ allLateTest j v times ≤ 1 := by
  constructor
  · apply prod_nonneg
    intro i hi
    split <;> norm_num
  · apply prod_le_one₀
    · intro i hi; split <;> norm_num
    · intro i hi; split <;> norm_num

theorem allLateTest_measurable (j : ℕ) (v : ℝ) : Measurable (allLateTest j v) := by
  unfold allLateTest
  apply Finset.measurable_prod
  intro i hi
  exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
    measurable_const measurable_const

theorem allLateTest_integrable (j : ℕ) (v : ℝ) : Integrable (allLateTest j v) (uniformClocks j) := by
  apply Integrable.of_bound (allLateTest_measurable j v).aestronglyMeasurable 1
  filter_upwards with times
  have h := allLateTest_bounds j v times
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem allLateTest_eq_one (j : ℕ) (v : ℝ) (times : Fin j → ℝ) :
    allLateTest j v times = 1 ↔ ∀ i, v < times i := by
  constructor
  · intro h i
    have hn : allLateTest j v times ≠ 0 := by rw [h]; norm_num
    have hf := prod_ne_zero_iff.mp hn i (mem_univ i)
    by_contra! hi
    simp [hi] at hf
  · intro h
    simp [allLateTest, not_le.mpr (h _)]

theorem allLateTest_integral (j : ℕ) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (∫ times, allLateTest j v times ∂uniformClocks j) = (1-v)^j := by
  change (∫ times : Fin j → ℝ, ∏ i, if times i ≤ v then (0 : ℝ) else 1
    ∂Measure.pi (fun _ : Fin j => unitLaw)) = _
  have hp := integral_fin_nat_prod_eq_prod (μ := fun _ : Fin j => unitLaw)
    (fun _ (t : ℝ) => if t ≤ v then (0 : ℝ) else 1)
  rw [hp]
  have hi : (∫ t : ℝ, if t ≤ v then (0 : ℝ) else 1 ∂unitLaw) = 1-v := by
    simpa using uniform_binary_average v hv0 hv1 0 1
  simp only [hi, prod_const, card_univ, Fintype.card_fin]

/-- The forbidden labels are independent of the high/low joint witness and
supply the exact factor (1-v)^j used by the source Q density. -/
theorem jointWitness_with_forbidden_lower (r m j : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin m)) (hne : theta ≠ []) (hu : 0 < u) (huv : u < v) (hv1 : v < 1)
    (ht : ∀ a ∈ theta, 0 ≤ a ∧ a ≤ u) :
    (1-v)^j * (theta.prod/u^theta.length * binomialPrefix r (theta.length-1) u (1-v) * (u/v)) ≤
      ∫ x : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ)),
        allLateTest j v x.1 * jointWitnessTest r m theta u v order x.2.1 x.2.2
        ∂(uniformClocks j).prod ((uniformClocks r).prod (uniformClocks m)) := by
  rw [integral_prod_mul (allLateTest j v)
    (fun x : (Fin r → ℝ) × (Fin m → ℝ) => jointWitnessTest r m theta u v order x.1 x.2), allLateTest_integral j v (hu.trans huv).le hv1.le]
  exact mul_le_mul_of_nonneg_left (jointWitness_probability_lower r m theta u v order hne hu huv hv1 ht)
    (pow_nonneg (sub_nonneg.mpr hv1.le) j)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointBinaryWitness -/
section
namespace SubmodularSecretary.GeneralEveryK

theorem blockerTest_binary (n : ℕ) (u v : ℝ) (times : Fin n → ℝ) :
    blockerTest n u v times = 0 ∨ blockerTest n u v times = 1 := by
  induction n with
  | zero => simp [blockerTest]
  | succ n ih =>
    simp only [blockerTest]
    split
    · split <;> simp
    · exact ih (Fin.tail times)

theorem lowJointTest_binary (m : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin m)) (low : Fin m → ℝ) :
    lowJointTest m theta u v order low = 0 ∨ lowJointTest m theta u v order low = 1 := by
  rcases thresholdTest_binary m theta u low with h | h <;>
    rcases blockerTest_binary m u v (low ∘ order) with hb | hb <;>
    simp [lowJointTest, h, hb]

theorem jointWitnessTest_binary (r m : ℕ) (theta : List ℝ) (u v : ℝ)
    (order : Equiv.Perm (Fin m)) (high : Fin r → ℝ) (low : Fin m → ℝ) :
    jointWitnessTest r m theta u v order high low = 0 ∨
      jointWitnessTest r m theta u v order high low = 1 := by
  induction r generalizing theta with
  | zero =>
    cases theta with
    | nil => simp [jointWitnessTest]
    | cons a theta => exact lowJointTest_binary m (a::theta) u v order low
  | succ r ih =>
    cases theta with
    | nil => simp [jointWitnessTest]
    | cons a theta =>
      simp only [jointWitnessTest]
      split
      · split
        · exact ih theta (Fin.tail high)
        · exact Or.inl rfl
      · exact ih (a::theta) (Fin.tail high)

theorem allLateTest_binary (j : ℕ) (v : ℝ) (times : Fin j → ℝ) :
    allLateTest j v times = 0 ∨ allLateTest j v times = 1 := by
  by_cases h : ∀ i, v < times i
  · exact Or.inr ((allLateTest_eq_one j v times).mpr h)
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    left
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointSelectionData -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- A deterministic decomposition into two candidates and independent
forbidden/high/low coordinate blocks, with its proved execution implication. -/
structure JointSelectionData (n k : ℕ) (theta : List ℝ) (f : Objective n) (z x : Fin (n+24)) where
  j : ℕ
  r : ℕ
  m : ℕ
  forbidden_card : j = (jointForbidden n f z x).card
  high_card : r = ((jointAllowed n f z x).filter (fun d =>
    twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)).card
  ranking : Fin (j+(r+m)+2) ≃ Fin (n+24)
  first : ranking 0 = z
  second : ranking 1 = x
  order : Equiv.Perm (Fin m)
  selection : ∀ (times : Fin (n+24) → ℝ), Function.Injective times → times z < times x →
    theta.Pairwise (· ≤ ·) → (∀ d, ∀ a ∈ theta, times d ≠ a) →
    allLateTest j (times x) (fun i => times (ranking (Fin.castAdd (r+m) i).succ.succ)) = 1 →
    jointWitnessTest r m (theta.filter (fun a => a ≤ times z)) (times z) (times x) order
      (fun i => times (ranking (Fin.natAdd j (Fin.castAdd m i)).succ.succ))
      (fun i => times (ranking (Fin.natAdd j (Fin.natAdd r i)).succ.succ)) = 1 →
    timestampJointIndicator n k theta f z x times = 1

/-- The data exist for every positive frozen marginal, without any partition,
ordering, or execution hypothesis supplied by the caller. -/
theorem jointSelectionData_nonempty (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ)
    (f : Objective n) (z x : Fin (n+24)) (hp : 0 < secondMarginal n f z x) :
    Nonempty (JointSelectionData n k theta f z x) := by
  classical
  obtain ⟨r,m,labels,order,hr,hselect⟩ := exists_joint_selection_witness n k hk theta f z x hp
  let F := jointForbidden n f z x
  let D := jointAllowed n f z x
  let forbidden : Fin F.card ≃ F := F.equivFin.symm
  have hzx : z ≠ x := by
    intro h; subst x
    exact not_lt_of_ge (secondMarginal_self_nonpositive n f z) hp
  have hF := jointForbidden_excludes n f z x hp
  have hD := jointAllowed_excludes n f z x
  obtain ⟨e,he0,he1,hef,hel⟩ := exists_two_block_ranking F D z x hzx hF.1 hF.2 hD.1 hD.2
    (jointPartition_disjoint n f z x).symm
    (fun d => by
      rcases jointPartition_cover n f z x d with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))) F.card (r+m) forbidden labels
  refine ⟨⟨F.card,r,m,rfl,hr,e,he0,he1,order,?_⟩⟩
  intro times ht htx hs ha hlate hw
  apply hselect times ht htx hs ha
  · intro d hd
    let i := forbidden.symm ⟨d,hd⟩
    have hi := (allLateTest_eq_one F.card (times x) _).mp hlate i
    rw [hef i] at hi
    simpa [i] using hi
  · simpa only [hel] using hw

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointTimes -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- Fix two distinguished coordinates and sample the remaining coordinates. -/
noncomputable def jointTimes {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α)
    (u v : ℝ) (rest : Fin M → ℝ) : α → ℝ :=
  (Fin.cons u (Fin.cons v rest)) ∘ ranking.symm

@[simp] theorem jointTimes_first {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α)
    (u v : ℝ) (rest : Fin M → ℝ) : jointTimes M ranking u v rest (ranking 0) = u := by
  simp [jointTimes]

@[simp] theorem jointTimes_second {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α)
    (u v : ℝ) (rest : Fin M → ℝ) : jointTimes M ranking u v rest (ranking 1) = v := by
  simp [jointTimes, Fin.cons_succ]

@[simp] theorem jointTimes_other {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α)
    (u v : ℝ) (rest : Fin M → ℝ) (i : Fin M) :
    jointTimes M ranking u v rest (ranking i.succ.succ) = rest i := by
  simp [jointTimes]

theorem jointTimes_measurable {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α) (u v : ℝ) :
    Measurable (jointTimes M ranking u v) := by
  apply Measurable.of_eval
  intro d
  unfold jointTimes Function.comp
  have hc : ∀ i : Fin (M+2), Measurable (fun rest : Fin M → ℝ => (Fin.cons u (Fin.cons v rest) : Fin (M+2) → ℝ) i) := by
    intro i
    refine Fin.cases measurable_const (fun j => ?_) i
    exact Fin.cases measurable_const (fun a => measurable_pi_apply a) j
  exact hc (ranking.symm d)

theorem jointTimes_good_ae {α : Type*} (M : ℕ) (ranking : Fin (M+2) ≃ α)
    (u v : ℝ) (huv : u ≠ v) (theta : List ℝ)
    (hu : ∀ a ∈ theta, u ≠ a) (hv : ∀ a ∈ theta, v ≠ a) :
    ∀ᵐ rest ∂uniformClocks M, Function.Injective (jointTimes M ranking u v rest) ∧
      ∀ d, ∀ a ∈ theta, jointTimes M ranking u v rest d ≠ a := by
  filter_upwards [uniform_timestamps_distinct M, uniform_avoids_thresholds M (u::v::theta)] with rest hi ha
  have hvrest : v ∉ Set.range rest := by
    rintro ⟨i,h⟩
    exact ha i v (by simp) h
  have hurest : u ∉ Set.range (Fin.cons v rest) := by
    rintro ⟨i,h⟩
    refine Fin.cases (fun h => huv h.symm) (fun j h => ?_) i h
    exact ha j u (by simp) h
  refine ⟨(Fin.cons_injective_of_injective hurest
    (Fin.cons_injective_of_injective hvrest hi)).comp ranking.symm.injective, ?_⟩
  intro d a hmem
  have hc : ∀ i : Fin (M+2), (Fin.cons u (Fin.cons v rest) : Fin (M+2) → ℝ) i ≠ a := by
    intro i
    refine Fin.cases (hu a hmem) (fun j => ?_) i
    exact Fin.cases (hv a hmem) (fun b => ha b a (by simp [hmem])) j
  exact hc (ranking.symm d)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointBlockTimes -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

noncomputable def jointBlockTimes (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) : Fin N → ℝ :=
  jointTimes (j+(r+m)) ranking u v (Fin.append p.1 (Fin.append p.2.1 p.2.2))

theorem uniform_triple_append_preserving (j r m : ℕ) :
    MeasurePreserving (fun p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ)) =>
      Fin.append p.1 (Fin.append p.2.1 p.2.2))
      ((uniformClocks j).prod ((uniformClocks r).prod (uniformClocks m)))
      (uniformClocks (j+(r+m))) := by
  exact (uniform_append_preserving j (r+m)).comp
    ((MeasurePreserving.id (uniformClocks j)).prod (uniform_append_preserving r m))

theorem jointBlockTimes_measurable (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N) (u v : ℝ) :
    Measurable (jointBlockTimes j r m N ranking u v) :=
  (jointTimes_measurable (j+(r+m)) ranking u v).comp (uniform_triple_append_preserving j r m).measurable

theorem jointBlockTimes_good_ae (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (huv : u ≠ v) (theta : List ℝ)
    (hu : ∀ a ∈ theta, u ≠ a) (hv : ∀ a ∈ theta, v ≠ a) :
    ∀ᵐ p ∂(uniformClocks j).prod ((uniformClocks r).prod (uniformClocks m)),
      Function.Injective (jointBlockTimes j r m N ranking u v p) ∧
      ∀ d, ∀ a ∈ theta, jointBlockTimes j r m N ranking u v p d ≠ a :=
  (uniform_triple_append_preserving j r m).quasiMeasurePreserving.ae
    (jointTimes_good_ae (j+(r+m)) ranking u v huv theta hu hv)

@[simp] theorem jointBlockTimes_first (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) :
    jointBlockTimes j r m N ranking u v p (ranking 0) = u := by simp [jointBlockTimes]

@[simp] theorem jointBlockTimes_second (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) :
    jointBlockTimes j r m N ranking u v p (ranking 1) = v := by simp [jointBlockTimes]

@[simp] theorem jointBlockTimes_forbidden (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) (i : Fin j) :
    jointBlockTimes j r m N ranking u v p (ranking (Fin.castAdd (r+m) i).succ.succ) = p.1 i := by
  simp [jointBlockTimes]

@[simp] theorem jointBlockTimes_high (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) (i : Fin r) :
    jointBlockTimes j r m N ranking u v p (ranking (Fin.natAdd j (Fin.castAdd m i)).succ.succ) = p.2.1 i := by
  simp [jointBlockTimes]

@[simp] theorem jointBlockTimes_low (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (u v : ℝ) (p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) (i : Fin m) :
    jointBlockTimes j r m N ranking u v p (ranking (Fin.natAdd j (Fin.natAdd r i)).succ.succ) = p.2.2 i := by
  simp [jointBlockTimes]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointConditionalProbability -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

/-- The exact source joint density lower-bounds the actual joint-selection
indicator, averaged over all coordinates except the fixed candidate times. -/
theorem jointPick_conditional_probability (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x)
    (hsort : theta.Pairwise (· ≤ ·)) (hpos : ∀ a ∈ theta, 0 ≤ a)
    (u v : ℝ) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (hau : ∀ a ∈ theta, u ≠ a) (hav : ∀ a ∈ theta, v ≠ a)
    (hne : theta.filter (fun a => a ≤ u) ≠ []) :
    (1-v)^data.j * ((theta.filter (fun a => a ≤ u)).prod /
      u^(theta.filter (fun a => a ≤ u)).length *
      binomialPrefix data.r ((theta.filter (fun a => a ≤ u)).length-1) u (1-v) * (u/v)) ≤
    ∫ p : (Fin data.j → ℝ) × ((Fin data.r → ℝ) × (Fin data.m → ℝ)),
      timestampJointIndicator n k theta f z x
        (jointBlockTimes data.j data.r data.m (n+24) data.ranking u v p)
      ∂(uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m)) := by
  let active := theta.filter (fun a => a ≤ u)
  let T := jointBlockTimes data.j data.r data.m (n+24) data.ranking u v
  let F := fun p => timestampJointIndicator n k theta f z x (T p)
  have hm : Measurable F := (timestampJointIndicator_measurable n k theta f z x).comp
    (jointBlockTimes_measurable data.j data.r data.m (n+24) data.ranking u v)
  have hi : Integrable F ((uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m))) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with p
    have h := timestampJointIndicator_bounds n k theta f z x (T p)
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hwi : Integrable (fun p : (Fin data.j → ℝ) × ((Fin data.r → ℝ) × (Fin data.m → ℝ)) =>
      allLateTest data.j v p.1 * jointWitnessTest data.r data.m active u v data.order p.2.1 p.2.2)
      ((uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m))) :=
    (allLateTest_integrable data.j v).mul_prod
      (jointWitnessTest_integrable data.r data.m active u v data.order)
  have hle : ∀ᵐ p ∂(uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m)),
      allLateTest data.j v p.1 * jointWitnessTest data.r data.m active u v data.order p.2.1 p.2.2 ≤ F p := by
    filter_upwards [jointBlockTimes_good_ae data.j data.r data.m (n+24) data.ranking u v
      (ne_of_lt huv) theta hau hav] with p hp
    rcases allLateTest_binary data.j v p.1 with hf | hf
    · rw [hf, zero_mul]; exact (timestampJointIndicator_bounds n k theta f z x (T p)).1
    rcases jointWitnessTest_binary data.r data.m active u v data.order p.2.1 p.2.2 with hw | hw
    · rw [hw, mul_zero]; exact (timestampJointIndicator_bounds n k theta f z x (T p)).1
    have hz : T p z = u := by rw [← data.first]; exact jointBlockTimes_first _ _ _ _ _ _ _ _
    have hx : T p x = v := by rw [← data.second]; exact jointBlockTimes_second _ _ _ _ _ _ _ _
    have hs := data.selection (T p) hp.1 (by rw [hz,hx]; exact huv) hsort hp.2
      (by simpa only [T, hx, jointBlockTimes_forbidden] using hf)
      (by simpa only [T, hz, hx, jointBlockTimes_high, jointBlockTimes_low, active] using hw)
    rw [hf, hw, mul_one]
    exact hs.ge
  apply (jointWitness_with_forbidden_lower data.r data.m data.j active u v data.order hne hu huv hv ?_).trans
    (integral_mono_ae hwi hi hle)
  intro a ha
  exact ⟨hpos a (List.mem_filter.mp ha).1, by simpa using (List.mem_filter.mp ha).2⟩

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointTimesFubini -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem finCons_measurable (M : ℕ) (u : ℝ) :
    Measurable (fun t : Fin M → ℝ => (Fin.cons u t : Fin (M+1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  exact Fin.cases measurable_const (fun j => measurable_pi_apply j) i

/-- Exact integration over two distinguished timestamps, for every bounded
measurable score and every fixed bijection of the remaining labels. -/
theorem jointTimes_integral (M N : ℕ) (ranking : Fin (M+2) ≃ Fin N)
    (F : (Fin N → ℝ) → ℝ) (hm : Measurable F) (C : ℝ) (hb : ∀ t, ‖F t‖ ≤ C) :
    (∫ t, F t ∂uniformClocks N) =
      ∫ u, ∫ v, ∫ rest, F (jointTimes M ranking u v rest)
        ∂uniformClocks M ∂unitLaw ∂unitLaw := by
  let G : (Fin (M+2) → ℝ) → ℝ := fun t => F (t ∘ ranking.symm)
  have hp := measurePreserving_piCongrLeft (fun _ : Fin N => unitLaw) ranking
  have hgm : Measurable G := by
    apply hm.comp
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (ranking.symm i)
  have hgi : Integrable G (uniformClocks (M+2)) :=
    Integrable.of_bound hgm.aestronglyMeasurable C (Filter.Eventually.of_forall (fun t => hb _))
  have hchange : (∫ t, G t ∂uniformClocks (M+2)) = ∫ t, F t ∂uniformClocks N := by
    simpa [G, uniformClocks, unitLaw, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft,
      Equiv.piCongrLeft', Function.comp_def] using hp.integral_comp' F
  rw [← hchange, uniform_integral_cons (M+1) G hgi]
  apply integral_congr_ae
  filter_upwards with u
  have hu : Integrable (fun t : Fin (M+1) → ℝ => G (Fin.cons u t)) (uniformClocks (M+1)) :=
    Integrable.of_bound (hgm.comp (finCons_measurable (M+1) u)).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun t => hb _))
  exact uniform_integral_cons M (fun t => G (Fin.cons u t)) hu

/-- The inner joint score can equivalently be averaged over the three
independent forbidden/high/low blocks. -/
theorem jointBlockTimes_integral (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N)
    (F : (Fin N → ℝ) → ℝ) (hm : Measurable F) (C : ℝ) (hb : ∀ t, ‖F t‖ ≤ C) :
    (∫ t, F t ∂uniformClocks N) =
      ∫ u, ∫ v, ∫ p : (Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ)),
        F (jointBlockTimes j r m N ranking u v p)
        ∂(uniformClocks j).prod ((uniformClocks r).prod (uniformClocks m)) ∂unitLaw ∂unitLaw := by
  rw [jointTimes_integral (j+(r+m)) N ranking F hm C hb]
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  have hp := uniform_triple_append_preserving j r m
  have hmeas := hm.comp (jointTimes_measurable (j+(r+m)) ranking u v)
  rw [← hp.map_eq]
  exact integral_map hp.measurable.aemeasurable hmeas.aestronglyMeasurable

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointPickAverage -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory

theorem jointTimes_all_measurable (M N : ℕ) (ranking : Fin (M+2) ≃ Fin N) :
    Measurable (fun p : (ℝ × ℝ) × (Fin M → ℝ) => jointTimes M ranking p.1.1 p.1.2 p.2) := by
  apply Measurable.of_eval
  intro d
  have hc : ∀ i : Fin (M+2), Measurable (fun p : (ℝ × ℝ) × (Fin M → ℝ) =>
      (Fin.cons p.1.1 (Fin.cons p.1.2 p.2) : Fin (M+2) → ℝ) i) := by
    intro i
    refine Fin.cases (measurable_fst.comp measurable_fst) (fun j => ?_) i
    exact Fin.cases (measurable_snd.comp measurable_fst)
      (fun a => (measurable_pi_apply a).comp measurable_snd) j
  exact hc (ranking.symm d)

theorem jointBlockTimes_all_measurable (j r m N : ℕ) (ranking : Fin (j+(r+m)+2) ≃ Fin N) :
    Measurable (fun p : (ℝ × ℝ) × ((Fin j → ℝ) × ((Fin r → ℝ) × (Fin m → ℝ))) =>
      jointBlockTimes j r m N ranking p.1.1 p.1.2 p.2) :=
  (jointTimes_all_measurable (j+(r+m)) N ranking).comp
    (measurable_fst.prodMk ((uniform_triple_append_preserving j r m).measurable.comp measurable_snd))

noncomputable def jointPickAverage (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) (u v : ℝ) : ℝ :=
  ∫ p : (Fin data.j → ℝ) × ((Fin data.r → ℝ) × (Fin data.m → ℝ)),
    timestampJointIndicator n k theta f z x
      (jointBlockTimes data.j data.r data.m (n+24) data.ranking u v p)
    ∂(uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m))

theorem jointPickAverage_measurable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) :
    Measurable (fun p : ℝ × ℝ => jointPickAverage n k theta f z x data p.1 p.2) := by
  have hm := (timestampJointIndicator_measurable n k theta f z x).comp
    (jointBlockTimes_all_measurable data.j data.r data.m (n+24) data.ranking)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem jointPickAverage_bounds (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) (u v : ℝ) :
    0 ≤ jointPickAverage n k theta f z x data u v ∧ jointPickAverage n k theta f z x data u v ≤ 1 := by
  have hm := (timestampJointIndicator_measurable n k theta f z x).comp
    (jointBlockTimes_measurable data.j data.r data.m (n+24) data.ranking u v)
  have hi : Integrable (fun p => timestampJointIndicator n k theta f z x
      (jointBlockTimes data.j data.r data.m (n+24) data.ranking u v p))
      ((uniformClocks data.j).prod ((uniformClocks data.r).prod (uniformClocks data.m))) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with p
    have h := timestampJointIndicator_bounds n k theta f z x
      (jointBlockTimes data.j data.r data.m (n+24) data.ranking u v p)
    simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  constructor
  · exact integral_nonneg (fun p => (timestampJointIndicator_bounds n k theta f z x _).1)
  · have h := integral_mono hi (integrable_const (1 : ℝ))
      (fun p => (timestampJointIndicator_bounds n k theta f z x _).2)
    simpa [jointPickAverage] using h

theorem jointPickAverage_integrable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) :
    Integrable (fun p : ℝ × ℝ => jointPickAverage n k theta f z x data p.1 p.2) (unitLaw.prod unitLaw) := by
  apply Integrable.of_bound (jointPickAverage_measurable n k theta f z x data).aestronglyMeasurable 1
  filter_upwards with p
  have h := jointPickAverage_bounds n k theta f z x data p.1 p.2
  simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem jointPickAverage_inner_integrable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) (v : ℝ) :
    Integrable (fun u => jointPickAverage n k theta f z x data u v) unitLaw := by
  apply Integrable.of_bound ((jointPickAverage_measurable n k theta f z x data).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
  filter_upwards with u
  have h := jointPickAverage_bounds n k theta f z x data u v
  simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

theorem jointPickAverage_integral (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) :
    (∫ v, ∫ u, jointPickAverage n k theta f z x data u v ∂unitLaw ∂unitLaw) =
      ∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24) := by
  have hb (times) : ‖timestampJointIndicator n k theta f z x times‖ ≤ 1 := by
    have h := timestampJointIndicator_bounds n k theta f z x times
    simpa only [Function.comp_def, id_eq, Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  rw [jointBlockTimes_integral data.j data.r data.m (n+24) data.ranking _
    (timestampJointIndicator_measurable n k theta f z x) 1 hb]
  exact (integral_integral_swap (f := fun u v => jointPickAverage n k theta f z x data u v)
    (jointPickAverage_integrable n k theta f z x data)).symm

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointStageBound -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- The conditional witness density is exactly the source Q stage integrand. -/
theorem jointPick_stage_bound (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x)
    (ht : ValidSchedule theta) (s : ℕ) (hs : s < theta.length) (u v : ℝ)
    (hu : theta.getD s 1 < u) (hu' : u < theta.getD (s+1) 1)
    (huv : u < v) (hv : v < 1) (hav : ∀ a ∈ theta, v ≠ a) :
    thresholdProduct theta s * qStageIntegrand data.r s data.j u v ≤
      jointPickAverage n k theta f z x data u v := by
  have h0 : 0 < u := (validSchedule_intervals theta ht s hs).1.trans hu
  have hfilter := schedule_stage_filter theta ht s hs u hu hu'
  have hlen : (theta.take (s+1)).length = s+1 := by simp; omega
  have hne : theta.filter (fun a => a ≤ u) ≠ [] := by
    rw [hfilter]
    intro h
    have hh := congrArg List.length h
    simp only [hlen, List.length_nil] at hh
    omega
  have hprod : (theta.take (s+1)).prod = thresholdProduct theta s :=
    schedule_take_prod theta (s+1) (by omega)
  have hh := jointPick_conditional_probability n k theta f z x data
    (ht.2.1.imp (fun h => h.le)) (fun a ha => (ht.2.2 a ha).1.le)
    u v h0 huv hv (schedule_stage_avoids theta ht s hs u hu hu') hav hne
  rw [hfilter, hlen, hprod, Nat.add_sub_cancel] at hh
  rw [qStageIntegrand_factor data.r s data.j u v h0.ne', zpow_neg, zpow_natCast]
  convert hh using 1
  · field_simp
    ring
  · rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QClippedStage -/
section
namespace SubmodularSecretary.GeneralEveryK
open MeasureTheory
open scoped Interval

/-- Extend a source Q-stage density by zero outside its outer integration interval. -/
noncomputable def qClippedStage (h s j : ℕ) (A B v : ℝ) : ℝ :=
  (Set.Icc A 1).indicator (fun v => ∫ u in A..min v B, qStageIntegrand h s j u v) v

theorem qClippedStage_integrable (h s j : ℕ) (A B : ℝ)
    (hA : 0 < A) (hAB : A ≤ B) (hB1 : B ≤ 1) :
    Integrable (qClippedStage h s j A B) unitLaw := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (hAB.trans hB1)).mp
    (qStage_outer_integrable h s j A B hA hAB hB1)
  have hg : Integrable (qClippedStage h s j A B) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hi
  exact hg.mono_measure Measure.restrict_le_self

theorem qClippedStage_integral (h s j : ℕ) (A B : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1) :
    (∫ v, qClippedStage h s j A B v ∂unitLaw) = qStageBlock h s j A B := by
  unfold qClippedStage
  rw [integral_indicator measurableSet_Icc]
  unfold unitLaw
  rw [Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc hA le_rfl)]
  rw [qStageBlock, intervalIntegral.integral_of_le hA1]
  exact integral_Icc_eq_integral_Ioc

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointKernelInner -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory
open scoped Interval

theorem jointPickAverage_inner_intervalIntegrable (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) (v : ℝ) :
    IntervalIntegrable (fun u => jointPickAverage n k theta f z x data u v) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (jointPickAverage_inner_integrable n k theta f z x data v)

theorem jointPick_clipped_stage_bound (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x)
    (ht : ValidSchedule theta) (s : ℕ) (hs : s < theta.length) (v : ℝ)
    (hv0 : 0 < v) (hv1 : v < 1) (hav : ∀ a ∈ theta, v ≠ a) :
    thresholdProduct theta s * qClippedStage data.r s data.j (theta.getD s 1) (theta.getD (s+1) 1) v ≤
      ∫ u in min v (theta.getD s 1)..min v (theta.getD (s+1) 1),
        jointPickAverage n k theta f z x data u v := by
  have hstage := validSchedule_intervals theta ht s hs
  by_cases hAv : theta.getD s 1 ≤ v
  · have hmin : theta.getD s 1 ≤ min v (theta.getD (s+1) 1) := le_min hAv hstage.2.1
    rw [qClippedStage, Set.indicator_of_mem (show v ∈ Set.Icc (theta.getD s 1) 1 from ⟨hAv,hv1.le⟩), min_eq_right hAv,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hmin
      ((qStageIntegrand_inner_integrable data.r s data.j v _ _ hstage.1
        (lt_min hv0 (hstage.1.trans_le hstage.2.1))).const_mul _)
    · apply (jointPickAverage_inner_intervalIntegrable n k theta f z x data v).mono_set
      rw [Set.uIcc_of_le hmin, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc hstage.1.le ((min_le_left _ _).trans hv1.le)
    · intro u hu
      exact jointPick_stage_bound n k theta f z x data ht s hs u v hu.1
        (hu.2.trans_le (min_le_right _ _)) (hu.2.trans_le (min_le_left _ _)) hv1 hav
  · have hvA : v ≤ theta.getD s 1 := (not_le.mp hAv).le
    have hvB : v ≤ theta.getD (s+1) 1 := hvA.trans hstage.2.1
    rw [qClippedStage, Set.indicator_of_notMem
      (show v ∉ Set.Icc (theta.getD s 1) 1 from fun h => hAv h.1),
      min_eq_left hvA, min_eq_left hvB]
    simp

theorem jointPick_inner_kernel_bound (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x)
    (ht : ValidSchedule theta) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1)
    (hav : ∀ a ∈ theta, v ≠ a) :
    (∑ s ∈ range theta.length, thresholdProduct theta s *
      qClippedStage data.r s data.j (theta.getD s 1) (theta.getD (s+1) 1) v) ≤
      ∫ u, jointPickAverage n k theta f z x data u v ∂unitLaw := by
  let C := fun u => jointPickAverage n k theta f z x data u v
  have hC := jointPickAverage_inner_intervalIntegrable n k theta f z x data v
  have hsC (s : ℕ) (hs : s < theta.length) :
      IntervalIntegrable C volume (min v (theta.getD s 1)) (min v (theta.getD (s+1) 1)) := by
    have hv := validSchedule_intervals theta ht s hs
    apply hC.mono_set
    rw [Set.uIcc_of_le (min_le_min_left v hv.2.1), Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (le_min hv0.le hv.1.le) ((min_le_left _ _).trans hv1.le)
  have hfirst := validSchedule_intervals theta ht 0 (List.length_pos_iff.mpr ht.1)
  calc
    _ ≤ ∑ s ∈ range theta.length, ∫ u in min v (theta.getD s 1)..min v (theta.getD (s+1) 1), C u :=
      sum_le_sum (fun s hs => jointPick_clipped_stage_bound n k theta f z x data ht s (mem_range.mp hs) v hv0 hv1 hav)
    _ = ∫ u in min v (theta.getD 0 1)..v, C u := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hsC]
      simp [min_eq_left hv1.le]
    _ ≤ ∫ u in (0 : ℝ)..1, C u :=
      intervalIntegral.integral_mono_interval (le_min hv0.le hfirst.1.le) (min_le_left _ _) hv1.le
        (Filter.Eventually.of_forall (fun u => (jointPickAverage_bounds n k theta f z x data u v).1)) hC
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integral_Icc_eq_integral_Ioc.symm

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.QRealOrder -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Stage decomposition without restricting the schedule to rational numbers. -/
theorem qKernel_real_stage_sum (theta : List ℝ) (ht : ScheduleIntervals theta)
    (h j : ℕ) : twoPickQKernel theta h j =
      ∑ s ∈ range theta.length, thresholdProduct theta s *
        qStageBlock h s j (theta.getD s 1) (theta.getD (s+1) 1) := by
  unfold twoPickQKernel
  apply sum_congr rfl
  intro s hs
  obtain ⟨hA, hAB, hB⟩ := ht s (mem_range.mp hs)
  rw [qStageBlock_eq_sum h s j _ _ hA hAB hB]
  rfl

theorem qKernel_real_nonnegative (theta : List ℝ) (ht : ScheduleIntervals theta)
    (h j : ℕ) : 0 ≤ twoPickQKernel theta h j := by
  unfold twoPickQKernel
  apply sum_nonneg
  intro s hs
  obtain ⟨hA, hAB, hB⟩ := ht s (mem_range.mp hs)
  apply mul_nonneg (thresholdProduct_nonnegative theta ht s (mem_range.mp hs))
  apply sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _) (qBlock_nonnegative _ _ _ _ hA hAB hB)

/-- First-rank monotonicity of the actual Q integral for real schedules. -/
theorem qKernel_real_antitone_first (theta : List ℝ) (ht : ScheduleIntervals theta)
    (j : ℕ) : Antitone (fun h => twoPickQKernel theta h j) := by
  intro h h' hh
  change twoPickQKernel theta h' j ≤ twoPickQKernel theta h j
  rw [qKernel_real_stage_sum theta ht h' j, qKernel_real_stage_sum theta ht h j]
  apply sum_le_sum
  intro s hs
  obtain ⟨hA, hAB, hB⟩ := ht s (mem_range.mp hs)
  exact mul_le_mul_of_nonneg_left (qStageBlock_antitone s j _ _ hA hAB hB hh)
    (thresholdProduct_nonnegative theta ht s (mem_range.mp hs))

/-- Second-rank monotonicity of the actual Q integral for real schedules. -/
theorem qKernel_real_antitone_second (theta : List ℝ) (ht : ScheduleIntervals theta)
    (h : ℕ) : Antitone (fun j => twoPickQKernel theta h j) := by
  intro j l hjl
  unfold twoPickQKernel
  apply sum_le_sum
  intro s hs
  obtain ⟨hA, hAB, hB⟩ := ht s (mem_range.mp hs)
  apply mul_le_mul_of_nonneg_left _ (thresholdProduct_nonnegative theta ht s (mem_range.mp hs))
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact qBlock_antitone_exponent _ _ _ hA hAB hB
    (Nat.sub_le_sub_right (Nat.add_le_add_left hjl h) a)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointPickKernelBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

theorem jointPick_probability_lower (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) (data : JointSelectionData n k theta f z x) (ht : ValidSchedule theta) :
    twoPickQKernel theta data.r data.j ≤
      ∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24) := by
  let K := fun s v => thresholdProduct theta s *
    qClippedStage data.r s data.j (theta.getD s 1) (theta.getD (s+1) 1) v
  have hi (s : ℕ) (hs : s ∈ range theta.length) : Integrable (K s) unitLaw := by
    have hv := validSchedule_intervals theta ht s (mem_range.mp hs)
    exact (qClippedStage_integrable data.r s data.j _ _ hv.1 hv.2.1 hv.2.2).const_mul _
  have hsum : (∫ v, ∑ s ∈ range theta.length, K s v ∂unitLaw) = twoPickQKernel theta data.r data.j := by
    rw [integral_finsetSum _ hi, qKernel_real_stage_sum theta (validSchedule_intervals theta ht)]
    apply sum_congr rfl
    intro s hs
    have hv := validSchedule_intervals theta ht s (mem_range.mp hs)
    dsimp only [K]
    rw [integral_const_mul, qClippedStage_integral _ _ _ _ _ hv.1.le (hv.2.1.trans hv.2.2)]
  have hav : ∀ᵐ v ∂unitLaw, ∀ a ∈ theta, v ≠ a := by
    have hall : ∀ᵐ v ∂unitLaw, ∀ i : Fin theta.length, v ≠ theta.get i :=
      Filter.eventually_all.mpr (fun i => unitLaw.ae_ne (theta.get i))
    filter_upwards [hall] with v hv
    intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
    simpa only [hi] using hv i
  have hmem : ∀ᵐ v ∂unitLaw, v ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hle : ∀ᵐ v ∂unitLaw, (∑ s ∈ range theta.length, K s v) ≤
      ∫ u, jointPickAverage n k theta f z x data u v ∂unitLaw := by
    filter_upwards [hav,hmem,unitLaw.ae_ne 0,unitLaw.ae_ne 1] with v ha hv h0 h1
    exact jointPick_inner_kernel_bound n k theta f z x data ht v
      (lt_of_le_of_ne hv.1 h0.symm) (lt_of_le_of_ne hv.2 h1) ha
  rw [← hsum, ← jointPickAverage_integral n k theta f z x data]
  apply integral_mono_ae (integrable_finset_sum _ hi)
    (jointPickAverage_integrable n k theta f z x data).integral_prod_right hle

/-- `ek:lem-twopick-joint`, second assertion, for the actual iid timestamp
experiment and every positive frozen marginal. The two natural cardinalities
are respectively the source h=r-e and the zero-based second-candidate rank. -/
theorem jointPick_probability_lower_canonical (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ)
    (f : Objective n) (z x : Fin (n+24)) (hp : 0 < secondMarginal n f z x)
    (ht : ValidSchedule theta) :
    twoPickQKernel theta
      ((jointAllowed n f z x).filter (fun d =>
        twoPickSingletonPriority n (virtualExtension 24 f) z <
          twoPickSingletonPriority n (virtualExtension 24 f) d)).card
      (jointForbidden n f z x).card ≤
        ∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24) := by
  obtain ⟨data⟩ := jointSelectionData_nonempty n k hk theta f z x hp
  have h := jointPick_probability_lower n k theta f z x data ht
  rwa [data.high_card, data.forbidden_card] at h

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickKernelGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

noncomputable def jointKernelWeight (n : ℕ) (theta : List ℝ) (f : Objective n)
    (z x : Fin (n+24)) : ℝ :=
  twoPickQKernel theta
    ((jointAllowed n f z x).filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)).card
    (jointForbidden n f z x).card

/-- Zero marginals need no probability premise; positive marginals use the
fully proved Q event bound. -/
theorem jointKernelWeight_gain_lower (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (ht : ValidSchedule theta) (z x : Fin (n+24)) :
    jointKernelWeight n theta f z x * firstGain (virtualExtension 24 f) z x ≤
      (∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24)) *
        firstGain (virtualExtension 24 f) z x := by
  by_cases hp : 0 < secondMarginal n f z x
  · exact mul_le_mul_of_nonneg_right (jointPick_probability_lower_canonical n k hk theta f z x hp ht)
      (firstGain_nonnegative _ _ _)
  · have hg : firstGain (virtualExtension 24 f) z x = 0 := max_eq_right (not_lt.mp hp)
    simp only [hg, mul_zero, le_refl]

/-- The complete actual P/Q kernel gain expression bounds the expectation.
The next LP step may restrict this sum to the ten leading first priorities. -/
theorem twoPick_kernel_gain_lower (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ) (f : Objective n)
    (hn : Nonnegative f) (ht : ValidSchedule theta) :
    (∑ z : Fin (n+24), (
      twoPickPKernel theta ((priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))).symm z).val *
        firstPhi (virtualExtension 24 f) z +
      ∑ x : Fin (n+24), jointKernelWeight n theta f z x * firstGain (virtualExtension 24 f) z x)) ≤
    expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k (virtualExtension 24 f) := by
  apply le_trans _ (twoPick_expected_gain_lower n k hk theta f hn)
  apply sum_le_sum
  intro z hz
  apply add_le_add
  · have h := firstPick_ranked_probability_lower n k theta f ht
      ((priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))).symm z)
    simp only [Equiv.apply_symm_apply] at h
    exact mul_le_mul_of_nonneg_right h (firstPhi_nonnegative _ (virtualExtension_nonnegative 24 f hn) z)
  · exact sum_le_sum (fun x hx => jointKernelWeight_gain_lower n k hk theta f ht z x)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PriorityRankSets -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

noncomputable def priorityRankSet {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) : Finset ℕ := S.image (fun d => (e.symm d).val)

theorem priorityRankSet_card {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) : (priorityRankSet e S).card = S.card :=
  card_image_of_injective _ (Fin.val_injective.comp e.symm.injective)

theorem priorityRankSet_subset_range {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) : priorityRankSet e S ⊆ range N := by
  intro i hi
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (e.symm d).isLt

theorem priorityRankSet_mono {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) {S T : Finset α} (h : S ⊆ T) : priorityRankSet e S ⊆ priorityRankSet e T :=
  image_subset_image h

theorem priorityRankSet_disjoint {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) {S T : Finset α} (h : Disjoint S T) :
    Disjoint (priorityRankSet e S) (priorityRankSet e T) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨d,hd,hdi⟩ := mem_image.mp hi
  obtain ⟨b,hb,hbi⟩ := mem_image.mp hj
  have he : d = b := e.symm.injective (Fin.ext (hdi.trans hbi.symm))
  subst b
  exact disjoint_left.mp h hd hb

theorem priorityRankSet_sum {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) (g : ℕ → ℝ) :
    (∑ i ∈ priorityRankSet e S, g i) = ∑ d ∈ S, g (e.symm d).val := by
  apply sum_image
  intro a ha b hb h
  exact e.symm.injective (Fin.ext h)

theorem priorityRankSet_filter {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) (j : ℕ) :
    (priorityRankSet e S).filter (fun i => i ≤ j) =
      priorityRankSet e (S.filter (fun d => (e.symm d).val ≤ j)) := by
  simp [priorityRankSet, filter_image]

theorem priorityRanking_above_card {β : Type} [LinearOrder β] (N : ℕ) (key : Fin N → β)
    (hk : Function.Injective key) (i : Fin N) :
    (univ.filter (fun d => key (priorityRanking N key i) < key d)).card = i.val := by
  let e := priorityRanking N key
  have hs := priorityRanking_strictAnti N key hk
  have he : (univ.filter (fun d => key (e i) < key d)).card = (Iio i).card := by
    apply card_bij (fun d _ => e.symm d)
    · intro d hd
      apply mem_Iio.mpr
      by_contra! h
      have hh := hs.antitone h
      simp only [e, Equiv.apply_symm_apply] at hh
      exact not_lt_of_ge hh (mem_filter.mp hd).2
    · intro a ha b hb h
      exact e.symm.injective h
    · intro a ha
      exact ⟨e a, mem_filter.mpr ⟨mem_univ _,hs (mem_Iio.mp ha)⟩, by simp⟩
  exact he.trans (Fin.card_Iio i)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointPartitionRanks -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The high block is precisely the higher singleton labels left after
removing the second candidate and its higher marginal-priority predecessors. -/
theorem jointAllowed_high_eq (n : ℕ) (f : Objective n) (z x : Fin (n+24)) :
    (jointAllowed n f z x).filter (fun d =>
      twoPickSingletonPriority n (virtualExtension 24 f) z <
        twoPickSingletonPriority n (virtualExtension 24 f) d) =
    (univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)) \ (insert x (jointForbidden n f z x)) := by
  ext d
  simp only [jointAllowed, jointForbidden, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert]
  constructor
  · rintro ⟨⟨hdz,hdq⟩,hdp⟩
    refine ⟨hdp, ?_⟩
    rintro (h | h)
    · subst d; exact lt_irrefl _ hdq
    · exact lt_asymm hdq h
  · rintro ⟨hdp, hn⟩
    refine ⟨⟨?_, ?_⟩,hdp⟩
    · intro h; subst d; exact lt_irrefl _ hdp
    · have hne : secondPriority n f z d ≠ secondPriority n f z x := by
        intro h
        exact hn (Or.inl (secondPriority_injective n f z h))
      rcases lt_or_gt_of_ne hne with h | h
      · exact h
      · exact (hn (Or.inr h)).elim

/-- Exact source parameter h=r-e, with zero-based first rank r. -/
theorem jointAllowed_high_card (n : ℕ) (f : Objective n) (z x : Fin (n+24)) :
    ((jointAllowed n f z x).filter (fun d =>
      twoPickSingletonPriority n (virtualExtension 24 f) z <
        twoPickSingletonPriority n (virtualExtension 24 f) d)).card =
    (univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)).card -
    ((univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)) ∩
      insert x (jointForbidden n f z x)).card := by
  rw [jointAllowed_high_eq, card_sdiff, inter_comm]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.JointKernelRanks -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem priorityRanking_prefix_iff {β : Type} [LinearOrder β] (N : ℕ) (key : Fin N → β)
    (hk : Function.Injective key) (i d : Fin N) :
    ((priorityRanking N key).symm d).val ≤ i.val ↔ key (priorityRanking N key i) ≤ key d := by
  let e := priorityRanking N key
  have hs := priorityRanking_strictAnti N key hk
  constructor
  · intro h
    have hh := hs.antitone h
    simpa only [Equiv.apply_symm_apply] using hh
  · intro h
    by_contra! hn
    have hh := hs hn
    simp only [Equiv.apply_symm_apply] at hh
    exact not_lt_of_ge h hh

theorem jointForbidden_prefix (n : ℕ) (f : Objective n) (z : Fin (n+24))
    (i d : Fin (n+24)) :
    d ∈ insert (priorityRanking (n+24) (secondPriority n f z) i)
      (jointForbidden n f z (priorityRanking (n+24) (secondPriority n f z) i)) ↔
      ((priorityRanking (n+24) (secondPriority n f z)).symm d).val ≤ i.val := by
  rw [priorityRanking_prefix_iff _ _ (secondPriority_injective n f z)]
  simp only [mem_insert, jointForbidden, mem_filter, mem_univ, true_and]
  constructor
  · rintro (h | h)
    · subst d; exact le_rfl
    · exact h.le
  · intro h
    rcases eq_or_lt_of_le h with he | he
    · exact Or.inl ((secondPriority_injective n f z he).symm)
    · exact Or.inr he

/-- The canonical joint probability bound has precisely the prefix-count
arguments used by the class lemma, in the complete second priority ranking. -/
theorem jointKernelWeight_rank_formula (n : ℕ) (theta : List ℝ) (f : Objective n)
    (z : Fin (n+24)) (i : Fin (n+24)) :
    let e := priorityRanking (n+24) (secondPriority n f z)
    let H := univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)
    jointKernelWeight n theta f z (e i) =
      twoPickQKernel theta (H.card-((priorityRankSet e H).filter (fun j => j ≤ i.val)).card) i.val := by
  dsimp only
  rw [jointKernelWeight, jointAllowed_high_card, jointForbidden_card_rank,
    priorityRankSet_filter, priorityRankSet_card]
  congr 2
  apply congrArg Finset.card
  ext d
  simp only [mem_inter, mem_filter]
  rw [jointForbidden_prefix]

/-- Positive-part frozen gains decrease in the complete marginal order. The
first label itself has zero gain, so keeping it in this order is harmless. -/
theorem secondRanking_gain_antitone (n : ℕ) (f : Objective n) (z : Fin (n+24)) :
    Antitone (fun i => firstGain (virtualExtension 24 f) z
      (priorityRanking (n+24) (secondPriority n f z) i)) := by
  intro i j hij
  have h := priorityRanking_antitone (n+24) (secondPriority n f z) hij
  have hraw := (Prod.Lex.toLex_le_toLex'.mp h).1
  exact max_le_max hraw le_rfl

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.FiniteGainSequence -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

noncomputable def finiteGainSequence {N : ℕ} (g : Fin N → ℝ) (i : ℕ) : ℝ :=
  if hi : i < N then g ⟨i,hi⟩ else 0

@[simp] theorem finiteGainSequence_fin {N : ℕ} (g : Fin N → ℝ) (i : Fin N) :
    finiteGainSequence g i.val = g i := by simp [finiteGainSequence, i.isLt]

theorem finiteGainSequence_nonnegative {N : ℕ} (g : Fin N → ℝ) (hg : ∀ i, 0 ≤ g i)
    (i : ℕ) : 0 ≤ finiteGainSequence g i := by
  unfold finiteGainSequence
  split <;> simp [hg]

theorem finiteGainSequence_antitone {N : ℕ} (g : Fin N → ℝ) (hg : Antitone g)
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) : finiteGainSequence g j ≤ finiteGainSequence g i := by
  have hi : i < N := hij.trans_lt hj
  simpa [finiteGainSequence, hi, hj] using hg (show (⟨i,hi⟩ : Fin N) ≤ ⟨j,hj⟩ from hij)

theorem finiteGainSequence_rank_sum {α : Type} [DecidableEq α] {N : ℕ}
    (e : Fin N ≃ α) (S : Finset α) (g : α → ℝ) :
    (∑ i ∈ priorityRankSet e S, finiteGainSequence (fun j => g (e j)) i) = ∑ d ∈ S, g d := by
  rw [priorityRankSet_sum]
  simp

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PrefixMass -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Finite layer-cake/Abel comparison: nonnegative prefix mass, tested against
any nonnegative decreasing gain sequence, has nonnegative weighted sum. -/
theorem weighted_prefix_nonnegative (n : ℕ) (g d : ℕ → ℝ)
    (hg : ∀ i, i < n → 0 ≤ g i)
    (hmono : ∀ i j, i ≤ j → j < n → g j ≤ g i)
    (hd : ∀ m, m ≤ n → 0 ≤ ∑ i ∈ range m, d i) :
    0 ≤ ∑ i ∈ range n, g i*d i := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hlast := hg n (by omega)
    have hbase := hd (n+1) le_rfl
    have hshift := ih (fun i => g i-g n)
      (fun i hi => sub_nonneg.mpr (hmono i n (by omega) (by omega)))
      (fun i j hij hj => sub_le_sub_right (hmono i j hij (by omega)) _)
      (fun m hm => hd m (by omega))
    have heq : (∑ i ∈ range (n+1), g i*d i) =
        (∑ i ∈ range n, (g i-g n)*d i) + g n*(∑ i ∈ range (n+1), d i) := by
      rw [sum_range_succ, sum_range_succ, mul_add, mul_sum]
      simp only [sub_mul, sum_sub_distrib]
      ring
    rw [heq]
    exact add_nonneg hshift (mul_nonneg hlast hbase)

/-- Prefix inequalities imply the class gain inequality for any decreasing
nonnegative list of marginal gains. No integral or layer-cake interchange
assumption is needed in this finite formulation. -/
theorem weighted_prefix_comparison (n : ℕ) (g p w : ℕ → ℝ)
    (hg : ∀ i, i < n → 0 ≤ g i)
    (hmono : ∀ i j, i ≤ j → j < n → g j ≤ g i)
    (hmass : ∀ m, m ≤ n → (∑ i ∈ range m, w i) ≤ ∑ i ∈ range m, p i) :
    (∑ i ∈ range n, g i*w i) ≤ ∑ i ∈ range n, g i*p i := by
  have hd : ∀ m, m ≤ n → 0 ≤ ∑ i ∈ range m, (p i-w i) := by
    intro m hm
    simpa only [sum_sub_distrib] using sub_nonneg.mpr (hmass m hm)
  have h := weighted_prefix_nonnegative n g (fun i => p i-w i) hg hmono hd
  simpa only [mul_sub, sum_sub_distrib, sub_nonneg] using h

/-- Among a fixed number of marked positions, placing every mark last
minimizes every prefix count, hence also each mass whose first coordinate
is decreasing. This is the combinatorial comparison in ek:lem-twopick-class. -/
theorem marked_prefix_mass_lower (ell a r : ℕ) (marks : Finset ℕ)
    (hmarks : marks ⊆ range ell) (hcard : marks.card = a)
    (q : ℕ → ℕ → ℝ) (hq : ∀ j, Antitone (fun h => q h j)) (j : ℕ) (hj : j < ell) :
    q (r-(a-(ell-(j+1)))) j ≤ q (r-(marks.filter (fun i => i ≤ j)).card) j := by
  have hpartition : marks.card =
      (marks.filter (fun i => i ≤ j)).card + (marks.filter (fun i => ¬ i ≤ j)).card := by
    exact (card_filter_add_card_filter_not (s := marks) (fun i => i ≤ j)).symm
  have hsub : marks.filter (fun i => ¬ i ≤ j) ⊆ Ico (j+1) ell := by
    intro i hi
    have hi' := mem_filter.mp hi
    have hir := mem_range.mp (hmarks hi'.1)
    exact mem_Ico.mpr ⟨by omega, hir⟩
  have htail := card_le_card hsub
  rw [Nat.card_Ico] at htail
  apply hq j
  omega

/-- The pointwise minimal marked pattern sums to the source's M_r formula. -/
theorem last_marks_mass_eq (q : ℕ → ℕ → ℝ) (r ell a : ℕ) (ha : a ≤ ell) :
    (∑ j ∈ range ell, q (r-(a-(ell-(j+1)))) j) = realClassMass q r ell a := by
  have hell : ell = (ell-a)+a := by omega
  conv_lhs => rw [hell, sum_range_add]
  unfold realClassMass
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    congr 1 <;> omega
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1 <;> omega

/-- The full finite marked-pattern mass comparison underlying the small-prefix
case of ek:lem-twopick-class. Monotonicity is assumed of the true Q kernel,
while the rational q table only needs entrywise lower bounds. -/
theorem marked_prefix_sum_lower (ell a r : ℕ) (marks : Finset ℕ)
    (hmarks : marks ⊆ range ell) (hcard : marks.card = a)
    (Q q : ℕ → ℕ → ℝ) (hQ : ∀ j, Antitone (fun h => Q h j))
    (hq : ∀ h j, h ≤ r → j < ell → q h j ≤ Q h j) :
    realClassMass q r ell a ≤
      ∑ j ∈ range ell, Q (r-(marks.filter (fun i => i ≤ j)).card) j := by
  have ha : a ≤ ell := by
    have h := card_le_card hmarks
    simpa [hcard] using h
  rw [← last_marks_mass_eq q r ell a ha]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  exact (hq _ j (Nat.sub_le _ _) hj').trans
    (marked_prefix_mass_lower ell a r marks hmarks hcard Q hQ j hj')

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ClassWeights -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

noncomputable def classWeight (high low : Finset ℕ) (alpha beta : ℝ) (i : ℕ) : ℝ :=
  (if i ∈ high then alpha else 0) + (if i ∈ low then beta else 0)

theorem classWeight_prefix (high low : Finset ℕ) (alpha beta : ℝ) (ell : ℕ) :
    (∑ i ∈ range ell, classWeight high low alpha beta i) =
      alpha * (high.filter (fun i => i < ell)).card +
      beta * (low.filter (fun i => i < ell)).card := by
  have heq (S : Finset ℕ) : (range ell).filter (fun i => i ∈ S) = S.filter (fun i => i < ell) := by
    ext i
    simp only [mem_filter, mem_range]
    exact and_comm
  simp only [classWeight, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, heq]
  ring

theorem classWeight_prefix_le_total (high low : Finset ℕ) (alpha beta : ℝ)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (ell : ℕ) :
    (∑ i ∈ range ell, classWeight high low alpha beta i) ≤
      alpha * high.card + beta * low.card := by
  rw [classWeight_prefix]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) ha
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) hb

theorem classWeight_gain (N : ℕ) (high low : Finset ℕ)
    (hhigh : high ⊆ range N) (hlow : low ⊆ range N) (alpha beta : ℝ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, g i * classWeight high low alpha beta i) =
      alpha * (∑ i ∈ high, g i) + beta * (∑ i ∈ low, g i) := by
  have heq (S : Finset ℕ) (hS : S ⊆ range N) : (range N).filter (fun i => i ∈ S) = S := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩
  simp only [classWeight, mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter,
    heq high hhigh, heq low hlow, ← sum_mul]
  ring

/-- The two disjoint selected classes occupy at most ell positions in a prefix. -/
theorem class_prefix_card_le (high low : Finset ℕ) (hd : Disjoint high low) (ell : ℕ) :
    (high.filter (fun i => i < ell)).card + (low.filter (fun i => i < ell)).card ≤ ell := by
  have hd' : Disjoint (high.filter (fun i => i < ell)) (low.filter (fun i => i < ell)) :=
    hd.mono (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint hd']
  have hs : high.filter (fun i => i < ell) ∪ low.filter (fun i => i < ell) ⊆ range ell := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_range.mpr (mem_filter.mp hi).2
    · exact mem_range.mpr (mem_filter.mp hi).2
  simpa only [card_range] using card_le_card hs

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ClassPrefix -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- Deterministic prefix mass comparison in ek:lem-twopick-class. The class
hypotheses are the source's finite tests and tail test; Q is the true kernel. -/
theorem class_prefix_bound (r : ℕ) (high low better : Finset ℕ)
    (hd : Disjoint high low) (hhb : high ⊆ better)
    (Q q : ℕ → ℕ → ℝ) (alpha beta : ℝ)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hQ0 : ∀ h j, 0 ≤ Q h j) (hQ : ∀ j, Antitone (fun h => Q h j))
    (hq : ∀ h j, h ≤ r → j < 20 → q h j ≤ Q h j)
    (hsmall : ∀ d, 1 ≤ d → d ≤ high.card+low.card → ∀ a,
      d+high.card-(high.card+low.card) ≤ a → a ≤ min high.card d →
      ∀ ell, d ≤ ell → ell ≤ 20 →
        alpha * (a : ℝ) + beta * ((d : ℝ)-a) ≤ realClassMass q r ell a)
    (htail : alpha * high.card + beta * low.card ≤ ∑ j ∈ range 20, q r j)
    (ell : ℕ) :
    (∑ i ∈ range ell, classWeight high low alpha beta i) ≤
      ∑ j ∈ range ell, Q (r-(better.filter (fun i => i ≤ j)).card) j := by
  by_cases hell : ell ≤ 20
  · let marks := high.filter (fun i => i < ell)
    let lows := low.filter (fun i => i < ell)
    have ham : marks.card ≤ high.card := card_filter_le _ _
    have hbm : lows.card ≤ low.card := card_filter_le _ _
    have hdell : marks.card+lows.card ≤ ell := class_prefix_card_le high low hd ell
    rw [classWeight_prefix]
    change alpha * marks.card + beta * lows.card ≤ _
    by_cases hz : marks.card+lows.card = 0
    · have haz : marks.card = 0 := by omega
      have hbz : lows.card = 0 := by omega
      simp only [haz, hbz, Nat.cast_zero, mul_zero, add_zero]
      exact sum_nonneg (fun j _ => hQ0 _ j)
    · have hc := hsmall (marks.card+lows.card) (by omega) (by omega) marks.card
        (by omega) (by omega) ell hdell hell
      have hc' : alpha * marks.card + beta * lows.card ≤ realClassMass q r ell marks.card := by
        simpa only [Nat.cast_add, add_sub_cancel_left] using hc
      apply hc'.trans
      have hm : marks ⊆ range ell := by
        intro i hi
        exact mem_range.mpr (mem_filter.mp hi).2
      apply (marked_prefix_sum_lower ell marks.card r marks hm rfl Q q hQ
        (fun h j hh hj => hq h j hh (by omega))).trans
      apply sum_le_sum
      intro j hj
      apply hQ j
      apply Nat.sub_le_sub_left
      apply card_le_card
      intro i hi
      have hi' := mem_filter.mp hi
      exact mem_filter.mpr ⟨hhb (mem_filter.mp hi'.1).1, hi'.2⟩
  · apply (classWeight_prefix_le_total high low alpha beta ha hb ell).trans
    apply htail.trans
    calc
      (∑ j ∈ range 20, q r j) ≤ ∑ j ∈ range 20, Q (r-(better.filter (fun i => i ≤ j)).card) j := by
        apply sum_le_sum
        intro j hj
        exact (hq r j le_rfl (mem_range.mp hj)).trans (hQ j (Nat.sub_le _ _))
      _ ≤ ∑ j ∈ range ell, Q (r-(better.filter (fun i => i ≤ j)).card) j := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        intro i _ _
        exact hQ0 _ i

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ClassGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The deterministic gain comparison in ek:lem-twopick-class. Once the
joint-event probability bounds are supplied, its right side bounds the
expected second gain on the corresponding first-pick event. This theorem
itself makes no assertion about those event probabilities. -/
theorem twoPick_class_gain (theta : List ℚ) (ht : RationalScheduleIntervals theta)
    (k N : ℕ) (r : Fin 10) (high low better : Finset ℕ)
    (hhigh : high ⊆ range N) (hlow : low ⊆ range N)
    (hd : Disjoint high low) (hhb : high ⊆ better) (hhr : high.card ≤ r.val)
    (hm : high.card+low.card = k-1 ∨ high.card+low.card = k)
    (q : ℕ → ℕ → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ)
    (hc : TwoPickClassHypotheses k q alpha beta)
    (hq : ∀ h : Fin 10, ∀ j : Fin 20,
      q h j ≤ twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ))) h j)
    (g : ℕ → ℝ) (hg : ∀ i, i < N → 0 ≤ g i)
    (hmono : ∀ i j, i ≤ j → j < N → g j ≤ g i) :
    alpha r (high.card+low.card) high.card * (∑ i ∈ high, g i) +
      beta r (high.card+low.card) high.card * (∑ i ∈ low, g i) ≤
      ∑ j ∈ range N, g j * twoPickQKernel (theta.map (fun a : ℚ => (a : ℝ)))
        (r.val-(better.filter (fun i => i ≤ j)).card) j := by
  obtain ⟨ha, hb, hs, htail⟩ := hc r (high.card+low.card) hm high.card (by omega)
  rw [← classWeight_gain N high low hhigh hlow]
  apply weighted_prefix_comparison N g _ _ hg hmono
  intro ell _
  apply class_prefix_bound r high low better hd hhb _ q _ _ ha hb
    (qKernel_nonnegative theta ht) (qKernel_antitone_first theta ht)
  · intro h j hh hj
    exact hq ⟨h, by omega⟩ ⟨j, hj⟩
  · exact hs
  · simpa only [Nat.cast_add, add_sub_cancel_left] using htail


/-- The deterministic gain comparison in ek:lem-twopick-class. Once the
joint-event probability bounds are supplied, its right side bounds the
expected second gain on the corresponding first-pick event. This theorem
itself makes no assertion about those event probabilities. -/
theorem twoPick_class_gain_real (theta : List ℝ) (ht : ValidSchedule theta)
    (k N : ℕ) (r : Fin 10) (high low better : Finset ℕ)
    (hhigh : high ⊆ range N) (hlow : low ⊆ range N)
    (hd : Disjoint high low) (hhb : high ⊆ better) (hhr : high.card ≤ r.val)
    (hm : high.card+low.card = k-1 ∨ high.card+low.card = k)
    (q : ℕ → ℕ → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ)
    (hc : TwoPickClassHypotheses k q alpha beta)
    (hq : ∀ h : Fin 10, ∀ j : Fin 20,
      q h j ≤ twoPickQKernel theta h j)
    (g : ℕ → ℝ) (hg : ∀ i, i < N → 0 ≤ g i)
    (hmono : ∀ i j, i ≤ j → j < N → g j ≤ g i) :
    alpha r (high.card+low.card) high.card * (∑ i ∈ high, g i) +
      beta r (high.card+low.card) high.card * (∑ i ∈ low, g i) ≤
      ∑ j ∈ range N, g j * twoPickQKernel theta
        (r.val-(better.filter (fun i => i ≤ j)).card) j := by
  obtain ⟨ha, hb, hs, htail⟩ := hc r (high.card+low.card) hm high.card (by omega)
  rw [← classWeight_gain N high low hhigh hlow]
  apply weighted_prefix_comparison N g _ _ hg hmono
  intro ell _
  apply class_prefix_bound r high low better hd hhb _ q _ _ ha hb
    (qKernel_real_nonnegative theta (validSchedule_intervals theta ht))
    (qKernel_real_antitone_first theta (validSchedule_intervals theta ht))
  · intro h j hh hj
    exact hq ⟨h, by omega⟩ ⟨j, hj⟩
  · exact hs
  · simpa only [Nat.cast_add, add_sub_cancel_left] using htail



end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ActualClassGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The class inequality in original label coordinates, with the actual Q
weights from the proved joint-selection bound. -/
theorem actual_class_gain (n k : ℕ) (theta : List ℝ) (ht : ValidSchedule theta)
    (f : Objective n) (z : Fin (n+24)) (r : Fin 10)
    (high low : Finset (Fin (n+24))) (hd : Disjoint high low)
    (hh : high ⊆ univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d))
    (hr : (univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
      twoPickSingletonPriority n (virtualExtension 24 f) d)).card = r.val)
    (hsize : high.card+low.card = k-1 ∨ high.card+low.card = k)
    (q : ℕ → ℕ → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ)
    (hc : TwoPickClassHypotheses k q alpha beta)
    (hq : ∀ h : Fin 10, ∀ j : Fin 20, q h j ≤ twoPickQKernel theta h j) :
    alpha r (high.card+low.card) high.card * (∑ x ∈ high, firstGain (virtualExtension 24 f) z x) +
      beta r (high.card+low.card) high.card * (∑ x ∈ low, firstGain (virtualExtension 24 f) z x) ≤
    ∑ x : Fin (n+24), jointKernelWeight n theta f z x * firstGain (virtualExtension 24 f) z x := by
  let e := priorityRanking (n+24) (secondPriority n f z)
  let H := univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) z <
    twoPickSingletonPriority n (virtualExtension 24 f) d)
  let g := finiteGainSequence (fun i => firstGain (virtualExtension 24 f) z (e i))
  have hhr : (priorityRankSet e high).card ≤ r.val := by
    rw [priorityRankSet_card, ← hr]
    exact card_le_card hh
  have hsz : (priorityRankSet e high).card+(priorityRankSet e low).card = k-1 ∨
      (priorityRankSet e high).card+(priorityRankSet e low).card = k := by
    simpa only [priorityRankSet_card] using hsize
  have hb := twoPick_class_gain_real theta ht k (n+24) r
    (priorityRankSet e high) (priorityRankSet e low) (priorityRankSet e H)
    (priorityRankSet_subset_range e high) (priorityRankSet_subset_range e low)
    (priorityRankSet_disjoint e hd) (priorityRankSet_mono e hh) hhr hsz q alpha beta hc hq g
    (fun i hi => finiteGainSequence_nonnegative _ (fun j => firstGain_nonnegative _ _ _) i)
    (finiteGainSequence_antitone _ (secondRanking_gain_antitone n f z))
  have hsum : (∑ j ∈ range (n+24), g j * twoPickQKernel theta
      (r.val-((priorityRankSet e H).filter (fun i => i ≤ j)).card) j) =
      ∑ x : Fin (n+24), jointKernelWeight n theta f z x * firstGain (virtualExtension 24 f) z x := by
    rw [← Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ i : Fin (n+24), jointKernelWeight n theta f z (e i) * firstGain (virtualExtension 24 f) z (e i) := by
        apply sum_congr rfl
        intro i hi
        have he := jointKernelWeight_rank_formula n theta f z i
        dsimp only at he
        rw [hr] at he
        rw [he]
        simp only [g, finiteGainSequence_fin]
        ring
      _ = _ := Equiv.sum_comp e (fun x => jointKernelWeight n theta f z x * firstGain (virtualExtension 24 f) z x)
  rw [hsum] at hb
  simpa only [priorityRankSet_card, g, finiteGainSequence_rank_sum] using hb

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TopTenPartition -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def topEmbed {N : ℕ} (hN : 10 ≤ N) (r : Fin 10) : Fin N := ⟨r.val, lt_of_lt_of_le r.isLt hN⟩

def topIndices {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) : Finset (Fin 10) :=
  univ.filter (fun r => topEmbed hN r ∈ O)

def tailIndices {N : ℕ} (O : Finset (Fin N)) : Finset (Fin N) :=
  O.filter (fun i => 10 ≤ i.val)

theorem topEmbed_injective {N : ℕ} (hN : 10 ≤ N) : Function.Injective (topEmbed hN) := by
  intro a b h
  apply Fin.ext
  exact congrArg (fun x : Fin N => x.val) h

@[simp] theorem mem_topIndices {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10) :
    r ∈ topIndices hN O ↔ topEmbed hN r ∈ O := by simp [topIndices]

theorem top_image {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) :
    (topIndices hN O).image (topEmbed hN) = O.filter (fun i => i.val < 10) := by
  ext i
  constructor
  · intro hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨(mem_topIndices hN O r).mp hr,r.isLt⟩
  · intro hi
    obtain ⟨hiO,hi10⟩ := mem_filter.mp hi
    let r : Fin 10 := ⟨i.val,hi10⟩
    have hr : topEmbed hN r = i := by apply Fin.ext; rfl
    exact mem_image.mpr ⟨r,(mem_topIndices hN O r).mpr (hr.symm ▸ hiO),hr⟩

theorem top_tail_disjoint {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) :
    Disjoint ((topIndices hN O).image (topEmbed hN)) (tailIndices O) := by
  rw [top_image]
  apply disjoint_left.mpr
  intro i hi ht
  have hi' := (mem_filter.mp hi).2
  have ht' := (mem_filter.mp ht).2
  omega

theorem top_tail_union {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) :
    (topIndices hN O).image (topEmbed hN) ∪ tailIndices O = O := by
  rw [top_image]
  ext i
  simp only [tailIndices, mem_union, mem_filter]
  constructor
  · rintro (⟨hi,_⟩ | ⟨hi,_⟩) <;> exact hi
  · intro hi
    by_cases h10 : i.val < 10
    · exact Or.inl ⟨hi,h10⟩
    · exact Or.inr ⟨hi,by omega⟩

theorem top_card_le {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) :
    (topIndices hN O).card ≤ O.card := by
  rw [← card_image_of_injective _ (topEmbed_injective hN), top_image]
  exact card_filter_le _ _

theorem tail_card {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) :
    (tailIndices O).card = O.card - (topIndices hN O).card := by
  have h := card_union_of_disjoint (top_tail_disjoint hN O)
  rw [top_tail_union, card_image_of_injective _ (topEmbed_injective hN)] at h
  omega

theorem sum_top_tail {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (u : Fin N → ℝ) :
    (∑ i ∈ O, u i) = (∑ r ∈ topIndices hN O, u (topEmbed hN r)) + ∑ i ∈ tailIndices O, u i := by
  have h := sum_union (f := u) (top_tail_disjoint hN O)
  rw [top_tail_union, sum_image] at h
  · exact h
  · intro a _ b _ hab
    exact topEmbed_injective hN hab

theorem tail_sum_bound {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N))
    (u : Fin N → ℝ) (hu : Antitone u) :
    (∑ i ∈ tailIndices O, u i) ≤ (O.card-(topIndices hN O).card)*u (topEmbed hN 9) := by
  calc
    (∑ i ∈ tailIndices O, u i) ≤ ∑ _i ∈ tailIndices O, u (topEmbed hN 9) := by
      apply sum_le_sum
      intro i hi
      apply hu
      have h10 := (mem_filter.mp hi).2
      change (9 : ℕ) ≤ i.val
      omega
    _ = _ := by rw [sum_const, nsmul_eq_mul, tail_card hN O, Nat.cast_sub (top_card_le hN O)]

/-- The top-ten plus tail expression covers the full sum of a decreasing
sequence. This is the finite rank truncation used by the LP cover constraint. -/
theorem top_ten_sum_bound {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N))
    (u : Fin N → ℝ) (hu : Antitone u) :
    (∑ i ∈ O, u i) ≤ (∑ r ∈ topIndices hN O, u (topEmbed hN r)) +
      (O.card-(topIndices hN O).card)*u (topEmbed hN 9) := by
  rw [sum_top_tail hN O u]
  exact add_le_add le_rfl (tail_sum_bound hN O u hu)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TopTenSides -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

theorem top_high_image {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10) :
    ((topIndices hN O).filter (fun i => i < r)).image (topEmbed hN) =
      O.filter (fun e => e < topEmbed hN r) := by
  ext e
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨(mem_topIndices hN O i).mp (mem_filter.mp hi).1,
      (mem_filter.mp hi).2⟩
  · intro he
    obtain ⟨heO,her⟩ := mem_filter.mp he
    have he10 : e.val < 10 := lt_trans her r.isLt
    let i : Fin 10 := ⟨e.val,he10⟩
    have hi : topEmbed hN i = e := by apply Fin.ext; rfl
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨(mem_topIndices hN O i).mpr (hi.symm ▸ heO),her⟩,hi⟩

theorem top_low_tail_union {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10) :
    ((topIndices hN O).filter (fun i => r < i)).image (topEmbed hN) ∪ tailIndices O =
      O.filter (fun e => topEmbed hN r < e) := by
  ext e
  constructor
  · intro he
    rcases mem_union.mp he with ht | ht
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(mem_topIndices hN O i).mp (mem_filter.mp hi).1,
        (mem_filter.mp hi).2⟩
    · obtain ⟨heO,he10⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨heO,by change r.val < e.val; omega⟩
  · intro he
    obtain ⟨heO,hre⟩ := mem_filter.mp he
    by_cases he10 : e.val < 10
    · let i : Fin 10 := ⟨e.val,he10⟩
      have hi : topEmbed hN i = e := by apply Fin.ext; rfl
      exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨(mem_topIndices hN O i).mpr (hi.symm ▸ heO),hre⟩,hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heO,by omega⟩)

theorem sum_high_eq {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10) (g : Fin N → ℝ) :
    (∑ e ∈ O.filter (fun e => e < topEmbed hN r), g e) =
      ∑ i ∈ (topIndices hN O).filter (fun i => i < r), g (topEmbed hN i) := by
  rw [← top_high_image, sum_image]
  intro a _ b _ hab
  exact topEmbed_injective hN hab

theorem sum_low_eq {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10) (g : Fin N → ℝ) :
    (∑ e ∈ O.filter (fun e => topEmbed hN r < e), g e) =
      (∑ i ∈ (topIndices hN O).filter (fun i => r < i), g (topEmbed hN i)) +
        ∑ e ∈ tailIndices O, g e := by
  have hd : Disjoint (((topIndices hN O).filter (fun i => r < i)).image (topEmbed hN))
      (tailIndices O) :=
    (top_tail_disjoint hN O).mono_left (image_subset_image (filter_subset _ _))
  rw [← top_low_tail_union, sum_union hd, sum_image]
  intro a _ b _ hab
  exact topEmbed_injective hN hab

/-- The exact high-rank sum upper bound appearing in the two-pick LP. -/
theorem high_rank_sum_bound {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10)
    (g u : Fin N → ℝ) (hgu : ∀ e, g e ≤ u e) :
    (∑ e ∈ O.filter (fun e => e < topEmbed hN r), g e) ≤
      ∑ i ∈ (topIndices hN O).filter (fun i => i < r), u (topEmbed hN i) := by
  rw [sum_high_eq hN O r g]
  exact sum_le_sum (fun i _ => hgu _)

/-- The exact low-rank plus tail upper bound appearing in the two-pick LP. -/
theorem low_rank_sum_bound {N : ℕ} (hN : 10 ≤ N) (O : Finset (Fin N)) (r : Fin 10)
    (g u : Fin N → ℝ) (hgu : ∀ e, g e ≤ u e) (hu : Antitone u) :
    (∑ e ∈ O.filter (fun e => topEmbed hN r < e), g e) ≤
      (∑ i ∈ (topIndices hN O).filter (fun i => r < i), u (topEmbed hN i)) +
        (O.card-(topIndices hN O).card)*u (topEmbed hN 9) := by
  rw [sum_low_eq hN O r g]
  apply add_le_add (sum_le_sum (fun i _ => hgu _))
  exact (sum_le_sum (fun i _ => hgu i)).trans (tail_sum_bound hN O u hu)

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickPointBuilder -/
section
namespace SubmodularSecretary.GeneralEveryK

/-- Pack the four source LP blocks without changing their finite indexing. -/
def makeTwoPickPoint (t y X Y : Fin 10 → ℝ) (j : Fin 40) : ℝ :=
  let r : Fin 10 := ⟨j.val % 10, Nat.mod_lt _ (by decide)⟩
  match j.val / 10 with
  | 0 => t r
  | 1 => y r
  | 2 => X r
  | _ => Y r

@[simp] theorem tvar_makeTwoPickPoint (t y X Y : Fin 10 → ℝ) (r : Fin 10) :
    tvar (makeTwoPickPoint t y X Y) r = t r := by
  simp [tvar, blockIndex, makeTwoPickPoint, Nat.div_eq_of_lt r.isLt, Nat.mod_eq_of_lt r.isLt]

@[simp] theorem yvar_makeTwoPickPoint (t y X Y : Fin 10 → ℝ) (r : Fin 10) :
    yvar (makeTwoPickPoint t y X Y) r = y r := by
  have hd : (10+r.val)/10 = 1 := by omega
  have hm : (10+r.val)%10 = r.val := by omega
  simp [yvar, blockIndex, makeTwoPickPoint, hd, hm]

@[simp] theorem Xvar_makeTwoPickPoint (t y X Y : Fin 10 → ℝ) (r : Fin 10) :
    Xvar (makeTwoPickPoint t y X Y) r = X r := by
  have hd : (20+r.val)/10 = 2 := by omega
  have hm : (20+r.val)%10 = r.val := by omega
  simp [Xvar, blockIndex, makeTwoPickPoint, hd, hm]

@[simp] theorem Yvar_makeTwoPickPoint (t y X Y : Fin 10 → ℝ) (r : Fin 10) :
    Yvar (makeTwoPickPoint t y X Y) r = Y r := by
  have hd : (30+r.val)/10 = 3 := by omega
  have hm : (30+r.val)%10 = r.val := by omega
  simp [Yvar, blockIndex, makeTwoPickPoint, hd, hm]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RankedLPWitness -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

noncomputable def rankedLPPoint {N : ℕ} (hN : 10 ≤ N) (f : Objective N) (O : Finset (Fin N)) : TwoPickPoint :=
  makeTwoPickPoint
    (fun r => firstPhi f (topEmbed hN r) / f O)
    (fun r => insertionHarm f O (topEmbed hN r) / f O)
    (fun r => (∑ e ∈ O.filter (fun e => e < topEmbed hN r), firstGain f (topEmbed hN r) e) / f O)
    (fun r => (∑ e ∈ O.filter (fun e => topEmbed hN r < e), firstGain f (topEmbed hN r) e) / f O)

theorem sum_sides_eq {N : ℕ} (O : Finset (Fin N)) (e : Fin N) (g : Fin N → ℝ) (hg : g e = 0) :
    (∑ x ∈ O.filter (fun x => x < e), g x) +
      (∑ x ∈ O.filter (fun x => e < x), g x) = ∑ x ∈ O, g x := by
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rcases lt_trichotomy x e with h | rfl | h
  · simp [h,lt_asymm h]
  · simp [hg]
  · simp [h,lt_asymm h]

/-- Complete deterministic feasibility of the source two-pick LP for an
objective whose labels are already ranked by singleton value. The witness
uses harm for all labels; this does not change any LP constraint. Stochastic
selection/class-gain bounds are separate from this theorem. -/
theorem rankedLPPoint_feasible {N : ℕ} (hN : 10 ≤ N) (k : ℕ) (hk : 1 ≤ k)
    (f : Objective N) (hf : Submodular f) (hn : Nonnegative f)
    (hsort : Antitone (fun e => f {e})) (O : Finset (Fin N))
    (hOk : O.card = k) (hopt : f O = optimum k f) (hW : 0 < f O) :
    TwoPickFeasible k (topIndices hN O) (rankedLPPoint hN f O) := by
  have hphi (e : Fin N) : firstPhi f e ≤ f O := by
    rw [hopt]
    exact firstPhi_le_optimum k hk f e
  have hanti := firstPhi_antitone f hsort
  have hupper (e : Fin N) (C : Finset (Fin N)) (hC : C.card ≤ k) :
      (∑ x ∈ C, firstGain f e x) ≤ (k : ℝ)*f O := by
    calc
      (∑ x ∈ C, firstGain f e x) ≤ ∑ _x ∈ C, f O :=
        sum_le_sum (fun x _ => (firstGain_le_phi f hf hn e x).trans (hphi x))
      _ = (C.card : ℝ)*f O := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (k : ℝ)*f O := mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hW.le
  constructor <;> simp only [rankedLPPoint, tvar_makeTwoPickPoint, yvar_makeTwoPickPoint,
    Xvar_makeTwoPickPoint, Yvar_makeTwoPickPoint]
  · intro r
    exact div_nonneg (firstPhi_nonnegative f hn _) hW.le
  · intro r
    exact (div_le_one hW).mpr (hphi _)
  · intro r
    apply div_le_div_of_nonneg_right _ hW.le
    apply hanti
    change r.val ≤ r.val+1
    omega
  · have hO : O.Nonempty := card_pos.mp (by omega)
    have hcov := (firstPhi_cover f hf hn O hO).trans (top_ten_sum_bound hN O (firstPhi f) hanti)
    rw [hOk] at hcov
    have hdiv : (1 : ℝ) ≤ ((∑ r ∈ topIndices hN O, firstPhi f (topEmbed hN r)) +
        ((k : ℝ)-(topIndices hN O).card)*firstPhi f (topEmbed hN 9))/f O :=
      (le_div_iff₀ hW).mpr (by simpa using hcov)
    simpa only [add_div, sum_div, mul_div_assoc] using hdiv
  · intro r
    exact div_nonneg (le_max_right _ _) hW.le
  · intro r hr
    rw [insertionHarm_of_mem f O _ ((mem_topIndices hN O r).mp hr), zero_div]
  · have hh := insertionHarm_sum f hf hn O ((univ : Finset (Fin 10)).image (topEmbed hN))
    rw [sum_image] at hh
    · have hdiv := (div_le_one hW).mpr hh
      simpa only [sum_div] using hdiv
    · intro a _ b _ hab
      exact topEmbed_injective hN hab
  · intro r
    exact div_nonneg (sum_nonneg (fun x _ => firstGain_nonnegative f _ x)) hW.le
  · intro r
    apply (div_le_iff₀ hW).mpr
    apply hupper
    exact (card_filter_le _ _).trans hOk.le
  · intro r
    exact div_nonneg (sum_nonneg (fun x _ => firstGain_nonnegative f _ x)) hW.le
  · intro r
    apply (div_le_iff₀ hW).mpr
    apply hupper
    exact (card_filter_le _ _).trans hOk.le
  · intro r
    have hg := firstGain_constraint f hf O (topEmbed hN r)
    rw [← sum_sides_eq O (topEmbed hN r) (firstGain f (topEmbed hN r)) (firstGain_self f _)] at hg
    have hd := (le_div_iff₀ hW).mpr (show (1 : ℝ)*f O ≤ _ by simpa using hg)
    simpa only [add_div] using hd
  · intro r
    have hh := high_rank_sum_bound hN O r (firstGain f (topEmbed hN r)) (firstPhi f)
      (firstGain_le_phi f hf hn _)
    have hd := div_le_div_of_nonneg_right hh hW.le
    simpa only [sum_div] using hd
  · intro r
    have hh := low_rank_sum_bound hN O r (firstGain f (topEmbed hN r)) (firstPhi f)
      (firstGain_le_phi f hf hn _) hanti
    rw [hOk] at hh
    have hd := div_le_div_of_nonneg_right hh hW.le
    simpa only [add_div, sum_div, mul_div_assoc] using hd

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RankedLPBound -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The unnormalized first/second-gain linear expression in the paper's
LP transport proof. The probability-to-expectation inequality is separate. -/
noncomputable def rankedGainExpression {N : ℕ} (hN : 10 ≤ N) (k : ℕ)
    (f : Objective N) (O : Finset (Fin N)) (p : Fin 10 → ℝ)
    (alpha beta : Fin 10 → ℕ → ℕ → ℝ) : ℝ :=
  let I := topIndices hN O
  ∑ r : Fin 10, (
    p r*firstPhi f (topEmbed hN r) +
    alpha r (k-if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card *
      (∑ e ∈ O.filter (fun e => e < topEmbed hN r), firstGain f (topEmbed hN r) e) +
    beta r (k-if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card *
      (∑ e ∈ O.filter (fun e => topEmbed hN r < e), firstGain f (topEmbed hN r) e))

/-- Complete deterministic LP reduction for ranked labels: any certified
lower bound for every source LP bounds the actual submodular gain expression.
No stochastic lower bound is hidden in the premises. -/
theorem rankedGainExpression_lower {N : ℕ} (hN : 10 ≤ N) (k : ℕ) (hk : 1 ≤ k)
    (f : Objective N) (hf : Submodular f) (hn : Nonnegative f)
    (hsort : Antitone (fun e => f {e})) (O : Finset (Fin N))
    (hOk : O.card = k) (hopt : f O = optimum k f) (hW : 0 < f O)
    (p : Fin 10 → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ) (rho : ℝ)
    (hLP : TwoPickLPBounds k p alpha beta rho) :
    rho * optimum k f ≤ rankedGainExpression hN k f O p alpha beta := by
  have hI : (topIndices hN O).card ≤ k := (top_card_le hN O).trans hOk.le
  have hp := hLP (topIndices hN O) hI (rankedLPPoint hN f O)
    (rankedLPPoint_feasible hN k hk f hf hn hsort O hOk hopt hW)
  have heq : twoPickObjective k (topIndices hN O) p alpha beta (rankedLPPoint hN f O) =
      rankedGainExpression hN k f O p alpha beta / f O := by
    simp only [twoPickObjective, rankedLPPoint, rankedGainExpression,
      tvar_makeTwoPickPoint, Xvar_makeTwoPickPoint, Yvar_makeTwoPickPoint,
      sum_div, add_div, mul_div_assoc]
  rw [heq] at hp
  have hb := (le_div_iff₀ hW).mp hp
  simpa only [hopt] using hb

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.ObjectiveRelabel -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

def relabelObjective {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) : Objective N :=
  fun S => f (S.image e)

theorem relabel_nonnegative {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N))
    (hn : Nonnegative f) : Nonnegative (relabelObjective f e) := fun S => hn _

theorem relabel_submodular {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N))
    (hf : Submodular f) : Submodular (relabelObjective f e) := by
  intro S T
  simpa only [relabelObjective, image_union, image_inter S T e.injective] using
    hf (S.image e) (T.image e)

theorem relabel_optimum {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) (k : ℕ) :
    optimum k (relabelObjective f e) = optimum k f := by
  apply le_antisymm
  · unfold optimum
    apply sup'_le
    intro S hS
    exact le_optimum k f (S.image e) ((card_image_le).trans (mem_filter.mp hS).2)
  · unfold optimum
    apply sup'_le
    intro S hS
    change f S ≤ optimum k (relabelObjective f e)
    have hb := le_optimum k (relabelObjective f e) (S.image e.symm)
      ((card_image_le).trans (mem_filter.mp hS).2)
    simpa [relabelObjective, image_image] using hb

theorem relabel_inverse_value {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    relabelObjective f e (S.image e.symm) = f S := by
  simp [relabelObjective, image_image]

/-- Every objective admits a singleton-value ranking. Ties may be resolved
by the deterministic order used by the round-1 ranking construction. -/
theorem exists_ranked_relabel {N : ℕ} (f : Objective N) :
    ∃ e : Equiv.Perm (Fin N), Antitone (fun i => relabelObjective f e {i}) := by
  obtain ⟨e,he⟩ := exists_value_ranking (fun i => f {i})
  exact ⟨e,by simpa only [relabelObjective, image_singleton, Function.comp_def] using he⟩

/-- The deterministic LP reduction applies to every objective after explicit
relabeling; optimum, feasibility and nonnegative submodularity are preserved.
This theorem concerns the gain expression, not yet the algorithm expectation. -/
theorem exists_relabel_gain_lower {N : ℕ} (hN : 10 ≤ N) (k : ℕ) (hk : 1 ≤ k)
    (f : Objective N) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin N)) (hOk : O.card = k) (hopt : f O = optimum k f) (hW : 0 < f O)
    (p : Fin 10 → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ) (rho : ℝ)
    (hLP : TwoPickLPBounds k p alpha beta rho) :
    ∃ e : Equiv.Perm (Fin N),
      Antitone (fun i => relabelObjective f e {i}) ∧
      rho * optimum k f ≤ rankedGainExpression hN k (relabelObjective f e) (O.image e.symm) p alpha beta := by
  obtain ⟨e,he⟩ := exists_ranked_relabel f
  refine ⟨e,he,?_⟩
  have hb := rankedGainExpression_lower hN k hk (relabelObjective f e)
    (relabel_submodular f e hf) (relabel_nonnegative f e hn) he (O.image e.symm)
    (by simpa [card_image_of_injective _ e.symm.injective] using hOk)
    (by simpa only [relabel_inverse_value,relabel_optimum] using hopt)
    (by simpa only [relabel_inverse_value] using hW) p alpha beta rho hLP
  simpa only [relabel_optimum] using hb

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RelabelGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

@[simp] theorem firstPhi_relabel {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) (z : Fin N) :
    firstPhi (relabelObjective f e) z = firstPhi f (e z) := by
  simp [firstPhi, relabelObjective]

theorem firstBase_relabel_image {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) (z : Fin N) :
    (firstBase (relabelObjective f e) z).image e = firstBase f (e z) := by
  simp only [firstBase, relabelObjective, image_empty, image_singleton]
  split <;> simp

@[simp] theorem firstGain_relabel {N : ℕ} (f : Objective N) (e : Equiv.Perm (Fin N)) (z x : Fin N) :
    firstGain (relabelObjective f e) z x = firstGain f (e z) (e x) := by
  unfold firstGain
  rw [firstPhi_relabel]
  change max (f ((insert x (firstBase (relabelObjective f e) z)).image e) - _) 0 = _
  rw [image_insert, firstBase_relabel_image]

theorem singletonPriority_relabel_antitone (n : ℕ) (f : Objective (n+24)) :
    Antitone (fun i => relabelObjective f (priorityRanking (n+24) (twoPickSingletonPriority n f)) {i}) := by
  intro i j hij
  have h := priorityRanking_antitone (n+24) (twoPickSingletonPriority n f) hij
  have hh := (Prod.Lex.toLex_le_toLex'.mp h).1
  simpa only [relabelObjective, image_singleton] using hh

theorem sides_disjoint {N : ℕ} (O : Finset (Fin N)) (z : Fin N) :
    Disjoint (O.filter (fun d => d < z)) (O.filter (fun d => z < d)) := by
  apply disjoint_left.mpr
  intro d hd hl
  exact lt_asymm (mem_filter.mp hd).2 (mem_filter.mp hl).2

theorem sides_union {N : ℕ} (O : Finset (Fin N)) (z : Fin N) :
    O.filter (fun d => d < z) ∪ O.filter (fun d => z < d) = O.erase z := by
  ext d
  simp only [mem_union, mem_filter, mem_erase]
  constructor
  · rintro (⟨h,hlt⟩ | ⟨h,hlt⟩)
    · exact ⟨ne_of_lt hlt,h⟩
    · exact ⟨ne_of_gt hlt,h⟩
  · rintro ⟨hne,h⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨h,hlt⟩
    · exact Or.inr ⟨h,hlt⟩

theorem sides_card {N : ℕ} (O : Finset (Fin N)) (z : Fin N) :
    (O.filter (fun d => d < z)).card+(O.filter (fun d => z < d)).card =
      O.card-if z ∈ O then 1 else 0 := by
  rw [← card_union_of_disjoint (sides_disjoint O z), sides_union]
  by_cases hz : z ∈ O
  · simp [hz]
  · simp [hz]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RankedActualClassGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- The original LP's high/low sums are bounded by the actual second-kernel
gain on the matching first-pick event, after canonical singleton relabeling. -/
theorem ranked_actual_class_gain (n k : ℕ) (theta : List ℝ) (ht : ValidSchedule theta)
    (f : Objective n) (O : Finset (Fin (n+24))) (hOk : O.card = k) (r : Fin 10)
    (q : ℕ → ℕ → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ)
    (hc : TwoPickClassHypotheses k q alpha beta)
    (hq : ∀ h : Fin 10, ∀ j : Fin 20, q h j ≤ twoPickQKernel theta h j) :
    let hN : 10 ≤ n+24 := by omega
    let e := priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))
    let F := relabelObjective (virtualExtension 24 f) e
    let I := topIndices hN O
    alpha r (k-if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card *
      (∑ d ∈ O.filter (fun d => d < topEmbed hN r), firstGain F (topEmbed hN r) d) +
    beta r (k-if r ∈ I then 1 else 0) (I.filter (fun i => i < r)).card *
      (∑ d ∈ O.filter (fun d => topEmbed hN r < d), firstGain F (topEmbed hN r) d) ≤
    ∑ x : Fin (n+24), jointKernelWeight n theta f (e (topEmbed hN r)) x *
      firstGain (virtualExtension 24 f) (e (topEmbed hN r)) x := by
  classical
  dsimp only
  let hN : 10 ≤ n+24 := by omega
  let e := priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))
  let a := topEmbed hN r
  let H := O.filter (fun d => d < a)
  let L := O.filter (fun d => a < d)
  have hcardH : (H.image e).card = H.card := card_image_of_injective _ e.injective
  have hcardL : (L.image e).card = L.card := card_image_of_injective _ e.injective
  have hdis : Disjoint (H.image e) (L.image e) := by
    apply disjoint_left.mpr
    intro d hd hl
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    obtain ⟨b,hb,he⟩ := mem_image.mp hl
    have he' := e.injective he
    subst b
    exact disjoint_left.mp (sides_disjoint O _) ha hb
  have hhigh : H.image e ⊆ univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) (e a) <
      twoPickSingletonPriority n (virtualExtension 24 f) d) := by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_univ _, priorityRanking_strictAnti (n+24) _
      (twoPickSingletonPriority_injective n _) (mem_filter.mp hb).2⟩
  have hcount : (univ.filter (fun d => twoPickSingletonPriority n (virtualExtension 24 f) (e a) <
      twoPickSingletonPriority n (virtualExtension 24 f) d)).card = r.val :=
    priorityRanking_above_card (n+24) _ (twoPickSingletonPriority_injective n _) a
  have hsize : (H.image e).card+(L.image e).card = k-1 ∨ (H.image e).card+(L.image e).card = k := by
    rw [hcardH,hcardL,sides_card O a,hOk]
    by_cases ha : a ∈ O <;> simp [ha]
  have hb := actual_class_gain n k theta ht f (e a) r (H.image e) (L.image e)
    hdis hhigh hcount hsize q alpha beta hc hq
  have hhighCard : H.card = ((topIndices hN O).filter (fun i => i < r)).card := by
    change (O.filter (fun d => d < topEmbed hN r)).card = _
    rw [← top_high_image hN O r, card_image_of_injective _ (topEmbed_injective hN)]
  have htotal : H.card+L.card = k-if r ∈ topIndices hN O then 1 else 0 := by
    rw [sides_card O a,hOk]
    simp only [mem_topIndices, a]
  have hsum (S : Finset (Fin (n+24))) :
      (∑ x ∈ S.image e, firstGain (virtualExtension 24 f) (e a) x) =
        ∑ d ∈ S, firstGain (relabelObjective (virtualExtension 24 f) e) a d := by
    rw [sum_image]
    · simp only [firstGain_relabel]
    · exact fun d hd b hb he => e.injective he
  rw [hcardH,hcardL,htotal,hhighCard,hsum H,hsum L] at hb
  exact hb

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.RankedExpectedGain -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

noncomputable def firstEventExpectedGain (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (z : Fin (n+24)) : ℝ :=
  (∫ times, timestampFirstIndicator n k theta f z times ∂uniformClocks (n+24)) * firstPhi (virtualExtension 24 f) z +
    ∑ x : Fin (n+24), (∫ times, timestampJointIndicator n k theta f z x times ∂uniformClocks (n+24)) *
      firstGain (virtualExtension 24 f) z x

theorem firstEventExpectedGain_nonnegative (n k : ℕ) (theta : List ℝ) (f : Objective n)
    (hn : Nonnegative f) (z : Fin (n+24)) : 0 ≤ firstEventExpectedGain n k theta f z := by
  apply add_nonneg
  · exact mul_nonneg (integral_nonneg (fun times => (timestampFirstIndicator_bounds n k theta f z times).1))
      (firstPhi_nonnegative _ (virtualExtension_nonnegative 24 f hn) z)
  · apply sum_nonneg
    intro x hx
    exact mul_nonneg (integral_nonneg (fun times => (timestampJointIndicator_bounds n k theta f z x times).1))
      (firstGain_nonnegative _ _ _)

theorem sum_fin_injection_le {N M : ℕ} (e : Fin M → Fin N) (he : Function.Injective e)
    (g : Fin N → ℝ) (hg : ∀ x, 0 ≤ g x) : (∑ i : Fin M, g (e i)) ≤ ∑ x : Fin N, g x := by
  rw [← sum_image (fun a ha b hb h => he h)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x hx hne => hg x)

/-- The complete ranked LP gain expression is now bounded by the actual
algorithm expectation, without any stochastic transport assumption. -/
theorem rankedGainExpression_expected_lower (n k : ℕ) (hk : 2 ≤ k) (theta : List ℝ)
    (ht : ValidSchedule theta) (f : Objective n) (hn : Nonnegative f)
    (O : Finset (Fin (n+24))) (hOk : O.card = k)
    (p : Fin 10 → ℝ) (q : ℕ → ℕ → ℝ) (alpha beta : Fin 10 → ℕ → ℕ → ℝ)
    (hp : ∀ r, p r ≤ twoPickPKernel theta r)
    (hc : TwoPickClassHypotheses k q alpha beta)
    (hq : ∀ h : Fin 10, ∀ j : Fin 20, q h j ≤ twoPickQKernel theta h j) :
    let hN : 10 ≤ n+24 := by omega
    let e := priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))
    rankedGainExpression hN k (relabelObjective (virtualExtension 24 f) e) O p alpha beta ≤
      expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k (virtualExtension 24 f) := by
  classical
  dsimp only
  let hN : 10 ≤ n+24 := by omega
  let e := priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))
  have hsum : (∑ r : Fin 10, firstEventExpectedGain n k theta f (e (topEmbed hN r))) ≤
      expectedValue (uniformClocks (n+24)) (twoPickPolicy n theta).compile k (virtualExtension 24 f) :=
    (sum_fin_injection_le (fun r => e (topEmbed hN r)) (e.injective.comp (topEmbed_injective hN))
      (firstEventExpectedGain n k theta f) (firstEventExpectedGain_nonnegative n k theta f hn)).trans
      (twoPick_expected_gain_lower n k hk theta f hn)
  apply le_trans _ hsum
  unfold rankedGainExpression
  apply sum_le_sum
  intro r hr
  rw [add_assoc, firstPhi_relabel]
  apply add_le_add
  · have hfirst := firstPick_ranked_probability_lower n k theta f ht (topEmbed hN r)
    have hp' : p r ≤ twoPickPKernel theta (topEmbed hN r).val := hp r
    exact mul_le_mul_of_nonneg_right (hp'.trans hfirst)
      (firstPhi_nonnegative _ (virtualExtension_nonnegative 24 f hn) _)
  · exact (ranked_actual_class_gain n k theta ht f O hOk r q alpha beta hc hq).trans
      (sum_le_sum (fun x hx => jointKernelWeight_gain_lower n k hk theta f ht (e (topEmbed hN r)) x))

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.MinimalOptimum -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- An optimum of minimum cardinality is inclusion-minimal: deleting any
member strictly reduces value. No normalization or monotonicity is assumed. -/
theorem exists_minimal_optimum {n : ℕ} (k : ℕ) (f : Objective n) :
    ∃ O : Finset (Fin n), O.card ≤ k ∧ f O = optimum k f ∧
      ∀ e ∈ O, f (O.erase e) < f O := by
  classical
  have hex : ∃ m : ℕ, ∃ O : Finset (Fin n), O.card = m ∧ O.card ≤ k ∧ f O = optimum k f := by
    obtain ⟨O,hk,ho⟩ := exists_optimum_value k f
    exact ⟨O.card,O,rfl,hk,ho⟩
  obtain ⟨O,hcard,hk,ho⟩ := Nat.find_spec hex
  refine ⟨O,hk,ho,?_⟩
  intro e he
  have hle : f (O.erase e) ≤ optimum k f :=
    le_optimum k f (O.erase e) ((card_erase_le).trans hk)
  rw [← ho] at hle
  apply lt_of_le_of_ne hle
  intro heq
  have hsmall : (O.erase e).card < Nat.find hex := by
    rw [← hcard]
    exact card_erase_lt_of_mem he
  exact Nat.find_min hex hsmall ⟨O.erase e,rfl,(card_erase_le).trans hk,heq.trans ho⟩

/-- Every real member of a minimum-cardinality optimum is proper. This
supplies the nonnormalized singleton condition used by the two-pick LP. -/
theorem exists_proper_optimum {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f) :
    ∃ O : Finset (Fin n), O.card ≤ k ∧ f O = optimum k f ∧
      ∀ e ∈ O, f ∅ < f {e} := by
  obtain ⟨O,hk,ho,hm⟩ := exists_minimal_optimum k f
  exact ⟨O,hk,ho,fun e he => optimal_member_proper hf O e he (hm e he)⟩

/-- Erasing virtual labels and then re-embedding restores a set containing
only real labels. -/
theorem image_realPart_of_real {n v : ℕ} (S : Finset (Fin (n+v)))
    (hS : ∀ e ∈ S, e.val < n) : (realPart n v S).image (Fin.castAdd v) = S := by
  ext e
  constructor
  · intro he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_realPart S i).mp hi
  · intro he
    let i : Fin n := ⟨e.val,hS e he⟩
    have hi : Fin.castAdd v i = e := by apply Fin.ext; rfl
    exact mem_image.mpr ⟨i,(mem_realPart S i).mpr (hi.symm ▸ he),hi⟩

theorem realPart_card_of_real {n v : ℕ} (S : Finset (Fin (n+v)))
    (hS : ∀ e ∈ S, e.val < n) : (realPart n v S).card = S.card := by
  rw [← card_image_of_injective _ (Fin.castAdd_injective n v), image_realPart_of_real S hS]

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.PaddedOptimum -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset

/-- An optimum can be padded to exactly k labels using ignored virtual
labels; every real member remains proper. This is the O construction in the
proof of ek:thm-twopick-lp, with no normalization assumption. -/
theorem exists_padded_proper_optimum {n v : ℕ} (k : ℕ) (hkv : k ≤ v)
    (f : Objective n) (hf : Submodular f) :
    ∃ O : Finset (Fin (n+v)), O.card = k ∧
      virtualExtension v f O = optimum k f ∧
      ∀ e ∈ O, e.val < n → virtualExtension v f ∅ < virtualExtension v f {e} := by
  classical
  obtain ⟨A,hAk,hAf,hproper⟩ := exists_proper_optimum k f hf
  obtain ⟨V,hVsub,hVcard⟩ := exists_subset_card_eq
    (show k-A.card ≤ (univ : Finset (Fin v)).card by simpa using (Nat.sub_le k A.card).trans hkv)
  let R := A.image (Fin.castAdd v)
  let W := V.image (Fin.natAdd n)
  have hdis : Disjoint R W := by
    apply disjoint_left.mpr
    intro e heR heW
    obtain ⟨a,_,ha⟩ := mem_image.mp heR
    obtain ⟨b,_,hb⟩ := mem_image.mp heW
    have hval := congrArg Fin.val (ha.trans hb.symm)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hW : realPart n v W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hi' := (mem_realPart W i).mp hi
    obtain ⟨j,_,hj⟩ := mem_image.mp hi'
    have hv := congrArg Fin.val hj
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    omega
  have hR : realPart n v R = A := realPart_image v A
  refine ⟨R ∪ W, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis]
    have hcR : R.card = A.card := card_image_of_injective _ (Fin.castAdd_injective n v)
    have hcW : W.card = V.card := card_image_of_injective _ (Fin.natAdd_injective v n)
    rw [hcR,hcW,hVcard]
    omega
  · simpa only [virtualExtension, realPart_union, hR, hW, union_empty] using hAf
  · intro e he hen
    rcases mem_union.mp he with heR | heW
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp heR
      have hsing : realPart n v {Fin.castAdd v i} = {i} := by
        simpa using realPart_real_insert (∅ : Finset (Fin (n+v))) i
      simpa only [virtualExtension, realPart_empty, hsing] using hproper i hi
    · obtain ⟨i,_,hi⟩ := mem_image.mp heW
      have hv := congrArg Fin.val hi
      simp only [Fin.val_natAdd] at hv
      omega

end SubmodularSecretary.GeneralEveryK
end

/-! ## GeneralEveryK.TwoPickTransport -/
section
namespace SubmodularSecretary.GeneralEveryK
open Finset MeasureTheory

/-- `ek:thm-twopick-lp`: the complete stochastic transport from every source
LP bound to the actual TwoPick expectation. The proof uses the actual P/Q
events, frozen-gain decomposition, class inequality, and deterministic LP
witness. No probability or execution hypothesis remains. -/
theorem twoPickLPTransport : TwoPickLPTransport := by
  intro k hk theta ht p q alpha beta rho hp hq hc hLP n hkn f hn hf
  have hk2 : 2 ≤ k := by rcases hk with rfl | rfl <;> omega
  by_cases hW : 0 < optimum k f
  · obtain ⟨O,hOk,hOval,hproper⟩ := exists_padded_proper_optimum (v := 24) k
      (by rcases hk with rfl | rfl <;> omega) f hf
    let e := priorityRanking (n+24) (twoPickSingletonPriority n (virtualExtension 24 f))
    let F := relabelObjective (virtualExtension 24 f) e
    let O' := O.image e.symm
    have hO' : O'.card = k := by simpa only [O', card_image_of_injective _ e.symm.injective] using hOk
    have hopt : F O' = optimum k F := by
      rw [show F O' = virtualExtension 24 f O from relabel_inverse_value _ e O,
        relabel_optimum, virtualExtension_optimum]
      exact hOval
    have hpos : 0 < F O' := by
      rw [show F O' = virtualExtension 24 f O from relabel_inverse_value _ e O, hOval]
      exact hW
    have hb := rankedGainExpression_lower (by omega : 10 ≤ n+24) k (by omega) F
      (relabel_submodular _ e (virtualExtension_submodular 24 f hf))
      (relabel_nonnegative _ e (virtualExtension_nonnegative 24 f hn))
      (singletonPriority_relabel_antitone n (virtualExtension 24 f)) O' hO' hopt hpos p alpha beta rho hLP
    have hb' : rho * optimum k f ≤ rankedGainExpression (by omega : 10 ≤ n+24) k F O' p alpha beta := by
      simpa only [F, relabel_optimum, virtualExtension_optimum] using hb
    exact hb'.trans (rankedGainExpression_expected_lower n k hk2 theta ht f hn O' hO' p q alpha beta
      (fun r => (hp r).2) hc (fun h j => (hq h j).2))
  · have he : optimum k f = 0 := le_antisymm (not_lt.mp hW) (optimum_nonnegative k f hn)
    rw [he, mul_zero, twoPick_expectedValue_timestamps]
    exact integral_nonneg (fun times => hn _)

end SubmodularSecretary.GeneralEveryK
end
