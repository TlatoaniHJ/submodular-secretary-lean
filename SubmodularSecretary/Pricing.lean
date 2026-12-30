import Model
import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.Model

/-! ## CoordinateFubini -/
section
/-! Explicit coordinate splitting of the official probability space. The
removed pair consists of one fixed element's timestamp and private coin. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)
noncomputable def coordinateLaw (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ => unitLaw.prod unitLaw)

instance unitLaw_probability : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩
instance coordinateLaw_probability (n : ℕ) : IsProbabilityMeasure (coordinateLaw n) := by
  unfold coordinateLaw
  infer_instance

noncomputable def splitPricingSeed {n : ℕ} (i : Fin (n+1)) :
    PricingSeed (n+1) ≃ᵐ (Fin n → ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n+1))).symm |>.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ × ℝ) i).trans
      MeasurableEquiv.prodComm)

theorem splitPricingSeed_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (splitPricingSeed i) (pricingLaw (n+1))
      ((coordinateLaw n).prod (unitLaw.prod unitLaw)) := by
  have h₁ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n+1))
    (fun _ => unitLaw) (fun _ => unitLaw)).symm
  have h₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw.prod unitLaw) i
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodComm : (ℝ × ℝ) × (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ × ℝ) × (ℝ × ℝ))
      ((unitLaw.prod unitLaw).prod (coordinateLaw n))
      ((coordinateLaw n).prod (unitLaw.prod unitLaw)) := Measure.measurePreserving_swap
  exact h₁.trans (h₂.trans h₃)

/-- Fubini isolates exactly the two private coordinates used by deletion. -/
theorem pricing_integral_split {n : ℕ} (i : Fin (n+1)) (F : PricingSeed (n+1) → ℝ)
    (hF : Integrable F (pricingLaw (n+1))) :
    (∫ seed, F seed ∂pricingLaw (n+1)) =
      ∫ rest, ∫ pair, F ((splitPricingSeed i).symm (rest,pair))
        ∂unitLaw.prod unitLaw ∂coordinateLaw n := by
  have hp := (splitPricingSeed_preserving i).symm
  have hi : Integrable (fun x => F ((splitPricingSeed i).symm x))
      ((coordinateLaw n).prod (unitLaw.prod unitLaw)) :=
    (hp.integrable_comp hF.aestronglyMeasurable).mpr hF
  rw [← hp.integral_comp' F, integral_prod _ hi]

end SubmodularSecretary
end

/-! ## UniformCoordinates -/
section
/-! Fubini for a head coordinate and the remaining independent uniforms. -/
namespace SubmodularSecretary
open MeasureTheory

instance uniformClocks_isProbability (n : ℕ) : IsProbabilityMeasure (uniformClocks n) := by
  change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => unitLaw))
  infer_instance

theorem uniform_integral_cons (n : ℕ) (F : (Fin (n+1) → ℝ) → ℝ)
    (hF : Integrable F (uniformClocks (n+1))) :
    (∫ times, F times ∂uniformClocks (n+1)) =
      ∫ t, ∫ rest, F (Fin.cons t rest) ∂uniformClocks n ∂unitLaw := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) 0).symm
  have hi : Integrable (fun x => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm x))
      (unitLaw.prod (uniformClocks n)) :=
    (hp.integrable_comp hF.aestronglyMeasurable).mpr hF
  have h := hp.integral_comp' F
  dsimp only [uniformClocks, unitLaw] at h hi ⊢
  rw [integral_prod _ hi] at h
  symm
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.insertNth_zero, cast_eq] using h

end SubmodularSecretary
end

/-! ## PricingObservations -/
section
/-! Oracle locality for the deterministic deletion analysis. Full-objective
observations are used only to describe the analysis transition; the implemented
online policy receives the masked observed-subset oracle. -/
namespace SubmodularSecretary
open Finset

def objectiveObservation {n : ℕ} (f : Objective n) (seen : Finset (Fin n)) (i : Fin n) : Observation n :=
  ⟨seen, ∅, i, fun S => f S.val⟩

@[simp] theorem objectiveObservation_value {n : ℕ} (f : Objective n) (seen S : Finset (Fin n))
    (i : Fin n) (hS : S ⊆ seen) : (objectiveObservation f seen i).value S = f S := by
  simp only [Observation.value, objectiveObservation, inter_eq_left.mpr hS]

/-- Every set tested by historical eligibility has already been observed. -/
def HistoryObserved {n : ℕ} (q : PricingMemory n) (seen : Finset (Fin n)) : Prop :=
  q.current.accepted ⊆ seen ∧ ∀ event ∈ q.history, event.2.accepted ⊆ seen

theorem snapshotAt_observed {n : ℕ} (q : PricingMemory n) (seen : Finset (Fin n))
    (h : HistoryObserved q seen) (u : ℝ) : (snapshotAt q u).accepted ⊆ seen := by
  unfold snapshotAt
  cases hf : q.history.find? (fun event => decide (event.1 ≤ u)) with
  | none => simpa only [hf, Option.getD_none] using h.1
  | some event =>
    simp only [Option.getD_some]
    exact h.2 event (List.mem_of_find?_eq_some hf)

/-- Extra revealed but rejected labels do not affect a hypothetical test. -/
theorem eligible_objectiveObservation {n : ℕ} (f : Objective n) (seen : Finset (Fin n))
    (i : Fin n) (hi : i ∈ seen) (q : PriceSnapshot n) (hq : q.accepted ⊆ seen) (k : ℕ) (u : ℝ) :
    eligible k (objectiveObservation f seen i) q u ↔
      eligible k (objectiveObservation f univ i) q u := by
  have hsingleton : ({i} : Finset (Fin n)) ⊆ seen := singleton_subset_iff.mpr hi
  have hinsert : insert i q.accepted ⊆ seen := insert_subset hi hq
  simp only [eligible, objectiveObservation, Observation.value,
    inter_eq_left.mpr hsingleton, inter_eq_left.mpr hinsert, inter_univ]

/-- Retrospective exposure is also unchanged by extra revealed labels. -/
theorem exposure_objectiveObservation {n : ℕ} (f : Objective n) (seen : Finset (Fin n))
    (i : Fin n) (hi : i ∈ seen) (q : PricingMemory n) (hq : HistoryObserved q seen) (k : ℕ) (t : ℝ) :
    exposure k (objectiveObservation f seen i) q t =
      exposure k (objectiveObservation f univ i) q t := by
  unfold exposure
  apply intervalIntegral.integral_congr
  intro u _
  have h := eligible_objectiveObservation f seen i hi _ (snapshotAt_observed q seen hq u) k u
  by_cases he : eligible k (objectiveObservation f seen i) (snapshotAt q u) u
  · simp only [if_pos he, if_pos (h.mp he)]
  · have he' : ¬eligible k (objectiveObservation f univ i) (snapshotAt q u) u := fun hh => he (h.mpr hh)
    simp only [if_neg he, if_neg he']

/-- The actual transition uses the observed oracle. On a valid history it
agrees with the analysis transition, which is independent of rejected labels. -/
theorem pricingStepAt_objectiveObservation {n : ℕ} (f : Objective n) (seen : Finset (Fin n))
    (i : Fin n) (hi : i ∈ seen) (q : PricingMemory n) (hq : HistoryObserved q seen)
    (k : ℕ) (rawTime coin : ℝ) :
    pricingStepAt n k rawTime coin q.current q.history q.resets (objectiveObservation f seen i) =
      pricingStepAt n k rawTime coin q.current q.history q.resets (objectiveObservation f univ i) := by
  classical
  have hs : (objectiveObservation f seen i).value {i} = f {i} :=
    objectiveObservation_value f seen _ i (singleton_subset_iff.mpr hi)
  have hv : (objectiveObservation f seen i).value (insert i q.current.accepted) =
      f (insert i q.current.accepted) := objectiveObservation_value f seen _ i (insert_subset hi hq.1)
  have he (t : ℝ) := eligible_objectiveObservation f seen i hi q.current hq.1 k t
  have hx (t : ℝ) := exposure_objectiveObservation f seen i hi
    (⟨[], fun _ => 0, q.current, q.history, q.resets⟩ : PricingMemory n) hq k t
  unfold pricingStepAt
  simp only [show (objectiveObservation f seen i).current = i from rfl,
    show (objectiveObservation f univ i).current = i from rfl,
    hs, hv, objectiveObservation_value f univ _ i (subset_univ _), he, hx]

end SubmodularSecretary
end

/-! ## PricingInvariants -/
section
/-! Deterministic invariants of the exact implemented pricing transition. -/
namespace SubmodularSecretary
open Finset

/-- A pricing transition adds exactly the current item on an acceptance and
never removes an accepted item, including at an epoch reset. -/
theorem pricingStepAt_accepted {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    let out := pricingStepAt n k rawTime coin current history resets o
    out.1.1.accepted = if out.2 then insert o.current current.accepted else current.accepted := by
  classical
  unfold pricingStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp_all [eligible]
  all_goals exfalso; linarith

/-- Every state stored in the history is an already observed accepted set. -/
theorem timedPricingStep_observed {n : ℕ} (k : ℕ) (q : PricingMemory n) (rawTime : ℝ)
    (o : Observation n) (seen : Finset (Fin n)) (hq : HistoryObserved q seen) :
    HistoryObserved (timedPricingStep n k q rawTime o).1 (insert o.current seen) := by
  classical
  have hcur : q.current.accepted ⊆ insert o.current seen := hq.1.trans (subset_insert _ _)
  have hins : insert o.current q.current.accepted ⊆ insert o.current seen := insert_subset_insert _ hq.1
  have hhist : ∀ event ∈ q.history, event.2.accepted ⊆ insert o.current seen :=
    fun event he => (hq.2 event he).trans (subset_insert _ _)
  unfold timedPricingStep pricingStepAt HistoryObserved
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals aesop

/-- The value cached with a snapshot is exactly its objective value. -/
def HistoryValues {n : ℕ} (f : Objective n) (q : PricingMemory n) : Prop :=
  q.current.value = f q.current.accepted ∧ ∀ event ∈ q.history, event.2.value = f event.2.accepted

theorem timedPricingInitial_observed {n : ℕ} (M : ℝ) (coins : Fin n → ℝ) (v : ℝ) :
    HistoryObserved (timedPricingInitial M coins v) ∅ := by
  simp [HistoryObserved, timedPricingInitial]

theorem timedPricingInitial_values {n : ℕ} (M : ℝ) (coins : Fin n → ℝ) (f : Objective n) :
    HistoryValues f (timedPricingInitial M coins (f ∅)) := by
  simp [HistoryValues, timedPricingInitial]

/-- Accepted snapshots and the external cap runner agree as long as the state
starts synchronized; after the cap the runner freezes both. -/
theorem timedPricingAdvance_consistent {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (timedAttenuatedPricing n k M)) (e : Fin n)
    (h : s.memory.current.accepted = s.accepted) :
    (timedAdvance (timedAttenuatedPricing n k M) cap f times s e).memory.current.accepted =
      (timedAdvance (timedAttenuatedPricing n k M) cap f times s e).accepted := by
  classical
  unfold timedAdvance
  split
  · change (timedPricingStep n k s.memory (times e) _).1.current.accepted = _
    have he := pricingStepAt_accepted k (times e) (s.memory.coins e)
      s.memory.current s.memory.history s.memory.resets
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)
    cases hflag : (pricingStepAt n k (times e) (s.memory.coins e)
      s.memory.current s.memory.history s.memory.resets
      (⟨insert e s.seen, s.accepted, e, fun S => f S.val⟩ : Observation n)).2 <;>
      simpa [timedAttenuatedPricing, timedPricingStep, hflag, h] using he
  · exact h

/-- The only post-sample rejection that can change retained state has a
nonpositive marginal. This is the exceptional-reset case in Lemma 4.1(c). -/
theorem pricingStepAt_rejection {n : ℕ} (k : ℕ) (rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) (hsample : sampleCutoff k ≤ rawTime)
    (hreject : (pricingStepAt n k rawTime coin current history resets o).2 = false) :
    (pricingStepAt n k rawTime coin current history resets o).1 = (current, history, resets) ∨
      o.value (insert o.current current.accepted)-current.value ≤ 0 := by
  classical
  simp only [pricingStepAt, if_neg (not_lt.mpr hsample)] at *
  split_ifs at * <;> simp_all
  all_goals split_ifs at * <;> simp_all

/-- Nonnegative scales give nonnegative historical prices. -/
theorem snapshot_price_nonnegative {n : ℕ} (q : PriceSnapshot n) (hq : 0 ≤ q.scale)
    (k : ℕ) (t : ℝ) : 0 ≤ q.price k t := by
  unfold PriceSnapshot.price priceWeight
  positivity

theorem eligible_positive_gain {n : ℕ} (q : PriceSnapshot n) (hq : 0 ≤ q.scale)
    (k : ℕ) (o : Observation n) (t : ℝ) (h : eligible k o q t) :
    0 < o.value (insert o.current q.accepted)-q.value := by
  unfold eligible at h
  split at h
  · exact h
  · exact (snapshot_price_nonnegative q hq k t).trans_lt h

end SubmodularSecretary
end

/-! ## TimestampDeletion -/
section
/-! Deterministic timestamp and active-set facts for Lemma 4.1. -/
namespace SubmodularSecretary
open Finset

@[simp] theorem mem_timedArrivals {n : ℕ} (S : Finset (Fin n)) (t : Fin n → ℝ) (e : Fin n) :
    e ∈ timedArrivals S t ↔ e ∈ S := by
  unfold timedArrivals
  rw [(List.mergeSort_perm _ _).mem_iff]
  exact mem_toList

theorem timedArrivals_nodup {n : ℕ} (S : Finset (Fin n)) (t : Fin n → ℝ) :
    (timedArrivals S t).Nodup := by
  exact (List.mergeSort_perm _ _).nodup_iff.mpr S.nodup_toList

theorem timedArrivals_sorted {n : ℕ} (S : Finset (Fin n)) (t : Fin n → ℝ) :
    (timedArrivals S t).Pairwise (fun a b => t a ≤ t b) := by
  letI : Std.Total (fun a b : Fin n => t a ≤ t b) := ⟨fun _ _ => le_total _ _⟩
  letI : IsTrans (Fin n) (fun a b => t a ≤ t b) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_mergeSort' _ _

/-- Sorting commutes with deletion/restriction on the full-measure event of
distinct fixed-element timestamps. -/
theorem timedArrivals_filter {n : ℕ} (S : Finset (Fin n)) (t : Fin n → ℝ)
    (ht : Function.Injective t) (p : Fin n → Prop) [DecidablePred p] :
    timedArrivals (S.filter p) t = (timedArrivals S t).filter p := by
  letI : Std.Antisymm (fun a b : Fin n => t a ≤ t b) :=
    ⟨fun _ _ h h' => ht (le_antisymm h h')⟩
  apply List.Perm.eq_of_pairwise' (timedArrivals_sorted _ _)
    ((timedArrivals_sorted S t).filter p)
  apply (List.perm_ext_iff_of_nodup (timedArrivals_nodup _ _)
    ((timedArrivals_nodup S t).filter p)).mpr
  intro e
  simp

/-- The deleted run has literally the same processed prefix before the deleted
item's timestamp; in particular, the private test at arrival sees that history. -/
theorem timedArrivals_before_delete {n : ℕ} (S : Finset (Fin n)) (t : Fin n → ℝ)
    (ht : Function.Injective t) (i : Fin n) (u : ℝ) (hu : u ≤ t i) :
    (timedArrivals (S.erase i) t).filter (fun e => t e < u) =
      (timedArrivals S t).filter (fun e => t e < u) := by
  rw [← timedArrivals_filter _ _ ht, ← timedArrivals_filter _ _ ht]
  congr 1
  ext e
  simp only [mem_filter, mem_erase]
  constructor
  · exact fun h => ⟨h.1.2, h.2⟩
  · rintro ⟨he, het⟩
    refine ⟨⟨?_, he⟩, het⟩
    intro hei
    subst e
    linarith

/-- Changing coordinates outside the active set leaves its sorted arrivals
unchanged. Only the original timestamps need be injective. -/
theorem timedArrivals_congr_on {n : ℕ} (S : Finset (Fin n)) (t u : Fin n → ℝ)
    (ht : Function.Injective t) (h : ∀ e ∈ S, t e = u e) :
    timedArrivals S t = timedArrivals S u := by
  letI : Std.Antisymm (fun a b : Fin n => t a ≤ t b) :=
    ⟨fun _ _ hab hba => ht (le_antisymm hab hba)⟩
  have hu : (timedArrivals S u).Pairwise (fun a b => t a ≤ t b) := by
    apply (timedArrivals_sorted S u).imp_of_mem
    intro a b ha hb hab
    rw [h a ((mem_timedArrivals S u a).mp ha), h b ((mem_timedArrivals S u b).mp hb)]
    exact hab
  apply List.Perm.eq_of_pairwise' (timedArrivals_sorted _ _) hu
  apply (List.perm_ext_iff_of_nodup (timedArrivals_nodup _ _) (timedArrivals_nodup _ _)).mpr
  intro e
  simp

noncomputable def timedStateBefore {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ) : TimedState P :=
  timedRunList P cap f seed times ((timedArrivals S times).filter (fun e => times e < u))

/-- The state and its complete retained history agree up to the arrival of the
deleted element. This holds for every timestamp-local policy. -/
theorem timedStateBefore_delete {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (ht : Function.Injective times)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) (hu : u ≤ times i) :
    timedStateBefore P cap f seed times (S.erase i) u =
      timedStateBefore P cap f seed times S u := by
  unfold timedStateBefore
  rw [timedArrivals_before_delete S times ht i u hu]

end SubmodularSecretary
end

/-! ## PricingCore -/
section
/-! Deterministic uncapped analysis transition. The separate oracle-locality
lemma identifies this with the implemented transition on observed histories. -/
namespace SubmodularSecretary
open Finset

abbrev PricingCore (n : ℕ) := PriceSnapshot n × List (ℝ × PriceSnapshot n) × ℕ

noncomputable def coreStep {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : PricingCore n :=
  (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).1

noncomputable def coreInitial {n : ℕ} (f : Objective n) (M : ℝ) : PricingCore n :=
  let q : PriceSnapshot n := ⟨∅, f ∅, M, 0, 0⟩
  (q, [(0,q)], 0)

noncomputable def coreRunList {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) : PricingCore n :=
  l.foldl (coreStep k f times coins) (coreInitial f M)

noncomputable def pricingScore {n : ℕ} (f : Objective n) (k : ℕ) (q : PriceSnapshot n)
    (i : Fin n) (t : ℝ) : ℝ := max (f (insert i q.accepted)-f q.accepted-q.price k t) 0

theorem coreStep_irrevocable {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : q.1.accepted ⊆ (coreStep k f times coins q i).1.accepted := by
  have h := pricingStepAt_accepted k (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)
  change q.1.accepted ⊆ (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted
  rw [h]
  split <;> simp

theorem coreFold_irrevocable {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) :
    q.1.accepted ⊆ (l.foldl (coreStep k f times coins) q).1.accepted := by
  induction l generalizing q with
  | nil => exact Subset.rfl
  | cons i l ih => exact (coreStep_irrevocable k f times coins q i).trans (ih _)

/-- A rejection that leaves retained state unchanged can be deleted from the
rest of the deterministic execution, regardless of future decisions. -/
theorem coreRunList_delete_unchanged {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (h : coreStep k f times coins (coreRunList k f M times coins pre) i =
      coreRunList k f M times coins pre) :
    coreRunList k f M times coins (pre ++ i::post) = coreRunList k f M times coins (pre ++ post) := by
  simp only [coreRunList, List.foldl_append, List.foldl_cons] at h ⊢
  rw [h]

/-- An accepted item's score is zero. -/
theorem pricingScore_zero_of_member {n : ℕ} (f : Objective n) (k : ℕ)
    (q : PriceSnapshot n) (i : Fin n) (t : ℝ) (hi : i ∈ q.accepted) (hM : 0 ≤ q.scale) :
    pricingScore f k q i t = 0 := by
  have hp := snapshot_price_nonnegative q hM k t
  simp only [pricingScore, insert_eq_of_mem hi, sub_self, zero_sub]
  exact max_eq_right (by linarith)

/-- A nonpositive marginal remains nonpositive as the accepted set grows, even
if an exceptional rejection changes prices and future acceptance decisions. -/
theorem pricingScore_zero_of_nonpositive {n : ℕ} (f : Objective n) (hf : Submodular f)
    (k : ℕ) (q : PriceSnapshot n) (i : Fin n) (t : ℝ) (A : Finset (Fin n))
    (hA : A ⊆ q.accepted) (hgain : f (insert i A)-f A ≤ 0) (hM : 0 ≤ q.scale) :
    pricingScore f k q i t = 0 := by
  have h := positive_marginal_antitone hf hA i
  rw [max_eq_right hgain] at h
  have hgain' := (le_max_left (f (insert i q.accepted)-f q.accepted) 0).trans h
  have hp := snapshot_price_nonnegative q hM k t
  apply max_eq_right
  linarith

/-- The analysis transition's cached value matches its accepted set. -/
theorem coreStep_value {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hq : q.1.value = f q.1.accepted) :
    (coreStep k f times coins q i).1.value = f (coreStep k f times coins q i).1.accepted := by
  classical
  unfold coreStep pricingStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- Nonnegative objective values preserve the nonnegative scale. -/
theorem coreStep_scale_nonnegative {n : ℕ} (k : ℕ) (f : Objective n) (hf : Nonnegative f)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) (hq : 0 ≤ q.1.scale) :
    0 ≤ (coreStep k f times coins q i).1.scale := by
  classical
  have hi := hf {i}
  unfold coreStep pricingStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals positivity

/-- Every scale is bounded by the optimum whenever the initial scale is. -/
theorem coreStep_scale_le_optimum {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) (hq : q.1.scale ≤ optimum k f) :
    (coreStep k f times coins q i).1.scale ≤ optimum k f := by
  classical
  have hi : f {i} ≤ optimum k f := le_optimum k f {i} (by simpa using hk)
  unfold coreStep pricingStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- At all deterministic prefixes, values are exact and scales lie in [0,W]. -/
theorem coreRunList_invariants {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n) (hf : Nonnegative f)
    (M : ℝ) (hM0 : 0 ≤ M) (hMW : M ≤ optimum k f)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    let q := coreRunList k f M times coins l
    q.1.value = f q.1.accepted ∧ 0 ≤ q.1.scale ∧ q.1.scale ≤ optimum k f := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n),
      q.1.value = f q.1.accepted → 0 ≤ q.1.scale → q.1.scale ≤ optimum k f →
      let out := l.foldl (coreStep k f times coins) q
      out.1.value = f out.1.accepted ∧ 0 ≤ out.1.scale ∧ out.1.scale ≤ optimum k f := by
    intro l
    induction l with
    | nil => intro q hv h0 hW; exact ⟨hv, h0, hW⟩
    | cons i l ih =>
      intro q hv h0 hW
      exact ih _ (coreStep_value k f times coins q i hv)
        (coreStep_scale_nonnegative k f hf times coins q i h0)
        (coreStep_scale_le_optimum k hk f times coins q i hW)
  exact aux l (coreInitial f M) rfl hM0 hMW

/-- The uncapped retained execution depends only on coordinates of items it
actually processes; it does not store the unused private coordinates. -/
theorem coreRunList_congr_on {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (l : List (Fin n))
    (ht : ∀ i ∈ l, times i = times' i) (hc : ∀ i ∈ l, coins i = coins' i) :
    coreRunList k f M times coins l = coreRunList k f M times' coins' l := by
  apply List.foldl_ext
  intro q i hi
  exact congrArg₂ (fun t c =>
    (pricingStepAt n k t c q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).1)
    (ht i hi) (hc i hi)

noncomputable def coreActiveRun {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) : PricingCore n :=
  coreRunList k f M times coins (timedArrivals S times)

/-- Changing an inactive timestamp or private coin cannot affect the deleted
retained run. This is the coordinate independence needed by Fubini. -/
theorem coreActiveRun_congr_on {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n))
    (hinj : Function.Injective times)
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    coreActiveRun k f M times coins S = coreActiveRun k f M times' coins' S := by
  unfold coreActiveRun
  rw [← timedArrivals_congr_on S times times' hinj ht]
  exact coreRunList_congr_on k f M times coins times' coins' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
    (fun i hi => hc i ((mem_timedArrivals S times i).mp hi))

theorem coreActiveRun_deleted_coordinate {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t c : ℝ)
    (hinj : Function.Injective times) :
    coreActiveRun k f M times coins (S.erase i) =
      coreActiveRun k f M (Function.update times i t) (Function.update coins i c) (S.erase i) := by
  apply coreActiveRun_congr_on k f M times coins _ _ (S.erase i) hinj
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

end SubmodularSecretary
end

/-! ## Attenuation -/
section
/-! Analytic survival identity for personal eligibility. Integrability is enough;
no continuity assumption is imposed on the eligibility indicator. -/
namespace SubmodularSecretary.Attenuation
open MeasureTheory Set

/-- exp is 1-Lipschitz on the nonpositive half-line. -/
theorem exp_lipschitz_nonpositive : LipschitzOnWith 1 Real.exp (Iic 0) := by
  apply (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
  intro x hx
  apply NNReal.coe_le_coe.mp
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)] using
    (Real.exp_le_one_iff.mpr hx)

/-- The exact integral identity, valid for any nonnegative integrable hazard.
The separate algorithm proof must identify I with deletion-run eligibility. -/
theorem survival_identity (I : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hI : IntervalIntegrable I volume 0 T) (hpos : ∀ u ∈ Icc 0 T, 0 ≤ I u) :
    (∫ t in 0..T, I t * Real.exp (-(∫ u in 0..t, I u))) =
      1-Real.exp (-(∫ u in 0..T, I u)) := by
  have hzero : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl,hT⟩
  have hac := (hI.absolutelyContinuousOnInterval_intervalIntegral hzero).neg
  have hmaps : MapsTo (fun t => -(∫ u in 0..t, I u)) (uIcc 0 T) (Iic 0) := by
    intro t ht
    rw [uIcc_of_le hT] at ht
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.1
      (fun u hu => hpos u ⟨hu.1, hu.2.trans ht.2⟩))
  have hexp := exp_lipschitz_nonpositive.comp_absolutelyContinuousOnInterval hmaps hac
  have hderiv : (∫ t in 0..T, deriv (fun t => Real.exp (-(∫ u in 0..t, I u))) t) =
      ∫ t in 0..T, -(I t * Real.exp (-(∫ u in 0..t, I u))) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hI.ae_hasDerivAt_integral] with t ht hmem
    have ht' : t ∈ uIcc 0 T := uIoc_subset_uIcc hmem
    have hd := (ht ht' 0 hzero).neg.exp
    simpa only [Pi.neg_apply, mul_neg, neg_mul, mul_comm] using hd.deriv
  have hftc := hexp.integral_deriv_eq_sub
  change (∫ t in 0..T, deriv (fun t => Real.exp (-(∫ u in 0..t, I u))) t) = _ at hftc
  rw [hderiv, intervalIntegral.integral_neg] at hftc
  simp only [Function.comp_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero] at hftc
  linarith

/-- Exposure never exceeds elapsed time for an eligibility indicator. -/
theorem exposure_bounds (I : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hI : IntervalIntegrable I volume 0 T)
    (hI0 : ∀ u ∈ Icc 0 T, 0 ≤ I u) (hI1 : ∀ u ∈ Icc 0 T, I u ≤ 1) :
    0 ≤ (∫ u in 0..T, I u) ∧ (∫ u in 0..T, I u) ≤ T := by
  refine ⟨intervalIntegral.integral_nonneg hT hI0, ?_⟩
  have h := intervalIntegral.integral_mono_on hT hI (intervalIntegrable_const (c := (1 : ℝ))) hI1
  simpa using h

/-- The private mark U ≤ 1/e passes every attenuation test with τ ≤ 1. -/
theorem marked_passes (U τ : ℝ) (hU : U ≤ Real.exp (-1)) (hτ : τ ≤ 1) :
    U ≤ Real.exp (-τ) := hU.trans (Real.exp_le_exp.mpr (by linarith))

/-- The survival identity gives the required inclusion bound. -/
theorem acceptance_bound (I : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hI : IntervalIntegrable I volume 0 T)
    (hI0 : ∀ u ∈ Icc 0 T, 0 ≤ I u) (hI1 : ∀ u ∈ Icc 0 T, I u ≤ 1) :
    (∫ t in 0..T, I t * Real.exp (-(∫ u in 0..t, I u))) ≤ 1-Real.exp (-T) := by
  rw [survival_identity I T hT hI hI0]
  have h := (exposure_bounds I T hT hI hI0 hI1).2
  have he : Real.exp (-T) ≤ Real.exp (-(∫ u in 0..T, I u)) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

end SubmodularSecretary.Attenuation
end

/-! ## Eligibility -/
section
namespace SubmodularSecretary
open MeasureTheory Set

noncomputable def eligibilityIndicator {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PriceSnapshot n) (u : ℝ) : ℝ := by
  classical
  exact if eligible k o q u then 1 else 0

theorem price_continuous {n : ℕ} (k : ℕ) (q : PriceSnapshot n) :
    Continuous (q.price k) := by
  unfold PriceSnapshot.price priceWeight
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => Real.exp_ne_zero _)

theorem eligibilityIndicator_measurable {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PriceSnapshot n) : Measurable (eligibilityIndicator k o q) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  unfold eligible
  by_cases he : q.scale < o.value {o.current}
  · simp only [he, ↓reduceIte]
    by_cases hw : 0 < o.value (insert o.current q.accepted)-q.value <;> simp [hw]
  · simp only [he, ↓reduceIte]
    exact measurableSet_lt (price_continuous k q).measurable measurable_const

/-- Any finite retained history defines measurable historical eligibility. -/
theorem historical_eligibility_measurable {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) :
    Measurable (fun u => eligibilityIndicator k o (snapshotAt q u) u) := by
  classical
  suffices ∀ (l : List (ℝ × PriceSnapshot n)) (fallback : PriceSnapshot n),
      Measurable (fun u => eligibilityIndicator k o
        (((l.find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u) from
    this q.history q.current
  intro l
  induction l with
  | nil => intro fallback; simpa using eligibilityIndicator_measurable k o fallback
  | cons event l ih =>
    intro fallback
    have heq : (fun u => eligibilityIndicator k o
        ((((event::l).find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u) =
        (fun u => if u < event.1 then eligibilityIndicator k o
          (((l.find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u
          else eligibilityIndicator k o event.2 u) := by
      funext u
      by_cases hu : event.1 ≤ u
      · simp [hu, not_lt.mpr hu]
      · simp [hu, lt_of_not_ge hu]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (ih fallback) (eligibilityIndicator_measurable k o event.2)

/-- Historical eligibility is integrable, so exposure is never a totalized
nonintegrable integral. This is a property of the actual implementation. -/
theorem historical_eligibility_integrable {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) :
    IntervalIntegrable (fun u => eligibilityIndicator k o (snapshotAt q u) u) volume 0 t := by
  classical
  apply IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
    (historical_eligibility_measurable k o q).aestronglyMeasurable
  filter_upwards with u
  unfold eligibilityIndicator
  split_ifs <;> norm_num

/-- The implemented private-coin exposure lies in [0,t]. -/
theorem actual_exposure_bounds {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ exposure k o q t ∧ exposure k o q t ≤ t := by
  classical
  apply Attenuation.exposure_bounds _ t ht (historical_eligibility_integrable k o q t)
  · intro u _; unfold eligibilityIndicator; split_ifs <;> norm_num
  · intro u _; unfold eligibilityIndicator; split_ifs <;> norm_num

end SubmodularSecretary
end

/-! ## JointEligibility -/
section
/-! Joint measurability of snapshots and exposure. Keeping the finite history's
lookup function as the invariant avoids imposing a topology on variable-length
lists of real-valued snapshots. -/
namespace SubmodularSecretary
open MeasureTheory

structure MeasurableSnapshot {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Ω → PriceSnapshot n) : Prop where
  accepted : Measurable (fun ω => (q ω).accepted)
  value : Measurable (fun ω => (q ω).value)
  scale : Measurable (fun ω => (q ω).scale)
  epochStart : Measurable (fun ω => (q ω).epochStart)
  normalCount : Measurable (fun ω => (q ω).normalCount)

theorem MeasurableSnapshot.const {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (q : PriceSnapshot n) :
    MeasurableSnapshot (fun _ : Ω => q) :=
  ⟨measurable_const, measurable_const, measurable_const, measurable_const, measurable_const⟩

theorem MeasurableSnapshot.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) {g : Ξ → Ω} (hg : Measurable g) :
    MeasurableSnapshot (q ∘ g) :=
  ⟨hq.accepted.comp hg, hq.value.comp hg, hq.scale.comp hg, hq.epochStart.comp hg, hq.normalCount.comp hg⟩

theorem MeasurableSnapshot.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {q r : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (hr : MeasurableSnapshot r) :
    MeasurableSnapshot (fun ω => if p ω then q ω else r ω) := by
  constructor
  all_goals simp only [apply_ite]
  · exact Measurable.ite hp hq.accepted hr.accepted
  · exact Measurable.ite hp hq.value hr.value
  · exact Measurable.ite hp hq.scale hr.scale
  · exact Measurable.ite hp hq.epochStart hr.epochStart
  · exact Measurable.ite hp hq.normalCount hr.normalCount

theorem MeasurableSnapshot.price {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ)
    {t : Ω → ℝ} (ht : Measurable t) : Measurable (fun ω => (q ω).price k (t ω)) := by
  have hM := hq.scale
  have hs := hq.epochStart
  have hj := hq.normalCount
  unfold PriceSnapshot.price priceWeight
  fun_prop

theorem MeasurableSnapshot.eligible {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) : MeasurableSet {ω | eligible k o (q ω) (t ω)} := by
  have hw : Measurable (fun ω => o.value (insert o.current (q ω).accepted)-(q ω).value) :=
    ((show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A))
      from Measurable.of_discrete).comp hq.accepted).sub hq.value
  convert (measurableSet_lt hq.scale (measurable_const (a := o.value {o.current}))).ite
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hw)
    (measurableSet_lt (hq.price k ht) hw) using 1
  ext ω
  change (if (q ω).scale < o.value {o.current} then
      0 < o.value (insert o.current (q ω).accepted)-(q ω).value
    else (q ω).price k (t ω) < o.value (insert o.current (q ω).accepted)-(q ω).value) ↔
    ((0 < o.value (insert o.current (q ω).accepted)-(q ω).value ∧
      (q ω).scale < o.value {o.current}) ∨
     ((q ω).price k (t ω) < o.value (insert o.current (q ω).accepted)-(q ω).value ∧
       ¬(q ω).scale < o.value {o.current}))
  split_ifs <;> tauto

theorem MeasurableSnapshot.indicator {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => eligibilityIndicator k o (q ω) (t ω)) := by
  classical
  exact Measurable.ite (hq.eligible k o ht) measurable_const measurable_const

/-- Measurability of a parameter-dependent interval integral, allowing either
orientation and without any continuity in the history parameters. -/
theorem measurable_variable_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    (g : Ω × ℝ → ℝ) (hg : Measurable g) (t : Ω → ℝ) (ht : Measurable t) :
    Measurable (fun ω => ∫ u in 0..t ω, g (ω,u)) := by
  classical
  have hleft : MeasurableSet {x : Ω × ℝ | 0 < x.2 ∧ x.2 ≤ t x.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (ht.comp measurable_fst))
  have hright : MeasurableSet {x : Ω × ℝ | t x.1 < x.2 ∧ x.2 ≤ 0} :=
    (measurableSet_lt (ht.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have h₁ := (hg.indicator hleft).stronglyMeasurable.integral_prod_right' (ν := volume)
  have h₂ := (hg.indicator hright).stronglyMeasurable.integral_prod_right' (ν := volume)
  convert h₁.measurable.sub h₂.measurable using 1
  ext ω
  change (∫ u in Set.Ioc 0 (t ω), g (ω,u)) - (∫ u in Set.Ioc (t ω) 0, g (ω,u)) =
    (∫ u, (Set.Ioc 0 (t ω)).indicator (fun v => g (ω,v)) u) -
    (∫ u, (Set.Ioc (t ω) 0).indicator (fun v => g (ω,v)) u)
  rw [integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]

/-- Historical exposure is jointly measurable whenever the retained history's
snapshot lookup is jointly measurable. -/
theorem exposure_jointly_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (o : Observation n) (q : Ω → PricingMemory n)
    (hq : MeasurableSnapshot (fun x : Ω × ℝ => snapshotAt (q x.1) x.2))
    (t : Ω → ℝ) (ht : Measurable t) : Measurable (fun ω => exposure k o (q ω) (t ω)) := by
  exact measurable_variable_intervalIntegral _ (hq.indicator k o measurable_snd) t ht

end SubmodularSecretary
end

/-! ## MeasurableHistory -/
section
/-! A finite-expression invariant for random histories. Histories arise from
measurable branching and prepending measurable snapshots; this is enough for
jointly measurable retrospective lookup without a measurable list encoding. -/
namespace SubmodularSecretary
open MeasureTheory

inductive MeasurableHistory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} :
    (Ω → List (ℝ × PriceSnapshot n)) → Prop
  | nil : MeasurableHistory (fun _ => [])
  | cons {t : Ω → ℝ} {q : Ω → PriceSnapshot n} {h : Ω → List (ℝ × PriceSnapshot n)}
      (ht : Measurable t) (hq : MeasurableSnapshot q) (hh : MeasurableHistory h) :
      MeasurableHistory (fun ω => (t ω,q ω)::h ω)
  | ite {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
      {h₁ h₂ : Ω → List (ℝ × PriceSnapshot n)} (hh₁ : MeasurableHistory h₁) (hh₂ : MeasurableHistory h₂) :
      MeasurableHistory (fun ω => if p ω then h₁ ω else h₂ ω)

theorem MeasurableHistory.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} {h : Ω → List (ℝ × PriceSnapshot n)} (hh : MeasurableHistory h)
    {g : Ξ → Ω} (hg : Measurable g) : MeasurableHistory (h ∘ g) := by
  induction hh with
  | nil => exact .nil
  | cons ht hq hh ih => exact .cons (ht.comp hg) (hq.comp hg) ih
  | @ite p inst hp h₁ h₂ hh₁ hh₂ ih₁ ih₂ => exact .ite (hg hp) ih₁ ih₂

theorem MeasurableHistory.lookup {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {h : Ω → List (ℝ × PriceSnapshot n)} (hh : MeasurableHistory h)
    {u : Ω → ℝ} (hu : Measurable u) {d : Ω → PriceSnapshot n} (hd : MeasurableSnapshot d) :
    MeasurableSnapshot (fun ω => (((h ω).find? (fun event => event.1 ≤ u ω)).getD (0,d ω)).2) := by
  classical
  induction hh with
  | nil => simpa using hd
  | @cons t q h ht hq hh ih =>
    have heq : (fun ω => ((((t ω,q ω)::h ω).find? (fun event => event.1 ≤ u ω)).getD (0,d ω)).2) =
        (fun ω => if t ω ≤ u ω then q ω else (((h ω).find? (fun event => event.1 ≤ u ω)).getD (0,d ω)).2) := by
      funext ω
      by_cases htu : t ω ≤ u ω <;> simp [htu]
    rw [heq]
    exact .ite (measurableSet_le ht hu) hq ih
  | @ite p inst hp h₁ h₂ hh₁ hh₂ ih₁ ih₂ =>
    have heq : (fun ω => ((((if p ω then h₁ ω else h₂ ω)).find?
        (fun event => event.1 ≤ u ω)).getD (0,d ω)).2) =
        (fun ω => if p ω then (((h₁ ω).find? (fun event => event.1 ≤ u ω)).getD (0,d ω)).2
          else (((h₂ ω).find? (fun event => event.1 ≤ u ω)).getD (0,d ω)).2) := by
      funext ω; split <;> rfl
    rw [heq]
    exact .ite hp ih₁ ih₂

structure MeasurableCore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Ω → PricingCore n) : Prop where
  current : MeasurableSnapshot (fun ω => (q ω).1)
  history : MeasurableHistory (fun ω => (q ω).2.1)
  resets : Measurable (fun ω => (q ω).2.2)

theorem MeasurableCore.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {q r : Ω → PricingCore n} (hq : MeasurableCore q) (hr : MeasurableCore r) :
    MeasurableCore (fun ω => if p ω then q ω else r ω) := by
  constructor
  all_goals simp only [apply_ite]
  · exact .ite hp hq.current hr.current
  · exact .ite hp hq.history hr.history
  · exact Measurable.ite hp hq.resets hr.resets

theorem MeasurableCore.exposure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PricingCore n} (hq : MeasurableCore q) (k : ℕ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => exposure k o ⟨[], fun _ => 0, (q ω).1, (q ω).2.1, (q ω).2.2⟩ (t ω)) := by
  apply exposure_jointly_measurable k o _ _ t ht
  exact (hq.history.comp measurable_fst).lookup measurable_snd (hq.current.comp measurable_fst)

theorem measurableCore_initial {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (f : Objective n) (M : ℝ) : MeasurableCore (fun _ : Ω => coreInitial f M) := by
  exact ⟨.const _, .cons measurable_const (.const _) .nil, measurable_const⟩

end SubmodularSecretary
end

/-! ## MeasurableTransition -/
section
/-! Joint measurability is preserved by the exact implementation transition,
including its retrospective attenuation integral and rejected-item resets. -/
namespace SubmodularSecretary
open MeasureTheory

theorem measurable_pricingStepAt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (o : Observation n) (q : Ω → PricingCore n) (hq : MeasurableCore q)
    (raw coin : Ω → ℝ) (hr : Measurable raw) (hc : Measurable coin) :
    MeasurableCore (fun ω => (pricingStepAt n k (raw ω) (coin ω)
      (q ω).1 (q ω).2.1 (q ω).2.2 o).1) := by
  classical
  let t : Ω → ℝ := fun ω => (raw ω-sampleCutoff k)/(1-sampleCutoff k)
  have ht : Measurable t := (hr.sub measurable_const).div_const _
  let nextValue : Ω → ℝ := fun ω => o.value (insert o.current (q ω).1.accepted)
  have hnext : Measurable nextValue :=
    (show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A)) from
      Measurable.of_discrete).comp hq.current.accepted
  let w : Ω → ℝ := fun ω => nextValue ω-(q ω).1.value
  have hw : Measurable w := hnext.sub hq.current.value
  let accept : Ω → Bool := fun ω => decide (eligible k o (q ω).1 (t ω) ∧
    coin ω ≤ Real.exp (-exposure k o ⟨[],fun _ => 0,(q ω).1,(q ω).2.1,(q ω).2.2⟩ (t ω)))
  have haccept : MeasurableSet {ω | accept ω = true} := by
    simp only [accept, decide_eq_true_eq]
    exact (hq.current.eligible k o ht).inter
      (measurableSet_le hc ((hq.exposure k o ht).neg.exp))
  let reset : Ω → Prop := fun ω => (q ω).1.scale < o.value {o.current} ∧ (accept ω = true ∨ w ω ≤ 0)
  have hreset : MeasurableSet {ω | reset ω} :=
    (measurableSet_lt hq.current.scale measurable_const).inter
      (haccept.union (measurableSet_le hw measurable_const))
  let acceptedSnap : Ω → PriceSnapshot n := fun ω =>
    { (q ω).1 with
      accepted := insert o.current (q ω).1.accepted
      value := nextValue ω
      normalCount := (q ω).1.normalCount+1 }
  have hasnap : MeasurableSnapshot acceptedSnap := by
    refine ⟨?_, hnext, hq.current.scale, hq.current.epochStart, hq.current.normalCount.add measurable_const⟩
    exact (show Measurable (fun A : Finset (Fin n) => insert o.current A) from
      Measurable.of_discrete).comp hq.current.accepted
  let snap : Ω → PriceSnapshot n := fun ω => if accept ω then acceptedSnap ω else (q ω).1
  have hsnap : MeasurableSnapshot snap := .ite haccept hasnap hq.current
  let resetSnap : Ω → PriceSnapshot n := fun ω =>
    { snap ω with scale := o.value {o.current}, epochStart := t ω, normalCount := 0 }
  have hrsnap : MeasurableSnapshot resetSnap :=
    ⟨hsnap.accepted, hsnap.value, measurable_const, ht, measurable_const⟩
  let finalSnap : Ω → PriceSnapshot n := fun ω => if reset ω then resetSnap ω else snap ω
  have hfinal : MeasurableSnapshot finalSnap := .ite hreset hrsnap hsnap
  let recorded : Ω → PricingCore n := fun ω =>
    (finalSnap ω, (t ω, finalSnap ω)::(q ω).2.1, (q ω).2.2 + if reset ω then 1 else 0)
  have hrecorded : MeasurableCore recorded :=
    ⟨hfinal, .cons ht hfinal hq.history,
      hq.resets.add (Measurable.ite hreset measurable_const measurable_const)⟩
  let sampleSnap : Ω → PriceSnapshot n := fun ω =>
    { (q ω).1 with scale := max (q ω).1.scale (o.value {o.current}) }
  have hssnap : MeasurableSnapshot sampleSnap :=
    ⟨hq.current.accepted, hq.current.value, hq.current.scale.max measurable_const,
      hq.current.epochStart, hq.current.normalCount⟩
  let sampled : Ω → PricingCore n := fun ω => (sampleSnap ω, [(0,sampleSnap ω)], (q ω).2.2)
  have hsampled : MeasurableCore sampled :=
    ⟨hssnap, .cons measurable_const hssnap .nil, hq.resets⟩
  have h := MeasurableCore.ite (measurableSet_lt hr (measurable_const (a := sampleCutoff k))) hsampled
    (MeasurableCore.ite (measurableSet_lt (measurable_const (a := pricingStop k)) ht) hq
      (MeasurableCore.ite (p := fun ω => accept ω = true ∨ reset ω) (haccept.union hreset) hrecorded hq))
  have fst_ite (p : Prop) [Decidable p] (a b : PricingCore n × Bool) :
      (if p then a else b).1 = if p then a.1 else b.1 := by split <;> rfl
  simpa only [pricingStepAt, t, w, nextValue, accept, reset, acceptedSnap, snap,
    resetSnap, finalSnap, recorded, sampleSnap, sampled, fst_ite, Prod.eta] using h

/-- The deterministic analysis fold is jointly measurable in every timestamp
and private-coin coordinate, for every fixed processing list. -/
theorem measurable_coreRunList {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) : MeasurableCore (fun ω => coreRunList k f M (times ω) (coins ω) l) := by
  have aux : ∀ (l : List (Fin n)) (q : Ω → PricingCore n), MeasurableCore q →
      MeasurableCore (fun ω => l.foldl (coreStep k f (times ω) (coins ω)) (q ω)) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih =>
      intro q hq
      exact ih _ (measurable_pricingStepAt k (objectiveObservation f Finset.univ i) q hq
        (fun ω => times ω i) (fun ω => coins ω i) (ht i) (hc i))
  exact aux l _ (measurableCore_initial f M)

end SubmodularSecretary
end

/-! ## MeasurableSelection -/
section
/-! Finite measurable selection handles timestamp sorting and stopping at a
variable observation time. No assumption of distinct timestamps is needed for
measurability. -/
namespace SubmodularSecretary
open MeasureTheory Finset

theorem MeasurableCore.select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (q : ι → Ω → PricingCore n) (hq : ∀ i, MeasurableCore (q i))
    (σ : Ω → ι) (hσ : Measurable σ) : MeasurableCore (fun ω => q (σ ω) ω) := by
  classical
  let fallback : Ω → PricingCore n := fun _ => coreInitial (fun _ => 0) 0
  have hfb : MeasurableCore fallback := measurableCore_initial _ _
  have aux (s : Finset ι) : MeasurableCore (fun ω => if σ ω ∈ s then q (σ ω) ω else fallback ω) := by
    induction s using Finset.induction_on with
    | empty => simpa using hfb
    | @insert i s hi ih =>
      have h := MeasurableCore.ite (hσ (measurableSet_singleton i)) (hq i) ih
      convert h using 1
      funext ω
      by_cases he : σ ω = i
      · simp [he]
      · simp [he]
  simpa using aux univ

/-- All pairwise timestamp comparisons form a finite-valued measurable map. -/
theorem measurable_time_comparisons {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (times : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun ω => times ω i)) :
    Measurable (fun ω (ij : Fin n × Fin n) => decide (times ω ij.1 ≤ times ω ij.2)) := by
  classical
  apply measurable_pi_lambda
  intro ij
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_le (ht ij.1) (ht ij.2)

/-- The full retained active-set execution is jointly measurable in its
fixed-element timestamps and private coins. -/
theorem measurable_coreActiveRun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) :
    MeasurableCore (fun ω => coreActiveRun k f M (times ω) (coins ω) S) := by
  exact MeasurableCore.select
    (fun cmp ω => coreRunList k f M (times ω) (coins ω)
      (S.toList.mergeSort (fun a b => cmp (a,b))))
    (fun _ => measurable_coreRunList k f M times coins ht hc _)
    (fun ω ij => decide (times ω ij.1 ≤ times ω ij.2)) (measurable_time_comparisons times ht)

/-- The same result holds jointly with a variable observation time. -/
theorem measurable_coreBefore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) (u : Ω → ℝ) (hu : Measurable u) :
    MeasurableCore (fun ω => coreRunList k f M (times ω) (coins ω)
      ((timedArrivals S (times ω)).filter (fun e => times ω e < u ω))) := by
  classical
  have hbefore : Measurable (fun ω i => decide (times ω i < u ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (ht i) hu
  exact MeasurableCore.select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) ω =>
      coreRunList k f M (times ω) (coins ω)
        ((S.toList.mergeSort (fun a b => choice.1 (a,b))).filter choice.2))
    (fun _ => measurable_coreRunList k f M times coins ht hc _)
    (fun ω => ((fun ij => decide (times ω ij.1 ≤ times ω ij.2)),
      (fun i => decide (times ω i < u ω))))
    ((measurable_time_comparisons times ht).prodMk hbefore)

end SubmodularSecretary
end

/-! ## CoreImplementation -/
section
/-! The full-objective analysis core is exactly the retained part of the online
implementation. The latter only receives queries on already observed subsets. -/
namespace SubmodularSecretary
open Finset

def memoryCore {n : ℕ} (q : PricingMemory n) : PricingCore n :=
  (q.current, q.history, q.resets)

theorem timedAdvance_seen {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P) (i : Fin n) :
    (timedAdvance P cap f times s i).seen = insert i s.seen := by
  unfold timedAdvance
  split <;> rfl

/-- The full private-coin vector is retained, but the transition only inspects
its current coordinate. -/
theorem timedPricingAdvance_coins {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (timedAttenuatedPricing n k M)) (i : Fin n) :
    (timedAdvance (timedAttenuatedPricing n k M) cap f times s i).memory.coins = s.memory.coins := by
  unfold timedAdvance
  split <;> rfl

theorem timedPricingAdvance_observed {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times : Fin n → ℝ) (s : TimedState (timedAttenuatedPricing n k M)) (i : Fin n)
    (h : HistoryObserved s.memory s.seen) :
    HistoryObserved (timedAdvance (timedAttenuatedPricing n k M) cap f times s i).memory
      (timedAdvance (timedAttenuatedPricing n k M) cap f times s i).seen := by
  unfold timedAdvance
  split
  · exact timedPricingStep_observed k s.memory (times i) _ s.seen h
  · exact ⟨h.1.trans (subset_insert _ _), fun event he => (h.2 event he).trans (subset_insert _ _)⟩

/-- When the outer cap is not binding, the retained transition coincides with
the analysis core. Extra observed labels cannot affect historical queries. -/
theorem timedPricingAdvance_core {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : TimedState (timedAttenuatedPricing n k M)) (i : Fin n)
    (ho : HistoryObserved s.memory s.seen) (hc : s.memory.coins = coins)
    (hcap : s.accepted.card < cap) :
    memoryCore (timedAdvance (timedAttenuatedPricing n k M) cap f times s i).memory =
      coreStep k f times coins (memoryCore s.memory) i := by
  have ho' : HistoryObserved s.memory (insert i s.seen) :=
    ⟨ho.1.trans (subset_insert _ _), fun event he => (ho.2 event he).trans (subset_insert _ _)⟩
  have hlocal := pricingStepAt_objectiveObservation f (insert i s.seen) i (mem_insert_self _ _)
    s.memory ho' k (times i) (coins i)
  simp only [timedAdvance, if_pos hcap, timedAttenuatedPricing, timedPricingStep, memoryCore, coreStep]
  rw [hc]
  exact congrArg Prod.fst hlocal

/-- A cap of n is never binding before a new element, because all accepted
items belong to the already observed set. -/
theorem uncapped_available {n : ℕ} (A seen : Finset (Fin n)) (i : Fin n)
    (hA : A ⊆ seen) (hi : i ∉ seen) : A.card < n := by
  have hn : i ∉ A := fun h => hi (hA h)
  have h := card_le_univ (insert i A)
  rw [card_insert_of_notMem hn, Fintype.card_fin] at h
  omega

/-- Deterministic refinement for any list of distinct active items. -/
theorem uncapped_fold_core {n : ℕ} (k : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (hl : l.Nodup)
    (s : TimedState (timedAttenuatedPricing n k M))
    (ho : HistoryObserved s.memory s.seen) (hc : s.memory.coins = coins)
    (ha : s.memory.current.accepted = s.accepted)
    (hd : ∀ i ∈ l, i ∉ s.seen) :
    memoryCore (l.foldl (timedAdvance (timedAttenuatedPricing n k M) n f times) s).memory =
      l.foldl (coreStep k f times coins) (memoryCore s.memory) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have hnodup := List.nodup_cons.mp hl
    have hcap := uncapped_available s.accepted s.seen i (ha ▸ ho.1) (hd i (by simp))
    have heq := timedPricingAdvance_core k n M f times coins s i ho hc hcap
    simp only [List.foldl_cons]
    rw [ih hnodup.2 _ (timedPricingAdvance_observed k n M f times s i ho)
      ((timedPricingAdvance_coins k n M f times s i).trans hc)
      (timedPricingAdvance_consistent k n M f times s i ha)]
    · rw [heq]
    · intro j hj
      rw [timedAdvance_seen]
      simp only [mem_insert, not_or]
      exact ⟨fun h => hnodup.1 (h ▸ hj), hd j (by simp [hj])⟩

/-- The official uncapped active-set execution has exactly the analysis state. -/
theorem activePricingRun_core {n : ℕ} (k : ℕ) (M : ℝ) (f : Objective n)
    (seed : PricingSeed n) (S : Finset (Fin n)) :
    memoryCore (activePricingRun n k M f seed S).memory = coreActiveRun k f M seed.1 seed.2 S := by
  apply uncapped_fold_core k M f seed.1 seed.2 _ (timedArrivals_nodup _ _)
  · exact timedPricingInitial_observed M seed.2 (f ∅)
  · rfl
  · rfl
  · simp

end SubmodularSecretary
end

/-! ## CappedCore -/
section
/-! The same deterministic core with the implementation's hard cardinality cap. -/
namespace SubmodularSecretary

noncomputable def cappedCoreStep {n : ℕ} (k cap : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) : PricingCore n :=
  if q.1.accepted.card < cap then coreStep k f times coins q i else q

noncomputable def cappedCoreRunList {n : ℕ} (k cap : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) : PricingCore n :=
  l.foldl (cappedCoreStep k cap f times coins) (coreInitial f M)

theorem timedPricingAdvance_cappedCore {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : TimedState (timedAttenuatedPricing n k M)) (i : Fin n)
    (ho : HistoryObserved s.memory s.seen) (hc : s.memory.coins = coins)
    (ha : s.memory.current.accepted = s.accepted) :
    memoryCore (timedAdvance (timedAttenuatedPricing n k M) cap f times s i).memory =
      cappedCoreStep k cap f times coins (memoryCore s.memory) i := by
  unfold cappedCoreStep
  change _ = if s.memory.current.accepted.card < cap then _ else _
  rw [ha]
  split_ifs with hcap
  · exact timedPricingAdvance_core k cap M f times coins s i ho hc hcap
  · simp only [timedAdvance, if_neg hcap]

theorem capped_fold_core {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (s : TimedState (timedAttenuatedPricing n k M))
    (ho : HistoryObserved s.memory s.seen) (hc : s.memory.coins = coins)
    (ha : s.memory.current.accepted = s.accepted) :
    memoryCore (l.foldl (timedAdvance (timedAttenuatedPricing n k M) cap f times) s).memory =
      l.foldl (cappedCoreStep k cap f times coins) (memoryCore s.memory) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih _ (timedPricingAdvance_observed k cap M f times s i ho)
      ((timedPricingAdvance_coins k cap M f times s i).trans hc)
      (timedPricingAdvance_consistent k cap M f times s i ha)]
    rw [timedPricingAdvance_cappedCore k cap M f times coins s i ho hc ha]

theorem timedPricingRunList_consistent {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (timedRunList (timedAttenuatedPricing n k M) cap f coins times l).memory.current.accepted =
      (timedRunList (timedAttenuatedPricing n k M) cap f coins times l).accepted := by
  have aux : ∀ (l : List (Fin n)) (s : TimedState (timedAttenuatedPricing n k M)),
      s.memory.current.accepted = s.accepted →
      (l.foldl (timedAdvance (timedAttenuatedPricing n k M) cap f times) s).memory.current.accepted =
        (l.foldl (timedAdvance (timedAttenuatedPricing n k M) cap f times) s).accepted := by
    intro l
    induction l with
    | nil => intro s hs; exact hs
    | cons i l ih => intro s hs; exact ih _ (timedPricingAdvance_consistent k cap M f times s i hs)
  exact aux l _ rfl

theorem timedPricingRunList_accepted_core {n : ℕ} (k cap : ℕ) (M : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (timedRunList (timedAttenuatedPricing n k M) cap f coins times l).accepted =
      (cappedCoreRunList k cap f M times coins l).1.accepted := by
  have h := capped_fold_core k cap M f times coins l
    (⟨timedPricingInitial M coins (f ∅), ∅, ∅⟩ : TimedState (timedAttenuatedPricing n k M))
    (timedPricingInitial_observed M coins (f ∅)) rfl rfl
  exact (timedPricingRunList_consistent k cap M f times coins l).symm.trans
    (congrArg (fun q => q.1.accepted) h)

theorem pricingOutput_eq_cappedCore {n : ℕ} (k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    pricingOutput n k f seed =
      (cappedCoreRunList k k f 0 seed.1 seed.2 (timedArrivals Finset.univ seed.1)).1.accepted :=
  timedPricingRunList_accepted_core k k 0 f seed.1 seed.2 _

end SubmodularSecretary
end

/-! ## Chain -/
section
/-! Modular lower bound associated with an ordered chain. -/
namespace SubmodularSecretary
open Finset

noncomputable def chainCharge {n : ℕ} (f : Objective n) :
    Finset (Fin n) → List (Fin n) → Finset (Fin n) → ℝ
  | _, [], _ => 0
  | A, e::l, S => (if e ∈ S then f (insert e A)-f A else 0) +
      chainCharge f (insert e A) l S

/-- The marginal weights along any complete chain give a modular minorant,
including for nonmonotone objectives. -/
theorem chain_minorant {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) (A B S : Finset (Fin n))
    (hBA : B ⊆ A) (hdis : Disjoint A l.toFinset) :
    chainCharge f A l S ≤ f (B ∪ (S ∩ l.toFinset))-f B := by
  induction l generalizing A B with
  | nil => simp [chainCharge]
  | cons e l ih =>
    have hn := List.nodup_cons.mp hl
    have heA : e ∉ A := by
      intro he
      exact Finset.disjoint_left.mp hdis he (by simp)
    have hd : Disjoint (insert e A) l.toFinset := by
      apply Finset.disjoint_left.mpr
      intro x hx hxl
      rcases mem_insert.mp hx with hx | hx
      · subst x; exact hn.1 (List.mem_toFinset.mp hxl)
      · exact Finset.disjoint_left.mp hdis hx (by simp [hxl])
    by_cases heS : e ∈ S
    · have h := ih hn.2 (insert e A) (insert e B) (insert_subset_insert e hBA) hd
      have hm := diminishing_returns hf hBA heA
      have heq : insert e B ∪ (S ∩ l.toFinset) = B ∪ (S ∩ (e::l).toFinset) := by
        ext x
        simp only [List.toFinset_cons, mem_union, mem_insert, mem_inter]
        grind
      rw [heq] at h
      simp only [chainCharge, ite_eq_left heS]
      linarith
    · have h := ih hn.2 (insert e A) B (hBA.trans (subset_insert e A)) hd
      have heq : B ∪ (S ∩ l.toFinset) = B ∪ (S ∩ (e::l).toFinset) := by
        ext x
        simp only [List.toFinset_cons, mem_union, mem_insert, mem_inter]
        grind
      rw [heq] at h
      simpa [chainCharge, heS] using h

/-- At the empty prefix, the minorant is a lower bound for every set supported
on the chain. -/
theorem chain_lower_bound {n : ℕ} {f : Objective n} (hf : Submodular f)
    (l : List (Fin n)) (hl : l.Nodup) (S : Finset (Fin n)) (hS : S ⊆ l.toFinset) :
    f ∅ + chainCharge f ∅ l S ≤ f S := by
  have h := chain_minorant hf l hl ∅ ∅ S (Subset.refl _) (by simp)
  rw [inter_eq_left.mpr hS, empty_union] at h
  linarith

end SubmodularSecretary

namespace SubmodularSecretary
open Finset

noncomputable def chainMean {n : ℕ} (f : Objective n) (p : Fin n → ℝ) :
    Finset (Fin n) → List (Fin n) → ℝ
  | _, [] => 0
  | A, e::l => p e * (f (insert e A)-f A) + chainMean f p (insert e A) l

/-- Abel-type bound for a chain ordered by decreasing inclusion probabilities. -/
theorem chainMean_lower {n : ℕ} (f : Objective n) (hf : Nonnegative f)
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => p j ≤ p i)) (q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i ∈ l, p i ≤ q) (A : Finset (Fin n)) :
    (1-q)*f A ≤ f A + chainMean f p A l := by
  induction l generalizing A q with
  | nil => simp only [chainMean]; nlinarith [mul_nonneg hq (hf A)]
  | cons e l ih =>
    obtain ⟨hpast, htail⟩ := List.pairwise_cons.mp hsort
    have h := ih htail (p e) (hp e) hpast (insert e A)
    have he := hbound e (by simp)
    simp only [chainMean]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (hf A)]

/-- Taking a finite expectation replaces each chain membership indicator by
its marginal probability. No independence between memberships is needed. -/
theorem mean_chainCharge {n : ℕ} {Ω : Type*} [Fintype Ω]
    (f : Objective n) (weight : Ω → ℝ) (sets : Ω → Finset (Fin n))
    (A : Finset (Fin n)) (l : List (Fin n)) :
    (∑ ω, weight ω * chainCharge f A l (sets ω)) =
      chainMean f (fun e => ∑ ω, if e ∈ sets ω then weight ω else 0) A l := by
  classical
  induction l generalizing A with
  | nil => simp [chainCharge, chainMean]
  | cons e l ih =>
    simp only [chainCharge, mul_add, sum_add_distrib, ih, chainMean]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro ω _
    split_ifs <;> ring

/-- The finite-distribution submodular inclusion lemma. A sorted complete
chain is supplied explicitly; choosing it does not assume independent items. -/
theorem finite_inclusion_bound {n : ℕ} {Ω : Type*} [Fintype Ω]
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (sets : Ω → Finset (Fin n)) (q : ℝ) (hq : 0 ≤ q)
    (l : List (Fin n)) (hl : l.Nodup) (hcover : l.toFinset = univ)
    (hsort : l.Pairwise (fun i j =>
      (∑ ω, if j ∈ sets ω then weight ω else 0) ≤
      (∑ ω, if i ∈ sets ω then weight ω else 0)))
    (hbound : ∀ i, (∑ ω, if i ∈ sets ω then weight ω else 0) ≤ q) :
    (1-q)*f ∅ ≤ ∑ ω, weight ω * f (sets ω) := by
  classical
  have hmean := chainMean_lower f hn
    (fun e => ∑ ω, if e ∈ sets ω then weight ω else 0)
    (fun i => sum_nonneg (fun ω _ => by split_ifs; exact hw ω; rfl))
    l hsort q hq (fun i _ => hbound i) ∅
  have hpoint : ∑ ω, weight ω * (f ∅+chainCharge f ∅ l (sets ω)) ≤
      ∑ ω, weight ω * f (sets ω) := by
    apply sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hw ω)
    exact chain_lower_bound hf l hl (sets ω) (by rw [hcover]; exact subset_univ _)
  simp only [mul_add, sum_add_distrib] at hpoint
  rw [← sum_mul, hwsum, one_mul, mean_chainCharge] at hpoint
  exact hmean.trans hpoint

end SubmodularSecretary

namespace SubmodularSecretary
open Finset

/-- General finite-law version of the submodular inclusion lemma, with no
ordering or independence assumption in its statement. -/
theorem random_set_nonnegative_bound {n : ℕ} {Ω : Type*} [Fintype Ω]
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (sets : Ω → Finset (Fin n)) (q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, (∑ ω, if i ∈ sets ω then weight ω else 0) ≤ q) :
    (1-q)*f ∅ ≤ ∑ ω, weight ω * f (sets ω) := by
  classical
  let p : Fin n → ℝ := fun i => ∑ ω, if i ∈ sets ω then weight ω else 0
  let cmp : Fin n → Fin n → Bool := fun i j => decide (p j ≤ p i)
  let l := (List.finRange n).mergeSort cmp
  have hperm : l.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hl : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hcover : l.toFinset = univ := by
    ext i
    simp only [List.mem_toFinset, mem_univ, iff_true]
    exact hperm.mem_iff.mpr (by simp)
  have hsort : l.Pairwise (fun i j => p j ≤ p i) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by intro a b c hab hbc; simp only [cmp, decide_eq_true_eq] at *; exact hbc.trans hab)
      (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (List.finRange n)
    simpa only [cmp, decide_eq_true_eq] using h
  exact finite_inclusion_bound f hf hn weight hw hwsum sets q hq l hl hcover hsort hbound

/-- The μ extension of the union lower bound, for an arbitrary finite law. -/
theorem random_union_monotonicity_bound {n : ℕ} {Ω : Type*} [Fintype Ω]
    (f : Objective n) (hf : Submodular f) (O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B)
    (weight : Ω → ℝ) (hw : ∀ ω, 0 ≤ weight ω) (hwsum : ∑ ω, weight ω = 1)
    (sets : Ω → Finset (Fin n)) (q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, (∑ ω, if i ∈ sets ω then weight ω else 0) ≤ q) :
    (μ+(1-μ)*(1-q))*f O ≤ ∑ ω, weight ω * f (O ∪ sets ω) := by
  classical
  let g : Objective n := fun S => f (O ∪ S)-μ*f O
  have hg : Submodular g := by
    intro A B
    have h := hf (O ∪ A) (O ∪ B)
    have hu : O ∪ A ∪ (O ∪ B) = O ∪ (A ∪ B) := by ext x; simp; tauto
    have hi : (O ∪ A) ∩ (O ∪ B) = O ∪ (A ∩ B) := by ext x; simp; tauto
    rw [hu, hi] at h
    dsimp [g]
    linarith
  have hn : Nonnegative g := fun S => sub_nonneg.mpr (hμ _ subset_union_left)
  have h := random_set_nonnegative_bound g hg hn weight hw hwsum sets q hq hbound
  dsimp [g] at h
  simp only [union_empty, mul_sub, sum_sub_distrib] at h
  rw [← sum_mul, hwsum, one_mul] at h
  nlinarith

end SubmodularSecretary
end

/-! ## MeasureChain -/
section
/-! The random-set bound for arbitrary probability spaces, obtained by pushing
forward to the finite space of subsets. No independence of memberships is used. -/
namespace SubmodularSecretary
open Finset MeasureTheory

/-- Integration against a finite-valued measurable random variable is a finite
weighted sum, even when the underlying sample space is continuous. -/
theorem finite_value_integral {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → X) (hs : Measurable s) (g : X → ℝ) :
    (∫ ω, g (s ω) ∂ν) = ∑ x, (ν.map s).real {x} * g x := by
  have hg : Integrable g (ν.map s) := by
    have h : IntegrableOn g Set.univ (ν.map s) := IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  rw [← integral_map hs.aemeasurable hg.aestronglyMeasurable, integral_fintype hg]
  simp only [smul_eq_mul]

/-- Arbitrary-law version of the μ union bound used in Lemma 4.3. -/
theorem measure_union_monotonicity_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (sets : Ω → Finset (Fin n)) (hs : Measurable sets)
    (f : Objective n) (hf : Submodular f) (O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B) (q : ℝ) (hq : 0 ≤ q)
    (hbound : ∀ i, (∫ ω, if i ∈ sets ω then (1 : ℝ) else 0 ∂ν) ≤ q) :
    (μ+(1-μ)*(1-q))*f O ≤ ∫ ω, f (O ∪ sets ω) ∂ν := by
  classical
  let weight : Finset (Fin n) → ℝ := fun S => (ν.map sets).real {S}
  have hw : ∀ S, 0 ≤ weight S := fun _ => ENNReal.toReal_nonneg
  have hsum : ∑ S, weight S = 1 := by
    have h := finite_value_integral ν sets hs (fun _ => (1 : ℝ))
    simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using h.symm
  have hb (i : Fin n) : (∑ S, if i ∈ S then weight S else 0) ≤ q := by
    have h := hbound i
    rw [finite_value_integral ν sets hs (fun S => if i ∈ S then (1 : ℝ) else 0)] at h
    simpa only [mul_ite, mul_one, mul_zero] using h
  have h := random_union_monotonicity_bound f hf O μ hμ weight hw hsum id q hq hb
  rw [finite_value_integral ν sets hs (fun S => f (O ∪ S))]
  exact h

end SubmodularSecretary
end

/-! ## PricingRegularity -/
section
/-! Regularity of the actual fixed-timestamp implementation, including its
hard-cap output. These facts apply to every finite objective. -/
namespace SubmodularSecretary
open MeasureTheory Finset

theorem measurable_cappedCoreRunList {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k cap : ℕ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) : MeasurableCore (fun ω => cappedCoreRunList k cap f M (times ω) (coins ω) l) := by
  have aux : ∀ (l : List (Fin n)) (q : Ω → PricingCore n), MeasurableCore q →
      MeasurableCore (fun ω => l.foldl (cappedCoreStep k cap f (times ω) (coins ω)) (q ω)) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih =>
      intro q hq
      apply ih
      apply MeasurableCore.ite _
        (measurable_pricingStepAt k (objectiveObservation f univ i) q hq
          (fun ω => times ω i) (fun ω => coins ω i) (ht i) (hc i)) hq
      exact measurableSet_lt
        ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp
          hq.current.accepted) measurable_const
  exact aux l _ (measurableCore_initial f M)

theorem measurable_pricingOutput (n k : ℕ) (f : Objective n) : Measurable (pricingOutput n k f) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  have h := MeasurableCore.select
    (fun (cmp : (Fin n × Fin n) → Bool) (seed : PricingSeed n) =>
      cappedCoreRunList k k f 0 seed.1 seed.2
        (univ.toList.mergeSort (fun a b => cmp (a,b))))
    (fun _ => measurable_cappedCoreRunList k k f 0 Prod.fst Prod.snd ht hc _)
    (fun (seed : PricingSeed n) ij => decide (seed.1 ij.1 ≤ seed.1 ij.2))
    (measurable_time_comparisons Prod.fst ht)
  convert h.current.accepted using 1
  funext seed
  exact pricingOutput_eq_cappedCore k f seed

/-- Every objective of the finite output is integrable: the headline theorem's
regularity requirement is proved, rather than assumed. -/
theorem pricingAdmissible (n k : ℕ) : PricingAdmissible n k := by
  haveI := pricingLaw_probability n
  intro f
  have hg : Integrable f ((pricingLaw n).map (pricingOutput n k f)) := by
    have h : IntegrableOn f Set.univ ((pricingLaw n).map (pricingOutput n k f)) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable (measurable_pricingOutput n k f).aemeasurable).mp hg

theorem coreStep_resets_le {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : (coreStep k f times coins q i).2.2 ≤ q.2.2+1 := by
  classical
  unfold coreStep pricingStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals omega

theorem coreRunList_resets_le {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (coreRunList k f M times coins l).2.2 ≤ l.length := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n),
      (l.foldl (coreStep k f times coins) q).2.2 ≤ q.2.2+l.length := by
    intro l
    induction l with
    | nil => intro q; simp
    | cons i l ih =>
      intro q
      have h := ih (coreStep k f times coins q i)
      have hs := coreStep_resets_le k f times coins q i
      simp only [List.foldl_cons, List.length_cons]
      omega
  simpa only [coreRunList, coreInitial, Nat.zero_add] using aux l (coreInitial f M)

theorem pricingResetCount_eq_core (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    pricingResetCount n k f seed = (coreActiveRun k f 0 seed.1 seed.2 univ).2.2 :=
  congrArg (fun q => q.2.2) (activePricingRun_core k 0 f seed univ)

theorem pricingResetCount_le (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    pricingResetCount n k f seed ≤ n := by
  rw [pricingResetCount_eq_core]
  have h := coreRunList_resets_le k f 0 seed.1 seed.2 (timedArrivals univ seed.1)
  simpa [coreActiveRun, timedArrivals] using h

theorem measurable_pricingResetCount (n k : ℕ) (f : Objective n) :
    Measurable (pricingResetCount n k f) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  have h := (measurable_coreActiveRun k f 0 Prod.fst Prod.snd ht hc univ).resets
  convert h using 1
  funext seed
  exact pricingResetCount_eq_core n k f seed

theorem pricingResetIntegrable (n k : ℕ) (f : Objective n) : PricingResetIntegrable n k f := by
  classical
  haveI := pricingLaw_probability n
  have hm : Measurable (fun seed => (pricingResetCount n k f seed : ℝ)) :=
    (show Measurable (fun x : ℕ => (x : ℝ)) from Measurable.of_discrete).comp
      (measurable_pricingResetCount n k f)
  have hd : Integrable (fun seed => (pricingResetCount n k f seed : ℝ)) (pricingLaw n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (n : ℝ)
    filter_upwards with seed
    simpa only [Real.norm_natCast] using (Nat.cast_le (α := ℝ)).mpr (pricingResetCount_le n k f seed)
  refine ⟨hd, ?_, ?_⟩
  · apply Integrable.of_bound ((hm.sub measurable_const).max measurable_const).aestronglyMeasurable (n : ℝ)
    filter_upwards with seed
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · have h : (pricingResetCount n k f seed : ℝ) ≤ n := by exact_mod_cast pricingResetCount_le n k f seed
      have hm0 : (0 : ℝ) ≤ resetAllowance k := Nat.cast_nonneg _
      change (pricingResetCount n k f seed : ℝ) - resetAllowance k ≤ n
      linarith
    · positivity
  · intro j
    apply Integrable.of_bound (Measurable.ite
      (measurableSet_le measurable_const (measurable_pricingResetCount n k f))
      measurable_const measurable_const).aestronglyMeasurable 1
    filter_upwards with seed
    split_ifs <;> norm_num

end SubmodularSecretary
end

/-! ## ArrivalRanks -/
section
/-! A deterministic rank permutation and invariance of the uniform product law. -/
namespace SubmodularSecretary
open MeasureTheory Finset

noncomputable def arrivalEquiv {n : ℕ} (times : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  let l := timedArrivals univ times
  let hlen : l.length = n := by simp [l, timedArrivals]
  (finCongr hlen).symm.trans
    ((timedArrivals_nodup univ times).getEquivOfForallMemList l (fun i => by simp [l]))

theorem arrivalEquiv_monotone {n : ℕ} (times : Fin n → ℝ) :
    Monotone (fun i => times (arrivalEquiv times i)) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · subst j; rfl
  · exact (List.pairwise_iff_get.mp (timedArrivals_sorted univ times)) _ _ hlt

theorem arrivalEquiv_ofFn {n : ℕ} (times : Fin n → ℝ) :
    List.ofFn (arrivalEquiv times) = timedArrivals univ times := by
  apply List.ext_getElem
  · simp [timedArrivals]
  · intro i hi hj
    simp [arrivalEquiv, List.Nodup.getEquivOfForallMemList]

/-- Reindexing by any fixed permutation preserves the timestamp or coin law. -/
theorem uniform_reindex_preserving {n : ℕ} (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun times : Fin n → ℝ => times ∘ e) (uniformClocks n) (uniformClocks n) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => unitLaw) e.symm
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, Equiv.coe_fn_symm_mk, eq_rec_constant, uniformClocks, unitLaw, Function.comp_def] using h

theorem uniform_integral_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (F : (Fin n → ℝ) → ℝ) :
    (∫ times, F (times ∘ e) ∂uniformClocks n) = ∫ times, F times ∂uniformClocks n := by
  have h := (measurePreserving_piCongrLeft (fun _ : Fin n => unitLaw) e.symm).integral_comp' F
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, Equiv.coe_fn_symm_mk, eq_rec_constant, uniformClocks, unitLaw, Function.comp_def] using h

/-- Singleton ranks can be fixed before the timestamps are drawn. -/
theorem exists_value_ranking {n : ℕ} (value : Fin n → ℝ) :
    ∃ e : Equiv.Perm (Fin n), Antitone (value ∘ e) := by
  refine ⟨arrivalEquiv (fun i => -value i), ?_⟩
  intro i j hij
  have h := arrivalEquiv_monotone (fun i => -value i) hij
  simpa using h

end SubmodularSecretary
end

/-! ## PolicyClockExecution -/
section
/-! Pathwise comparison of the sorted-private-clock policy and timed execution.
The two runners may keep different memory after the cap, but their outputs agree. -/
namespace SubmodularSecretary
open Finset MeasureTheory

theorem policy_fold_full {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (l : List (Fin n)) (s : ExecutionState P)
    (h : k ≤ s.accepted.card) :
    (l.foldl (advance P k f) s).accepted = s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have ha : (advance P k f s i).accepted = s.accepted := by
      simp [advance, show ¬ s.accepted.card < k by omega]
    rw [List.foldl_cons, ih _ (by simpa only [ha] using h), ha]

theorem timed_fold_full {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState P)
    (h : k ≤ s.accepted.card) :
    (l.foldl (timedAdvance P k f times) s).accepted = s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    have ha : (timedAdvance P k f times s i).accepted = s.accepted := by
      simp [timedAdvance, show ¬ s.accepted.card < k by omega]
    rw [List.foldl_cons, ih _ (by simpa only [ha] using h), ha]

/-- Matched current clocks suffice; future clocks never enter a decision. -/
theorem pricing_clock_fold {n : ℕ} (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n))
    (s : ExecutionState (attenuatedPricing n k))
    (t : TimedState (timedAttenuatedPricing n k))
    (hs : s.seen = t.seen) (ha : s.accepted = t.accepted)
    (hc : s.memory.clocks = l.map times)
    (hm : s.memory.coins = t.memory.coins ∧ s.memory.current = t.memory.current ∧
      s.memory.history = t.memory.history ∧ s.memory.resets = t.memory.resets) :
    (l.foldl (advance (attenuatedPricing n k) k f) s).accepted =
      (l.foldl (timedAdvance (timedAttenuatedPricing n k) k f times) t).accepted := by
  induction l generalizing s t with
  | nil => exact ha
  | cons i l ih =>
    by_cases hcap : s.accepted.card < k
    · have htcap : t.accepted.card < k := ha ▸ hcap
      simp only [List.foldl_cons]
      apply ih
      · simp only [advance, timedAdvance, if_pos htcap, hs]
      · simp only [advance, timedAdvance, if_pos htcap, attenuatedPricing,
          timedAttenuatedPricing, pricingStep, timedPricingStep, hc, List.map_cons,
          List.headD_cons, hs, ha, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
        simp only [← ha, hcap, and_true]
        cases s; cases t; dsimp only at hs; cases hs; rfl
      · simp only [advance, attenuatedPricing, pricingStep, hc, List.map_cons, List.tail_cons]
      · simp only [advance, timedAdvance, if_pos htcap, attenuatedPricing,
          timedAttenuatedPricing, pricingStep, timedPricingStep, hc, List.map_cons,
          List.headD_cons, hs, ha, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, and_self]
        cases s; cases t; dsimp only at hs; cases hs; simp
    · rw [policy_fold_full _ _ _ _ _ (by omega),
        timed_fold_full _ _ _ _ _ _ (by rw [← ha]; omega)]
      exact ha

/-- This identity holds even when some private clock values coincide. -/
theorem pricing_runList_clock_match {n : ℕ} (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (times : Fin n → ℝ) (l : List (Fin n))
    (hc : ((List.finRange n).map seed.1).mergeSort (· ≤ ·) = l.map times) :
    (runList (attenuatedPricing n k) k f seed l).accepted =
      (cappedCoreRunList k k f 0 times seed.2 l).1.accepted := by
  rw [← timedPricingRunList_accepted_core]
  exact pricing_clock_fold k f times l _ _ rfl rfl hc ⟨rfl,rfl,rfl,rfl⟩

end SubmodularSecretary
end

/-! ## UniformDistinct -/
section
/-! The finite uniform timestamp law gives distinct interior coordinates
almost surely. -/
namespace SubmodularSecretary
open MeasureTheory

instance unitLaw_nullSingleton : NullSingletonClass unitLaw := by
  unfold unitLaw
  infer_instance

theorem uniform_timestamps_interior (n : ℕ) :
    ∀ᵐ times ∂uniformClocks n, ∀ i, 0 ≤ times i ∧ times i < 1 := by
  apply Filter.eventually_all.mpr
  intro i
  have hmem : ∀ᵐ t ∂unitLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ t ∂unitLaw, t ≠ 1 := unitLaw.ae_ne 1
  have hu : ∀ᵐ t ∂unitLaw, 0 ≤ t ∧ t < 1 := by
    filter_upwards [hmem, hne] with t ht hn
    exact ⟨ht.1, lt_of_le_of_ne ht.2 hn⟩
  exact (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae hu

theorem uniform_timestamps_distinct : ∀ n : ℕ,
    ∀ᵐ times ∂uniformClocks n, Function.Injective times := by
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => Function.injective_of_subsingleton _)
  | succ n ih =>
    have hp := (Measure.measurePreserving_swap (μ := unitLaw) (ν := Measure.pi (fun _ : Fin n => unitLaw))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) 0)
    have hne (i : Fin n) : ∀ᵐ x ∂(uniformClocks n).prod unitLaw, x.2 ≠ x.1 i := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
        ((measurable_pi_apply i).comp measurable_fst)).compl).mpr
      exact Filter.Eventually.of_forall (fun rest => unitLaw.ae_ne (rest i))
    have hall : ∀ᵐ x ∂(uniformClocks n).prod unitLaw, ∀ i, x.2 ≠ x.1 i :=
      Filter.eventually_all.mpr hne
    have htail : ∀ᵐ x ∂(uniformClocks n).prod unitLaw, Function.Injective x.1 :=
      (measurePreserving_fst (μ := uniformClocks n) (ν := unitLaw)).quasiMeasurePreserving.ae ih
    have hh := hp.quasiMeasurePreserving.ae (htail.and hall)
    filter_upwards [hh] with times ht
    have hi : Function.Injective (Fin.tail times) := by simpa using ht.1
    have hn : ∀ i : Fin n, times 0 ≠ times i.succ := by simpa [Fin.tail] using ht.2
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro hij; exact False.elim (hn j hij)
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro hij; exact False.elim (hn i hij.symm)
      · intro hij; exact congrArg Fin.succ (hi hij)

end SubmodularSecretary
end

/-! ## PreservingIntegral -/
section
namespace SubmodularSecretary
open MeasureTheory

/-- Integral preservation for a possibly noninjective measure-preserving map. -/
theorem preserving_integral {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {ν : Measure Ω} {η : Measure Ξ} {g : Ω → Ξ} (hg : MeasurePreserving g ν η)
    (F : Ξ → ℝ) (hF : AEStronglyMeasurable F η) :
    (∫ ω, F (g ω) ∂ν) = ∫ ξ, F ξ ∂η := by
  have hm : AEStronglyMeasurable F (ν.map g) := by rw [hg.map_eq]; exact hF
  have h := integral_map hg.aemeasurable hm
  rw [hg.map_eq] at h
  exact h.symm

end SubmodularSecretary
end

/-! ## SortedClockLaw -/
section
/-! Sorting private clocks and assigning them to an independent uniform arrival
permutation reconstructs the i.i.d. timestamp law. We prove this by finite
permutation symmetrization, avoiding conditional distributions of order statistics. -/
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Assign the j-th smallest private clock to the j-th arriving label. -/
noncomputable def assignedTimes {n : ℕ} (times : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    Fin n → ℝ := times ∘ arrivalEquiv times ∘ π.symm

theorem sorted_clocks_eq_rank {n : ℕ} (times : Fin n → ℝ) :
    ((List.finRange n).map times).mergeSort (· ≤ ·) =
      List.ofFn (times ∘ arrivalEquiv times) := by
  apply List.Perm.eq_of_pairwise' (List.pairwise_mergeSort' _ _)
  · exact List.pairwise_ofFn.mpr (fun i j hij => arrivalEquiv_monotone times hij.le)
  · exact (List.mergeSort_perm _ _).trans
      (by simpa only [List.ofFn_eq_map] using ((arrivalEquiv times).ofFn_comp_perm times).symm)

theorem assignedTimes_clock_match {n : ℕ} (times : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    ((List.finRange n).map times).mergeSort (· ≤ ·) =
      ((List.finRange n).map π).map (assignedTimes times π) := by
  rw [sorted_clocks_eq_rank, List.map_map, ← List.ofFn_eq_map]
  congr 1
  funext i
  simp [assignedTimes, Function.comp_def]

theorem assignedTimes_arrivals {n : ℕ} (times : Fin n → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin n)) :
    timedArrivals univ (assignedTimes times π) = (List.finRange n).map π := by
  have hi : Function.Injective (assignedTimes times π) :=
    ht.comp ((arrivalEquiv times).injective.comp π.symm.injective)
  letI : Std.Antisymm (fun a b => assignedTimes times π a ≤ assignedTimes times π b) :=
    ⟨fun _ _ hab hba => hi (le_antisymm hab hba)⟩
  apply List.Perm.eq_of_pairwise' (timedArrivals_sorted _ _)
  · rw [← List.ofFn_eq_map]
    apply List.pairwise_ofFn.mpr
    intro i j hij
    simpa only [assignedTimes, Function.comp_apply, Equiv.symm_apply_apply] using
      arrivalEquiv_monotone times hij.le
  · apply (List.perm_ext_iff_of_nodup (timedArrivals_nodup _ _)
      ((List.nodup_finRange n).map π.injective)).mpr
    intro i
    simp only [mem_timedArrivals, mem_univ, List.mem_map, List.mem_finRange, true_and, true_iff]
    exact π.surjective i

/-- Exact pathwise output equality on the full-measure distinct-clock event. -/
theorem policy_output_eq_assigned {n : ℕ} (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (ht : Function.Injective seed.1) (π : Equiv.Perm (Fin n)) :
    output (attenuatedPricing n k) k f seed π =
      pricingOutput n k f (assignedTimes seed.1 π, seed.2) := by
  rw [pricingOutput_eq_cappedCore, assignedTimes_arrivals _ ht]
  exact pricing_runList_clock_match k f seed _ _ (assignedTimes_clock_match _ _)

/-- The rank chosen by finite timestamp comparisons is measurable. -/
theorem measurable_arrivalEquiv_apply {n : ℕ} (i : Fin n) :
    Measurable (fun times : Fin n → ℝ => arrivalEquiv times i) := by
  classical
  let select : ((Fin n × Fin n) → Bool) → Fin n := fun cmp =>
    (univ.toList.mergeSort (fun a b => cmp (a,b))).getD i.val i
  have hs : Measurable select := Measurable.of_discrete
  have h := hs.comp (measurable_time_comparisons id (fun j => measurable_pi_apply j))
  convert h using 1
  funext times
  change arrivalEquiv times i = (timedArrivals univ times).getD i.val i
  rw [← arrivalEquiv_ofFn, List.getD_eq_getElem _ _ (by simpa using i.isLt)]
  simp

theorem measurable_assignedTimes {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Measurable (fun times : Fin n → ℝ => assignedTimes times π) := by
  apply Measurable.of_eval
  intro i
  have hev : Measurable (fun x : (Fin n → ℝ) × Fin n => x.1 x.2) :=
    measurable_from_prod_countable_left (fun j => measurable_pi_apply j)
  exact hev.comp (measurable_id.prodMk (measurable_arrivalEquiv_apply (π.symm i)))

/-- Finite symmetrization: the random rank permutation merely reindexes the
sum over all independent arrival permutations. -/
theorem assignedTimes_sum {n : ℕ} (times : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ) :
    (∑ π : Equiv.Perm (Fin n), G (assignedTimes times π)) =
      ∑ ρ : Equiv.Perm (Fin n), G (times ∘ ρ) := by
  let e := (Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulLeft (arrivalEquiv times))
  have h := Equiv.sum_comp e (fun ρ => G (times ∘ ρ))
  convert h using 1
  apply sum_congr rfl
  intro π _
  apply congrArg G
  funext i
  rfl

/-- Reindexing only the timestamp half of a pricing seed preserves its law. -/
theorem pricing_reindex_preserving {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun seed : PricingSeed n => (seed.1 ∘ ρ, seed.2))
      (pricingLaw n) (pricingLaw n) :=
  (uniform_reindex_preserving ρ).prod (MeasurePreserving.id (uniformClocks n))

end SubmodularSecretary
end


/-! ## Beyond.ProbeTest -/
section
namespace SubmodularSecretary.Beyond
open Finset

structure ProbeResult where
  passed : Bool
  remaining : ℕ
  stopped : Bool

/-- Implements the historical eligibility test using cached snapshot values and
the current singleton value. Every visited point makes exactly one oracle call.
Stopping before an unavailable probe is permanent; a failed test is not. -/
noncomputable def probeTest {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ) :
    List ℝ → ℕ → OracleProgram n seen ProbeResult
  | [], fuel => .done ⟨true, fuel, false⟩
  | u :: us, fuel =>
      if 0 ≤ u ∧ u < t then
        match fuel with
        | 0 => .done ⟨false, 0, true⟩
        | fuel + 1 =>
            let snap := snapshotAt q u
            .query ⟨insert i snap.accepted ∩ seen, inter_subset_right⟩ fun value =>
              if (if snap.scale < singleton then 0 < value - snap.value
                  else snap.price k u < value - snap.value) then
                .done ⟨false, fuel, false⟩
              else probeTest k seen i q singleton t us fuel
      else probeTest k seen i q singleton t us fuel

/-- Actual probes plus the remaining shared budget never exceed the input budget. -/
theorem probeTest_accounting_exact {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) (f : Objective n) :
    ((probeTest k seen i q singleton t us fuel).run f).2.length +
      ((probeTest k seen i q singleton t us fuel).run f).1.remaining = fuel := by
  induction us generalizing fuel with
  | nil => simp [probeTest, OracleProgram.run]
  | cons u us ih =>
      rw [probeTest.eq_def]
      dsimp only
      split
      · cases fuel with
        | zero => simp [OracleProgram.run]
        | succ fuel =>
            simp only [OracleProgram.run]
            split_ifs <;> simp only [OracleProgram.run, List.length_cons, List.length_nil]
            all_goals have h := ih fuel
            all_goals omega
      · exact ih fuel

theorem probeTest_accounting {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) (f : Objective n) :
    ((probeTest k seen i q singleton t us fuel).run f).2.length +
      ((probeTest k seen i q singleton t us fuel).run f).1.remaining ≤ fuel :=
  (probeTest_accounting_exact k seen i q singleton t us fuel f).le

/-- The entire adaptive program has depth at most the remaining probe budget. -/
theorem probeTest_bounded {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) :
    OracleProgram.Bounded fuel (probeTest k seen i q singleton t us fuel) := by
  induction us generalizing fuel with
  | nil => simp [probeTest, OracleProgram.Bounded]
  | cons u us ih =>
      rw [probeTest.eq_def]
      dsimp only
      split
      · cases fuel with
        | zero => trivial
        | succ fuel =>
            intro value
            dsimp only
            split_ifs <;> first | exact ih fuel | simp [OracleProgram.Bounded]
      · exact ih fuel

/-- Enough fuel for every listed point prevents the permanent-stop branch,
even when some points lie outside the historical test interval. -/
theorem probeTest_not_stopped {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) (f : Objective n) (h : us.length ≤ fuel) :
    ((probeTest k seen i q singleton t us fuel).run f).1.stopped = false := by
  induction us generalizing fuel with
  | nil => simp [probeTest, OracleProgram.run]
  | cons u us ih =>
      rw [probeTest.eq_def]
      dsimp only
      split
      · cases fuel with
        | zero => simp at h
        | succ fuel =>
            simp only [OracleProgram.run]
            split_ifs <;> first
              | rfl
              | exact ih fuel (by simpa using h)
      · exact ih fuel (by simp only [List.length_cons] at h; omega)

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbePolicy -/
section
namespace SubmodularSecretary.Beyond
open Finset

structure ProbeMemory (n : ℕ) where
  pricing : PricingMemory n
  points : Fin n → List ℝ
  remaining : ℕ
  stopped : Bool

noncomputable def probeInitial {n : ℕ} (seed : ProbeSeed n) (v : ℝ) : ProbeMemory n :=
  ⟨pricingInitial (seed.1, fun _ => 0) v, fun i => List.ofFn (fun j : Fin (seed.2.1 i) => seed.2.2 i j), 2*n, false⟩

/-- The same accepted-value cache, scale reset, and epoch update as pricingStepAt, with the accept/reject decision supplied by the explicit probe computation. -/
noncomputable def probeFinish {n : ℕ} (q : PricingMemory n) (e : Fin n)
    (singleton nextValue t : ℝ) (accept : Bool) : PricingMemory n := by
  classical
  let w := nextValue - q.current.value
  let reset := q.current.scale < singleton ∧ (accept = true ∨ w ≤ 0)
  let snap := if accept then
    { q.current with accepted := insert e q.current.accepted, value := nextValue, normalCount := q.current.normalCount + 1 }
    else q.current
  let snap := if reset then
    { snap with scale := singleton, epochStart := t, normalCount := 0 } else snap
  exact { q with clocks := q.clocks.tail, current := snap, history := if accept = true ∨ reset then (t,snap) :: q.history else q.history, resets := q.resets + if reset then 1 else 0 }

noncomputable def probeStep (n k : ℕ) (s : ProbeMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n) :
    OracleProgram n seen (ProbeMemory n × Bool) := by
  classical
  exact
    if s.stopped = true ∨ k ≤ accepted.card then .done (s, false)
    else
      .query ⟨{e} ∩ seen, inter_subset_right⟩ fun singleton =>
        let q := s.pricing
        let rawTime := q.clocks.headD 0
        if rawTime < sampleCutoff k then
          let snap := { q.current with scale := max q.current.scale singleton }
          .done ({ s with pricing := { q with clocks := q.clocks.tail, current := snap, history := [(0,snap)] } }, false)
        else
          let t := (rawTime - sampleCutoff k) / (1 - sampleCutoff k)
          if pricingStop k < t then
            .done ({ s with pricing := { q with clocks := q.clocks.tail } }, false)
          else
            .query ⟨insert e q.current.accepted ∩ seen, inter_subset_right⟩ fun nextValue =>
              let eligible := (q.current.scale < singleton ∧ 0 < nextValue - q.current.value) ∨
                (¬q.current.scale < singleton ∧ q.current.price k t < nextValue - q.current.value)
              if eligible then
                (probeTest k seen e q singleton t (s.points e) s.remaining).bind fun result =>
                  .done ({ s with pricing := probeFinish q e singleton nextValue t result.passed, remaining := result.remaining, stopped := result.stopped }, result.passed)
              else .done ({ s with pricing := probeFinish q e singleton nextValue t false }, false)

noncomputable def poissonProbePolicy (n k : ℕ) : QueryPolicy (ProbeSeed n) n where
  State := ProbeMemory n
  initial := probeInitial
  step := probeStep n k

/-- Per arrival, at most two ordinary calls plus the number of spent probes. -/
theorem probeStep_accounting (n k : ℕ) (s : ProbeMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n) (f : Objective n) :
    ((probeStep n k s seen accepted e).run f).2.length +
      ((probeStep n k s seen accepted e).run f).1.1.remaining ≤ 2 + s.remaining := by
  classical
  unfold probeStep
  split
  · simp [OracleProgram.run]
  · simp only [OracleProgram.run]
    split
    · simp [OracleProgram.run]
    · split
      · simp [OracleProgram.run]
      · simp only [OracleProgram.run]
        split
        · simp only [OracleProgram.run_bind, OracleProgram.run, List.append_nil, List.length_cons]
          have h := probeTest_accounting k seen e s.pricing
            (f ({e} ∩ seen))
            ((s.pricing.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k))
            (s.points e) s.remaining f
          omega
        · simp [OracleProgram.run]

/-- The paper's deterministic query cap, for arbitrary private probes and clocks.
This counts actual oracle calls, including the initialization query. -/
theorem poissonProbe_query_bound (n k : ℕ) (f : Objective n) (seed : ProbeSeed n)
    (π : Equiv.Perm (Fin n)) :
    queryCount (poissonProbePolicy n k) k f seed π ≤ 4*n+1 := by
  have h := queryFold_amortized (poissonProbePolicy n k) k 2
    (fun s => s.remaining) f (fun s seen accepted e => probeStep_accounting n k s seen accepted e f)
    ((List.finRange n).map π) ⟨⟨probeInitial seed (f ∅), ∅, ∅⟩, [∅]⟩
  simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil, probeInitial] at h
  simp only [queryCount, queryRunList, poissonProbePolicy, probeInitial] at *
  omega

theorem poissonProbe_cap (n k : ℕ) (f : Objective n) (seed : ProbeSeed n)
    (π : Equiv.Perm (Fin n)) :
    (output (poissonProbePolicy n k).toPolicy k f seed π).card ≤ k :=
  output_cap _ _ _ _ _

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeFuel -/
section
namespace SubmodularSecretary.Beyond

/-- The executed test cannot query more points than its input list contains. -/
theorem probeTest_length_le {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) (f : Objective n) :
    ((probeTest k seen i q singleton t us fuel).run f).2.length ≤ us.length := by
  induction us generalizing fuel with
  | nil => simp [probeTest, OracleProgram.run]
  | cons u us ih =>
      rw [probeTest.eq_def]
      dsimp only
      split
      · cases fuel with
        | zero => simp [OracleProgram.run]
        | succ fuel =>
            simp only [OracleProgram.run]
            split_ifs <;> simp only [OracleProgram.run, List.length_cons, List.length_nil]
            all_goals have h := ih fuel
            all_goals omega
      · have h := ih fuel
        simp only [List.length_cons]
        omega

/-- Once sufficient fuel is available, neither the result nor the executed
oracle trace depends on the size of that fuel budget. -/
theorem probeTest_fuel_irrelevant {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (a b : ℕ) (f : Objective n)
    (ha : us.length ≤ a) (hb : us.length ≤ b) :
    let x := (probeTest k seen i q singleton t us a).run f
    let y := (probeTest k seen i q singleton t us b).run f
    (x.1.passed, x.1.stopped, x.2) = (y.1.passed, y.1.stopped, y.2) := by
  induction us generalizing a b with
  | nil => rfl
  | cons u us ih =>
      dsimp only
      rw [probeTest.eq_def, probeTest.eq_def]
      dsimp only
      split
      · cases a with
        | zero => simp at ha
        | succ a =>
          cases b with
          | zero => simp at hb
          | succ b =>
            simp only [OracleProgram.run]
            split_ifs <;> first
              | rfl
              | (have h := ih a b (by simpa using ha) (by simpa using hb)
                 dsimp only at h ⊢
                 exact congrArg (fun z => (z.1, z.2.1, (insert i (snapshotAt q u).accepted ∩ seen) :: z.2.2)) h)
      · exact ih a b (by simp only [List.length_cons] at ha; omega)
          (by simp only [List.length_cons] at hb; omega)

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeCoupling -/
section
namespace SubmodularSecretary.Beyond

/-- State used to determine decisions, excluding only the probe accounting. -/
def ProbeMemory.content {n : ℕ} (s : ProbeMemory n) :=
  (s.pricing, s.points, s.stopped)

/-- Probe lists are retained, no more than the current list can be consumed,
and sufficient fuel prevents a new permanent stop. -/
theorem probeStep_resources (n k : ℕ) (s : ProbeMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n) (f : Objective n) :
    let out := ((probeStep n k s seen accepted e).run f).1.1
    out.points = s.points ∧ s.remaining ≤ out.remaining + (s.points e).length ∧
      (s.stopped = false → (s.points e).length ≤ s.remaining → out.stopped = false) := by
  classical
  unfold probeStep
  split
  · simp [OracleProgram.run]; exact fun h _ => h
  · simp only [OracleProgram.run]
    split
    · simp [OracleProgram.run]; exact fun h _ => h
    · split
      · simp [OracleProgram.run]; exact fun h _ => h
      · simp only [OracleProgram.run]
        split
        · simp only [OracleProgram.run_bind, OracleProgram.run]
          refine ⟨trivial, ?_, ?_⟩
          · have ha := probeTest_accounting_exact k seen e s.pricing
              (f ({e} ∩ seen))
              ((s.pricing.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k))
              (s.points e) s.remaining f
            have hl := probeTest_length_le k seen e s.pricing
              (f ({e} ∩ seen))
              ((s.pricing.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k))
              (s.points e) s.remaining f
            omega
          · intro _ hfuel
            exact probeTest_not_stopped _ _ _ _ _ _ _ _ _ hfuel
        · simp [OracleProgram.run]; exact fun h _ => h

/-- A transition with sufficient fuel is independent of the exact budget,
including the accept/reject decision and the complete oracle-call trace. -/
theorem probeStep_fuel_irrelevant (n k : ℕ) (s : ProbeMemory n)
    (seen accepted : Finset (Fin n)) (e : Fin n) (f : Objective n) (fuel : ℕ)
    (ha : (s.points e).length ≤ s.remaining) (hb : (s.points e).length ≤ fuel) :
    let a := (probeStep n k s seen accepted e).run f
    let b := (probeStep n k {s with remaining := fuel} seen accepted e).run f
    (a.1.1.content, a.1.2, a.2) = (b.1.1.content, b.1.2, b.2) := by
  classical
  simp only [probeStep]
  split_ifs <;> simp only [OracleProgram.run]
  all_goals first | rfl | (split_ifs <;> simp only [OracleProgram.run, OracleProgram.run_bind, ProbeMemory.content])
  all_goals
    have h := probeTest_fuel_irrelevant k seen e s.pricing
      (f ({e} ∩ seen))
      ((s.pricing.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k))
      (s.points e) s.remaining fuel f ha hb
    dsimp only at h ⊢
    rcases Prod.mk.inj h with ⟨hpass, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hstop, htrace⟩
    rw [hpass, hstop, htrace]

/-- The unlimited implementation gives each arrival enough fuel for its whole
private list. It uses the same local oracle programs as the bounded policy. -/
noncomputable def unlimitedProbePolicy (n k : ℕ) : QueryPolicy (ProbeSeed n) n where
  State := ProbeMemory n
  initial := probeInitial
  step := fun s seen accepted e =>
    probeStep n k {s with remaining := (s.points e).length} seen accepted e

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeRegularity -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

/-- Joint regularity of a random pricing memory, using the existing finite-history
invariant. Probe lists and coin fields are handled separately. -/
structure MeasurableProbePricing {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Ω → PricingMemory n) : Prop where
  clocks : ∀ j, Measurable (fun ω => (q ω).clocks.getD j 0)
  current : MeasurableSnapshot (fun ω => (q ω).current)
  history : MeasurableHistory (fun ω => (q ω).history)
  resets : Measurable (fun ω => (q ω).resets)

structure MeasurableProbeResult {Ω : Type*} [MeasurableSpace Ω]
    (r : Ω → ProbeResult) : Prop where
  passed : Measurable (fun ω => (r ω).passed)
  remaining : Measurable (fun ω => (r ω).remaining)
  stopped : Measurable (fun ω => (r ω).stopped)

theorem MeasurableProbeResult.ite {Ω : Type*} [MeasurableSpace Ω]
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {a b : Ω → ProbeResult} (ha : MeasurableProbeResult a) (hb : MeasurableProbeResult b) :
    MeasurableProbeResult (fun ω => if p ω then a ω else b ω) := by
  constructor
  all_goals simp only [apply_ite]
  · exact Measurable.ite hp ha.passed hb.passed
  · exact Measurable.ite hp ha.remaining hb.remaining
  · exact Measurable.ite hp ha.stopped hb.stopped

/-- The complete adaptive test is jointly measurable in the retained history,
locations, time, and a variable fuel budget. The list length is fixed here. -/
theorem measurable_probeTest {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (seen : Finset (Fin n)) (i : Fin n) (f : Objective n)
    (q : Ω → PricingMemory n) (hq : MeasurableProbePricing q)
    (singleton : ℝ) (t : Ω → ℝ) (ht : Measurable t)
    (us : List (Ω → ℝ)) (hus : ∀ u ∈ us, Measurable u)
    (fuel : Ω → ℕ) (hf : Measurable fuel) :
    MeasurableProbeResult (fun ω =>
      ((probeTest k seen i (q ω) singleton (t ω) (us.map (fun u => u ω)) (fuel ω)).run f).1) := by
  classical
  induction us generalizing fuel with
  | nil => exact ⟨measurable_const, hf, measurable_const⟩
  | cons u us ih =>
    have hu := hus u (by simp)
    have hus' : ∀ v ∈ us, Measurable v := fun v hv => hus v (by simp [hv])
    let predFuel : Ω → ℕ := fun ω => fuel ω - 1
    have hpred : Measurable predFuel := hf.sub_const 1
    let tailResult (fuel : Ω → ℕ) : Ω → ProbeResult := fun ω =>
      ((probeTest k seen i (q ω) singleton (t ω) (us.map (fun u => u ω)) (fuel ω)).run f).1
    have htail : MeasurableProbeResult (tailResult fuel) := ih hus' fuel hf
    have htailPred : MeasurableProbeResult (tailResult predFuel) := ih hus' predFuel hpred
    let snap : Ω → PriceSnapshot n := fun ω => snapshotAt (q ω) (u ω)
    have hsnap : MeasurableSnapshot snap := hq.history.lookup hu hq.current
    let value : Ω → ℝ := fun ω => f (insert i (snap ω).accepted ∩ seen)
    have hvalue : Measurable value :=
      (show Measurable (fun A : Finset (Fin n) => f (insert i A ∩ seen)) from
        Measurable.of_discrete).comp hsnap.accepted
    let reject : Ω → Prop := fun ω =>
      if (snap ω).scale < singleton then 0 < value ω - (snap ω).value
      else (snap ω).price k (u ω) < value ω - (snap ω).value
    have hreject : MeasurableSet {ω | reject ω} := by
      convert (measurableSet_lt hsnap.scale (measurable_const (a := singleton))).ite
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) (hvalue.sub hsnap.value))
        (measurableSet_lt (hsnap.price k hu) (hvalue.sub hsnap.value)) using 1
      ext ω
      change (if (snap ω).scale < singleton then 0 < value ω - (snap ω).value
        else (snap ω).price k (u ω) < value ω - (snap ω).value) ↔
        ((0 < value ω - (snap ω).value ∧ (snap ω).scale < singleton) ∨
        ((snap ω).price k (u ω) < value ω - (snap ω).value ∧ ¬(snap ω).scale < singleton))
      split_ifs <;> tauto
    let result : Ω → ProbeResult := fun ω =>
      if 0 ≤ u ω ∧ u ω < t ω then
        if fuel ω = 0 then ⟨false, 0, true⟩
        else if reject ω then ⟨false, predFuel ω, false⟩ else tailResult predFuel ω
      else tailResult fuel ω
    have hr : MeasurableProbeResult result :=
      .ite (p := fun ω => 0 ≤ u ω ∧ u ω < t ω) ((measurableSet_le measurable_const hu).inter (measurableSet_lt hu ht))
        (.ite (p := fun ω => fuel ω = 0) (hf (measurableSet_singleton 0))
          ⟨measurable_const, measurable_const, measurable_const⟩
          (.ite (p := reject) hreject ⟨measurable_const, hpred, measurable_const⟩ htailPred)) htail
    convert hr using 1
    funext ω
    simp only [List.map_cons]
    rw [probeTest.eq_def]
    dsimp only
    by_cases hactive : 0 ≤ u ω ∧ u ω < t ω
    · simp only [if_pos hactive]
      cases hnum : fuel ω with
      | zero => simp [result, hactive, hnum, OracleProgram.run]
      | succ m =>
        simp only [OracleProgram.run]
        simp [result, hactive, hnum, predFuel, reject, snap, value, tailResult]
        split_ifs <;> rfl
    · simp [result, hactive, tailResult]

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeStateRegularity -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

theorem MeasurableProbePricing.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {a b : Ω → PricingMemory n} (ha : MeasurableProbePricing a) (hb : MeasurableProbePricing b) :
    MeasurableProbePricing (fun ω => if p ω then a ω else b ω) := by
  classical
  constructor
  · intro j
    have he : (fun ω => (if p ω then a ω else b ω).clocks.getD j 0) =
        (fun ω => if p ω then (a ω).clocks.getD j 0 else (b ω).clocks.getD j 0) := by
      funext ω
      split <;> rfl
    rw [he]
    exact Measurable.ite hp (ha.clocks j) (hb.clocks j)
  · simpa only [apply_ite] using MeasurableSnapshot.ite hp ha.current hb.current
  · simpa only [apply_ite] using MeasurableHistory.ite hp ha.history hb.history
  · simpa only [apply_ite] using Measurable.ite hp ha.resets hb.resets

theorem clocks_tail_getD (l : List ℝ) (j : ℕ) :
    l.tail.getD j 0 = l.getD (j+1) 0 := by
  cases l <;> simp [List.getD]

/-- All cached snapshot and epoch updates preserve joint measurability for any
measurable acceptance decision. -/
theorem measurable_probeFinish {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Ω → PricingMemory n) (hq : MeasurableProbePricing q) (e : Fin n)
    (singleton : ℝ) (nextValue t : Ω → ℝ) (hv : Measurable nextValue) (ht : Measurable t)
    (accept : Ω → Bool) (ha : Measurable accept) :
    MeasurableProbePricing (fun ω => probeFinish (q ω) e singleton (nextValue ω) (t ω) (accept ω)) := by
  classical
  let reset : Ω → Prop := fun ω =>
    (q ω).current.scale < singleton ∧ (accept ω = true ∨ nextValue ω - (q ω).current.value ≤ 0)
  have hreset : MeasurableSet {ω | reset ω} :=
    (measurableSet_lt hq.current.scale measurable_const).inter
      ((ha (measurableSet_singleton true)).union
        (measurableSet_le (hv.sub hq.current.value) measurable_const))
  let acceptedSnap : Ω → PriceSnapshot n := fun ω =>
    { (q ω).current with accepted := insert e (q ω).current.accepted, value := nextValue ω, normalCount := (q ω).current.normalCount + 1 }
  have hasnap : MeasurableSnapshot acceptedSnap := by
    refine ⟨?_, hv, hq.current.scale, hq.current.epochStart, hq.current.normalCount.add_const 1⟩
    exact (show Measurable (fun A : Finset (Fin n) => insert e A) from
      Measurable.of_discrete).comp hq.current.accepted
  let snap : Ω → PriceSnapshot n := fun ω => if accept ω then acceptedSnap ω else (q ω).current
  have hsnap : MeasurableSnapshot snap :=
    .ite (ha (measurableSet_singleton true)) hasnap hq.current
  let finalSnap : Ω → PriceSnapshot n := fun ω =>
    if reset ω then {snap ω with scale := singleton, epochStart := t ω, normalCount := 0}
    else snap ω
  have hfinal : MeasurableSnapshot finalSnap :=
    .ite hreset ⟨hsnap.accepted, hsnap.value, measurable_const, ht, measurable_const⟩ hsnap
  have hhistory : MeasurableHistory (fun ω =>
      if accept ω = true ∨ reset ω then (t ω, finalSnap ω) :: (q ω).history else (q ω).history) :=
    .ite (p := fun ω => accept ω = true ∨ reset ω) ((ha (measurableSet_singleton true)).union hreset)
      (.cons ht hfinal hq.history) hq.history
  constructor
  · intro j
    simpa only [probeFinish, clocks_tail_getD] using hq.clocks (j+1)
  · exact hfinal
  · exact hhistory
  · exact hq.resets.add (Measurable.ite hreset measurable_const measurable_const)

structure MeasurableProbeMemory {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (s : Ω → ProbeMemory n) : Prop where
  pricing : MeasurableProbePricing (fun ω => (s ω).pricing)
  remaining : Measurable (fun ω => (s ω).remaining)
  stopped : Measurable (fun ω => (s ω).stopped)

structure MeasurableProbeStep {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (r : Ω → ProbeMemory n × Bool) : Prop where
  memory : MeasurableProbeMemory (fun ω => (r ω).1)
  accept : Measurable (fun ω => (r ω).2)

theorem MeasurableProbeMemory.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {a b : Ω → ProbeMemory n} (ha : MeasurableProbeMemory a) (hb : MeasurableProbeMemory b) :
    MeasurableProbeMemory (fun ω => if p ω then a ω else b ω) := by
  constructor
  · simpa only [apply_ite] using MeasurableProbePricing.ite hp ha.pricing hb.pricing
  · simpa only [apply_ite] using Measurable.ite hp ha.remaining hb.remaining
  · simpa only [apply_ite] using Measurable.ite hp ha.stopped hb.stopped

theorem MeasurableProbeStep.ite {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {ω | p ω})
    {a b : Ω → ProbeMemory n × Bool} (ha : MeasurableProbeStep a) (hb : MeasurableProbeStep b) :
    MeasurableProbeStep (fun ω => if p ω then a ω else b ω) := by
  constructor
  · simpa only [apply_ite] using MeasurableProbeMemory.ite hp ha.memory hb.memory
  · simpa only [apply_ite] using Measurable.ite hp ha.accept hb.accept

/-- Joint measurability of one actual bounded transition. The current private
list is presented by a fixed finite list of measurable coordinates. -/
theorem measurable_probeStep {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (seen accepted : Finset (Fin n)) (e : Fin n) (f : Objective n)
    (s : Ω → ProbeMemory n) (hs : MeasurableProbeMemory s)
    (us : List (Ω → ℝ)) (hus : ∀ u ∈ us, Measurable u)
    (hpoints : ∀ ω, (s ω).points e = us.map (fun u => u ω)) :
    MeasurableProbeStep (fun ω => ((probeStep n k (s ω) seen accepted e).run f).1) := by
  classical
  let q : Ω → PricingMemory n := fun ω => (s ω).pricing
  have hq : MeasurableProbePricing q := hs.pricing
  let singleton := f ({e} ∩ seen)
  let raw : Ω → ℝ := fun ω => (q ω).clocks.headD 0
  have hraw : Measurable raw := by
    simpa only [raw, List.headD_eq_getD] using hq.clocks 0
  let t : Ω → ℝ := fun ω => (raw ω - sampleCutoff k) / (1 - sampleCutoff k)
  have ht : Measurable t := (hraw.sub_const _).div_const _
  let nextValue : Ω → ℝ := fun ω => f (insert e (q ω).current.accepted ∩ seen)
  have hv : Measurable nextValue :=
    (show Measurable (fun A : Finset (Fin n) => f (insert e A ∩ seen)) from
      Measurable.of_discrete).comp hq.current.accepted
  let result : Ω → ProbeResult := fun ω =>
    ((probeTest k seen e (q ω) singleton (t ω) ((s ω).points e) (s ω).remaining).run f).1
  have hresult : MeasurableProbeResult result := by
    simpa only [result, hpoints] using measurable_probeTest k seen e f q hq
      singleton t ht us hus (fun ω => (s ω).remaining) hs.remaining
  let finished : Ω → ProbeMemory n × Bool := fun ω =>
    ({s ω with pricing := probeFinish (q ω) e singleton (nextValue ω) (t ω) (result ω).passed, remaining := (result ω).remaining, stopped := (result ω).stopped}, (result ω).passed)
  have hfinished : MeasurableProbeStep finished :=
    ⟨⟨measurable_probeFinish q hq e singleton nextValue t hv ht _ hresult.passed,
      hresult.remaining, hresult.stopped⟩, hresult.passed⟩
  let rejected : Ω → ProbeMemory n × Bool := fun ω =>
    ({s ω with pricing := probeFinish (q ω) e singleton (nextValue ω) (t ω) false}, false)
  have hrejected : MeasurableProbeStep rejected :=
    ⟨⟨measurable_probeFinish q hq e singleton nextValue t hv ht _ measurable_const,
      hs.remaining, hs.stopped⟩, measurable_const⟩
  let active : Ω → Prop := fun ω =>
    ((q ω).current.scale < singleton ∧ 0 < nextValue ω - (q ω).current.value) ∨
      (¬(q ω).current.scale < singleton ∧ (q ω).current.price k (t ω) < nextValue ω - (q ω).current.value)
  have hactive : MeasurableSet {ω | active ω} :=
    ((measurableSet_lt hq.current.scale measurable_const).inter
      (measurableSet_lt measurable_const (hv.sub hq.current.value))).union
      ((measurableSet_lt hq.current.scale measurable_const).compl.inter
        (measurableSet_lt (hq.current.price k ht) (hv.sub hq.current.value)))
  let expired : Ω → ProbeMemory n × Bool := fun ω =>
    ({s ω with pricing := {q ω with clocks := (q ω).clocks.tail}}, false)
  have hexpired : MeasurableProbeStep expired := by
    refine ⟨⟨⟨?_, hq.current, hq.history, hq.resets⟩, hs.remaining, hs.stopped⟩, measurable_const⟩
    intro j
    simpa only [expired, clocks_tail_getD] using hq.clocks (j+1)
  let sampleSnap : Ω → PriceSnapshot n := fun ω =>
    {(q ω).current with scale := max (q ω).current.scale singleton}
  have hssnap : MeasurableSnapshot sampleSnap :=
    ⟨hq.current.accepted, hq.current.value, hq.current.scale.max measurable_const,
      hq.current.epochStart, hq.current.normalCount⟩
  let sampled : Ω → ProbeMemory n × Bool := fun ω =>
    ({s ω with pricing := {q ω with clocks := (q ω).clocks.tail, current := sampleSnap ω, history := [(0, sampleSnap ω)]}}, false)
  have hsampled : MeasurableProbeStep sampled := by
    refine ⟨⟨⟨?_, hssnap, .cons measurable_const hssnap .nil, hq.resets⟩,
      hs.remaining, hs.stopped⟩, measurable_const⟩
    intro j
    simpa only [sampled, clocks_tail_getD] using hq.clocks (j+1)
  let stopped : Ω → ProbeMemory n × Bool := fun ω => (s ω, false)
  have hstopped : MeasurableProbeStep stopped := ⟨hs, measurable_const⟩
  let out : Ω → ProbeMemory n × Bool := fun ω =>
    if (s ω).stopped = true ∨ k ≤ accepted.card then stopped ω
    else if raw ω < sampleCutoff k then sampled ω
    else if pricingStop k < t ω then expired ω
    else if active ω then finished ω else rejected ω
  have hout : MeasurableProbeStep out :=
    .ite (p := fun ω => (s ω).stopped = true ∨ k ≤ accepted.card)
      ((hs.stopped (measurableSet_singleton true)).union
        (measurableSet_le (measurable_const (a := k)) (measurable_const (a := accepted.card))))
      hstopped (.ite (p := fun ω => raw ω < sampleCutoff k)
        (measurableSet_lt hraw measurable_const) hsampled
        (.ite (p := fun ω => pricingStop k < t ω) (measurableSet_lt measurable_const ht)
          hexpired (.ite (p := active) hactive hfinished hrejected)))
  convert hout using 1
  funext ω
  simp only [probeStep]
  split_ifs <;> simp only [OracleProgram.run]
  all_goals simp only [out, stopped, sampled, expired, finished, rejected, result,
    active, q, singleton, raw, t, sampleSnap, nextValue]
  all_goals split_ifs <;> simp_all only [OracleProgram.run, OracleProgram.run_bind]

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeLaw -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

local instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

theorem poissonProbeLaw_probability (n : ℕ) : IsProbabilityMeasure (poissonProbeLaw n) := by
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold poissonProbeLaw uniformClocks
  infer_instance

end SubmodularSecretary.Beyond
end

/-! ## PolicyBridge -/
section
/-! The exact algorithm in Algorithms.lean is an admissible Policy, and its
uniform-permutation expectation equals the fixed-element timestamp expectation. -/
namespace SubmodularSecretary
open MeasureTheory Finset

theorem measurable_policy_pricing_output (n k : ℕ) (f : Objective n)
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun seed => output (attenuatedPricing n k) k f seed π) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => assignedTimes seed.1 π i) :=
    (measurable_assignedTimes π).eval.comp measurable_fst
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  have h := (measurable_cappedCoreRunList k k f 0
    (fun seed : PricingSeed n => assignedTimes seed.1 π) Prod.snd ht hc
    ((List.finRange n).map π)).current.accepted
  convert h using 1
  funext seed
  exact pricing_runList_clock_match k f seed _ _ (assignedTimes_clock_match _ _)

/-- Integrability holds for every objective, without regularity assumptions on f. -/
theorem attenuatedPricing_admissible (n k : ℕ) :
    Admissible (pricingLaw n) (attenuatedPricing n k) k := by
  haveI := pricingLaw_probability n
  intro f π
  let out := fun seed => output (attenuatedPricing n k) k f seed π
  have hm : Measurable out := measurable_policy_pricing_output n k f π
  have hg : Integrable f ((pricingLaw n).map out) := by
    have h : IntegrableOn f Set.univ ((pricingLaw n).map out) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

/-- Equality, rather than an inequality: ties have probability zero and
post-cap memory differences do not affect the accepted set. -/
theorem attenuatedPricing_expectedValue (n k : ℕ) (f : Objective n) :
    expectedValue (pricingLaw n) (attenuatedPricing n k) k f =
      pricingExpectedValue n k f := by
  classical
  haveI := pricingLaw_probability n
  have had := attenuatedPricing_admissible n k f
  have hdist : ∀ᵐ seed ∂pricingLaw n, Function.Injective seed.1 :=
    (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
      (uniform_timestamps_distinct n)
  have hs : (∫ seed, ∑ π : Equiv.Perm (Fin n),
      f (output (attenuatedPricing n k) k f seed π) ∂pricingLaw n) =
      ∫ seed, ∑ ρ : Equiv.Perm (Fin n), f (pricingOutput n k f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [hdist] with seed ht
    simp_rw [policy_output_eq_assigned k f seed ht]
    exact assignedTimes_sum seed.1 (fun times => f (pricingOutput n k f (times, seed.2)))
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ seed, f (pricingOutput n k f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n) =
        pricingExpectedValue n k f :=
    preserving_integral (pricing_reindex_preserving ρ) _ (pricingAdmissible n k f).aestronglyMeasurable
  have hri (ρ : Equiv.Perm (Fin n)) :
      Integrable (fun seed => f (pricingOutput n k f (seed.1 ∘ ρ, seed.2))) (pricingLaw n) :=
    (pricing_reindex_preserving ρ).integrable_comp_of_integrable (pricingAdmissible n k f)
  rw [integral_finset_sum _ (fun π _ => had π), integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [hre] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary
end

/-! ## Beyond.ProbeAdmissibility -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory Finset

theorem MeasurableProbeStep.select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n : ℕ}
    (q : ι → Ω → ProbeMemory n × Bool) (hq : ∀ i, MeasurableProbeStep (q i))
    (σ : Ω → ι) (hσ : Measurable σ) : MeasurableProbeStep (fun ω => q (σ ω) ω) := by
  classical
  let fallback := q (Classical.arbitrary ι)
  have hfb : MeasurableProbeStep fallback := hq _
  have aux (s : Finset ι) : MeasurableProbeStep
      (fun ω => if σ ω ∈ s then q (σ ω) ω else fallback ω) := by
    induction s using Finset.induction_on with
    | empty => simpa using hfb
    | @insert i s hi ih =>
      have h := MeasurableProbeStep.ite (p := fun ω => σ ω = i)
        (hσ (measurableSet_singleton i)) (hq i) ih
      convert h using 1
      funext ω
      by_cases he : σ ω = i <;> simp [he]
  simpa using aux univ

structure MeasurableProbeExecution {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (s : Ω → QueryState (poissonProbePolicy n k)) : Prop where
  memory : MeasurableProbeMemory (fun ω => (s ω).core.memory)
  seen : Measurable (fun ω => (s ω).core.seen)
  accepted : Measurable (fun ω => (s ω).core.accepted)

theorem measurable_queryAdvance_probe {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (f : Objective n) (s : Ω → QueryState (poissonProbePolicy n k))
    (hs : MeasurableProbeExecution s) (e : Fin n)
    (us : List (Ω → ℝ)) (hus : ∀ u ∈ us, Measurable u)
    (hpoints : ∀ ω, (s ω).core.memory.points e = us.map (fun u => u ω)) :
    MeasurableProbeExecution (fun ω => queryAdvance (poissonProbePolicy n k) k f (s ω) e) := by
  classical
  let seen : Ω → Finset (Fin n) := fun ω => insert e (s ω).core.seen
  have hseen : Measurable seen :=
    (show Measurable (fun A : Finset (Fin n) => insert e A) from Measurable.of_discrete).comp hs.seen
  let step : Ω → ProbeMemory n × Bool := fun ω =>
    ((probeStep n k (s ω).core.memory (seen ω) (s ω).core.accepted e).run f).1
  have hstep : MeasurableProbeStep step :=
    MeasurableProbeStep.select
      (fun data ω => ((probeStep n k (s ω).core.memory data.1 data.2 e).run f).1)
      (fun data => measurable_probeStep k data.1 data.2 e f _ hs.memory us hus hpoints)
      (fun ω => (seen ω, (s ω).core.accepted)) (hseen.prodMk hs.accepted)
  have hcap : MeasurableSet {ω | (step ω).2 = true ∧ (s ω).core.accepted.card < k} :=
    (hstep.accept (measurableSet_singleton true)).inter
      (measurableSet_lt
        ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp hs.accepted)
        measurable_const)
  refine ⟨hstep.memory, hseen, ?_⟩
  exact Measurable.ite hcap
    ((show Measurable (fun A : Finset (Fin n) => insert e A) from Measurable.of_discrete).comp hs.accepted)
    hs.accepted

theorem measurable_queryFold_probe {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (f : Objective n) (l : List (Fin n)) (s : Ω → QueryState (poissonProbePolicy n k))
    (hs : MeasurableProbeExecution s)
    (us : Fin n → List (Ω → ℝ)) (hus : ∀ e u, u ∈ us e → Measurable u)
    (hpoints : ∀ ω e, (s ω).core.memory.points e = (us e).map (fun u => u ω)) :
    MeasurableProbeExecution (fun ω => l.foldl (queryAdvance (poissonProbePolicy n k) k f) (s ω)) := by
  induction l generalizing s with
  | nil => exact hs
  | cons e l ih =>
    apply ih _ (measurable_queryAdvance_probe f s hs e (us e) (hus e) (fun ω => hpoints ω e))
    intro ω j
    have hp := (probeStep_resources n k (s ω).core.memory (insert e (s ω).core.seen)
      (s ω).core.accepted e f).1
    change ((probeStep n k (s ω).core.memory (insert e (s ω).core.seen)
      (s ω).core.accepted e).run f).1.1.points j = _
    rw [hp, hpoints]

theorem measurable_sorted_clock (n j : ℕ) :
    Measurable (fun times : Fin n → ℝ =>
      (((List.finRange n).map times).mergeSort (· ≤ ·)).getD j 0) := by
  simp only [sorted_clocks_eq_rank]
  by_cases hj : j < n
  · have h := (measurable_pi_apply (⟨j,hj⟩ : Fin n)).comp
      (measurable_assignedTimes (Equiv.refl (Fin n)))
    simpa [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, assignedTimes, Function.comp_def] using h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_false, Option.getD_none]
    exact measurable_const

/-- With the count vector fixed, the complete bounded execution is jointly
measurable in all clocks and probe locations. -/
theorem measurable_probe_output_fixed_counts (n k : ℕ) (f : Objective n)
    (counts : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable (fun r : (Fin n → ℝ) × (Fin n → ℕ → ℝ) =>
      output (poissonProbePolicy n k).toPolicy k f (r.1, counts, r.2) π) := by
  let us (e : Fin n) : List (((Fin n → ℝ) × (Fin n → ℕ → ℝ)) → ℝ) :=
    List.ofFn (fun j : Fin (counts e) => fun r => r.2 e j)
  have hus : ∀ e u, u ∈ us e → Measurable u := by
    intro e u hu
    rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩
    fun_prop
  let initial : ((Fin n → ℝ) × (Fin n → ℕ → ℝ)) → QueryState (poissonProbePolicy n k) :=
    fun r => ⟨⟨probeInitial (r.1,counts,r.2) (f ∅), ∅, ∅⟩, [∅]⟩
  have hi : MeasurableProbeExecution initial := by
    refine ⟨⟨⟨?_, .const _, .cons measurable_const (.const _) .nil, measurable_const⟩,
      measurable_const, measurable_const⟩, measurable_const, measurable_const⟩
    intro j
    exact (measurable_sorted_clock n j).comp measurable_fst
  have hp : ∀ r e, (initial r).core.memory.points e = (us e).map (fun u => u r) := by
    intro r e
    simp [initial, probeInitial, us, Function.comp_def]
  have hm := (measurable_queryFold_probe f ((List.finRange n).map π) initial hi us hus hp).accepted
  convert hm using 1
  funext r
  exact (congrArg ExecutionState.accepted
    (queryRunList_core (poissonProbePolicy n k) k f (r.1, counts, r.2) ((List.finRange n).map π))).symm

/-- Countable measurable selection of the Poisson count vector yields joint
measurability on the full private seed space used by the actual algorithm. -/
theorem measurable_poissonProbe_output (n k : ℕ) (f : Objective n) (π : Equiv.Perm (Fin n)) :
    Measurable (fun seed => output (poissonProbePolicy n k).toPolicy k f seed π) := by
  have h : Measurable (fun r : ((Fin n → ℝ) × (Fin n → ℕ → ℝ)) × (Fin n → ℕ) =>
      output (poissonProbePolicy n k).toPolicy k f (r.1.1, r.2, r.1.2) π) :=
    measurable_from_prod_countable_left (fun counts => measurable_probe_output_fixed_counts n k f counts π)
  exact h.comp (show Measurable (fun seed : ProbeSeed n => ((seed.1, seed.2.2), seed.2.1)) by fun_prop)

/-- The actual bounded algorithm is admissible for every n and k and every
finite objective, without any monotonicity or submodularity assumption. -/
theorem poissonProbe_admissible (n k : ℕ) :
    Admissible (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k := by
  letI := poissonProbeLaw_probability n
  intro f π
  let out := fun seed => output (poissonProbePolicy n k).toPolicy k f seed π
  have hm : Measurable out := measurable_poissonProbe_output n k f π
  have hg : Integrable f ((poissonProbeLaw n).map out) := by
    have h : IntegrableOn f Set.univ ((poissonProbeLaw n).map out) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

end SubmodularSecretary.Beyond
end


/-! ## Beyond.DecisionTree -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

/-- A finite adaptive computation consumes one fresh independent tape coordinate
at each level. Every binary test is measurably specified. -/
inductive DecisionTree (α β : Type) [MeasurableSpace α] : ℕ → Type
  | leaf (value : β) : DecisionTree α β 0
  | node {m : ℕ} (test : α → Bool) (measurable_test : Measurable test)
      (yes no : DecisionTree α β m) : DecisionTree α β (m+1)

namespace DecisionTree
variable {α β : Type} [MeasurableSpace α]

def eval : {m : ℕ} → DecisionTree α β m → (Fin m → α) → β
  | _, .leaf value, _ => value
  | _, .node test _ yes no, tape =>
      if test (tape 0) then eval yes (fun i => tape i.succ) else eval no (fun i => tape i.succ)

theorem measurable_eval [MeasurableSpace β] {m : ℕ} (tree : DecisionTree α β m) :
    Measurable tree.eval := by
  induction tree with
  | leaf value => exact measurable_const
  | @node m test htest yes no hy hn =>
    exact Measurable.ite ((htest.comp (measurable_pi_apply 0)) (measurableSet_singleton true))
      (hy.comp (by fun_prop)) (hn.comp (by fun_prop))

theorem integrable_eval [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {m : ℕ} (tree : DecisionTree α β m) (μ : Measure α) [IsProbabilityMeasure μ] (f : β → ℝ) :
    Integrable (fun tape => f (tree.eval tape)) (Measure.pi (fun _ : Fin m => μ)) := by
  have hm := tree.measurable_eval
  have hg : Integrable f ((Measure.pi (fun _ : Fin m => μ)).map tree.eval) := by
    have h : IntegrableOn f Set.univ ((Measure.pi (fun _ : Fin m => μ)).map tree.eval) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

noncomputable def expectation {m : ℕ} (tree : DecisionTree α β m) (μ : Measure α) (f : β → ℝ) : ℝ :=
  ∫ tape, f (tree.eval tape) ∂Measure.pi (fun _ : Fin m => μ)

theorem integral_bool_choice (μ : Measure α) [IsProbabilityMeasure μ]
    (test : α → Bool) (htest : Measurable test) (yes no : ℝ) :
    (∫ x, if test x then yes else no ∂μ) =
      μ.real {x | test x = true} * yes + (1-μ.real {x | test x = true}) * no := by
  classical
  let E := {x | test x = true}
  have hE : MeasurableSet E := htest (measurableSet_singleton true)
  change (∫ x, E.piecewise (fun _ => yes) (fun _ => no) x ∂μ) = _
  rw [integral_piecewise hE (integrableOn_const) (integrableOn_const)]
  simp only [setIntegral_const, smul_eq_mul, measureReal_compl hE, probReal_univ]
  rfl

/-- Exact one-step expectation recursion for fresh independent randomness. -/
theorem expectation_node [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {m : ℕ} (test : α → Bool) (htest : Measurable test) (yes no : DecisionTree α β m)
    (μ : Measure α) [IsProbabilityMeasure μ] (f : β → ℝ) :
    (node test htest yes no).expectation μ f =
      μ.real {x | test x = true} * yes.expectation μ f +
        (1-μ.real {x | test x = true}) * no.expectation μ f := by
  let tree := node test htest yes no
  let split := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) 0).symm
  have hi := split.integrable_comp_of_integrable (tree.integrable_eval μ f)
  have he : tree.expectation μ f =
      ∫ x : α × (Fin m → α),
        (if test x.1 then f (yes.eval x.2) else f (no.eval x.2))
          ∂μ.prod (Measure.pi (fun _ : Fin m => μ)) := by
    rw [expectation, ← split.integral_comp']
    congr 1
    funext x
    cases ht : test x.1 <;> simp [ht, tree, eval, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.zero_succAbove]
  rw [he]
  have hi' : Integrable (fun x : α × (Fin m → α) =>
      if test x.1 then f (yes.eval x.2) else f (no.eval x.2))
      (μ.prod (Measure.pi (fun _ : Fin m => μ))) := by
    convert hi using 1
    funext x
    cases ht : test x.1 <;> simp [ht, tree, eval, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.zero_succAbove]
  rw [integral_prod _ hi']
  have hinner (x : α) :
      (∫ tape, (if test x then f (yes.eval tape) else f (no.eval tape))
        ∂Measure.pi (fun _ : Fin m => μ)) =
        if test x then yes.expectation μ f else no.expectation μ f := by
    cases h : test x <;> simp [h, expectation]
  simp_rw [hinner]
  exact integral_bool_choice μ test htest _ _

/-- Recursive agreement of local decision laws, allowing different private
randomness spaces for the two implementations. -/
inductive SameLaw {γ : Type} [MeasurableSpace γ] (μ : Measure α) (ν : Measure γ) :
    {m : ℕ} → DecisionTree α β m → DecisionTree γ β m → Prop
  | leaf (value : β) : SameLaw μ ν (.leaf value) (.leaf value)
  | node {m : ℕ} {a : α → Bool} {b : γ → Bool} {ha : Measurable a} {hb : Measurable b}
      {ay an : DecisionTree α β m} {byes bn : DecisionTree γ β m}
      (test_eq : μ.map a = ν.map b)
      (yes_eq : SameLaw μ ν ay byes) (no_eq : SameLaw μ ν an bn) :
      SameLaw μ ν (.node a ha ay an) (.node b hb byes bn)

/-- Induction over adaptive arrivals from equality of fresh local decision laws. -/
theorem SameLaw.expectation_eq {γ : Type} [MeasurableSpace γ]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure α} {ν : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {m : ℕ} {a : DecisionTree α β m} {b : DecisionTree γ β m}
    (h : SameLaw μ ν a b) (f : β → ℝ) : a.expectation μ f = b.expectation ν f := by
  induction h with
  | leaf value => simp [expectation, eval, probReal_univ]
  | @node m a b ha hb ay an byes bn he hy hn ihy ihn =>
    rw [expectation_node, expectation_node, ihy, ihn]
    have ht : μ.real {x | a x = true} = ν.real {x | b x = true} := by
      have hh := congrArg (fun law : Measure Bool => law {true}) he
      rw [Measure.map_apply ha (measurableSet_singleton true),
        Measure.map_apply hb (measurableSet_singleton true)] at hh
      exact congrArg ENNReal.toReal hh
    rw [ht]

end DecisionTree
end SubmodularSecretary.Beyond
end

/-! ## Beyond.PoissonTail -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Exact generating function at 2 for a Poisson count, proved by its exponential
series. This is not a finite certificate or a numerical approximation. -/
theorem poisson_two_hasSum (r : ℝ≥0) :
    HasSum (fun m : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ)^m / (m.factorial : ℝ) * 2^m)
      (Real.exp (r : ℝ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (2*(r : ℝ))).mul_left
    (Real.exp (-(r : ℝ)))
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · ext m
    rw [mul_pow]
    ring
  · congr 1
    ring

theorem poisson_two_integrable (r : ℝ≥0) :
    Integrable (fun m : ℕ => (2 : ℝ)^m) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
    using (poisson_two_hasSum r).summable

theorem poisson_two_integral (r : ℝ≥0) :
    (∫ m : ℕ, (2 : ℝ)^m ∂poissonMeasure r) = Real.exp (r : ℝ) := by
  rw [integral_poissonMeasure]
  exact (poisson_two_hasSum r).tsum_eq

/-- The exact failure-probability upper bound in `prop:queries`, for a Poisson(n)
count. Identifying the actual sum of private probe counts is a separate obligation. -/
theorem poisson_double_tail (n : ℕ) :
    (poissonMeasure n).real {m : ℕ | 2*n < m} ≤
      Real.exp (-(2*Real.log 2-1)*(n : ℝ)) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := poissonMeasure (n : ℝ≥0))
    (ae_of_all _ (fun m : ℕ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m))
    (poisson_two_integrable n) ((2 : ℝ)^(2*n))
  rw [poisson_two_integral] at h
  have hs : {m : ℕ | 2*n < m} ⊆ {m : ℕ | (2 : ℝ)^(2*n) ≤ 2^m} := by
    intro m hm
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt hm)
  have hm := measureReal_mono (μ := poissonMeasure (n : ℝ≥0)) hs
  have hp : 0 < (2 : ℝ)^(2*n) := by positivity
  have hb : (poissonMeasure (n : ℝ≥0)).real {m : ℕ | 2*n < m} ≤
      Real.exp (n : ℝ) / (2 : ℝ)^(2*n) := by
    apply (le_div_iff₀ hp).mpr
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hm hp.le).trans h
  apply hb.trans_eq
  have he : (2 : ℝ)^(2*n) = Real.exp ((2*n : ℕ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he, ← Real.exp_sub]
  congr 1
  push_cast
  ring

/-- The Poisson generating-function identity underlying the void probability:
if each independent point avoids a set of measure τ with probability 1-τ,
then averaging the count-conditioned avoidance probabilities gives exp(-τ).
The interpretation as an avoidance event is a separate measure-theoretic step. -/
theorem poisson_void_series (τ : ℝ) :
    HasSum (fun m : ℕ => Real.exp (-1) * (1-τ)^m / (m.factorial : ℝ))
      (Real.exp (-τ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (1-τ)).mul_left (Real.exp (-1))
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
  convert h using 1
  · ext m
    ring
  · congr 1
    ring

end SubmodularSecretary.Beyond
end

/-! ## Beyond.PoissonVoid -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

noncomputable def unitProbeLaw : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance unitProbeLaw_probability : IsProbabilityMeasure unitProbeLaw := ⟨by simp [unitProbeLaw]⟩

noncomputable def probeLocationLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => unitProbeLaw)

instance probeLocationLaw_probability : IsProbabilityMeasure probeLocationLaw := by
  unfold probeLocationLaw
  infer_instance

/-- The event that the first m independent locations avoid a measurable set. -/
def Avoids (m : ℕ) (E : Set ℝ) : Set (ℕ → ℝ) := {x | ∀ j < m, x j ∉ E}

theorem avoids_eq_pi (m : ℕ) (E : Set ℝ) :
    Avoids m E = Set.pi (Finset.range m) (fun _ => Eᶜ) := by
  ext x
  simp [Avoids, Set.mem_pi]

theorem avoids_measurable (m : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (Avoids m E) := by
  rw [avoids_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => hE.compl)

/-- The probability of avoiding a fixed eligibility set, conditional on m probes. -/
theorem avoids_probability (m : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
    probeLocationLaw (Avoids m E) = (1-unitProbeLaw E)^m := by
  rw [avoids_eq_pi, probeLocationLaw, Measure.infinitePi_pi _ (fun _ _ => hE.compl)]
  simp only [Finset.prod_const, Finset.card_range]
  rw [measure_compl hE (measure_ne_top _ _), measure_univ]

/-- A count and a sequence of locations avoid E exactly when all counted
locations avoid it. The event is a countable disjoint union of measurable boxes. -/
def VoidEvent (E : Set ℝ) : Set (ℕ × (ℕ → ℝ)) :=
  ⋃ m : ℕ, ({m} : Set ℕ) ×ˢ Avoids m E

theorem voidEvent_measurable (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (VoidEvent E) :=
  MeasurableSet.iUnion (fun m => (measurableSet_singleton m).prod (avoids_measurable m E hE))

theorem voidEvent_section (m : ℕ) (E : Set ℝ) :
    Prod.mk m ⁻¹' VoidEvent E = Avoids m E := by
  ext x
  simp [VoidEvent]

/-- Event-level Poisson void probability for an arbitrary fixed measurable
eligibility set, under the actual count-plus-independent-locations model. -/
theorem poisson_void_probability (E : Set ℝ) (hE : MeasurableSet E) :
    ((ProbabilityTheory.poissonMeasure 1).prod probeLocationLaw) (VoidEvent E) =
      ENNReal.ofReal (Real.exp (-unitProbeLaw.real E)) := by
  have hV := voidEvent_measurable E hE
  have hprob : 0 ≤ 1-unitProbeLaw.real E := sub_nonneg.mpr measureReal_le_one
  have hcomp : 1-unitProbeLaw E = ENNReal.ofReal (1-unitProbeLaw.real E) := by
    rw [ENNReal.ofReal_sub 1 (measureReal_nonneg : 0 ≤ unitProbeLaw.real E),
      ENNReal.ofReal_one, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ProbabilityTheory.poissonMeasure, Measure.prod_sum_left, Measure.sum_apply _ hV]
  simp_rw [Measure.prod_smul_left, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hV,
    voidEvent_section, avoids_probability _ _ hE, hcomp]
  simp only [NNReal.coe_one, one_pow, mul_one]
  have hs := poisson_void_series (unitProbeLaw.real E)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs.summable]
  congr 1
  ext m
  rw [← ENNReal.ofReal_pow hprob, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeExposure -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory Set

/-- The historical eligibility region tested by rate-one probes. -/
def HistoricalRegion {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingMemory n)
    (t : ℝ) : Set ℝ := Ico 0 t ∩ {u | eligible k o (snapshotAt q u) u}

theorem historicalEligible_measurable {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) : MeasurableSet {u | eligible k o (snapshotAt q u) u} := by
  have heq : {u | eligible k o (snapshotAt q u) u} =
      (fun u => eligibilityIndicator k o (snapshotAt q u) u) ⁻¹' {1} := by
    ext u
    simp [eligibilityIndicator]
  rw [heq]
  exact (historical_eligibility_measurable k o q) (measurableSet_singleton 1)

theorem historicalRegion_measurable {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) : MeasurableSet (HistoricalRegion k o q t) :=
  measurableSet_Ico.inter (historicalEligible_measurable k o q)

/-- The measured region of eligible probe points has exactly the retrospective
exposure used by the existing AttenuatedPricing definition. -/
theorem historicalRegion_mass {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    unitProbeLaw.real (HistoricalRegion k o q t) = exposure k o q t := by
  classical
  have hE := historicalEligible_measurable k o q
  have hR := historicalRegion_measurable k o q t
  have hsub : HistoricalRegion k o q t ⊆ Icc 0 1 := by
    intro u hu
    exact ⟨hu.1.1, hu.1.2.le.trans ht1⟩
  have hmass : unitProbeLaw.real (HistoricalRegion k o q t) =
      volume.real (HistoricalRegion k o q t) := by
    simp only [unitProbeLaw, measureReal_def, Measure.restrict_apply hR,
      inter_eq_left.mpr hsub]
  rw [hmass]
  unfold exposure
  rw [intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc]
  have heq : (fun u => if eligible k o (snapshotAt q u) u then (1 : ℝ) else 0) =
      {u | eligible k o (snapshotAt q u) u}.indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp only [indicator_apply, mem_setOf_eq]
  rw [heq, integral_indicator hE]
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply hE, HistoricalRegion, inter_comm]

theorem historical_void_probability {n : ℕ} (k : ℕ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((ProbabilityTheory.poissonMeasure 1).prod probeLocationLaw)
      (VoidEvent (HistoricalRegion k o q t)) = ENNReal.ofReal (Real.exp (-exposure k o q t)) := by
  rw [poisson_void_probability _ (historicalRegion_measurable k o q t),
    historicalRegion_mass k o q t ht ht1]

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeSemantics -/
section
namespace SubmodularSecretary.Beyond
open Finset MeasureTheory

/-- The set of probe locations that reject a fixed history. -/
def RejectingLocation {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ) (f : Objective n) (u : ℝ) : Prop :=
  0 ≤ u ∧ u < t ∧
    (if (snapshotAt q u).scale < singleton then
      0 < f (insert i (snapshotAt q u).accepted ∩ seen) - (snapshotAt q u).value
    else (snapshotAt q u).price k u <
      f (insert i (snapshotAt q u).accepted ∩ seen) - (snapshotAt q u).value)

/-- With sufficient fuel, the implemented test passes exactly when every private
point avoids the fixed-history eligibility set. -/
theorem probeTest_pass_iff {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (singleton t : ℝ)
    (us : List ℝ) (fuel : ℕ) (f : Objective n) (hfuel : us.length ≤ fuel) :
    ((probeTest k seen i q singleton t us fuel).run f).1.passed = true ↔
      ∀ u ∈ us, ¬ RejectingLocation k seen i q singleton t f u := by
  induction us generalizing fuel with
  | nil => simp [probeTest, OracleProgram.run]
  | cons u us ih =>
      rw [probeTest.eq_def]
      dsimp only
      split
      · rename_i hu
        cases fuel with
        | zero => simp at hfuel
        | succ fuel =>
            have ih' := ih fuel (by simpa using hfuel)
            simp only [OracleProgram.run]
            split_ifs <;> simp_all [OracleProgram.run, RejectingLocation]
            all_goals intro _; split_ifs <;> linarith
      · rename_i hu
        have ih' := ih fuel (by simp only [List.length_cons] at hfuel; omega)
        have hr : ¬ RejectingLocation k seen i q singleton t f u := by
          intro h; exact hu ⟨h.1, h.2.1⟩
        simpa [hr] using ih'

def probeObservation {n : ℕ} (seen : Finset (Fin n)) (i : Fin n)
    (f : Objective n) : Observation n := ⟨seen, ∅, i, fun S => f S.val⟩

theorem rejectingLocation_iff {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (t : ℝ) (f : Objective n) (u : ℝ) :
    RejectingLocation k seen i q (f ({i} ∩ seen)) t f u ↔
      u ∈ HistoricalRegion k (probeObservation seen i f) q t := by
  simp only [RejectingLocation, HistoricalRegion, Set.mem_inter_iff, Set.mem_Ico,
    Set.mem_setOf_eq, eligible, probeObservation, Observation.value]
  tauto

/-- A single complete probe list implements exactly the measurable void event.
Its budget here is the list length; this is the unlimited local test, not the
algorithm's globally budgeted test. -/
theorem probeTest_count_pass_iff {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (t : ℝ) (f : Objective n)
    (m : ℕ) (x : ℕ → ℝ) :
    ((probeTest k seen i q (f ({i} ∩ seen)) t
      (List.ofFn (fun j : Fin m => x j)) m).run f).1.passed = true ↔
      (m,x) ∈ VoidEvent (HistoricalRegion k (probeObservation seen i f) q t) := by
  rw [probeTest_pass_iff k seen i q (f ({i} ∩ seen)) t _ m f (by simp)]
  change _ ↔ x ∈ Prod.mk m ⁻¹' VoidEvent _
  rw [voidEvent_section]
  constructor
  · intro h j hj
    exact (rejectingLocation_iff k seen i q t f (x j)).not.mp
      (h (x j) (List.mem_ofFn.mpr ⟨⟨j,hj⟩, rfl⟩))
  · intro h u hu
    rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩
    exact (rejectingLocation_iff k seen i q t f (x j)).not.mpr (h j j.isLt)

/-- The actual oracle-program test, with enough fuel to inspect all points, has
pass probability exp(-exposure) for every fixed history. This does not assert
independence when the history is itself generated by the algorithm. -/
theorem probeTest_pass_probability {n : ℕ} (k : ℕ) (seen : Finset (Fin n))
    (i : Fin n) (q : PricingMemory n) (t : ℝ) (f : Objective n)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ((ProbabilityTheory.poissonMeasure 1).prod probeLocationLaw)
      {r : ℕ × (ℕ → ℝ) | ((probeTest k seen i q (f ({i} ∩ seen)) t
        (List.ofFn (fun j : Fin r.1 => r.2 j)) r.1).run f).1.passed = true} =
      ENNReal.ofReal (Real.exp (-exposure k (probeObservation seen i f) q t)) := by
  have heq : {r : ℕ × (ℕ → ℝ) | ((probeTest k seen i q (f ({i} ∩ seen)) t
        (List.ofFn (fun j : Fin r.1 => r.2 j)) r.1).run f).1.passed = true} =
      VoidEvent (HistoricalRegion k (probeObservation seen i f) q t) := by
    ext r
    exact probeTest_count_pass_iff k seen i q t f r.1 r.2
  rw [heq]
  exact historical_void_probability k (probeObservation seen i f) q t ht ht1

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeKernel -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory ProbabilityTheory

abbrev ProbeProcess := ℕ × (ℕ → ℝ)

noncomputable def probeProcessLaw : Measure ProbeProcess :=
  (poissonMeasure 1).prod probeLocationLaw

instance probeProcessLaw_probability : IsProbabilityMeasure probeProcessLaw := by
  unfold probeProcessLaw
  infer_instance

/-- A complete current-element test, with no global truncation. -/
noncomputable def probePass {n : ℕ} (k : ℕ) (seen : Finset (Fin n)) (i : Fin n)
    (q : PricingMemory n) (t : ℝ) (f : Objective n) (r : ProbeProcess) : Bool :=
  ((probeTest k seen i q (f ({i} ∩ seen)) t
    (List.ofFn (fun j : Fin r.1 => r.2 j)) r.1).run f).1.passed

theorem measurable_probePass {n : ℕ} (k : ℕ) (seen : Finset (Fin n)) (i : Fin n)
    (q : PricingMemory n) (t : ℝ) (f : Objective n) :
    Measurable (probePass k seen i q t f) := by
  apply measurable_to_bool
  have heq : (probePass k seen i q t f) ⁻¹' {true} =
      VoidEvent (HistoricalRegion k (probeObservation seen i f) q t) := by
    ext r
    exact probeTest_count_pass_iff k seen i q t f r.1 r.2
  rw [heq]
  exact voidEvent_measurable _ (historicalRegion_measurable k _ q t)

/-- Two Boolean laws agree as soon as they have the same passing probability. -/
theorem bool_law_eq_of_true {μ ν : Measure Bool} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ {true} = ν {true}) : μ = ν := by
  apply Measure.ext_of_singleton
  intro b
  cases b with
  | true => exact h
  | false =>
    have heq : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [heq, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ, measure_univ, h]

/-- A fresh uniform coin has the desired threshold probability, including the
endpoints; the weak versus strict comparison has no effect on this law. -/
theorem uniform_coin_probability (p : ℝ) (_hp : 0 ≤ p) (hp1 : p ≤ 1) :
    unitProbeLaw {u | u ≤ p} = ENNReal.ofReal p := by
  change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Iic p) = _
  rw [Measure.restrict_apply measurableSet_Iic]
  have heq : Set.Iic p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 p := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · intro h; exact ⟨h.2.1, h.1⟩
    · intro h; exact ⟨h.2, h.1, h.2.trans hp1⟩
  rw [heq, Real.volume_Icc, sub_zero]

/-- Equality of the complete local decision laws for every fixed history.
The adaptive induction and product-measure transport are supplied in
`ProbeDecisionModel.lean` and `ProbeExecutionLaw.lean`. -/
theorem probePass_law_eq_coin {n : ℕ} (k : ℕ) (seen : Finset (Fin n)) (i : Fin n)
    (q : PricingMemory n) (t : ℝ) (f : Objective n) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    probeProcessLaw.map (probePass k seen i q t f) =
      unitProbeLaw.map (fun u => decide (u ≤ Real.exp (-exposure k (probeObservation seen i f) q t))) := by
  classical
  let p := Real.exp (-exposure k (probeObservation seen i f) q t)
  have hm := measurable_probePass k seen i q t f
  have hc : Measurable (fun u : ℝ => decide (u ≤ p)) := by
    apply measurable_to_bool
    simpa only [id_eq, probeProcessLaw, probePass, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
      (measurableSet_le measurable_id (measurable_const (a := p)))
  apply bool_law_eq_of_true
  rw [Measure.map_apply hm (measurableSet_singleton true),
    Measure.map_apply hc (measurableSet_singleton true)]
  have hp : 0 ≤ p := (Real.exp_pos _).le
  have hp1 : p ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h := (actual_exposure_bounds k (probeObservation seen i f) q t ht).1
    linarith
  have hu := uniform_coin_probability p hp hp1
  simpa only [id_eq, probeProcessLaw, probePass, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using
    (probeTest_pass_probability k seen i q t f ht ht1).trans hu.symm

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeDecisionModel -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

/-- Public decision state: no unseen private processes, private coin function,
or numerical fuel is read by this analysis state. PricingMemory.coins is retained
as an inert field and is not inspected by any definition below. -/
structure ProbePublicState (n : ℕ) where
  pricing : PricingMemory n
  seen : Finset (Fin n)
  accepted : Finset (Fin n)

noncomputable def probeTime {n : ℕ} (k : ℕ) (s : ProbePublicState n) : ℝ :=
  (s.pricing.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k)

def ProbeWindow {n : ℕ} (k : ℕ) (s : ProbePublicState n) : Prop :=
  s.accepted.card < k ∧ sampleCutoff k ≤ s.pricing.clocks.headD 0 ∧ probeTime k s ≤ pricingStop k

/-- Deterministic update with a supplied attenuation-test result. Current
eligibility, sampling, the horizon, and the cardinality cap are still enforced. -/
noncomputable def probePublicAdvance {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) (pass : Bool) : ProbePublicState n := by
  classical
  let seen := insert e s.seen
  let q := s.pricing
  let singleton := f ({e} ∩ seen)
  let raw := q.clocks.headD 0
  let t := probeTime k s
  exact if k ≤ s.accepted.card then {s with seen := seen}
    else if raw < sampleCutoff k then
      let snap := {q.current with scale := max q.current.scale singleton}
      ⟨{q with clocks := q.clocks.tail, current := snap, history := [(0,snap)]}, seen, s.accepted⟩
    else if pricingStop k < t then
      ⟨{q with clocks := q.clocks.tail}, seen, s.accepted⟩
    else
      let nextValue := f (insert e q.current.accepted ∩ seen)
      let accept := decide (eligible k (probeObservation seen e f) q.current t) && pass
      ⟨probeFinish q e singleton nextValue t accept, seen,
        if accept then insert e s.accepted else s.accepted⟩

/-- The analysis may sample a redundant attenuation test for an ineligible
arrival; probePublicAdvance then ignores that test's outcome. -/
noncomputable def processDecision {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) : ProbeProcess → Bool := by
  classical
  exact if ProbeWindow k s then probePass k (insert e s.seen) e s.pricing (probeTime k s) f
    else fun _ => false

noncomputable def coinDecision {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) : ℝ → Bool := by
  classical
  exact if ProbeWindow k s then fun u => decide
    (u ≤ Real.exp (-exposure k (probeObservation (insert e s.seen) e f) s.pricing (probeTime k s)))
    else fun _ => false

theorem measurable_processDecision {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) : Measurable (processDecision k f s e) := by
  classical
  unfold processDecision
  split
  · exact measurable_probePass _ _ _ _ _ _
  · exact measurable_const

theorem measurable_coinDecision {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) : Measurable (coinDecision k f s e) := by
  classical
  unfold coinDecision
  split
  · apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using
      measurableSet_le measurable_id (measurable_const (a :=
        Real.exp (-exposure k (probeObservation (insert e s.seen) e f) s.pricing (probeTime k s))))
  · exact measurable_const

theorem processDecision_law_eq_coin {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (s : ProbePublicState n) (e : Fin n) :
    probeProcessLaw.map (processDecision k f s e) =
      unitProbeLaw.map (coinDecision k f s e) := by
  classical
  unfold processDecision coinDecision
  split
  · rename_i hwindow
    have hkR : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hp : sampleCutoff k < 1 := by
      unfold sampleCutoff
      exact (div_lt_one (by linarith)).mpr hkR
    have ht : 0 ≤ probeTime k s :=
      div_nonneg (sub_nonneg.mpr hwindow.2.1) (by linarith)
    have ht1 : probeTime k s ≤ 1 :=
      hwindow.2.2.trans (pricingStop_lt_one k (by omega)).le
    exact probePass_law_eq_coin _ _ _ _ _ _ ht ht1
  · simp

noncomputable def probeDecisionTree {n : ℕ} (k : ℕ) (f : Objective n) :
    (l : List (Fin n)) → ProbePublicState n → DecisionTree ProbeProcess (Finset (Fin n)) l.length
  | [], s => .leaf s.accepted
  | e :: l, s => .node (processDecision k f s e) (measurable_processDecision k f s e)
      (probeDecisionTree k f l (probePublicAdvance k f s e true))
      (probeDecisionTree k f l (probePublicAdvance k f s e false))

noncomputable def coinDecisionTree {n : ℕ} (k : ℕ) (f : Objective n) :
    (l : List (Fin n)) → ProbePublicState n → DecisionTree ℝ (Finset (Fin n)) l.length
  | [], s => .leaf s.accepted
  | e :: l, s => .node (coinDecision k f s e) (measurable_coinDecision k f s e)
      (coinDecisionTree k f l (probePublicAdvance k f s e true))
      (coinDecisionTree k f l (probePublicAdvance k f s e false))

/-- Exact adaptive law induction for the detached decision model. The actual Policy
runners are related to these trees in `ProbeTreeExecution.lean` and
`CoinTreeExecution.lean`. -/
theorem probeDecisionTrees_sameLaw {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (l : List (Fin n)) (s : ProbePublicState n) :
    DecisionTree.SameLaw probeProcessLaw unitProbeLaw
      (probeDecisionTree k f l s) (coinDecisionTree k f l s) := by
  induction l generalizing s with
  | nil => exact .leaf s.accepted
  | cons e l ih =>
    exact .node (processDecision_law_eq_coin k hk f s e) (ih _) (ih _)

theorem probeDecisionTrees_expectation_eq {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (l : List (Fin n)) (s : ProbePublicState n) :
    (probeDecisionTree k f l s).expectation probeProcessLaw f =
      (coinDecisionTree k f l s).expectation unitProbeLaw f :=
  (probeDecisionTrees_sameLaw k hk f l s).expectation_eq f

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeDecisionBridge -/
section
namespace SubmodularSecretary.Beyond
set_option maxHeartbeats 1500000

/-- Projection of the unlimited runner to the deterministic decision state. -/
def unlimitedPublic {n k : ℕ} (s : QueryState (unlimitedProbePolicy n k)) : ProbePublicState n :=
  ⟨s.core.memory.pricing, s.core.seen, s.core.accepted⟩

/-- One unlimited step agrees with the detached decision model, and never
introduces the global-budget stop flag. -/
theorem unlimited_probe_step_public {n k : ℕ} (f : Objective n)
    (s : QueryState (unlimitedProbePolicy n k)) (e : Fin n) (r : ProbeProcess)
    (hstop : s.core.memory.stopped = false)
    (hpoints : s.core.memory.points e = List.ofFn (fun j : Fin r.1 => r.2 j)) :
    let out := queryAdvance (unlimitedProbePolicy n k) k f s e
    out.core.memory.stopped = false ∧
      unlimitedPublic out = probePublicAdvance k f (unlimitedPublic s) e
        (processDecision k f (unlimitedPublic s) e r) := by
  classical
  have hs := probeStep_resources n k
    {s.core.memory with remaining := (s.core.memory.points e).length}
    (insert e s.core.seen) s.core.accepted e f
  refine ⟨hs.2.2 hstop le_rfl, ?_⟩
  clear hs
  rcases s with ⟨⟨⟨q, points, fuel, stopped⟩, seen, accepted⟩, calls⟩
  dsimp only at hstop hpoints
  set singleton := f ({e} ∩ insert e seen) with hsingleton
  set value := f (insert e q.current.accepted ∩ insert e seen) with hvalue
  set t := (q.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k) with ht
  let active : Prop := (q.current.scale < singleton ∧ 0 < value - q.current.value) ∨
    (¬q.current.scale < singleton ∧ q.current.price k t < value - q.current.value)
  have he : eligible k (probeObservation (insert e seen) e f) q.current t ↔ active := by
    change (if q.current.scale < singleton then 0 < value - q.current.value
      else q.current.price k t < value - q.current.value) ↔ active
    unfold active
    by_cases hh : q.current.scale < singleton <;>
      simp only [hh, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        true_and, false_and, true_or, false_or, or_false]
  by_cases hcap : k ≤ accepted.card
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and, and_false, and_true, true_and, List.length_ofFn, queryAdvance, unlimitedProbePolicy, unlimitedPublic, probePublicAdvance,
      probeStep, hstop, hcap, OracleProgram.run, Nat.not_lt.mpr hcap]
  · have hcard : accepted.card < k := Nat.lt_of_not_ge hcap
    by_cases hsample : q.clocks.headD 0 < sampleCutoff k
    · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and, and_false, and_true, true_and, List.length_ofFn, queryAdvance, unlimitedProbePolicy, unlimitedPublic, probePublicAdvance,
        probeStep, hstop, hcap, hsample, OracleProgram.run]
    · by_cases hexpired : pricingStop k < t
      · simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and, and_false, and_true, true_and, List.length_ofFn, queryAdvance, unlimitedProbePolicy, unlimitedPublic, probePublicAdvance,
          probeStep, hstop, hcap, hsample, OracleProgram.run, probeTime, ← ht, hexpired]
      · have hwindow : ProbeWindow k ⟨q,seen,accepted⟩ :=
          ⟨hcard, le_of_not_gt hsample, le_of_not_gt hexpired⟩
        by_cases hactive : active
        · have he' := he.mpr hactive
          simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and, and_false, and_true, true_and, List.length_ofFn, queryAdvance, unlimitedProbePolicy, unlimitedPublic, probePublicAdvance,
            probeStep, hstop, hcap, hcard, hsample, OracleProgram.run, OracleProgram.run_bind,
            probeTime, ← ht, ← hsingleton, ← hvalue, show
              ((q.current.scale < singleton ∧ 0 < value - q.current.value) ∨
              (¬q.current.scale < singleton ∧ q.current.price k t < value - q.current.value)) from hactive,
            hexpired, he', processDecision, hwindow, probePass, hpoints]
          simp
        · have he' := mt he.mp hactive
          simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and, and_false, and_true, true_and, List.length_ofFn, queryAdvance, unlimitedProbePolicy, unlimitedPublic, probePublicAdvance,
            probeStep, hstop, hcap, hcard, hsample, OracleProgram.run, OracleProgram.run_bind,
            probeTime, ← ht, ← hsingleton, ← hvalue, show
              ¬((q.current.scale < singleton ∧ 0 < value - q.current.value) ∨
              (¬q.current.scale < singleton ∧ q.current.price k t < value - q.current.value)) from hactive,
            hexpired, he']
          simp


end SubmodularSecretary.Beyond
end

/-! ## Beyond.DecisionTape -/
section
namespace SubmodularSecretary.Beyond

/-- Read seeds randomness in the supplied arrival order. -/
def decisionTape {α β : Type} (l : List α) (seeds : α → β) : Fin l.length → β :=
  fun j => seeds (l.get j)

@[simp] theorem decisionTape_cons_zero {α β : Type} (e : α) (l : List α) (seeds : α → β) :
    decisionTape (e :: l) seeds 0 = seeds e := rfl

@[simp] theorem decisionTape_cons_succ {α β : Type} (e : α) (l : List α) (seeds : α → β)
    (j : Fin l.length) :
    decisionTape (e :: l) seeds j.succ = decisionTape l seeds j := rfl

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeTreeExecution -/
section
namespace SubmodularSecretary.Beyond

/-- Exact pathwise interpretation of the unlimited decision tree. No
independence or absence of repeated labels is needed for this deterministic
identity; those conditions enter only when transporting the seed laws. -/
theorem probeDecisionTree_eq_queryFold {n k : ℕ} (f : Objective n) (l : List (Fin n))
    (processes : Fin n → ProbeProcess) (s : QueryState (unlimitedProbePolicy n k))
    (hstop : s.core.memory.stopped = false)
    (hpoints : ∀ e, s.core.memory.points e =
      List.ofFn (fun j : Fin (processes e).1 => (processes e).2 j)) :
    (probeDecisionTree k f l (unlimitedPublic s)).eval (decisionTape l processes) =
      (l.foldl (queryAdvance (unlimitedProbePolicy n k) k f) s).core.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    let next := queryAdvance (unlimitedProbePolicy n k) k f s e
    have hstep := unlimited_probe_step_public f s e (processes e) hstop (hpoints e)
    have hpnext : ∀ j, next.core.memory.points j =
        List.ofFn (fun z : Fin (processes j).1 => (processes j).2 z) := by
      intro j
      have hp := (probeStep_resources n k
        {s.core.memory with remaining := (s.core.memory.points e).length}
        (insert e s.core.seen) s.core.accepted e f).1
      change ((probeStep n k {s.core.memory with remaining := (s.core.memory.points e).length}
        (insert e s.core.seen) s.core.accepted e).run f).1.1.points j = _
      rw [hp, hpoints]
    change _ = (l.foldl (queryAdvance (unlimitedProbePolicy n k) k f) next).core.accepted
    rw [← ih next hstep.1 hpnext, hstep.2]
    simp only [probeDecisionTree, DecisionTree.eval, decisionTape_cons_zero, decisionTape_cons_succ]
    exact (show ∀ b : Bool,
      (if b then (probeDecisionTree k f l (probePublicAdvance k f (unlimitedPublic s) e true)).eval
        (decisionTape l processes) else
        (probeDecisionTree k f l (probePublicAdvance k f (unlimitedPublic s) e false)).eval
        (decisionTape l processes)) =
      (probeDecisionTree k f l (probePublicAdvance k f (unlimitedPublic s) e b)).eval
        (decisionTape l processes) from by intro b; cases b <;> rfl) _

noncomputable def initialProbePublic (n : ℕ) (f : Objective n) (clocks : Fin n → ℝ) :
    ProbePublicState n := ⟨pricingInitial (clocks, fun _ => 0) (f ∅), ∅, ∅⟩

/-- The actual unlimited policy output is exactly the decision-tree output
with private probe processes read in arrival order. -/
theorem unlimitedProbe_output_eq_tree (n k : ℕ) (f : Objective n)
    (seed : ProbeSeed n) (π : Equiv.Perm (Fin n)) :
    output (unlimitedProbePolicy n k).toPolicy k f seed π =
      (probeDecisionTree k f ((List.finRange n).map π) (initialProbePublic n f seed.1)).eval
        (decisionTape ((List.finRange n).map π) (fun i => (seed.2.1 i, seed.2.2 i))) := by
  have h := probeDecisionTree_eq_queryFold f ((List.finRange n).map π)
    (fun i => (seed.2.1 i, seed.2.2 i))
    (⟨⟨probeInitial seed (f ∅), ∅, ∅⟩, [∅]⟩ : QueryState (unlimitedProbePolicy n k)) rfl (fun _ => rfl)
  change _ = _ at h
  unfold output
  rw [← queryRunList_core (unlimitedProbePolicy n k) k f seed ((List.finRange n).map π)]
  exact h.symm

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeFinishBridge -/
section
namespace SubmodularSecretary.Beyond

/-- The original active-time transition is exactly the shared cache/epoch
update with its uniform-threshold acceptance decision supplied explicitly. -/
theorem pricingStepAt_eq_probeFinish {n : ℕ} (k : ℕ) (q : PricingMemory n)
    (o : Observation n) (raw coin : ℝ)
    (hsample : ¬ raw < sampleCutoff k)
    (hstop : ¬ pricingStop k < (raw - sampleCutoff k) / (1 - sampleCutoff k)) :
    let t := (raw - sampleCutoff k) / (1 - sampleCutoff k)
    let accept := @decide (eligible k o q.current t ∧ coin ≤ Real.exp (-exposure k o q t)) (Classical.propDecidable _)
    let finish := probeFinish q o.current (o.value {o.current})
      (o.value (insert o.current q.current.accepted)) t accept
    pricingStepAt n k raw coin q.current q.history q.resets o =
      ((finish.current, finish.history, finish.resets), accept) := by
  classical
  have he : exposure k o ⟨[], fun _ => 0, q.current, q.history, q.resets⟩
      ((raw - sampleCutoff k) / (1 - sampleCutoff k)) =
      exposure k o q ((raw - sampleCutoff k) / (1 - sampleCutoff k)) := rfl
  simp only [pricingStepAt, hsample, hstop, ↓reduceIte, he]
  by_cases hP : eligible k o q.current ((raw - sampleCutoff k) / (1 - sampleCutoff k)) ∧
      coin ≤ Real.exp (-exposure k o q ((raw - sampleCutoff k) / (1 - sampleCutoff k)))
  all_goals simp only [hP, decide_true, decide_false, probeFinish, Bool.false_eq_true,
    ↓reduceIte, true_or, false_or]
  all_goals split_ifs <;> simp_all

end SubmodularSecretary.Beyond
end

/-! ## Beyond.CoinDecisionBridge -/
section
namespace SubmodularSecretary.Beyond
set_option maxHeartbeats 1500000

/-- Erase the unused coin store from the public state; the current coin is
supplied separately to the transition. -/
def coinPublic {n k : ℕ} (s : ExecutionState (attenuatedPricing n k)) : ProbePublicState n :=
  ⟨{s.memory with coins := fun _ => 0}, s.seen, s.accepted⟩

/-- Before the cap binds, the original restricted-oracle policy agrees exactly
with the detached uniform-coin decision transition. -/
theorem pricing_step_public {n k : ℕ} (f : Objective n)
    (s : ExecutionState (attenuatedPricing n k)) (e : Fin n)
    (hcap : s.accepted.card < k) :
    coinPublic (advance (attenuatedPricing n k) k f s e) =
      probePublicAdvance k f (coinPublic s) e
        (coinDecision k f (coinPublic s) e (s.memory.coins e)) := by
  classical
  rcases s with ⟨q, seen, accepted⟩
  dsimp only at hcap
  have hnot : ¬ k ≤ accepted.card := Nat.not_le.mpr hcap
  by_cases hsample : q.clocks.headD 0 < sampleCutoff k
  · simp only [advance, attenuatedPricing, pricingStep, pricingStepAt, coinPublic,
      probePublicAdvance, hsample, hnot, ↓reduceIte, Bool.false_eq_true, false_and]
    rfl
  · by_cases hexpired : pricingStop k < (q.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k)
    · simp only [advance, attenuatedPricing, pricingStep, pricingStepAt, coinPublic,
        probePublicAdvance, hsample, hnot, probeTime, hexpired, ↓reduceIte,
        Bool.false_eq_true, false_and]
    · let o : Observation n := ⟨insert e seen, accepted, e, fun S => f S.val⟩
      set t := (q.clocks.headD 0 - sampleCutoff k) / (1 - sampleCutoff k) with ht
      have hcore := pricingStepAt_eq_probeFinish k q o (q.clocks.headD 0) (q.coins e) hsample hexpired
      have hwindow : ProbeWindow k ⟨{q with coins := fun _ => 0},seen,accepted⟩ :=
        ⟨hcap, le_of_not_gt hsample, le_of_not_gt hexpired⟩
      have hExp : exposure k (probeObservation (insert e seen) e f)
          {q with coins := fun _ => 0} t = exposure k o q t := rfl
      have hElig : eligible k (probeObservation (insert e seen) e f) q.current t =
          eligible k o q.current t := rfl
      simp only [advance, attenuatedPricing, pricingStep, coinPublic,
        probePublicAdvance, coinDecision, hwindow, hcap, hnot, hsample,
        probeTime, hexpired, ↓reduceIte, and_true]
      rw [hcore]
      change ¬ pricingStop k < t at hexpired
      simp only [← ht, hExp, hElig, Bool.decide_and, and_true, hcap, hexpired, ↓reduceIte]
      rfl

/-- Once the cap binds, every continuation of the decision tree keeps the same
accepted set, even though the original policy may continue updating memory. -/
theorem coinDecisionTree_full {n : ℕ} (k : ℕ) (f : Objective n) (l : List (Fin n))
    (s : ProbePublicState n) (tape : Fin l.length → ℝ) (hcap : k ≤ s.accepted.card) :
    (coinDecisionTree k f l s).eval tape = s.accepted := by
  classical
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    simp only [coinDecisionTree, DecisionTree.eval, coinDecision, ProbeWindow,
      Nat.not_lt.mpr hcap, false_and, ↓reduceIte, Bool.false_eq_true]
    have ha : (probePublicAdvance k f s e false).accepted = s.accepted := by
      simp [probePublicAdvance, hcap]
    simpa only [ha] using ih (probePublicAdvance k f s e false)
      (fun i => tape i.succ) (by simpa only [ha] using hcap)

end SubmodularSecretary.Beyond
end

/-! ## Beyond.CoinTreeExecution -/
section
namespace SubmodularSecretary.Beyond

theorem pricing_advance_coins {n k : ℕ} (f : Objective n)
    (s : ExecutionState (attenuatedPricing n k)) (e : Fin n) :
    (advance (attenuatedPricing n k) k f s e).memory.coins = s.memory.coins := rfl

/-- Exact output refinement of the original uniform-coin policy by the
detached tree; memory differences after the cap cannot change the output. -/
theorem coinDecisionTree_eq_policyFold {n k : ℕ} (f : Objective n) (l : List (Fin n))
    (coins : Fin n → ℝ) (s : ExecutionState (attenuatedPricing n k))
    (hcoins : s.memory.coins = coins) :
    (coinDecisionTree k f l (coinPublic s)).eval (decisionTape l coins) =
      (l.foldl (advance (attenuatedPricing n k) k f) s).accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    by_cases hcap : s.accepted.card < k
    · let next := advance (attenuatedPricing n k) k f s e
      have hcnext : next.memory.coins = coins := (pricing_advance_coins f s e).trans hcoins
      change _ = (l.foldl (advance (attenuatedPricing n k) k f) next).accepted
      rw [← ih next hcnext, pricing_step_public f s e hcap]
      simp only [coinDecisionTree, DecisionTree.eval, decisionTape_cons_zero, decisionTape_cons_succ, hcoins]
      exact (show ∀ b : Bool,
        (if b then (coinDecisionTree k f l (probePublicAdvance k f (coinPublic s) e true)).eval
          (decisionTape l coins) else
          (coinDecisionTree k f l (probePublicAdvance k f (coinPublic s) e false)).eval
          (decisionTape l coins)) =
        (coinDecisionTree k f l (probePublicAdvance k f (coinPublic s) e b)).eval
          (decisionTape l coins) from by intro b; cases b <;> rfl) _
    · rw [coinDecisionTree_full k f (e :: l) (coinPublic s) _ (Nat.le_of_not_gt hcap),
        policy_fold_full _ k f (e :: l) s (Nat.le_of_not_gt hcap)]
      rfl

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeTapeLaw -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory ProbabilityTheory

/-- Assemble the actual count/location seed from independent per-label process
pairs. This rearrangement preserves the full seed measure exactly. -/
theorem probe_process_seed_preserving (n : ℕ) :
    MeasurePreserving
      (fun r : (Fin n → ℝ) × (Fin n → ProbeProcess) =>
        (r.1, (fun i => (r.2 i).1), (fun i => (r.2 i).2)))
      ((uniformClocks n).prod (Measure.pi (fun _ : Fin n => probeProcessLaw)))
      (poissonProbeLaw n) := by
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  letI : IsProbabilityMeasure (uniformClocks n) := by unfold uniformClocks; infer_instance
  have h := measurePreserving_arrowProdEquivProdArrow ℕ (ℕ → ℝ) (Fin n)
    (fun _ => poissonMeasure 1) (fun _ => probeLocationLaw)
  exact (MeasurePreserving.id (uniformClocks n)).prod h

/-- The position-to-label equivalence induced by a full arrival permutation. -/
def arrivalTapeEquiv (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Fin (((List.finRange n).map π).length) ≃ Fin n :=
  (finCongr (by simp)).trans π

theorem decisionTape_perm_eq {α : Type} (n : ℕ) (π : Equiv.Perm (Fin n)) (seeds : Fin n → α) :
    decisionTape ((List.finRange n).map π) seeds = seeds ∘ arrivalTapeEquiv n π := by
  funext j
  simp only [decisionTape, arrivalTapeEquiv, List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Function.comp_apply, Equiv.trans_apply, finCongr_apply]
  apply congrArg seeds
  apply congrArg π
  apply Fin.ext
  rfl

/-- Independent identically distributed private processes remain independent
when read in arrival order. The source and target index types may have
propositionally, rather than definitionally, equal cardinality. -/
theorem decisionTape_preserving {α : Type} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (n : ℕ) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (decisionTape ((List.finRange n).map π))
      (Measure.pi (fun _ : Fin n => μ))
      (Measure.pi (fun _ : Fin (((List.finRange n).map π).length) => μ)) := by
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin (((List.finRange n).map π).length) => μ) (arrivalTapeEquiv n π).symm
  convert h using 1
  funext seeds j
  simp [decisionTape_perm_eq, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Function.comp_def]

/-- Expected decision-tree value is unchanged by assigning per-label private
randomness to its unique position in the arrival permutation. -/
theorem decisionTape_integral {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (π : Equiv.Perm (Fin n))
    (tree : DecisionTree α (Finset (Fin n)) (((List.finRange n).map π).length))
    (f : Objective n) :
    (∫ seeds, f (tree.eval (decisionTape ((List.finRange n).map π) seeds))
      ∂Measure.pi (fun _ : Fin n => μ)) = tree.expectation μ f :=
  preserving_integral (decisionTape_preserving μ n π) _ (tree.integrable_eval μ f).aestronglyMeasurable

end SubmodularSecretary.Beyond
end

/-! ## Beyond.UnlimitedProbeAdmissibility -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory Finset

structure MeasurableUnlimitedProbeExecution {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (s : Ω → QueryState (unlimitedProbePolicy n k)) : Prop where
  memory : MeasurableProbeMemory (fun ω => (s ω).core.memory)
  seen : Measurable (fun ω => (s ω).core.seen)
  accepted : Measurable (fun ω => (s ω).core.accepted)

theorem measurable_queryAdvance_unlimitedProbe {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (f : Objective n) (s : Ω → QueryState (unlimitedProbePolicy n k))
    (hs : MeasurableUnlimitedProbeExecution s) (e : Fin n)
    (us : List (Ω → ℝ)) (hus : ∀ u ∈ us, Measurable u)
    (hpoints : ∀ ω, (s ω).core.memory.points e = us.map (fun u => u ω)) :
    MeasurableUnlimitedProbeExecution (fun ω => queryAdvance (unlimitedProbePolicy n k) k f (s ω) e) := by
  classical
  let seen : Ω → Finset (Fin n) := fun ω => insert e (s ω).core.seen
  have hseen : Measurable seen :=
    (show Measurable (fun A : Finset (Fin n) => insert e A) from Measurable.of_discrete).comp hs.seen
  let step : Ω → ProbeMemory n × Bool := fun ω =>
    ((probeStep n k {(s ω).core.memory with remaining := ((s ω).core.memory.points e).length} (seen ω) (s ω).core.accepted e).run f).1
  have hstep : MeasurableProbeStep step :=
    MeasurableProbeStep.select
      (fun data ω => ((probeStep n k {(s ω).core.memory with remaining := ((s ω).core.memory.points e).length} data.1 data.2 e).run f).1)
      (fun data => by
        have h := measurable_probeStep k data.1 data.2 e f
          (fun ω => {(s ω).core.memory with remaining := us.length})
          ⟨hs.memory.pricing, measurable_const, hs.memory.stopped⟩ us hus hpoints
        simpa only [hpoints, List.length_map] using h)
      (fun ω => (seen ω, (s ω).core.accepted)) (hseen.prodMk hs.accepted)
  have hcap : MeasurableSet {ω | (step ω).2 = true ∧ (s ω).core.accepted.card < k} :=
    (hstep.accept (measurableSet_singleton true)).inter
      (measurableSet_lt
        ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp hs.accepted)
        measurable_const)
  refine ⟨hstep.memory, hseen, ?_⟩
  exact Measurable.ite hcap
    ((show Measurable (fun A : Finset (Fin n) => insert e A) from Measurable.of_discrete).comp hs.accepted)
    hs.accepted

theorem measurable_queryFold_unlimitedProbe {Ω : Type*} [MeasurableSpace Ω] {n k : ℕ}
    (f : Objective n) (l : List (Fin n)) (s : Ω → QueryState (unlimitedProbePolicy n k))
    (hs : MeasurableUnlimitedProbeExecution s)
    (us : Fin n → List (Ω → ℝ)) (hus : ∀ e u, u ∈ us e → Measurable u)
    (hpoints : ∀ ω e, (s ω).core.memory.points e = (us e).map (fun u => u ω)) :
    MeasurableUnlimitedProbeExecution (fun ω => l.foldl (queryAdvance (unlimitedProbePolicy n k) k f) (s ω)) := by
  induction l generalizing s with
  | nil => exact hs
  | cons e l ih =>
    apply ih _ (measurable_queryAdvance_unlimitedProbe f s hs e (us e) (hus e) (fun ω => hpoints ω e))
    intro ω j
    have hp := (probeStep_resources n k {(s ω).core.memory with remaining := ((s ω).core.memory.points e).length} (insert e (s ω).core.seen)
      (s ω).core.accepted e f).1
    change ((probeStep n k {(s ω).core.memory with remaining := ((s ω).core.memory.points e).length} (insert e (s ω).core.seen)
      (s ω).core.accepted e).run f).1.1.points j = _
    rw [hp, hpoints]

/-- With the count vector fixed, the complete unlimited execution is jointly
measurable in all clocks and probe locations. -/
theorem measurable_unlimitedProbe_output_fixed_counts (n k : ℕ) (f : Objective n)
    (counts : Fin n → ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable (fun r : (Fin n → ℝ) × (Fin n → ℕ → ℝ) =>
      output (unlimitedProbePolicy n k).toPolicy k f (r.1, counts, r.2) π) := by
  let us (e : Fin n) : List (((Fin n → ℝ) × (Fin n → ℕ → ℝ)) → ℝ) :=
    List.ofFn (fun j : Fin (counts e) => fun r => r.2 e j)
  have hus : ∀ e u, u ∈ us e → Measurable u := by
    intro e u hu
    rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩
    fun_prop
  let initial : ((Fin n → ℝ) × (Fin n → ℕ → ℝ)) → QueryState (unlimitedProbePolicy n k) :=
    fun r => ⟨⟨probeInitial (r.1,counts,r.2) (f ∅), ∅, ∅⟩, [∅]⟩
  have hi : MeasurableUnlimitedProbeExecution initial := by
    refine ⟨⟨⟨?_, .const _, .cons measurable_const (.const _) .nil, measurable_const⟩,
      measurable_const, measurable_const⟩, measurable_const, measurable_const⟩
    intro j
    exact (measurable_sorted_clock n j).comp measurable_fst
  have hp : ∀ r e, (initial r).core.memory.points e = (us e).map (fun u => u r) := by
    intro r e
    simp [initial, probeInitial, us, Function.comp_def]
  have hm := (measurable_queryFold_unlimitedProbe f ((List.finRange n).map π) initial hi us hus hp).accepted
  convert hm using 1
  funext r
  exact (congrArg ExecutionState.accepted
    (queryRunList_core (unlimitedProbePolicy n k) k f (r.1, counts, r.2) ((List.finRange n).map π))).symm

/-- Countable measurable selection of the Poisson count vector yields joint
measurability on the full private seed space used by the actual algorithm. -/
theorem measurable_unlimitedProbe_output (n k : ℕ) (f : Objective n) (π : Equiv.Perm (Fin n)) :
    Measurable (fun seed => output (unlimitedProbePolicy n k).toPolicy k f seed π) := by
  have h : Measurable (fun r : ((Fin n → ℝ) × (Fin n → ℕ → ℝ)) × (Fin n → ℕ) =>
      output (unlimitedProbePolicy n k).toPolicy k f (r.1.1, r.2, r.1.2) π) :=
    measurable_from_prod_countable_left (fun counts => measurable_unlimitedProbe_output_fixed_counts n k f counts π)
  exact h.comp (show Measurable (fun seed : ProbeSeed n => ((seed.1, seed.2.2), seed.2.1)) by fun_prop)

/-- The actual unlimited algorithm is admissible for every n and k and every
finite objective, without any monotonicity or submodularity assumption. -/
theorem unlimitedProbe_admissible (n k : ℕ) :
    Admissible (poissonProbeLaw n) (unlimitedProbePolicy n k).toPolicy k := by
  letI := poissonProbeLaw_probability n
  intro f π
  let out := fun seed => output (unlimitedProbePolicy n k).toPolicy k f seed π
  have hm : Measurable out := measurable_unlimitedProbe_output n k f π
  have hg : Integrable f ((poissonProbeLaw n).map out) := by
    have h : IntegrableOn f Set.univ ((poissonProbeLaw n).map out) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeCountTail -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory ProbabilityTheory

noncomputable def probeCountLaw (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.pi (fun _ : Fin n => poissonMeasure 1)

instance probeCountLaw_probability (n : ℕ) : IsProbabilityMeasure (probeCountLaw n) := by
  unfold probeCountLaw
  infer_instance

def totalProbes {n : ℕ} (counts : Fin n → ℕ) : ℕ := ∑ i, counts i

theorem totalProbes_two_integrable (n : ℕ) :
    Integrable (fun counts => (2 : ℝ)^(totalProbes counts)) (probeCountLaw n) := by
  simpa only [totalProbes, probeCountLaw, ← Finset.prod_pow_eq_pow_sum] using
    Integrable.fintype_prod (μ := fun _ : Fin n => poissonMeasure 1)
      (fun _ : Fin n => poisson_two_integrable 1)

theorem totalProbes_two_integral (n : ℕ) :
    (∫ counts, (2 : ℝ)^(totalProbes counts) ∂probeCountLaw n) = Real.exp n := by
  simp only [probeCountLaw, totalProbes, ← Finset.prod_pow_eq_pow_sum]
  rw [integral_fintype_prod_eq_prod]
  simp only [poisson_two_integral, NNReal.coe_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul, mul_one]

/-- Chernoff bound for the actual n independent Poisson(1) counts. This avoids
needing a separate convolution-law proof for their sum. -/
theorem totalProbes_double_tail (n : ℕ) :
    (probeCountLaw n).real {counts | 2*n < totalProbes counts} ≤
      Real.exp (-(2*Real.log 2-1)*(n : ℝ)) := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (μ := probeCountLaw n)
    (ae_of_all _ (fun counts => pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (totalProbes counts)))
    (totalProbes_two_integrable n) ((2 : ℝ)^(2*n))
  rw [totalProbes_two_integral] at h
  have hs : {counts : Fin n → ℕ | 2*n < totalProbes counts} ⊆
      {counts | (2 : ℝ)^(2*n) ≤ 2^(totalProbes counts)} := by
    intro counts hc
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt hc)
  have hm := measureReal_mono (μ := probeCountLaw n) hs
  have hp : 0 < (2 : ℝ)^(2*n) := by positivity
  have hb : (probeCountLaw n).real {counts | 2*n < totalProbes counts} ≤
      Real.exp (n : ℝ) / (2 : ℝ)^(2*n) := by
    apply (le_div_iff₀ hp).mpr
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hm hp.le).trans h
  apply hb.trans_eq
  have he : (2 : ℝ)^(2*n) = Real.exp ((2*n : ℕ)*Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [he, ← Real.exp_sub]
  congr 1
  push_cast
  ring

theorem poissonProbeLaw_counts (n : ℕ) :
    (poissonProbeLaw n).map (fun seed => seed.2.1) = probeCountLaw n := by
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  letI : IsProbabilityMeasure (uniformClocks n) := by
    unfold uniformClocks
    infer_instance
  change (poissonProbeLaw n).map (Prod.fst ∘ Prod.snd) = probeCountLaw n
  rw [← Measure.map_map measurable_fst measurable_snd, poissonProbeLaw,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

/-- The tail bound on the full private seed law actually used by the policy. -/
theorem poissonProbeLaw_total_tail (n : ℕ) :
    (poissonProbeLaw n).real {seed | 2*n < totalProbes seed.2.1} ≤
      Real.exp (-(2*Real.log 2-1)*(n : ℝ)) := by
  have h := totalProbes_double_tail n
  rw [← poissonProbeLaw_counts n, measureReal_def,
    Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet] at h
  exact h

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeExecutionCoupling -/
section
namespace SubmodularSecretary.Beyond

/-- Bounded and unlimited states agree on all decision data and their exact
oracle-call histories; only the numerical fuel fields may differ. -/
def ProbeCoupled {n k : ℕ}
    (a : QueryState (poissonProbePolicy n k))
    (b : QueryState (unlimitedProbePolicy n k)) : Prop :=
  a.core.memory.content = b.core.memory.content ∧ a.core.seen = b.core.seen ∧
    a.core.accepted = b.core.accepted ∧ a.calls = b.calls

theorem queryAdvance_probeCoupled {n k : ℕ} (f : Objective n)
    (a : QueryState (poissonProbePolicy n k))
    (b : QueryState (unlimitedProbePolicy n k)) (e : Fin n)
    (h : ProbeCoupled a b) (hfuel : (a.core.memory.points e).length ≤ a.core.memory.remaining) :
    ProbeCoupled (queryAdvance (poissonProbePolicy n k) k f a e)
      (queryAdvance (unlimitedProbePolicy n k) k f b e) := by
  rcases a with ⟨⟨⟨qa, pa, ra, sa⟩, va, aa⟩, ca⟩
  rcases b with ⟨⟨⟨qb, pb, rb, sb⟩, vb, ab⟩, cb⟩
  simp only [ProbeCoupled, ProbeMemory.content, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hs := probeStep_fuel_irrelevant n k ⟨qa,pa,ra,sa⟩ (insert e va) aa e f
    (pa e).length hfuel le_rfl
  dsimp only at hs
  rcases Prod.mk.inj hs with ⟨hcontent, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hpass, htrace⟩
  simp only [ProbeCoupled, queryAdvance, poissonProbePolicy, unlimitedProbePolicy]
  exact ⟨hcontent, trivial, congrArg (fun pass => if pass = true ∧ aa.card < k then insert e aa else aa) hpass,
    congrArg (fun trace => ca ++ trace) htrace⟩

/-- Fuel sufficient for all as-yet-unprocessed lists gives exact coupling for
an arbitrary suffix. No probabilistic assumption is used. -/
theorem queryFold_probeCoupled {n k : ℕ} (f : Objective n) (l : List (Fin n))
    (a : QueryState (poissonProbePolicy n k))
    (b : QueryState (unlimitedProbePolicy n k)) (h : ProbeCoupled a b)
    (hfuel : (l.map (fun e => (a.core.memory.points e).length)).sum ≤ a.core.memory.remaining) :
    ProbeCoupled (l.foldl (queryAdvance (poissonProbePolicy n k) k f) a)
      (l.foldl (queryAdvance (unlimitedProbePolicy n k) k f) b) := by
  induction l generalizing a b with
  | nil => exact h
  | cons e l ih =>
      have hf : (a.core.memory.points e).length ≤ a.core.memory.remaining := by
        simp only [List.map_cons, List.sum_cons] at hfuel
        omega
      have hs := probeStep_resources n k a.core.memory (insert e a.core.seen)
        a.core.accepted e f
      apply ih _ _ (queryAdvance_probeCoupled f a b e h hf)
      simp only [queryAdvance, poissonProbePolicy]
      dsimp only at hs
      rw [hs.1]
      simp only [List.map_cons, List.sum_cons] at hfuel
      omega

/-- Outside the total-probe tail event, the actual bounded policy and its
unlimited counterpart make exactly the same decisions and oracle requests. -/
theorem poissonProbe_coupled_of_total_le (n k : ℕ) (f : Objective n)
    (seed : ProbeSeed n) (π : Equiv.Perm (Fin n))
    (h : totalProbes seed.2.1 ≤ 2*n) :
    ProbeCoupled
      (queryRunList (poissonProbePolicy n k) k f seed ((List.finRange n).map π))
      (queryRunList (unlimitedProbePolicy n k) k f seed ((List.finRange n).map π)) := by
  apply queryFold_probeCoupled
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · simpa [poissonProbePolicy, probeInitial, List.map_map,
      List.sum_ofFn, ← List.ofFn_eq_map, totalProbes, Equiv.sum_comp] using h

/-- The pathwise output equality needed for the expected truncation bound. -/
theorem poissonProbe_output_eq_unlimited_of_total_le (n k : ℕ) (f : Objective n)
    (seed : ProbeSeed n) (π : Equiv.Perm (Fin n))
    (h : totalProbes seed.2.1 ≤ 2*n) :
    output (poissonProbePolicy n k).toPolicy k f seed π =
      output (unlimitedProbePolicy n k).toPolicy k f seed π := by
  have hc := (poissonProbe_coupled_of_total_le n k f seed π h).2.2.1
  simpa only [queryRunList_core, output] using hc

end SubmodularSecretary.Beyond
end

/-! ## Beyond.Truncation -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

/-- On the failure event only the unlimited output needs an optimum upper bound.
This does not assume monotonicity or compare the values of nested output sets. -/
theorem truncation_pointwise {n : ℕ} (k : ℕ) (f : Objective n) (hf : Nonnegative f)
    (A B : Finset (Fin n)) (hA : A.card ≤ k) (bad : Prop) [Decidable bad]
    (hagree : ¬bad → A = B) :
    f A ≤ f B + if bad then optimum k f else 0 := by
  by_cases h : bad
  · simp only [if_pos h]
    exact (le_optimum k f A hA).trans (by linarith [hf B])
  · simp only [if_neg h, add_zero, hagree h]
    rfl

/-- Coupling/truncation estimate used in `prop:queries`. All probabilistic
premises, including agreement away from failure, are explicit. -/
theorem truncation_expected_loss {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] {n : ℕ} (k : ℕ)
    (f : Objective n) (hf : Nonnegative f) (A B : Ω → Finset (Fin n))
    (hA : ∀ ω, (A ω).card ≤ k)
    (hAi : Integrable (fun ω => f (A ω)) law)
    (hBi : Integrable (fun ω => f (B ω)) law)
    (E : Set Ω) (hE : MeasurableSet E) (hagree : ∀ ω ∉ E, A ω = B ω) :
    (∫ ω, f (A ω) ∂law) - law.real E * optimum k f ≤ ∫ ω, f (B ω) ∂law := by
  classical
  have hI : Integrable (E.indicator (fun _ => optimum k f)) law :=
    (integrable_const _).indicator hE
  have hp : ∀ ω, f (A ω) ≤ f (B ω) + E.indicator (fun _ => optimum k f) ω := by
    intro ω
    simpa only [Set.indicator_apply] using
      truncation_pointwise k f hf (A ω) (B ω) (hA ω) (ω ∈ E) (hagree ω)
  have h := integral_mono hAi (hBi.add hI) hp
  simp only [Pi.add_apply] at h
  rw [integral_add hBi hI, integral_indicator hE] at h
  simp only [setIntegral_const, smul_eq_mul, measureReal_def] at h
  exact sub_le_iff_le_add.mpr (by simpa [add_comm, measureReal_def] using h)

end SubmodularSecretary.Beyond
end

/-! ## Beyond.Statements -/
section
/-! Faithful headline propositions. Definitions are not proofs; see STATUS_BEYOND.md. -/
namespace SubmodularSecretary.Beyond
open MeasureTheory Filter

/-- `prop:queries`: “at most 4n+1 value queries, all on subsets of arrived
 elements, and accepts at most k elements”, with the displayed finite guarantee.
Locality is enforced by QueryPolicy, and queryCount counts actual executed calls.
The private law explicitly generates Poisson probes; there is no optimum advice. -/
def PoissonProbeGuarantee : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < pricingStop k →
    Admissible (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k ∧
    (∀ f seed π, queryCount (poissonProbePolicy n k) k f seed π ≤ 4*n+1) ∧
    (∀ f seed π, (output (poissonProbePolicy n k).toPolicy k f seed π).card ≤ k) ∧
    ∀ f : Objective n, Nonnegative f → Submodular f →
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
        optimum k f * ((1-sampleCutoff k) *
          (μ*(1-Real.exp (-pricingStop k)) +
            (1-μ)*pricingStop k*Real.exp (-pricingStop k)) -
          200/(k+1 : ℝ)^3 - Real.exp (-(2*Real.log 2-1)*n)) ≤
        expectedValue (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k f

/-- `thm:main`: the same algorithm has linear query complexity, the general
O(log² k/k) rate, and the rate O(log k/√k) uniformly in μ (including μ=1). -/
def MainWithQueries : Prop :=
  ∃ (c : ℝ) (k₀ : ℕ), 0 ≤ c ∧ 1 ≤ k₀ ∧
    ∀ k n : ℕ, k₀ ≤ k → k ≤ n →
      Admissible (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k ∧
      (∀ f seed π, queryCount (poissonProbePolicy n k) k f seed π ≤ 4*n+1) ∧
      (∀ f seed π, (output (poissonProbePolicy n k).toPolicy k f seed π).card ≤ k) ∧
      ∀ f : Objective n, Nonnegative f → Submodular f →
        optimum k f * (Real.exp (-1)-c*(logBudget k)^2/k) ≤
          expectedValue (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k f ∧
        ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
          optimum k f * (Real.exp (-1)+μ*(1-2*Real.exp (-1))-
            c*logBudget k/Real.sqrt k) ≤
            expectedValue (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k f

/-- A fixed budget/size algorithm with a bound on actual calls and a uniform
objective guarantee. Algorithm and law are chosen before the objective. -/
def HasQueryGuarantee (n k bound : ℕ) (ratio : ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω) (law : Measure Ω) (P : QueryPolicy Ω n),
    IsProbabilityMeasure law ∧ @Admissible Ω m n law P.toPolicy k ∧
    (∀ f seed π, queryCount P k f seed π ≤ bound) ∧
    (∀ f seed π, (output P.toPolicy k f seed π).card ≤ k) ∧
    ∀ f : Objective n, Nonnegative f → Submodular f →
      optimum k f * ratio ≤ expectedValue law P.toPolicy k f

/-- `thm:beyond`: “knows only n and k ... polynomially many value queries ...
(1/e + 3.5·10⁻⁶ - o(1)) OPT”, uniformly in n≥k and f.
The polynomial is expressed by fixed natural coefficients C,d, with bound
C*(n+k+1)^d; both precede all parameters and inputs. -/
def BeyondGuarantee : Prop :=
  ∃ (C d : ℕ) (err : ℕ → ℝ),
    Tendsto err atTop (nhds 0) ∧ (∀ k, 0 ≤ err k) ∧
    ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      HasQueryGuarantee n k (C*(n+k+1)^d)
        (Real.exp (-1) + (35 : ℝ)/10000000 - err k)

/-- Uniform achievable ratio in the original Policy model, with arbitrary
private probability spaces and no oracle query restriction beyond locality. -/
def Achievable (k : ℕ) (r : ℝ) : Prop :=
  ∀ n : ℕ, k ≤ n →
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (law : Measure Ω) (P : Policy Ω n),
      IsProbabilityMeasure law ∧ @Admissible Ω m n law P k ∧
      ∀ f : Objective n, Nonnegative f → Submodular f →
        optimum k f * r ≤ expectedValue law P k f

/-- The optimal guaranteed ratio; the upper restriction removes no feasible
ratio for k≥1, since the constant-one objective bounds every ratio by one. -/
noncomputable def optimalRatio (k : ℕ) : ℝ := sSup {r | r ≤ 1 ∧ Achievable k r}

/-- Lower half of `cor:general-between`: “liminf ρ_k ≥ 1/e+3.5·10⁻⁶ > 1/e”. -/
def GeneralBetweenLower : Prop :=
  Real.exp (-1) + (35 : ℝ)/10000000 ≤ liminf optimalRatio atTop ∧
    Real.exp (-1) < liminf optimalRatio atTop

end SubmodularSecretary.Beyond
end

/-! ## PathIntegral -/
section
/-! Integration of a finite chronological state path. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def pathAt {State E : Type*} (step : State → E → State) (times : E → ℝ) :
    State → List E → ℝ → State
  | q, [], _ => q
  | q, i::l, u => if times i ≤ u then pathAt step times (step q i) l u else q

noncomputable def pathIntegral {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H : State → ℝ → ℝ) (T : ℝ) : State → ℝ → List E → ℝ
  | q, s, [] => ∫ u in s..T, H q u
  | q, s, i::l => (∫ u in s..times i, H q u)+pathIntegral step times H T (step q i) (times i) l

theorem pathAt_eq_fold_filter {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (q : State) (l : List E) (hsort : l.Pairwise (fun i j => times i ≤ times j)) (u : ℝ) :
    pathAt step times q l u = (l.filter (fun i => times i ≤ u)).foldl step q := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    by_cases ht : times i ≤ u
    · simpa only [pathAt, if_pos ht, List.filter_cons, decide_eq_true ht, ↓reduceIte, List.foldl_cons] using ih (step q i) hs.2
    · have hl : l.filter (fun j => times j ≤ u) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j hj
        simpa only [decide_eq_true_eq] using not_le.mpr ((lt_of_not_ge ht).trans_le (hs.1 j hj))
      simp [pathAt, ht, hl]

/-- A finite path is interval integrable, and its integral is the sum of the
continuous-state integrals between arrivals. Endpoints and timestamp ties are
handled by open-interval congruence. -/
theorem pathIntegral_eq_integral {State E : Type*} (step : State → E → State) (times : E → ℝ)
    (H : State → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) (T : ℝ)
    (q : State) (s : ℝ) (l : List E) (hsT : s ≤ T)
    (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (ht : ∀ i ∈ l, s ≤ times i ∧ times i ≤ T) :
    IntervalIntegrable (fun u => H (pathAt step times q l u) u) volume s T ∧
    pathIntegral step times H T q s l = ∫ u in s..T, H (pathAt step times q l u) u := by
  induction l generalizing q s with
  | nil => exact ⟨(hH q).intervalIntegrable s T,rfl⟩
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hi := ht i (by simp)
    have htail := ih (step q i) (times i) hi.2 hs.2
      (fun j hj => ⟨hs.1 j hj, (ht j (by simp [hj])).2⟩)
    have hleft : (Set.Ioo s (times i)).EqOn (H q)
        (fun u => H (pathAt step times q (i::l) u) u) := by
      intro u hu
      simp [pathAt, not_le.mpr hu.2]
    have hright : (Set.Ioo (times i) T).EqOn
        (fun u => H (pathAt step times (step q i) l u) u)
        (fun u => H (pathAt step times q (i::l) u) u) := by
      intro u hu
      simp [pathAt, hu.1.le]
    have hli : IntervalIntegrable (fun u => H (pathAt step times q (i::l) u) u) volume s (times i) :=
      ((hH q).intervalIntegrable s (times i)).congr_uIoo (by simpa only [Set.uIoo_of_le hi.1] using hleft)
    have hri : IntervalIntegrable (fun u => H (pathAt step times q (i::l) u) u) volume (times i) T :=
      htail.1.congr_uIoo (by simpa only [Set.uIoo_of_le hi.2] using hright)
    refine ⟨hli.trans hri, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hli hri]
    simp only [pathIntegral]
    rw [htail.2, intervalIntegral.integral_congr_Ioo_of_le hi.1 hleft,
      intervalIntegral.integral_congr_Ioo_of_le hi.2 hright]

end SubmodularSecretary
end

/-! ## CoreHistory -/
section
/-! Retrospective snapshot lookup is stable under future updates. These are
sample-path facts needed to identify the exposure integral with the deleted
execution's eligibility process. -/
namespace SubmodularSecretary

noncomputable def coreSnapshot {n : ℕ} (q : PricingCore n) (u : ℝ) : PriceSnapshot n :=
  snapshotAt ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ u

/-- An initial epoch is retained at every nonnegative analysis time. -/
def HistoryCovers {n : ℕ} (q : PricingCore n) (u : ℝ) : Prop :=
  ∃ event, q.2.1.find? (fun event => event.1 ≤ u) = some event

theorem coreInitial_covers {n : ℕ} (f : Objective n) (M u : ℝ) (hu : 0 ≤ u) :
    HistoryCovers (coreInitial f M) u := by
  simp [HistoryCovers, coreInitial, hu]

theorem coreStep_covers {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u) (hq : HistoryCovers q u) :
    HistoryCovers (coreStep k f times coins q i) u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold coreStep pricingStepAt HistoryCovers
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals by_cases htu : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u <;> simp_all
  all_goals aesop

theorem coreRunList_covers {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) :
    HistoryCovers (coreRunList k f M times coins l) u := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n), HistoryCovers q u →
      HistoryCovers (l.foldl (coreStep k f times coins) q) u := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih => intro q hq; exact ih _ (coreStep_covers k f times coins q i u hu hq)
  exact aux l _ (coreInitial_covers f M u hu)

/-- A post-sample transition cannot change an earlier historical snapshot,
even when it starts a new epoch or changes the current accepted set. -/
theorem coreStep_snapshot_before {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hq : HistoryCovers q u)
    (hsample : sampleCutoff k ≤ times i)
    (hu : u < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    coreSnapshot (coreStep k f times coins q i) u = coreSnapshot q u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold coreSnapshot snapshotAt coreStep pricingStepAt
  simp only [if_neg (not_lt.mpr hsample)]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [not_le.mpr hu, hevent]

/-- Every snapshot at a given time survives an arbitrary suffix of strictly
later arrivals. -/
theorem coreFold_snapshot_before {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) (hq : HistoryCovers q u)
    (hsample : ∀ i ∈ l, sampleCutoff k ≤ times i)
    (hlater : ∀ i ∈ l, u < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    coreSnapshot (l.foldl (coreStep k f times coins) q) u = coreSnapshot q u := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (coreStep_covers k f times coins q i u hu hq)
      (fun j hj => hsample j (by simp [hj])) (fun j hj => hlater j (by simp [hj]))]
    exact coreStep_snapshot_before k f times coins q i u hq (hsample i (by simp)) (hlater i (by simp))

/-- After a transition at or before u, lookup at u returns the current state
provided it did so before the transition. -/
theorem coreStep_snapshot_after {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u)
    (hq : coreSnapshot q u = q.1)
    (htime : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) :
    coreSnapshot (coreStep k f times coins q i) u = (coreStep k f times coins q i).1 := by
  classical
  unfold coreSnapshot snapshotAt coreStep pricingStepAt at *
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [htime]

theorem coreRunList_snapshot_after {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (htime : ∀ i ∈ l, (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) :
    coreSnapshot (coreRunList k f M times coins l) u = (coreRunList k f M times coins l).1 := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n), coreSnapshot q u = q.1 →
      (∀ i ∈ l, (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) →
      coreSnapshot (l.foldl (coreStep k f times coins) q) u = (l.foldl (coreStep k f times coins) q).1 := by
    intro l
    induction l with
    | nil => intro q hq ht; exact hq
    | cons i l ih =>
      intro q hq ht
      exact ih _ (coreStep_snapshot_after k f times coins q i u hu hq (ht i (by simp)))
        (fun j hj => ht j (by simp [hj]))
  apply aux l (coreInitial f M) _ htime
  simp [coreSnapshot, snapshotAt, coreInitial, hu]

end SubmodularSecretary
end

/-! ## HistoryPrefixes -/
section
/-! Identification of retrospective exposure with the completed history. -/
namespace SubmodularSecretary
open MeasureTheory

theorem sorted_filter_partition {E : Type*} (r : E → ℝ) (l : List E)
    (hl : l.Pairwise (fun a b => r a ≤ r b)) (u : ℝ) :
    l.filter (fun e => r e ≤ u) ++ l.filter (fun e => u < r e) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hparts := List.pairwise_cons.mp hl
    by_cases ha : r a ≤ u
    · simpa [ha, not_lt.mpr ha] using congrArg (List.cons a) (ih hparts.2)
    · have ha' : u < r a := lt_of_not_ge ha
      have hleft : l.filter (fun e => r e ≤ u) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simpa only [decide_eq_true_eq] using not_le.mpr (ha'.trans_le (hparts.1 e he))
      have hright : l.filter (fun e => u < r e) = l := by
        apply List.filter_eq_self.mpr
        intro e he
        exact decide_eq_true (ha'.trans_le (hparts.1 e he))
      simp [ha, ha', hleft, hright]

/-- Lookup in a completed execution returns the state after all arrivals at or
before the queried analysis time. -/
theorem coreRunList_snapshot_filtered {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (hsample : ∀ i ∈ l, sampleCutoff k ≤ times i)
    (hsorted : l.Pairwise (fun a b =>
      (times a-sampleCutoff k)/(1-sampleCutoff k) ≤ (times b-sampleCutoff k)/(1-sampleCutoff k))) :
    coreSnapshot (coreRunList k f M times coins l) u =
      (coreRunList k f M times coins
        (l.filter (fun e => (times e-sampleCutoff k)/(1-sampleCutoff k) ≤ u))).1 := by
  let r := fun e => (times e-sampleCutoff k)/(1-sampleCutoff k)
  let pre := l.filter (fun e => r e ≤ u)
  let post := l.filter (fun e => u < r e)
  have hpartition : pre ++ post = l := sorted_filter_partition r l hsorted u
  have hpre : ∀ i ∈ pre, r i ≤ u := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hpost : ∀ i ∈ post, u < r i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hs : ∀ i ∈ post, sampleCutoff k ≤ times i :=
    fun i hi => hsample i (List.mem_of_mem_filter hi)
  have hhist := coreFold_snapshot_before k f times coins (coreRunList k f M times coins pre)
    post u hu (coreRunList_covers k f M times coins pre u hu) hs hpost
  have heq : coreRunList k f M times coins l =
      post.foldl (coreStep k f times coins) (coreRunList k f M times coins pre) := by
    rw [← hpartition]
    exact List.foldl_append
  rw [heq, hhist]
  exact coreRunList_snapshot_after k f M times coins pre u hu hpre

/-- Appending arrivals at or after t leaves the integral of historical
eligibility through t unchanged. Equality at the endpoint itself is unnecessary. -/
theorem coreRunList_exposure_append {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (o : Observation n) (t : ℝ) (ht : 0 ≤ t)
    (hsample : ∀ i ∈ post, sampleCutoff k ≤ times i)
    (hlater : ∀ i ∈ post, t ≤ (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    let q := coreRunList k f M times coins pre
    let full := coreRunList k f M times coins (pre ++ post)
    exposure k o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t =
      exposure k o ⟨[],fun _ => 0,full.1,full.2.1,full.2.2⟩ t := by
  classical
  dsimp only
  unfold exposure
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ t := volume.ae_ne t
  filter_upwards [hae] with u hut hu
  rw [Set.uIoc_of_le ht] at hu
  have hult : u < t := lt_of_le_of_ne hu.2 hut
  have hhist := coreFold_snapshot_before k f times coins
    (coreRunList k f M times coins pre) post u hu.1.le
    (coreRunList_covers k f M times coins pre u hu.1.le) hsample
    (fun i hi => hult.trans_le (hlater i hi))
  have heq : coreRunList k f M times coins (pre ++ post) =
      post.foldl (coreStep k f times coins) (coreRunList k f M times coins pre) := List.foldl_append
  change (if eligible k o (coreSnapshot (coreRunList k f M times coins pre) u) u then (1 : ℝ) else 0) =
    (if eligible k o (coreSnapshot (coreRunList k f M times coins (pre ++ post)) u) u then 1 else 0)
  rw [heq, hhist]

end SubmodularSecretary
end

/-! ## Pricing -/
section
/-! Exact within-epoch identities for Section 5. These are deterministic;
the stochastic ledger and its coupling to execution remain separate. -/
namespace SubmodularSecretary.Pricing
open MeasureTheory

noncomputable def potential (M lam b k s t j : ℝ) : ℝ :=
  M / (Real.exp lam-1) * Real.exp (lam*(j-b)-k*(Real.exp lam-1)*(t-s))

noncomputable def weightedPrice (M lam b k s t j : ℝ) : ℝ :=
  M * Real.exp (lam*(j-b)-k*(Real.exp lam-1)*(t-s))

/-- The potential has exactly the normal price jump; there is no Taylor error. -/
theorem normal_jump (M lam b k s t j : ℝ) (hlam : lam ≠ 0) :
    potential M lam b k s t (j+1) - potential M lam b k s t j =
      weightedPrice M lam b k s t j := by
  have he : Real.exp lam-1 ≠ 0 := sub_ne_zero.mpr (by
    intro h; exact hlam (by simpa using congrArg Real.log h))
  unfold potential weightedPrice
  rw [show lam*(j+1-b)-k*(Real.exp lam-1)*(t-s) =
    (lam*(j-b)-k*(Real.exp lam-1)*(t-s)) + lam by ring, Real.exp_add]
  field_simp

/-- Exact continuous decay within an epoch. -/
theorem potential_derivative (M lam b k s j t : ℝ) (hlam : lam ≠ 0) :
    HasDerivAt (fun u => potential M lam b k s u j)
      (-k * weightedPrice M lam b k s t j) t := by
  have he : Real.exp lam-1 ≠ 0 := sub_ne_zero.mpr (by
    intro h; exact hlam (by simpa using congrArg Real.log h))
  have hd : HasDerivAt (fun u : ℝ => lam*(j-b)-k*(Real.exp lam-1)*(u-s))
      (-k*(Real.exp lam-1)) t := by
    convert (((hasDerivAt_id t).sub_const s).const_mul (k*(Real.exp lam-1))).const_sub
      (lam*(j-b)) using 1
    · funext u; dsimp
    · ring
  convert hd.exp.const_mul (M/(Real.exp lam-1)) using 1
  · rfl
  · unfold weightedPrice
    field_simp

theorem potential_nonnegative (M lam b k s t j : ℝ) (hM : 0 ≤ M) (hlam : 0 < lam) :
    0 ≤ potential M lam b k s t j := by
  unfold potential
  have h : 0 < Real.exp lam-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  positivity

/-- Every epoch starts with this injection; the bound uses only M ≤ W. -/
theorem reset_injection (M W lam b k s : ℝ) (hMW : M ≤ W) (hlam : 0 < lam) :
    potential M lam b k s s 0 ≤ W*Real.exp (-lam*b)/(Real.exp lam-1) := by
  have he : 0 < Real.exp lam-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  unfold potential
  simp only [sub_self, mul_zero, sub_zero, zero_sub, mul_neg]
  rw [← neg_mul, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMW (Real.exp_nonneg _)) he.le

/-- Once the epoch count reaches b + ν k(t-s), the price is at least M. -/
theorem price_barrier (M lam b k s t T j : ℝ) (hM : 0 ≤ M) (hlam : 0 < lam)
    (ht : t ≤ T) (hj : b + ((Real.exp lam-1)/lam)*k*(t-s) ≤ j) :
    M ≤ weightedPrice M lam b k s t j / Real.exp (t-T) := by
  have he : 0 ≤ lam*(j-b)-k*(Real.exp lam-1)*(t-s) := by
    have h := mul_le_mul_of_nonneg_left hj hlam.le
    field_simp at h
    nlinarith
  have hx : 1 ≤ Real.exp (lam*(j-b)-k*(Real.exp lam-1)*(t-s)) :=
    Real.one_le_exp_iff.mpr he
  have hy : Real.exp (t-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  unfold weightedPrice
  nlinarith [mul_le_mul_of_nonneg_left hx hM, mul_le_mul_of_nonneg_left hy hM]

/-- Algebra of the pathwise count once the epochwise bound has been summed. -/
theorem count_rearrangement (B k b m D ν T : ℝ)
    (hT : ν*k*T = k-(m+1)*(b+1)-m)
    (hB : B ≤ ν*k*T+(D+1)*(b+1)+D) :
    B ≤ k+(b+2)*(D-m) := by
  rw [hT] at hB
  nlinarith

/-- A scalar form of the price ledger after telescoping, with reset injections
already bounded. The stochastic proof must establish the two hypotheses. -/
theorem ledger_of_balance (terminal initial jumps decay injections bound : ℝ)
    (hterminal : 0 ≤ terminal)
    (hbalance : terminal = initial+jumps-decay+injections)
    (hinject : initial+injections ≤ bound) : -bound ≤ jumps-decay := by
  linarith

end SubmodularSecretary.Pricing
end

/-! ## CountControl -/
section
/-! Deterministic normal-acceptance barrier and loss from hard-cap truncation. -/
namespace SubmodularSecretary
open Finset

theorem marginal_le_singleton {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (A : Finset (Fin n)) (e : Fin n) :
    f (insert e A)-f A ≤ f {e} := by
  by_cases he : e ∈ A
  · simp only [insert_eq_of_mem he, sub_self]
    exact hn {e}
  · have h := diminishing_returns hf (empty_subset A) he
    simp only [insert_empty_eq] at h
    have h0 := hn ∅
    linarith

/-- Accepted normal arrivals must occur strictly below the epoch barrier. -/
theorem normal_count_barrier (M lam b k s t T j w : ℝ)
    (hM : 0 ≤ M) (hlam : 0 < lam) (ht : t ≤ T) (hwM : w ≤ M)
    (haccept : Pricing.weightedPrice M lam b k s t j / Real.exp (t-T) < w) :
    j < b + ((Real.exp lam-1)/lam)*k*(t-s) := by
  by_contra! h
  have hprice := Pricing.price_barrier M lam b k s t T j hM hlam ht h
  linarith

/-- Abstract one-epoch induction: increasing time preserves the upper bound,
and an accepted normal arrival strictly below the barrier adds at most one. -/
theorem epoch_count_step (j b rate t s : ℝ)
    (h : j < b+rate*(t-s)) : j+1 ≤ b+1+rate*(t-s) := by linarith

/-- Each additional accepted marginal is at most W, even when the evolving
set itself is infeasible. No false f(A_uncapped) ≤ W assumption is used. -/
theorem marginal_le_optimum {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (k : ℕ) (hk : 1 ≤ k) (A : Finset (Fin n)) (e : Fin n) :
    f (insert e A)-f A ≤ optimum k f :=
  (marginal_le_singleton hf hn A e).trans (le_optimum k f {e} (by simpa))

/-- Appending a list of arrivals can gain at most its length times W. This
provides the sample-path cap loss after coupling to the first k acceptances. -/
theorem continuation_gain_bound {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (k : ℕ) (hk : 1 ≤ k) (A : Finset (Fin n))
    (l : List (Fin n)) :
    f (l.foldl (fun S e => insert e S) A)-f A ≤ (l.length : ℝ)*optimum k f := by
  induction l generalizing A with
  | nil => simp
  | cons e l ih =>
    have h := marginal_le_optimum hf hn k hk A e
    have h' := ih (insert e A)
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

end SubmodularSecretary
end

/-! ## CountTransitions -/
section
/-! The three possible changes to the count state: no change, normal
acceptance, or an epoch reset. -/
namespace SubmodularSecretary
open Finset
open scoped Classical

theorem coreStep_count_cases {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) :
    let r := coreStep k f times coins q i
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    (r.1.accepted.card ≤ q.1.accepted.card ∧ r.1.normalCount = q.1.normalCount ∧
      r.1.epochStart = q.1.epochStart ∧ r.2.2 = q.2.2) ∨
    (r.1.accepted.card ≤ q.1.accepted.card+1 ∧ r.1.normalCount = q.1.normalCount+1 ∧
      r.1.epochStart = q.1.epochStart ∧ r.2.2 = q.2.2 ∧
      q.1.price k t < f (insert i q.1.accepted)-q.1.value ∧ f {i} ≤ q.1.scale ∧
      sampleCutoff k ≤ times i ∧ t ≤ pricingStop k) ∨
    (r.1.accepted.card ≤ q.1.accepted.card+1 ∧ r.1.normalCount = 0 ∧
      r.1.epochStart = t ∧ r.2.2 = q.2.2+1 ∧ sampleCutoff k ≤ times i ∧ t ≤ pricingStop k) := by
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  let past : PricingMemory n := ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩
  have hval : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
    simp [o, objectiveObservation, Observation.value]
  have hsing : o.value {o.current} = f {i} := by simp [o, objectiveObservation, Observation.value]
  by_cases hs : times i < sampleCutoff k
  · left
    simp [coreStep, pricingStepAt, hs]
  · by_cases ht : pricingStop k < t
    · left
      simp [coreStep, pricingStepAt, hs, ht, t]
    · have hs' := le_of_not_gt hs
      have ht' := le_of_not_gt ht
      by_cases he : q.1.scale < f {i}
      · by_cases ha : eligible k o q.1 t ∧ coins i ≤ Real.exp (-exposure k o past t)
        · right; right
          simp only [coreStep, pricingStepAt, hs, ↓reduceIte]
          simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, decide_true, Bool.true_eq, hsing, he, true_or, true_and]
          exact ⟨card_insert_le _ _,hs',ht'⟩
        · by_cases hw : f (insert i q.1.accepted)-q.1.value ≤ 0
          · right; right
            simp only [coreStep, pricingStepAt, hs, ↓reduceIte]
            simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
              show objectiveObservation f univ i = o from rfl,
              show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
              ha, decide_false, Bool.false_eq_true, hsing, hval, he, hw, false_or, true_and]
            exact ⟨by omega,hs',ht'⟩
          · left
            simp only [coreStep, pricingStepAt, hs, ↓reduceIte]
            simp [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht,
              show objectiveObservation f univ i = o from rfl,
              show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
              ha, hsing, hval, he, hw]
      · by_cases ha : eligible k o q.1 t ∧ coins i ≤ Real.exp (-exposure k o past t)
        · right; left
          have hel : q.1.price k t < f (insert i q.1.accepted)-q.1.value := by
            simpa only [eligible, hsing, hval, if_neg he] using ha.1
          simp only [coreStep, pricingStepAt, hs, ↓reduceIte]
          simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, decide_true, Bool.true_eq, hsing, he, false_and, true_or, Nat.add_zero]
          exact ⟨card_insert_le _ _,rfl,rfl,rfl,hel,le_of_not_gt he,hs',ht'⟩
        · left
          simp only [coreStep, pricingStepAt, hs, ↓reduceIte]
          simp [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, hsing, he]

end SubmodularSecretary
end

/-! ## FiniteTails -/
section
/-! Tail integration for bounded integer counts, by finite summation only. -/
namespace SubmodularSecretary
open Finset MeasureTheory

theorem nat_excess_finite_tail (D m N : ℕ) (hD : D ≤ N) :
    max ((D : ℝ)-m) 0 = ∑ j ∈ range N, if m+j+1 ≤ D then (1 : ℝ) else 0 := by
  classical
  rw [sum_boole]
  have heq : (range N).filter (fun j => m+j+1 ≤ D) = range (D-m) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [heq, card_range]
  by_cases hm : m ≤ D
  · rw [Nat.cast_sub hm, max_eq_left (sub_nonneg.mpr (by exact_mod_cast hm))]
  · have hm' : D ≤ m := by omega
    rw [Nat.sub_eq_zero_of_le hm', Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast hm'))]

theorem integral_finite_tail {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (D : Ω → ℕ) (hD : Measurable D) (m N : ℕ) (hN : ∀ ω, D ω ≤ N) :
    (∫ ω, max ((D ω : ℝ)-m) 0 ∂ν) =
      ∑ j ∈ range N, ∫ ω, if m+j+1 ≤ D ω then (1 : ℝ) else 0 ∂ν := by
  classical
  have heq : (fun ω => max ((D ω : ℝ)-m) 0) =
      (fun ω => ∑ j ∈ range N, if m+j+1 ≤ D ω then (1 : ℝ) else 0) := by
    funext ω
    exact nat_excess_finite_tail (D ω) m N (hN ω)
  rw [heq]
  apply integral_finsetSum
  intro j hj
  apply Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const hD)
    measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with ω
  split_ifs <;> norm_num

theorem geometric_sum_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    (∑ j ∈ range N, a^j) ≤ 1/(1-a) := by
  apply (le_div_iff₀ (sub_pos.mpr ha1)).mpr
  have h := geom_sum_mul a N
  have hp := pow_nonneg ha0 N
  nlinarith

/-- Two geometric tail bounds imply a quantitative excess bound for any
bounded measurable count; no exchange of infinite sums is necessary. -/
theorem geometric_excess_bound {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (D : Ω → ℕ) (hD : Measurable D) (m N : ℕ) (hN : ∀ ω, D ω ≤ N)
    (a b c : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) (hc : 0 ≤ c)
    (htail : ∀ j : ℕ, 1 ≤ j → (∫ ω, if j ≤ D ω then (1 : ℝ) else 0 ∂ν) ≤ a^j+c*b^j) :
    (∫ ω, max ((D ω : ℝ)-m) 0 ∂ν) ≤ a^m/(1-a)+c*b^m/(1-b) := by
  rw [integral_finite_tail ν D hD m N hN]
  calc
    _ ≤ ∑ j ∈ range N, (a^(m+j+1)+c*b^(m+j+1)) :=
      sum_le_sum (fun j hj => htail _ (by omega))
    _ = a^m*a*(∑ j ∈ range N, a^j) + c*b^m*b*(∑ j ∈ range N, b^j) := by
      simp only [pow_add, pow_one, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro j hj <;> ring
    _ ≤ a^m*a*(1/(1-a))+c*b^m*b*(1/(1-b)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (geometric_sum_le a ha0 ha1 N) (by positivity)
      · exact mul_le_mul_of_nonneg_left (geometric_sum_le b hb0 hb1 N) (by positivity)
    _ ≤ a^m/(1-a)+c*b^m/(1-b) := by
      have h₁ : a^m*a ≤ a^m := mul_le_of_le_one_right (pow_nonneg ha0 _) ha1.le
      have h₂ : c*b^m*b ≤ c*b^m := mul_le_of_le_one_right (by positivity) hb1.le
      simpa only [mul_one_div] using add_le_add
        (div_le_div_of_nonneg_right h₁ (by linarith)) (div_le_div_of_nonneg_right h₂ (by linarith))

end SubmodularSecretary
end

/-! ## CandidateTail -/
section
/-! An exponential-moment route to the paper's candidate-count tail. It avoids
padding adaptive candidate sequences: the remaining execution obligation is to
prove the two moments for the actual candidate and marked-record counts. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

theorem exp_neg_one_le_three_eighths : Real.exp (-1) ≤ 3/8 := by
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := Real.exp_one_gt_d9
  linarith

/-- At a predictable candidate, averaging its fresh mark contracts the
exponential potential exp((5q/8) C - R). -/
theorem candidate_one_step_moment (q : ℝ) (hq : 0 ≤ q) :
    Real.exp (5*q/8)*((1-q)+q*Real.exp (-1)) ≤ 1 := by
  have he := exp_neg_one_le_three_eighths
  have hlin : (1-q)+q*Real.exp (-1) ≤ 1-5*q/8 := by
    nlinarith [mul_le_mul_of_nonneg_left he hq]
  have hexp : 1-5*q/8 ≤ Real.exp (-(5*q/8)) := by
    have h := Real.add_one_le_exp (-(5*q/8)); linarith
  calc
    _ ≤ Real.exp (5*q/8)*(1-5*q/8) := mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ ≤ Real.exp (5*q/8)*Real.exp (-(5*q/8)) := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Deterministic split into too few marked candidates and a large marked
record count. This is the source of the two terms in Lemma 4.5. -/
theorem candidate_tail_pointwise (C R j : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    (if j ≤ C then (1 : ℝ) else 0) ≤
      Real.exp (-q*j/8)*Real.exp ((5*q/8)*C-R) + (2 : ℝ)^(-q*j/2)*(2 : ℝ)^R := by
  by_cases hC : j ≤ C
  · rw [if_pos hC]
    by_cases hR : q*j/2 ≤ (R : ℝ)
    · have he : 1 ≤ (2 : ℝ)^((R : ℝ)-q*j/2) := Real.one_le_rpow (by norm_num) (by linarith)
      have heq : (2 : ℝ)^(-q*j/2)*(2 : ℝ)^R = (2 : ℝ)^((R : ℝ)-q*j/2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      rw [heq]
      have hp : 0 ≤ Real.exp (-q*j/8)*Real.exp ((5*q/8)*C-R) := by positivity
      linarith
    · have hC' : (j : ℝ) ≤ C := by exact_mod_cast hC
      have hmul := mul_le_mul_of_nonneg_left hC' hq
      have hexp : 1 ≤ Real.exp (-q*j/8+((5*q/8)*C-R)) :=
        Real.one_le_exp_iff.mpr (by nlinarith)
      rw [Real.exp_add] at hexp
      have hp : 0 ≤ (2 : ℝ)^(-q*j/2)*(2 : ℝ)^R := by positivity
      linarith
  · rw [if_neg hC]
    positivity

/-- Integrating the two actual moments is enough for the exact tail shape.
The moment premises are explicit; this is not a headline reset theorem. -/
theorem candidate_tail_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (D C R : Ω → ℕ)
    (hD : Measurable D) (hDC : ∀ ω, D ω ≤ C ω) (q K : ℝ) (hq : 0 ≤ q)
    (hM : Integrable (fun ω => Real.exp ((5*q/8)*C ω-R ω)) ν)
    (hR : Integrable (fun ω => (2 : ℝ)^(R ω)) ν)
    (hMbound : (∫ ω, Real.exp ((5*q/8)*C ω-R ω) ∂ν) ≤ 1)
    (hRbound : (∫ ω, (2 : ℝ)^(R ω) ∂ν) ≤ K) (j : ℕ) :
    (∫ ω, if j ≤ D ω then (1 : ℝ) else 0 ∂ν) ≤
      Real.exp (-q*j/8)+K*(2 : ℝ)^(-q*j/2) := by
  have hDi : Integrable (fun ω => if j ≤ D ω then (1 : ℝ) else 0) ν := by
    apply Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const hD)
      measurable_const measurable_const).aestronglyMeasurable 1
    filter_upwards with ω
    split_ifs <;> norm_num
  have hpoint (ω : Ω) : (if j ≤ D ω then (1 : ℝ) else 0) ≤
      Real.exp (-q*j/8)*Real.exp ((5*q/8)*C ω-R ω) + (2 : ℝ)^(-q*j/2)*(2 : ℝ)^(R ω) := by
    have h := candidate_tail_pointwise (C ω) (R ω) j q hq
    by_cases hd : j ≤ D ω
    · have hc := hd.trans (hDC ω)
      simpa only [if_pos hd, if_pos hc] using h
    · rw [if_neg hd]; positivity
  have h := integral_mono hDi ((hM.const_mul _).add (hR.const_mul _)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (hM.const_mul _) (hR.const_mul _), integral_const_mul, integral_const_mul] at h
  have h₁ := mul_le_mul_of_nonneg_left hMbound (Real.exp_pos (-q*j/8)).le
  have h₂ := mul_le_mul_of_nonneg_left hRbound (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-q*j/2))
  nlinarith

end SubmodularSecretary
end

/-! ## BernoulliAverage -/
section
/-! Finite Bernoulli products and predictable candidate counting. -/
namespace SubmodularSecretary
open Finset

def boolConsEquiv (n : ℕ) : Bool × (Fin n → Bool) ≃ (Fin (n+1) → Bool) where
  toFun x := Fin.cons x.1 x.2
  invFun f := (f 0, Fin.tail f)
  left_inv x := by cases x; rfl
  right_inv f := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl

noncomputable def markWeight (q : ℝ) (n : ℕ) (marks : Fin n → Bool) : ℝ :=
  ∏ i, if marks i then q else 1-q

noncomputable def markAverage (q : ℝ) (n : ℕ) (F : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ marks, markWeight q n marks * F marks

theorem markWeight_nonnegative (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (marks : Fin n → Bool) :
    0 ≤ markWeight q n marks := by
  apply prod_nonneg
  intro i hi
  split_ifs <;> linarith

theorem markAverage_zero (q : ℝ) (F : (Fin 0 → Bool) → ℝ) :
    markAverage q 0 F = F Fin.elim0 := by
  simp only [markAverage, markWeight, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
  exact congrArg F (Subsingleton.elim _ _)

theorem markAverage_succ (q : ℝ) (n : ℕ) (F : (Fin (n+1) → Bool) → ℝ) :
    markAverage q (n+1) F =
      q*markAverage q n (fun marks => F (Fin.cons true marks)) +
      (1-q)*markAverage q n (fun marks => F (Fin.cons false marks)) := by
  unfold markAverage
  rw [← (boolConsEquiv n).sum_comp (fun marks => markWeight q (n+1) marks * F marks), Fintype.sum_prod_type]
  simp only [boolConsEquiv, Equiv.coe_fn_mk, markWeight, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  simp only [mul_sum, mul_assoc]

theorem markAverage_const (q : ℝ) (n : ℕ) (c : ℝ) : markAverage q n (fun _ => c) = c := by
  induction n with
  | zero => exact markAverage_zero q _
  | succ n ih => rw [markAverage_succ, ih]; ring

theorem markAverage_mul_const (q : ℝ) (n : ℕ) (F : (Fin n → Bool) → ℝ) (c : ℝ) :
    markAverage q n (fun marks => F marks*c) = markAverage q n F*c := by
  simp only [markAverage, mul_assoc, sum_mul]

theorem markAverage_mono (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (F G : (Fin n → Bool) → ℝ) (h : ∀ marks, F marks ≤ G marks) :
    markAverage q n F ≤ markAverage q n G :=
  sum_le_sum (fun marks hm => mul_le_mul_of_nonneg_left (h marks) (markWeight_nonnegative q hq0 hq1 n marks))

/-- The state and candidate predicate may depend arbitrarily on every previous
mark. The current mark is revealed only after the candidate decision. -/
def predictableCounts {StateType : Type*} (candidate : ℕ → StateType → Bool) (update : ℕ → StateType → Bool → StateType) :
    (n : ℕ) → StateType → (Fin n → Bool) → ℕ × ℕ
  | 0, _, _ => (0,0)
  | n+1, s, marks =>
    let tail := predictableCounts candidate update n (update n s (marks 0)) (Fin.tail marks)
    (tail.1 + if candidate n s then 1 else 0,
      tail.2 + if candidate n s && marks 0 then 1 else 0)

/-- Direct finite induction replaces the padded adaptive-candidate Chernoff
argument. It permits arbitrary predictable decisions and state updates. -/
theorem predictable_candidate_moment {StateType : Type*}
    (candidate : ℕ → StateType → Bool) (update : ℕ → StateType → Bool → StateType)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (s : StateType) :
    markAverage q n (fun marks =>
      Real.exp ((5*q/8)*(predictableCounts candidate update n s marks).1-
        (predictableCounts candidate update n s marks).2)) ≤ 1 := by
  induction n generalizing s with
  | zero => simp [markAverage_zero, predictableCounts]
  | succ n ih =>
    rw [markAverage_succ]
    by_cases hcan : candidate n s = true
    · have heq (b : Bool) :
        (fun marks => Real.exp ((5*q/8)*(predictableCounts candidate update (n+1) s (Fin.cons b marks)).1-
          (predictableCounts candidate update (n+1) s (Fin.cons b marks)).2)) =
        (fun marks => Real.exp ((5*q/8)*(predictableCounts candidate update n (update n s b) marks).1-
          (predictableCounts candidate update n (update n s b) marks).2) *
          Real.exp (5*q/8 - if b then 1 else 0)) := by
        funext marks
        simp only [predictableCounts, Fin.cons_zero, Fin.tail_cons, hcan, Bool.true_and, ↓reduceIte,
          Nat.cast_add, Nat.cast_one]
        rw [← Real.exp_add]
        congr 1
        split_ifs <;> push_cast <;> ring
      rw [heq true, heq false, markAverage_mul_const, markAverage_mul_const]
      have h₁ := mul_le_mul_of_nonneg_right (ih (update n s true)) (Real.exp_pos (5*q/8-1)).le
      have h₂ := mul_le_mul_of_nonneg_right (ih (update n s false)) (Real.exp_pos (5*q/8-0)).le
      have h₃ := add_le_add (mul_le_mul_of_nonneg_left h₁ hq0)
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq1))
      have he : q*Real.exp (5*q/8-1)+(1-q)*Real.exp (5*q/8) ≤ 1 := by
        calc
          _ = Real.exp (5*q/8)*((1-q)+q*Real.exp (-1)) := by
            rw [show 5*q/8-1 = 5*q/8+(-1) by ring, Real.exp_add]
            ring
          _ ≤ 1 := candidate_one_step_moment q hq0
      simpa using h₃.trans (by simpa using he)
    · simp only [predictableCounts, Fin.cons_zero, Fin.tail_cons, hcan, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h := add_le_add (mul_le_mul_of_nonneg_left (ih (update n s true)) hq0)
        (mul_le_mul_of_nonneg_left (ih (update n s false)) (sub_nonneg.mpr hq1))
      simpa using h

end SubmodularSecretary
end

/-! ## CandidateLists -/
section
/-! Deterministic predictable candidates in chronological order. The state is
the largest singleton value among previously marked elements. -/
namespace SubmodularSecretary
open scoped Classical

noncomputable def nextMarkedMaximum {α : Type*} (value : α → ℝ) (marks : α → Bool)
    (best : ℝ) (i : α) : ℝ := if marks i then max best (value i) else best

noncomputable def candidateLabels {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool) :
    ℝ → List α → List α
  | _, [] => []
  | best, i::l =>
    let rest := candidateLabels p value times marks (nextMarkedMaximum value marks best i) l
    if p ≤ times i ∧ best < value i then i::rest else rest

theorem nextMarkedMaximum_ge {α : Type*} (value : α → ℝ) (marks : α → Bool) (best : ℝ) (i : α) :
    best ≤ nextMarkedMaximum value marks best i := by
  unfold nextMarkedMaximum
  split_ifs
  · exact le_max_left _ _
  · rfl

theorem nextMarkedMaximum_marked {α : Type*} (value : α → ℝ) (marks : α → Bool)
    (best : ℝ) (i : α) (hi : marks i = true) : value i ≤ nextMarkedMaximum value marks best i := by
  simp only [nextMarkedMaximum, hi, ↓reduceIte]
  exact le_max_right _ _

theorem candidateLabels_sublist {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool)
    (best : ℝ) (l : List α) : (candidateLabels p value times marks best l).Sublist l := by
  induction l generalizing best with
  | nil => exact List.Sublist.refl _
  | cons i l ih =>
    simp only [candidateLabels]
    split_ifs
    · exact (ih _).cons_cons i
    · exact (ih _).cons i

theorem candidateLabels_value {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool)
    (best : ℝ) (l : List α) (i : α) (hi : i ∈ candidateLabels p value times marks best l) :
    p ≤ times i ∧ best < value i := by
  induction l generalizing best with
  | nil => simp [candidateLabels] at hi
  | cons j l ih =>
    simp only [candidateLabels] at hi
    split_ifs at hi with hj
    · rcases List.mem_cons.mp hi with he | hi
      · subst j; exact hj
      · have h := ih _ hi
        exact ⟨h.1, (nextMarkedMaximum_ge value marks best j).trans_lt h.2⟩
    · have h := ih _ hi
      exact ⟨h.1, (nextMarkedMaximum_ge value marks best j).trans_lt h.2⟩

/-- Each candidate strictly exceeds every marked singleton that arrived earlier. -/
theorem candidateLabels_record {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool)
    (best : ℝ) (l : List α) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (i : α) (hi : i ∈ candidateLabels p value times marks best l)
    (j : α) (hj : j ∈ l) (hm : marks j = true) (ht : times j < times i) :
    value j < value i := by
  induction l generalizing best with
  | nil => simp at hj
  | cons a l ih =>
    have hs := List.pairwise_cons.mp hsort
    have himem := (candidateLabels_sublist p value times marks best (a::l)).subset hi
    by_cases he : i = a
    · subst i
      rcases List.mem_cons.mp hj with rfl | hj
      · exact False.elim (lt_irrefl _ ht)
      · exact False.elim ((not_lt_of_ge (hs.1 j hj)) ht)
    · have hitail : i ∈ candidateLabels p value times marks (nextMarkedMaximum value marks best a) l := by
        simp only [candidateLabels] at hi
        split_ifs at hi
        · exact (List.mem_cons.mp hi).resolve_left he
        · exact hi
      rcases List.mem_cons.mp hj with heja | hj
      · subst j
        exact (nextMarkedMaximum_marked value marks best a hm).trans_lt
          (candidateLabels_value p value times marks _ l i hitail).2
      · exact ih _ hs.2 hitail hj

end SubmodularSecretary
end

/-! ## MarkedScale -/
section
/-! The deterministic invariant behind reset domination: before the horizon,
the scale dominates every arrived marked singleton. -/
namespace SubmodularSecretary
open Finset

theorem coreStep_scale_mono {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : q.1.scale ≤ (coreStep k f times coins q i).1.scale := by
  classical
  unfold coreStep pricingStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals linarith

theorem coreStep_resets_of_normal {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (h : f {i} ≤ q.1.scale) :
    (coreStep k f times coins q i).2.2 = q.2.2 := by
  classical
  unfold coreStep pricingStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals linarith

/-- A marked post-sample item either was already below the scale, passes the
positive-marginal test, or triggers the nonpositive-marginal reset. -/
theorem coreStep_marked_scale {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n)
    (hmark : coins i ≤ Real.exp (-1))
    (ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k))
    (ht1 : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ 1)
    (hstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k) :
    f {i} ≤ (coreStep k f times coins q i).1.scale := by
  classical
  by_cases hs : times i < sampleCutoff k
  · simp [coreStep, pricingStepAt, hs, objectiveObservation, Observation.value]
  · by_cases hn : f {i} ≤ q.1.scale
    · exact hn.trans (coreStep_scale_mono k f times coins q i)
    · have he : q.1.scale < f {i} := lt_of_not_ge hn
      let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
      let o := objectiveObservation f univ i
      let past : PricingMemory n := ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩
      have hx : exposure k o past t ≤ 1 := (actual_exposure_bounds k o past t ht0).2.trans ht1
      have hc := Attenuation.marked_passes (coins i) (exposure k o past t) hmark hx
      have hs' : ¬pricingStop k < t := not_lt.mpr hstop
      have hsingleton : o.value {o.current} = f {i} := by simp [o, objectiveObservation, Observation.value]
      have hgain : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
        simp [o, objectiveObservation, Observation.value]
      by_cases hw : 0 < f (insert i q.1.accepted)-q.1.value
      · have hel : eligible k o q.1 t := by simp only [eligible, hsingleton, hgain, if_pos he]; exact hw
        change f {i} ≤ (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.scale
        simp only [pricingStepAt, if_neg hs, hs', ↓reduceIte, hsingleton, hgain]
        simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl,
          show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
          hs', hel, hc, he, and_self, decide_true, Bool.true_eq, true_or, ↓reduceIte]
        exact le_rfl
      · have hw' : f (insert i q.1.accepted) ≤ q.1.value := by linarith
        change f {i} ≤ (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.scale
        have hel : ¬eligible k o q.1 t := by simp only [eligible, hsingleton, hgain, if_pos he]; exact hw
        simp only [pricingStepAt, if_neg hs, hs', ↓reduceIte, hsingleton, hgain]
        simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl,
          hs', hel, he, sub_nonpos.mpr hw', false_and, decide_false, Bool.false_eq_true,
          true_or, false_or, and_self, ↓reduceIte]
        exact le_rfl

end SubmodularSecretary
end

/-! ## UniformTest -/
section
/-! Exact integration of a uniform private threshold test. -/
namespace SubmodularSecretary
open MeasureTheory Set

theorem uniform_coin_test (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ c, if c ≤ x then (1 : ℝ) else 0 ∂unitLaw) = x := by
  classical
  change (∫ c, (Iic x).indicator (fun _ => (1 : ℝ)) c ∂unitLaw) = x
  rw [integral_indicator_const 1 measurableSet_Iic]
  have heq : Iic x ∩ Icc 0 1 = Icc 0 x := by
    ext c
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · exact fun h => ⟨h.2.1, h.1⟩
    · exact fun h => ⟨h.2, h.1, h.2.trans hx1⟩
  simp [unitLaw, measureReal_def, Measure.restrict_apply measurableSet_Iic, heq, hx0]

/-- Scaling the test by a fixed score is exact, without a nonnegativity
restriction on that score. -/
theorem uniform_coin_test_mul (x z : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ c, if c ≤ x then z else 0 ∂unitLaw) = x*z := by
  have heq : (fun c => if c ≤ x then z else 0) = (fun c => (if c ≤ x then (1 : ℝ) else 0)*z) := by
    funext c; split <;> simp
  rw [heq, integral_mul_const, uniform_coin_test x hx0 hx1]

/-- Marginalizing the coin produces the exact attenuation factor. -/
theorem uniform_attenuation_test (τ z : ℝ) (hτ : 0 ≤ τ) :
    (∫ c, if c ≤ Real.exp (-τ) then z else 0 ∂unitLaw) = Real.exp (-τ)*z :=
  uniform_coin_test_mul _ _ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ))

end SubmodularSecretary
end

/-! ## UniformMarks -/
section
/-! Independent uniform private coins induce the exact finite Bernoulli law.
This connects finite predictable-count arguments to the official coin measure. -/
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def privateMarks (q : ℝ) {n : ℕ} (coins : Fin n → ℝ) : Fin n → Bool :=
  fun i => decide (coins i ≤ q)

theorem measurable_private_mark (q : ℝ) : Measurable (fun c : ℝ => decide (c ≤ q)) := by
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq, id_eq] using
    measurableSet_le measurable_id (measurable_const (a := q))

theorem mark_bit_integrable (q : ℝ) (b : Bool) :
    Integrable (fun c : ℝ => if decide (c ≤ q) = b then (1 : ℝ) else 0) unitLaw := by
  apply Integrable.of_bound (Measurable.ite
    ((measurable_private_mark q) (measurableSet_singleton b)) measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with c
  split_ifs <;> norm_num

theorem mark_bit_integral (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (∫ c : ℝ, if decide (c ≤ q) = b then (1 : ℝ) else 0 ∂unitLaw) = if b then q else 1-q := by
  cases b with
  | true => simpa only [decide_eq_true_eq, ↓reduceIte] using uniform_coin_test q hq0 hq1
  | false =>
    have heq : (fun c : ℝ => if decide (c ≤ q) = false then (1 : ℝ) else 0) =
        (fun c => 1-(if decide (c ≤ q) = true then (1 : ℝ) else 0)) := by
      funext c
      by_cases hc : c ≤ q <;> simp [hc]
    rw [heq, integral_sub (integrable_const 1) (mark_bit_integrable q true)]
    simp only [decide_eq_true_eq, integral_const, probReal_univ, smul_eq_mul, one_mul,
      uniform_coin_test q hq0 hq1, Bool.false_eq_true, ↓reduceIte]

/-- Every function of the marks, including adaptive candidate counts, averages
under the independent Bernoulli product weights. -/
theorem uniform_marks_average (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (F : (Fin n → Bool) → ℝ) :
    (∫ coins, F (privateMarks q coins) ∂uniformClocks n) = markAverage q n F := by
  have hpoint (coins : Fin n → ℝ) : F (privateMarks q coins) =
      ∑ marks : Fin n → Bool, (∏ i, if privateMarks q coins i = marks i then (1 : ℝ) else 0)*F marks := by
    simp only [prod_boole, mem_univ, forall_const]
    simp only [← funext_iff]
    simp
  have hi (marks : Fin n → Bool) :
      Integrable (fun coins : Fin n → ℝ =>
        (∏ i, if privateMarks q coins i = marks i then (1 : ℝ) else 0)*F marks) (uniformClocks n) := by
    exact (Integrable.fintype_prod_dep (fun i => mark_bit_integrable q (marks i))).mul_const _
  simp_rw [hpoint]
  rw [integral_finsetSum univ (fun marks hm => hi marks)]
  unfold markAverage
  apply sum_congr rfl
  intro marks hm
  rw [integral_mul_const]
  congr 1
  change (∫ coins, ∏ i, if decide (coins i ≤ q) = marks i then (1 : ℝ) else 0
    ∂Measure.pi (fun _ : Fin n => unitLaw)) = markWeight q n marks
  have hprod := integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => unitLaw)
    (fun i (c : ℝ) => if decide (c ≤ q) = marks i then (1 : ℝ) else 0)
  simpa only [mark_bit_integral q hq0 hq1, markWeight] using hprod

/-- The predictable candidate bound holds under the implementation's actual
uniform private coins, without a conditional independence premise. -/
theorem uniform_predictable_candidate_moment {StateType : Type*}
    (candidate : ℕ → StateType → Bool) (update : ℕ → StateType → Bool → StateType)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) (s : StateType) :
    (∫ coins, Real.exp ((5*q/8)*(predictableCounts candidate update n s (privateMarks q coins)).1-
      (predictableCounts candidate update n s (privateMarks q coins)).2) ∂uniformClocks n) ≤ 1 := by
  rw [uniform_marks_average q hq0 hq1 n (fun marks => Real.exp ((5*q/8)*
    (predictableCounts candidate update n s marks).1-(predictableCounts candidate update n s marks).2))]
  exact predictable_candidate_moment candidate update q hq0 hq1 n s

end SubmodularSecretary
end

/-! ## ResetDomination -/
section
/-! Pathwise domination of executed resets by predictable candidates. -/
namespace SubmodularSecretary
open Finset
open scoped Classical

theorem sampleCutoff_lt_one (k : ℕ) (hk : 2 ≤ k) : sampleCutoff k < 1 := by
  unfold sampleCutoff
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  exact (div_lt_one (by linarith)).mpr hk'

theorem coreStep_resets_le_candidate {n : ℕ} (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (best : ℝ) (hbest : best ≤ q.1.scale) (i : Fin n) :
    (coreStep k f times coins q i).2.2 ≤ q.2.2 +
      if sampleCutoff k ≤ times i ∧ best < f {i} then 1 else 0 := by
  by_cases hc : sampleCutoff k ≤ times i ∧ best < f {i}
  · simpa only [if_pos hc] using coreStep_resets_le k f times coins q i
  · rw [if_neg hc, Nat.add_zero]
    by_cases hs : times i < sampleCutoff k
    · simp [coreStep, pricingStepAt, hs]
    · have hv : f {i} ≤ best := by
        exact le_of_not_gt (fun h => hc ⟨le_of_not_gt hs,h⟩)
      rw [coreStep_resets_of_normal k f times coins q i (hv.trans hbest)]

theorem coreFold_resets_after_stop {n : ℕ} (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (l : List (Fin n))
    (h : ∀ i ∈ l, sampleCutoff k ≤ times i ∧
      pricingStop k < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    (l.foldl (coreStep k f times coins) q).2.2 = q.2.2 := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have hi := h i (by simp)
    have he : coreStep k f times coins q i = q := by
      simp [coreStep, pricingStepAt, not_lt.mpr hi.1, hi.2]
    simp only [List.foldl_cons, he]
    exact ih q (fun j hj => h j (by simp [hj]))

/-- The best previously marked singleton is below the actual scale until the
horizon. After the horizon the reset count is constant. -/
theorem coreFold_resets_le_candidates {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (best : ℝ) (hbest : best ≤ q.1.scale)
    (l : List (Fin n)) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    (l.foldl (coreStep k f times coins) q).2.2 ≤ q.2.2 +
      (candidateLabels (sampleCutoff k) (fun i => f {i}) times (privateMarks (Real.exp (-1)) coins) best l).length := by
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  induction l generalizing q best with
  | nil => simp [candidateLabels]
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    let marks := privateMarks (Real.exp (-1)) coins
    let b' := nextMarkedMaximum (fun i => f {i}) marks best i
    by_cases hafter : sampleCutoff k ≤ times i ∧
        pricingStop k < (times i-sampleCutoff k)/(1-sampleCutoff k)
    · have hall : ∀ j ∈ i::l, sampleCutoff k ≤ times j ∧
          pricingStop k < (times j-sampleCutoff k)/(1-sampleCutoff k) := by
        intro j hj
        have ht : times i ≤ times j := by
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · exact hs.1 j hj
        refine ⟨hafter.1.trans ht, hafter.2.trans_le ?_⟩
        exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) hp.le
      rw [coreFold_resets_after_stop k f times coins q (i::l) hall]
      exact Nat.le_add_right _ _
    · have hb : b' ≤ (coreStep k f times coins q i).1.scale := by
        unfold b' nextMarkedMaximum
        by_cases hm : marks i = true
        · simp only [hm, ↓reduceIte]
          apply max_le
          · exact hbest.trans (coreStep_scale_mono k f times coins q i)
          · by_cases hsample : times i < sampleCutoff k
            · simp [coreStep, pricingStepAt, hsample, objectiveObservation, Observation.value]
            · have ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k) :=
                div_nonneg (sub_nonneg.mpr (le_of_not_gt hsample)) hp.le
              have htstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k :=
                le_of_not_gt (fun ht => hafter ⟨le_of_not_gt hsample,ht⟩)
              apply coreStep_marked_scale k f times coins q i _ ht0
                (htstop.trans (pricingStop_lt_one k (by omega)).le) htstop
              simpa [marks, privateMarks] using hm
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact hbest.trans (coreStep_scale_mono k f times coins q i)
      have htail := ih (coreStep k f times coins q i) b' hb hs.2
      have hhead := coreStep_resets_le_candidate k f times coins q best hbest i
      dsimp only [b', marks] at htail
      simp only [List.foldl_cons, candidateLabels]
      by_cases hc : sampleCutoff k ≤ times i ∧ best < f {i}
      · simp only [hc, true_and, ↓reduceIte, List.length_cons] at hhead ⊢
        omega
      · simp only [hc, ↓reduceIte] at hhead ⊢
        omega

theorem pricingResetCount_le_candidates (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) (seed : PricingSeed n) :
    pricingResetCount n k f seed ≤
      (candidateLabels (sampleCutoff k) (fun i => f {i}) seed.1
        (privateMarks (Real.exp (-1)) seed.2) 0 (timedArrivals univ seed.1)).length := by
  rw [pricingResetCount_eq_core]
  simpa only [coreActiveRun, coreRunList, coreInitial, Nat.zero_add] using
    coreFold_resets_le_candidates k hk f seed.1 seed.2 (coreInitial f 0) 0 le_rfl
    (timedArrivals univ seed.1) (timedArrivals_sorted univ seed.1)

end SubmodularSecretary
end

/-! ## EpochCounts -/
section
/-! Count invariants for the implemented epoch state. -/
namespace SubmodularSecretary

structure CountBounds {n : ℕ} (k : ℕ) (q : PricingCore n) (t : ℝ) : Prop where
  start_le : q.1.epochStart ≤ t
  current : (q.1.normalCount : ℝ) ≤ epochWidth k+1+priceNu k*k*(t-q.1.epochStart)
  past : (q.1.accepted.card : ℝ) ≤ q.1.normalCount+priceNu k*k*q.1.epochStart+q.2.2*(epochWidth k+2)

theorem CountBounds.mono {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : PricingCore n) (s t : ℝ)
    (h : CountBounds k q s) (hst : s ≤ t) : CountBounds k q t := by
  have hrate : 0 ≤ priceNu k*k := mul_nonneg ((priceNu_ge_one k hk).trans' (by norm_num)) (by positivity)
  refine ⟨h.start_le.trans hst, ?_, h.past⟩
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hst q.1.epochStart) hrate
  linarith [h.current]

noncomputable def countTime (k : ℕ) (raw : ℝ) : ℝ :=
  min (pricingStop k) (max 0 ((raw-sampleCutoff k)/(1-sampleCutoff k)))

theorem countTime_mono (k : ℕ) (hk : 2 ≤ k) : Monotone (countTime k) := by
  intro s t hst
  apply min_le_min_left
  apply max_le_max_left
  exact div_le_div_of_nonneg_right (sub_le_sub_right hst _) (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)

theorem countTime_nonnegative (k : ℕ) (hT : 0 ≤ pricingStop k) (raw : ℝ) : 0 ≤ countTime k raw :=
  le_min hT (le_max_left _ _)

theorem countTime_le_stop (k : ℕ) (raw : ℝ) : countTime k raw ≤ pricingStop k := min_le_left _ _

theorem coreStep_countBounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale)
    (hq : CountBounds k q (countTime k (times i))) :
    CountBounds k (coreStep k f times coins q i) (countTime k (times i)) := by
  let r := coreStep k f times coins q i
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  have hcases := coreStep_count_cases k f times coins q i
  change _ ∨ _ ∨ _ at hcases
  rcases hcases with hsame | hnormal | hreset
  · rcases hsame with ⟨hcard,hj,hs,hD⟩
    refine ⟨by simpa only [hs] using hq.start_le, by simpa only [hj,hs] using hq.current, ?_⟩
    rw [hj,hs,hD]
    exact (show ((coreStep k f times coins q i).1.accepted.card : ℝ) ≤ q.1.accepted.card by
      exact_mod_cast hcard).trans hq.past
  · rcases hnormal with ⟨hcard,hj,hs,hD,hprice,hscale,hsample,hstop⟩
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsample) hp.le
    have ht : countTime k (times i) = t := by
      change min (pricingStop k) (max 0 t) = t
      rw [max_eq_right ht0, min_eq_right hstop]
    rw [ht] at hq ⊢
    have hw : f (insert i q.1.accepted)-q.1.value ≤ q.1.scale := by
      rw [hv]
      exact (marginal_le_singleton hf hn q.1.accepted i).trans hscale
    have hbar : (q.1.normalCount : ℝ) < epochWidth k+priceNu k*k*(t-q.1.epochStart) := by
      apply normal_count_barrier q.1.scale (priceLambda k) (epochWidth k) k q.1.epochStart t
        (pricingStop k) q.1.normalCount _ hM (priceLambda_pos k (by omega)) hstop hw
      exact hprice
    refine ⟨by simpa only [hs] using hq.start_le, ?_, ?_⟩
    · rw [hj,hs, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [hj,hs,hD, Nat.cast_add, Nat.cast_one]
      have hc : ((coreStep k f times coins q i).1.accepted.card : ℝ) ≤ q.1.accepted.card+1 := by exact_mod_cast hcard
      linarith [hq.past]
  · rcases hreset with ⟨hcard,hj,hs,hD,hsample,hstop⟩
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsample) hp.le
    have ht : countTime k (times i) = t := by
      change min (pricingStop k) (max 0 t) = t
      rw [max_eq_right ht0, min_eq_right hstop]
    rw [ht] at hq ⊢
    refine ⟨by rw [hs], ?_, ?_⟩
    · rw [hj,hs, Nat.cast_zero, sub_self, mul_zero, add_zero]
      positivity
    · rw [hj,hs,hD, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
      have hc : ((coreStep k f times coins q i).1.accepted.card : ℝ) ≤ q.1.accepted.card+1 := by exact_mod_cast hcard
      nlinarith [hq.current,hq.past]

end SubmodularSecretary
end

/-! ## SnapshotPotential -/
section
/-! Exact potential calculus for the implemented pricing snapshots. -/
namespace SubmodularSecretary
open MeasureTheory Finset

noncomputable def snapshotPotential {n : ℕ} (k : ℕ) (q : PriceSnapshot n) (t : ℝ) : ℝ :=
  Pricing.potential q.scale (priceLambda k) (epochWidth k) k q.epochStart t q.normalCount

noncomputable def snapshotWeightedPrice {n : ℕ} (k : ℕ) (q : PriceSnapshot n) (t : ℝ) : ℝ :=
  Pricing.weightedPrice q.scale (priceLambda k) (epochWidth k) k q.epochStart t q.normalCount

noncomputable def resetInjection (k : ℕ) (W : ℝ) : ℝ :=
  W*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1)

theorem snapshotWeightedPrice_eq {n : ℕ} (k : ℕ) (q : PriceSnapshot n) (t : ℝ) :
    snapshotWeightedPrice k q t = priceWeight k t*q.price k t := by
  unfold snapshotWeightedPrice Pricing.weightedPrice PriceSnapshot.price priceKappa priceWeight
  rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)]

theorem snapshotPotential_nonnegative {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : PriceSnapshot n)
    (hq : 0 ≤ q.scale) (t : ℝ) : 0 ≤ snapshotPotential k q t :=
  Pricing.potential_nonnegative _ _ _ _ _ _ _ hq (priceLambda_pos k hk)

theorem snapshotPotential_decay {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : PriceSnapshot n) (s t : ℝ) :
    snapshotPotential k q t - snapshotPotential k q s =
      -(k : ℝ)*(∫ u in s..t, snapshotWeightedPrice k q u) := by
  have hd (u : ℝ) : HasDerivAt (snapshotPotential k q) (-(k : ℝ)*snapshotWeightedPrice k q u) u :=
    Pricing.potential_derivative _ _ _ _ _ _ _ (priceLambda_pos k hk).ne'
  have hc : Continuous (fun u => -(k : ℝ)*snapshotWeightedPrice k q u) := by
    unfold snapshotWeightedPrice Pricing.weightedPrice
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hd u) (hc.intervalIntegrable s t)
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

theorem coreStep_scale_no_reset_post {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hs : sampleCutoff k ≤ times i)
    (hD : (coreStep k f times coins q i).2.2 = q.2.2) :
    (coreStep k f times coins q i).1.scale = q.1.scale := by
  classical
  unfold coreStep pricingStepAt at hD ⊢
  simp only [not_lt.mpr hs, ↓reduceIte] at hD ⊢
  split_ifs at hD ⊢ <;> simp_all
  all_goals omega

noncomputable def normalPricePayment {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : ℝ :=
  if q.1.normalCount < (coreStep k f times coins q i).1.normalCount
  then snapshotWeightedPrice k q.1 (countTime k (times i)) else 0

/-- A normal jump is exactly its weighted price. A reset injects at most one
bounded epoch potential; all other post-sample transitions preserve it. -/
theorem coreStep_potential_jump {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n)
    (hM : 0 ≤ q.1.scale) (hW : q.1.scale ≤ optimum k f) (hsample : sampleCutoff k ≤ times i) :
    snapshotPotential k (coreStep k f times coins q i).1 (countTime k (times i))-
      snapshotPotential k q.1 (countTime k (times i)) ≤ normalPricePayment k f times coins q i +
      ((coreStep k f times coins q i).2.2-q.2.2 : ℝ)*resetInjection k (optimum k f) := by
  have hcases := coreStep_count_cases k f times coins q i
  rcases hcases with hsame | hnormal | hreset
  · rcases hsame with ⟨hcard,hj,hs,hD⟩
    have hscale := coreStep_scale_no_reset_post k f times coins q i hsample hD
    simp [snapshotPotential, hscale, hj, hs, hD, normalPricePayment]
  · rcases hnormal with ⟨hcard,hj,hs,hD,hprice,hscale,hsamp,hstop⟩
    have hscale' := coreStep_scale_no_reset_post k f times coins q i hsample hD
    have heq := Pricing.normal_jump q.1.scale (priceLambda k) (epochWidth k) k q.1.epochStart
      (countTime k (times i)) q.1.normalCount (priceLambda_pos k (by omega)).ne'
    simp only [snapshotPotential, normalPricePayment, hj, hs, hD, hscale', Nat.lt_succ_self,
      ↓reduceIte, sub_self, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact heq.le
  · rcases hreset with ⟨hcard,hj,hs,hD,hsamp,hstop⟩
    have ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k) :=
      div_nonneg (sub_nonneg.mpr hsample) (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)
    have ht : countTime k (times i) = (times i-sampleCutoff k)/(1-sampleCutoff k) := by
      unfold countTime
      rw [max_eq_right ht0, min_eq_right hstop]
    have hinj := Pricing.reset_injection (coreStep k f times coins q i).1.scale (optimum k f)
      (priceLambda k) (epochWidth k) k ((times i-sampleCutoff k)/(1-sampleCutoff k))
      (coreStep_scale_le_optimum k (by omega) f times coins q i hW) (priceLambda_pos k (by omega))
    have hpos := snapshotPotential_nonnegative k (by omega) q.1 hM (countTime k (times i))
    simp only [normalPricePayment, hj, Nat.not_lt_zero, ↓reduceIte, hD, Nat.cast_add, Nat.cast_one]
    change snapshotPotential k (coreStep k f times coins q i).1 (countTime k (times i))-
      snapshotPotential k q.1 (countTime k (times i)) ≤ _
    have hr : snapshotPotential k (coreStep k f times coins q i).1 (countTime k (times i)) ≤
        resetInjection k (optimum k f) := by
      simpa only [snapshotPotential, hj, hs, ht, Nat.cast_zero, resetInjection] using hinj
    linarith

end SubmodularSecretary
end

/-! ## PriceTrace -/
section
/-! Finite-arrival price ledger. The integral is split into the intervals
between consecutive retained states, making potential telescoping finite. -/
namespace SubmodularSecretary

noncomputable def priceTrace {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ) :
    PricingCore n → ℝ → List (Fin n) → ℝ × ℝ
  | q, s, [] => (0, ∫ u in s..pricingStop k, snapshotWeightedPrice k q.1 u)
  | q, s, i::l =>
    let t := countTime k (times i)
    let r := coreStep k f times coins q i
    let rest := priceTrace k f times coins r t l
    (normalPricePayment k f times coins q i + rest.1,
      (∫ u in s..t, snapshotWeightedPrice k q.1 u) + rest.2)

/-- Finite telescoping: every post-sample reset adds at most one injection. -/
theorem priceTrace_potential_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ)
    (hM : 0 ≤ q.1.scale) (hW : q.1.scale ≤ optimum k f)
    (l : List (Fin n)) (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) :
    snapshotPotential k (l.foldl (coreStep k f times coins) q).1 (pricingStop k) ≤
      snapshotPotential k q.1 s + (priceTrace k f times coins q s l).1 -
      k*(priceTrace k f times coins q s l).2 +
      ((l.foldl (coreStep k f times coins) q).2.2-q.2.2 : ℝ)*resetInjection k (optimum k f) := by
  induction l generalizing q s with
  | nil =>
    have h := snapshotPotential_decay k (by omega) q.1 s (pricingStop k)
    simp only [List.foldl_nil, priceTrace, add_zero, sub_self, zero_mul]
    linarith
  | cons i l ih =>
    have hstep := coreStep_potential_jump k hk f times coins q i hM hW (hpost i (by simp))
    have hdecay := snapshotPotential_decay k (by omega) q.1 s (countTime k (times i))
    have htail := ih (coreStep k f times coins q i) (countTime k (times i))
      (coreStep_scale_nonnegative k f hn times coins q i hM)
      (coreStep_scale_le_optimum k (by omega) f times coins q i hW)
      (fun j hj => hpost j (by simp [hj]))
    simp only [List.foldl_cons, priceTrace]
    linarith

/-- Price balance from a fixed initial sample scale. This is the finite-sum
form of Lemma 4.4(a); exposure/history identification is separate. -/
theorem postSample_price_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hW : M ≤ optimum k f)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) :
    -((coreRunList k f M times coins l).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤
      (priceTrace k f times coins (coreInitial f M) 0 l).1-
        k*(priceTrace k f times coins (coreInitial f M) 0 l).2 := by
  have h := priceTrace_potential_bound k hk f hn times coins (coreInitial f M) 0 hM hW l hpost
  have hinit := Pricing.reset_injection M (optimum k f) (priceLambda k) (epochWidth k) k 0
    hW (priceLambda_pos k (by omega))
  have hlast := (coreRunList_invariants k (by omega) f hn M hM hW times coins l).2.1
  have hnonneg := snapshotPotential_nonnegative k (by omega)
    (coreRunList k f M times coins l).1 hlast (pricingStop k)
  change snapshotPotential k (coreRunList k f M times coins l).1 (pricingStop k) ≤ _ at h
  have hinit' : snapshotPotential k (coreInitial f M).1 0 ≤ resetInjection k (optimum k f) := by
    simpa only [snapshotPotential, coreInitial, Nat.cast_zero, resetInjection] using hinit
  rw [show (coreInitial f M).2.2 = 0 from rfl, Nat.cast_zero, sub_zero] at h
  change snapshotPotential k (coreRunList k f M times coins l).1 (pricingStop k) ≤
    snapshotPotential k (coreInitial f M).1 0 + (priceTrace k f times coins (coreInitial f M) 0 l).1-
    k*(priceTrace k f times coins (coreInitial f M) 0 l).2+
    (coreRunList k f M times coins l).2.2*resetInjection k (optimum k f) at h
  linarith

end SubmodularSecretary
end

/-! ## WeightedLedger -/
section
/-! Finite weighted-gain ledger: integration by parts is a finite telescoping
identity over the executed arrivals. -/
namespace SubmodularSecretary

theorem priceWeight_integral (k : ℕ) (s t : ℝ) :
    (∫ u in s..t, priceWeight k u) = priceWeight k t-priceWeight k s := by
  have hd (u : ℝ) : HasDerivAt (priceWeight k) (priceWeight k u) u := by
    change HasDerivAt (fun x : ℝ => Real.exp (x-pricingStop k)) (Real.exp (u-pricingStop k)) u
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).sub_const (pricingStop k)).exp
  have hc : Continuous (priceWeight k) := by unfold priceWeight; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hd u) (hc.intervalIntegrable s t)

noncomputable def valueTrace {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ) :
    PricingCore n → ℝ → List (Fin n) → ℝ × ℝ
  | q, s, [] => (0, ∫ u in s..pricingStop k, priceWeight k u*f q.1.accepted)
  | q, s, i::l =>
    let t := countTime k (times i)
    let r := coreStep k f times coins q i
    let rest := valueTrace k f times coins r t l
    (priceWeight k t*(f r.1.accepted-f q.1.accepted)+rest.1,
      (∫ u in s..t, priceWeight k u*f q.1.accepted)+rest.2)

/-- Exact weighted-gain identity on every finite execution. No stochastic
regularity or differentiability of the accepted-set process is assumed. -/
theorem valueTrace_identity {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (valueTrace k f times coins q s l).1 =
      f (l.foldl (coreStep k f times coins) q).1.accepted - priceWeight k s*f q.1.accepted-
      (valueTrace k f times coins q s l).2 := by
  induction l generalizing q s with
  | nil =>
    simp only [valueTrace, List.foldl_nil, intervalIntegral.integral_mul_const, priceWeight_integral]
    simp only [priceWeight, sub_self, Real.exp_zero]
    ring
  | cons i l ih =>
    have h := ih (coreStep k f times coins q i) (countTime k (times i))
    simp only [valueTrace, List.foldl_cons, intervalIntegral.integral_mul_const, priceWeight_integral]
    linarith

end SubmodularSecretary
end


/-! ## HistoryIntegral -/
section
/-! Identification of finite trace integrals with the implemented retained
history. Endpoint conventions disappear under interval integration. -/
namespace SubmodularSecretary
open MeasureTheory

theorem postSample_path_snapshot {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i)
    (hsort : l.Pairwise (fun i j => times i ≤ times j)) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) (pricingStop k)) :
    (pathAt (coreStep k f times coins) (fun i => countTime k (times i)) (coreInitial f M) l u).1 =
      coreSnapshot (coreRunList k f M times coins l) u := by
  have hsorted : l.Pairwise (fun i j => countTime k (times i) ≤ countTime k (times j)) :=
    hsort.imp (fun h => countTime_mono k hk h)
  rw [pathAt_eq_fold_filter _ _ _ _ hsorted]
  have heq : l.filter (fun i => countTime k (times i) ≤ u) =
      l.filter (fun i => (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) := by
    apply List.filter_congr
    intro i hi
    simp only [countTime, min_le_iff, max_le_iff, not_le.mpr hu.2, hu.1.le, false_or, true_and]
  rw [heq]
  symm
  apply coreRunList_snapshot_filtered k f M times coins l u hu.1.le hpost
  apply hsort.imp
  intro i j hij
  exact div_le_div_of_nonneg_right (sub_le_sub_right hij _) (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)

theorem postSample_path_integral {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (H : PriceSnapshot n → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) :
    IntervalIntegrable (fun u => H (coreSnapshot (coreRunList k f M times coins l) u) u) volume 0 (pricingStop k) ∧
    pathIntegral (coreStep k f times coins) (fun i => countTime k (times i)) (fun q u => H q.1 u)
      (pricingStop k) (coreInitial f M) 0 l =
      ∫ u in 0..pricingStop k, H (coreSnapshot (coreRunList k f M times coins l) u) u := by
  have h := pathIntegral_eq_integral (coreStep k f times coins) (fun i => countTime k (times i))
    (fun q u => H q.1 u) (fun q => hH q.1) (pricingStop k) (coreInitial f M) 0 l hT
    (hsort.imp (fun hij => countTime_mono k hk hij))
    (fun i hi => ⟨countTime_nonnegative k hT (times i), countTime_le_stop k (times i)⟩)
  have heq : (Set.Ioo (0 : ℝ) (pricingStop k)).EqOn
      (fun u => H (pathAt (coreStep k f times coins) (fun i => countTime k (times i)) (coreInitial f M) l u).1 u)
      (fun u => H (coreSnapshot (coreRunList k f M times coins l) u) u) := by
    intro u hu
    dsimp only
    rw [postSample_path_snapshot k hk f M times coins l hpost hsort u hu]
  exact ⟨h.1.congr_uIoo (by simpa only [Set.uIoo_of_le hT] using heq),
    h.2.trans (intervalIntegral.integral_congr_Ioo_of_le hT heq)⟩

theorem priceTrace_integral_eq_pathIntegral {n : ℕ} (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (priceTrace k f times coins q s l).2 =
      pathIntegral (coreStep k f times coins) (fun i => countTime k (times i))
        (fun q u => snapshotWeightedPrice k q.1 u) (pricingStop k) q s l := by
  induction l generalizing q s with
  | nil => rfl
  | cons i l ih => simp only [priceTrace, pathIntegral, ih]

theorem valueTrace_integral_eq_pathIntegral {n : ℕ} (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (valueTrace k f times coins q s l).2 =
      pathIntegral (coreStep k f times coins) (fun i => countTime k (times i))
        (fun q u => priceWeight k u*f q.1.accepted) (pricingStop k) q s l := by
  induction l generalizing q s with
  | nil => rfl
  | cons i l ih => simp only [valueTrace, pathIntegral, ih]

end SubmodularSecretary
end

/-! ## HistoricalLedgers -/
section
/-! The finite ledgers expressed using the actual retained-history price and
accepted-set processes. -/
namespace SubmodularSecretary
open MeasureTheory

theorem historical_price_integral {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    (priceTrace k f times coins (coreInitial f M) 0 l).2 =
      ∫ u in 0..pricingStop k, priceWeight k u*(coreSnapshot (coreRunList k f M times coins l) u).price k u := by
  rw [priceTrace_integral_eq_pathIntegral]
  have h := postSample_path_integral k hk hT f M times coins l hpost hsort (snapshotWeightedPrice k)
    (fun q => by unfold snapshotWeightedPrice Pricing.weightedPrice; fun_prop)
  rw [h.2]
  apply intervalIntegral.integral_congr
  intro u hu
  exact snapshotWeightedPrice_eq k _ u

theorem historical_value_integral {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    (valueTrace k f times coins (coreInitial f M) 0 l).2 =
      ∫ u in 0..pricingStop k, priceWeight k u*f (coreSnapshot (coreRunList k f M times coins l) u).accepted := by
  rw [valueTrace_integral_eq_pathIntegral]
  exact (postSample_path_integral k hk hT f M times coins l hpost hsort
    (fun q u => priceWeight k u*f q.accepted) (fun q => by unfold priceWeight; fun_prop)).2

/-- Lemma 4.4(a) for the completed retained-history process, conditional on a
fixed initial sample scale. -/
theorem historical_price_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hW : M ≤ optimum k f)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    -((coreRunList k f M times coins l).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤
      (priceTrace k f times coins (coreInitial f M) 0 l).1-
        k*(∫ u in 0..pricingStop k, priceWeight k u*(coreSnapshot (coreRunList k f M times coins l) u).price k u) := by
  have h := postSample_price_ledger k hk f hn M hM hW times coins l hpost
  rwa [historical_price_integral k hk hT f M times coins l hpost hsort] at h

/-- The exact integration-by-parts identity used in Lemma 4.3, expressed with
completed-history accepted sets. -/
theorem historical_gain_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    (valueTrace k f times coins (coreInitial f M) 0 l).1 =
      f (coreRunList k f M times coins l).1.accepted-priceWeight k 0*f ∅-
        ∫ u in 0..pricingStop k, priceWeight k u*f (coreSnapshot (coreRunList k f M times coins l) u).accepted := by
  have h := valueTrace_identity k f times coins (coreInitial f M) 0 l
  rw [historical_value_integral k hk hT f M times coins l hpost hsort] at h
  exact h

end SubmodularSecretary
end

/-! ## FoldPayments -/
section
namespace SubmodularSecretary

/-- Additive payments along a finite stateful execution. -/
noncomputable def foldPayments {E Q : Type*} (step : Q → E → Q) (pay : Q → E → ℝ) : Q → List E → ℝ
  | _, [] => 0
  | q, i::l => pay q i + foldPayments step pay (step q i) l

/-- Each payment uses exactly the state after the strict timestamp prefix. -/
theorem foldPayments_eq_prefix_sum {E Q : Type*} (step : Q → E → Q) (pay : Q → E → ℝ)
    (time : E → ℝ) (q : Q) (l : List E) (hs : l.Pairwise (fun i j => time i < time j)) :
    foldPayments step pay q l =
      (l.map (fun i => pay ((l.filter (fun j => time j < time i)).foldl step q) i)).sum := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have hs' := List.pairwise_cons.mp hs
    have hfilter : (i::l).filter (fun j => time j < time i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      have hnot : ¬time j < time i := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact lt_irrefl _
        · exact not_lt.mpr (hs'.1 j hj).le
      simpa using hnot
    simp only [foldPayments, List.map_cons, List.sum_cons, hfilter, List.foldl_nil]
    rw [ih _ hs'.2]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simp only [List.filter_cons, hs'.1 j hj, decide_true, Bool.true_eq, ↓reduceIte, List.foldl_cons]

/-- The difference of the two ledgers is the additive weighted net payment. -/
theorem ledgers_eq_foldPayments {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (valueTrace k f times coins q s l).1-(priceTrace k f times coins q s l).1 =
    foldPayments (coreStep k f times coins)
      (fun q i => priceWeight k (countTime k (times i))*
        (f (coreStep k f times coins q i).1.accepted-f q.1.accepted)-normalPricePayment k f times coins q i) q l := by
  induction l generalizing q s with
  | nil => simp [valueTrace, priceTrace, foldPayments]
  | cons i l ih =>
    simp only [valueTrace, priceTrace, foldPayments]
    rw [← ih _ (countTime k (times i))]
    ring

end SubmodularSecretary
end

/-! ## TransitionGain -/
section
/-! Deterministic and one-coin ingredients of Lemma 4.2. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

theorem pricingStepAt_decision {n : ℕ} (k : ℕ) (raw coin : ℝ)
    (q : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ) (o : Observation n)
    (hsample : sampleCutoff k ≤ raw)
    (hstop : (raw-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k) :
    (pricingStepAt n k raw coin q history resets o).2 =
      decide (eligible k o q ((raw-sampleCutoff k)/(1-sampleCutoff k)) ∧
        coin ≤ Real.exp (-exposure k o ⟨[],fun _ => 0,q,history,resets⟩
          ((raw-sampleCutoff k)/(1-sampleCutoff k)))) := by
  classical
  unfold pricingStepAt
  simp only [if_neg (not_lt.mpr hsample), if_neg (not_lt.mpr hstop)]
  split_ifs <;> simp_all

noncomputable def arrivalNetGain {n : ℕ} (k : ℕ) (o : Observation n) (q : PriceSnapshot n)
    (t : ℝ) : ℝ :=
  (o.value (insert o.current q.accepted)-q.value) -
    if q.scale < o.value {o.current} then 0 else q.price k t

/-- An eligible arrival's net gain is nonnegative and dominates its positive
price-adjusted score; an ineligible one has zero positive score. -/
theorem eligible_net_gain {n : ℕ} (k : ℕ) (o : Observation n) (q : PriceSnapshot n)
    (t : ℝ) (hM : 0 ≤ q.scale) :
    (if eligible k o q t then arrivalNetGain k o q t else 0) ≥
      max (o.value (insert o.current q.accepted)-q.value-q.price k t) 0 := by
  classical
  have hp := snapshot_price_nonnegative q hM k t
  unfold arrivalNetGain eligible
  split_ifs <;> apply max_le <;> linarith

/-- Integrating the fresh private coin supplies the survival factor multiplying
the deleted-run score. The timestamp is held fixed in this step. -/
theorem coin_net_gain_bound {n : ℕ} (k : ℕ) (f : Objective n) (q : PricingCore n)
    (i : Fin n) (raw : ℝ) (hsample : sampleCutoff k ≤ raw)
    (hstop : (raw-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k)
    (ht0 : 0 ≤ (raw-sampleCutoff k)/(1-sampleCutoff k))
    (hM : 0 ≤ q.1.scale) (hv : q.1.value = f q.1.accepted) :
    let t := (raw-sampleCutoff k)/(1-sampleCutoff k)
    let o := objectiveObservation f Finset.univ i
    let τ := exposure k o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t
    Real.exp (-τ)*pricingScore f k q.1 i t ≤
      ∫ coin, if (pricingStepAt n k raw coin q.1 q.2.1 q.2.2 o).2 then
        arrivalNetGain k o q.1 t else 0 ∂unitLaw := by
  classical
  dsimp only
  let t := (raw-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f Finset.univ i
  let τ := exposure k o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t
  have hτ : 0 ≤ τ := (actual_exposure_bounds k o _ t ht0).1
  have hn := eligible_net_gain k o q.1 t hM
  have hscore : max (o.value (insert o.current q.1.accepted)-q.1.value-q.1.price k t) 0 =
      pricingScore f k q.1 i t := by simp [o, objectiveObservation, Observation.value, pricingScore, hv]
  rw [hscore] at hn
  have heq : (fun coin => if (pricingStepAt n k raw coin q.1 q.2.1 q.2.2 o).2 then
      arrivalNetGain k o q.1 t else 0) =
      (fun coin => if coin ≤ Real.exp (-τ) then (if eligible k o q.1 t then arrivalNetGain k o q.1 t else 0) else 0) := by
    funext coin
    rw [pricingStepAt_decision k raw coin q.1 q.2.1 q.2.2 o hsample hstop]
    by_cases he : eligible k o q.1 t <;> by_cases hc : coin ≤ Real.exp (-τ) <;>
      simp only [decide_eq_true_eq, t, o, τ] at * <;> simp_all
  change Real.exp (-τ)*pricingScore f k q.1 i t ≤ _
  rw [heq, uniform_attenuation_test τ _ hτ]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

end SubmodularSecretary
end

/-! ## StepNetPayments -/
section
namespace SubmodularSecretary
open Finset
open scoped Classical

noncomputable def stepNetGain {n : ℕ} (k : ℕ) (f : Objective n) (q : PricingCore n)
    (i : Fin n) (raw coin : ℝ) : ℝ :=
  if (pricingStepAt n k raw coin q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2 then
    arrivalNetGain k (objectiveObservation f univ i) q.1 ((raw-sampleCutoff k)/(1-sampleCutoff k)) else 0

theorem pricingStepAt_normal_increase {n : ℕ} (k : ℕ) (raw coin : ℝ)
    (q : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (D : ℕ) (o : Observation n) :
    q.normalCount < (pricingStepAt n k raw coin q history D o).1.1.normalCount ↔
      (pricingStepAt n k raw coin q history D o).2 = true ∧ ¬q.scale < o.value {o.current} := by
  unfold pricingStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals omega

/-- The ledger's weighted value jump minus normal price is exactly the
weighted net gain of this executed arrival. -/
theorem coreStep_net_payment {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hv : q.1.value = f q.1.accepted)
    (hs : sampleCutoff k ≤ times i)
    (ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    priceWeight k (countTime k (times i))*(f (coreStep k f times coins q i).1.accepted-f q.1.accepted)-
      normalPricePayment k f times coins q i =
    priceWeight k ((times i-sampleCutoff k)/(1-sampleCutoff k))*stepNetGain k f q i (times i) (coins i) := by
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  by_cases ht : pricingStop k < t
  · simp [normalPricePayment, coreStep, pricingStepAt, not_lt.mpr hs, ht, t, stepNetGain]
  · have hclip : countTime k (times i) = t := by
      change min (pricingStop k) (max 0 t) = t
      rw [max_eq_right (show 0 ≤ t from ht0), min_eq_right (le_of_not_gt ht)]
    have ha := pricingStepAt_accepted k (times i) (coins i) q.1 q.2.1 q.2.2 o
    have hj := pricingStepAt_normal_increase k (times i) (coins i) q.1 q.2.1 q.2.2 o
    unfold normalPricePayment
    change priceWeight k (countTime k (times i))*
      (f (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.accepted-f q.1.accepted)-
      (if q.1.normalCount < (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.normalCount
       then snapshotWeightedPrice k q.1 (countTime k (times i)) else 0) = _
    rw [hclip, ha]
    simp only [hj, snapshotWeightedPrice_eq, stepNetGain, arrivalNetGain]
    have ho : o.current = i := rfl
    have hval : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
      simp [o, objectiveObservation, Observation.value]
    change _ = priceWeight k t*(if (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 o).2 then
      o.value (insert o.current q.1.accepted)-q.1.value-(if q.1.scale < o.value {o.current} then 0 else q.1.price k t) else 0)
    rw [hval, hv, ho]
    split_ifs <;> simp_all <;> ring

end SubmodularSecretary
end

/-! ## CoreDeletion -/
section
/-! Pointwise deletion, before any integration over timestamps or private coins.
These statements use the uncapped retained execution and keep every other
coordinate and the initial scale fixed. -/
namespace SubmodularSecretary
open Finset

/-- Lemma 4.1(c), deterministic part: after an eligible-window arrival, its
actual score equals its deleted-run score until acceptance, and is zero after
acceptance. An exceptional nonpositive reset makes both scores zero. -/
theorem core_deletion_score {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (hMW : M ≤ optimum k f) (times coins : Fin n → ℝ) (pre post : List (Fin n))
    (i : Fin n) (hsample : sampleCutoff k ≤ times i) (t : ℝ) :
    let actual := coreRunList k f M times coins (pre ++ i::post)
    let deleted := coreRunList k f M times coins (pre ++ post)
    pricingScore f k actual.1 i t =
      if i ∈ actual.1.accepted then 0 else pricingScore f k deleted.1 i t := by
  classical
  dsimp only
  let q := coreRunList k f M times coins pre
  let out := pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2
    (objectiveObservation f univ i)
  have hactual := coreRunList_invariants k hk f hn M hM hMW times coins (pre ++ i::post)
  have hdeleted := coreRunList_invariants k hk f hn M hM hMW times coins (pre ++ post)
  by_cases hi : i ∈ (coreRunList k f M times coins (pre ++ i::post)).1.accepted
  · rw [if_pos hi]
    exact pricingScore_zero_of_member f k _ i t hi hactual.2.1
  · rw [if_neg hi]
    have hprefix : out.1.1.accepted ⊆
        (coreRunList k f M times coins (pre ++ i::post)).1.accepted := by
      simpa only [out, q, coreStep, coreRunList, List.foldl_append, List.foldl_cons] using
        coreFold_irrevocable k f times coins (coreStep k f times coins q i) post
    have hreject : out.2 = false := by
      cases hb : out.2 with
      | false => rfl
      | true =>
        have ha := pricingStepAt_accepted k (times i) (coins i) q.1 q.2.1 q.2.2
          (objectiveObservation f univ i)
        change out.1.1.accepted = (if out.2 then _ else _) at ha
        rw [hb] at ha
        have hm : i ∈ out.1.1.accepted := by rw [ha]; simp [objectiveObservation]
        exact False.elim (hi (hprefix hm))
    have hr := pricingStepAt_rejection k (times i) (coins i) q.1 q.2.1 q.2.2
      (objectiveObservation f univ i) hsample hreject
    rcases hr with heq | hgain
    · have heq' : coreStep k f times coins q i = q := heq
      rw [coreRunList_delete_unchanged k f M times coins pre post i heq']
    · have hq := coreRunList_invariants k hk f hn M hM hMW times coins pre
      have hv : q.1.value = f q.1.accepted := hq.1
      have hg : f (insert i q.1.accepted)-f q.1.accepted ≤ 0 := by
        simpa only [objectiveObservation, Observation.value, inter_univ, hv] using hgain
      have hA : q.1.accepted ⊆
          (coreRunList k f M times coins (pre ++ i::post)).1.accepted := by
        simpa only [q, coreRunList, List.foldl_append] using
          coreFold_irrevocable k f times coins q (i::post)
      have hD : q.1.accepted ⊆
          (coreRunList k f M times coins (pre ++ post)).1.accepted := by
        simpa only [q, coreRunList, List.foldl_append] using
          coreFold_irrevocable k f times coins q post
      rw [pricingScore_zero_of_nonpositive f hf k _ i t q.1.accepted hA hg hactual.2.1,
        pricingScore_zero_of_nonpositive f hf k _ i t q.1.accepted hD hg hdeleted.2.1]

noncomputable def coreBefore {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ) : PricingCore n :=
  coreRunList k f M times coins ((timedArrivals S times).filter (fun e => times e < u))

/-- Lemma 4.1(a): the entire retained history before an item's timestamp is
unchanged when that item is deleted. -/
theorem coreBefore_delete {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u : ℝ)
    (hinj : Function.Injective times) (hu : u ≤ times i) :
    coreBefore k f M times coins S u = coreBefore k f M times coins (S.erase i) u := by
  unfold coreBefore
  rw [timedArrivals_before_delete S times hinj i u hu]

end SubmodularSecretary
end

/-! ## TimestampIndependence -/
section
/-! Coordinate independence holds even at timestamp ties: stable sorting only
compares labels in its active set. Ties need be removed only for chronology
and deletion identities, not for independence of the deleted run. -/
namespace SubmodularSecretary
open Finset

theorem timedArrivals_eq_of_eqOn {n : ℕ} (S : Finset (Fin n)) (t u : Fin n → ℝ)
    (h : ∀ i ∈ S, t i = u i) : timedArrivals S t = timedArrivals S u := by
  have hsort := List.map_mergeSort (f := id) (l := S.toList)
    (r := fun a b => decide (t a ≤ t b)) (s := fun a b => decide (u a ≤ u b))
    (by intro a ha b hb; rw [h a (mem_toList.mp ha), h b (mem_toList.mp hb)]; rfl)
  simpa only [timedArrivals, List.map_id] using hsort

theorem coreActiveRun_eq_of_eqOn {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n))
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    coreActiveRun k f M times coins S = coreActiveRun k f M times' coins' S := by
  unfold coreActiveRun
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  exact coreRunList_congr_on k f M times coins times' coins' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
    (fun i hi => hc i ((mem_timedArrivals S times i).mp hi))

theorem coreBefore_eq_of_eqOn {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ)
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    coreBefore k f M times coins S u = coreBefore k f M times' coins' S u := by
  unfold coreBefore
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  have hf : (timedArrivals S times).filter (fun i => times i < u) =
      (timedArrivals S times).filter (fun i => times' i < u) := by
    apply List.filter_congr
    intro i hi
    rw [ht i ((mem_timedArrivals S times i).mp hi)]
  rw [← hf]
  apply coreRunList_congr_on
  · intro i hi
    exact ht i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))
  · intro i hi
    exact hc i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))

/-- Unconditional pointwise independence of both removed coordinates. -/
theorem deleted_core_independent {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t c : ℝ) :
    coreActiveRun k f M times coins (S.erase i) =
      coreActiveRun k f M (Function.update times i t) (Function.update coins i c) (S.erase i) := by
  apply coreActiveRun_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

theorem deleted_prefix_independent {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u t c : ℝ) :
    coreBefore k f M times coins (S.erase i) u =
      coreBefore k f M (Function.update times i t) (Function.update coins i c) (S.erase i) u := by
  apply coreBefore_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

end SubmodularSecretary
end

/-! ## RescaledModel -/
section
/-! The post-sample analysis uses independent uniform rescaled timestamps on
an arbitrary fixed active set and an arbitrary fixed initial sample scale. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def postRawTime (k : ℕ) (t : ℝ) : ℝ := sampleCutoff k+(1-sampleCutoff k)*t

noncomputable def postTimes {n : ℕ} (k : ℕ) (times : Fin n → ℝ) : Fin n → ℝ :=
  fun i => postRawTime k (times i)

theorem postRawTime_rescale (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    (postRawTime k t-sampleCutoff k)/(1-sampleCutoff k) = t := by
  have hp := (sub_pos.mpr (sampleCutoff_lt_one k hk)).ne'
  unfold postRawTime
  field_simp
  ring

theorem postRawTime_strictMono (k : ℕ) (hk : 2 ≤ k) : StrictMono (postRawTime k) := by
  intro s t hst
  change sampleCutoff k+(1-sampleCutoff k)*s < sampleCutoff k+(1-sampleCutoff k)*t
  nlinarith [mul_lt_mul_of_pos_left hst (sub_pos.mpr (sampleCutoff_lt_one k hk))]

theorem postRawTime_ge_sample (k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
    sampleCutoff k ≤ postRawTime k t := by
  have hp := sub_nonneg.mpr (sampleCutoff_lt_one k hk).le
  unfold postRawTime
  nlinarith

theorem postTimes_injective {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (times : Fin n → ℝ)
    (ht : Function.Injective times) : Function.Injective (postTimes k times) :=
  (postRawTime_strictMono k hk).injective.comp ht

theorem postTimes_update {n : ℕ} (k : ℕ) (times : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    postTimes k (Function.update times i t) = Function.update (postTimes k times) i (postRawTime k t) := by
  ext j
  by_cases hj : j = i <;> simp [postTimes,hj,Function.update_of_ne]

theorem postTimes_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (k : ℕ)
    (times : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun ω => times ω i)) :
    ∀ i, Measurable (fun ω => postTimes k (times ω) i) := by
  intro i
  exact measurable_const.add ((ht i).const_mul _)

noncomputable def postCoreBefore {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) : PricingCore n :=
  coreBefore k f M (postTimes k seed.1) seed.2 S (postRawTime k u)

noncomputable def postCoreRun {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) : PricingCore n :=
  coreActiveRun k f M (postTimes k seed.1) seed.2 S

theorem measurable_postCoreBefore {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) : MeasurableCore (postCoreBefore k f M S u) := by
  exact measurable_coreBefore k f M (fun seed => postTimes k seed.1) Prod.snd
    (postTimes_measurable k Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S (fun _ => postRawTime k u) measurable_const

theorem postCoreRun_deleted_update {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (t c : ℝ) :
    postCoreRun k f M (S.erase i) seed =
      postCoreRun k f M (S.erase i) (Function.update seed.1 i t, Function.update seed.2 i c) := by
  unfold postCoreRun
  rw [postTimes_update]
  exact deleted_core_independent k f M (postTimes k seed.1) seed.2 S i (postRawTime k t) c

end SubmodularSecretary
end

/-! ## FiniteRandomIntegrability -/
section
/-! Finite-valued random variables and bounded integer count pairs. -/
namespace SubmodularSecretary
open MeasureTheory

theorem finite_value_integrable {Ω X : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure Ω) [IsFiniteMeasure ν] (s : Ω → X) (hs : Measurable s) (g : X → ℝ) :
    Integrable (fun ω => g (s ω)) ν := by
  have hg : Integrable g (ν.map s) := by
    have h : IntegrableOn g Set.univ (ν.map s) := IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hs.aemeasurable).mp hg

theorem bounded_natPair_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (s : Ω → ℕ × ℕ) (hs : Measurable s)
    (N : ℕ) (hN : ∀ ω, (s ω).1 ≤ N ∧ (s ω).2 ≤ N) (g : ℕ × ℕ → ℝ) :
    Integrable (fun ω => g (s ω)) ν := by
  let s' : Ω → ↥(Finset.range (N+1)) × ↥(Finset.range (N+1)) := fun ω =>
    (⟨(s ω).1, Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ω).1)⟩, ⟨(s ω).2, Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ω).2)⟩)
  have hm : Measurable s' := hs.fst.subtype_mk.prodMk hs.snd.subtype_mk
  exact finite_value_integrable ν s' hm (fun x => g (x.1.val,x.2.val))

end SubmodularSecretary
end

/-! ## ScoreRegularity -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Scores are jointly measurable in a measurable state and query time. -/
theorem MeasurableSnapshot.score {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (f : Objective n)
    (i : Fin n) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => pricingScore f k (q ω) i (t ω)) := by
  have h₁ : Measurable (fun A : Finset (Fin n) => f (insert i A)) := Measurable.of_discrete
  have h₂ : Measurable f := Measurable.of_discrete
  exact (((h₁.comp hq.accepted).sub (h₂.comp hq.accepted)).sub (hq.price k ht)).max measurable_const

/-- A finite objective gives a uniform score bound independent of prices and
timestamps, provided the scale is nonnegative. -/
theorem pricingScore_norm_bound {n : ℕ} (k : ℕ) (f : Objective n)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (i : Fin n) (t : ℝ) :
    ‖pricingScore f k q i t‖ ≤ 2 * ∑ A : Finset (Fin n), ‖f A‖ := by
  have hp := snapshot_price_nonnegative q hM k t
  have h₁ : ‖f (insert i q.accepted)‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have h₂ : ‖f q.accepted‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ pricingScore f k q i t from le_max_right _ _)]
  apply max_le
  · have ha := le_abs_self (f (insert i q.accepted))
    have hb := neg_le_abs (f q.accepted)
    rw [Real.norm_eq_abs] at h₁ h₂
    linarith
  · positivity

theorem score_integrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] {q : Ω → PriceSnapshot n}
    (hq : MeasurableSnapshot q) (k : ℕ) (f : Objective n) (i : Fin n)
    (t : Ω → ℝ) (ht : Measurable t) (hM : ∀ ω, 0 ≤ (q ω).scale) :
    Integrable (fun ω => pricingScore f k (q ω) i (t ω)) ν := by
  apply Integrable.of_bound (hq.score k f i ht).aestronglyMeasurable (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun ω => pricingScore_norm_bound k f (q ω) (hM ω) i (t ω))

theorem post_score_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => pricingScore f k (postCoreBefore k f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact score_integrable (pricingLaw n) (measurable_postCoreBefore k f M S u).current k f i
    (fun _ => u) measurable_const (fun seed =>
      (coreRunList_invariants k hk f hn M hM hMW (postTimes k seed.1) seed.2 _).2.1)

end SubmodularSecretary
end

/-! ## NetGainRegularity -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem pricingStepAt_true_iff {n : ℕ} (k : ℕ) (raw coin : ℝ)
    (q : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (D : ℕ) (o : Observation n) :
    (pricingStepAt n k raw coin q history D o).2 = true ↔
      sampleCutoff k ≤ raw ∧ (raw-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k ∧
      eligible k o q ((raw-sampleCutoff k)/(1-sampleCutoff k)) ∧
      coin ≤ Real.exp (-exposure k o ⟨[],fun _ => 0,q,history,D⟩ ((raw-sampleCutoff k)/(1-sampleCutoff k))) := by
  unfold pricingStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem stepNetGain_nonnegative {n : ℕ} (k : ℕ) (f : Objective n) (q : PricingCore n)
    (hM : 0 ≤ q.1.scale) (i : Fin n) (raw coin : ℝ) : 0 ≤ stepNetGain k f q i raw coin := by
  unfold stepNetGain
  split_ifs with ha
  · have he := (pricingStepAt_true_iff k raw coin q.1 q.2.1 q.2.2 _).mp ha
    have hg := eligible_net_gain k (objectiveObservation f univ i) q.1
      ((raw-sampleCutoff k)/(1-sampleCutoff k)) hM
    rw [if_pos he.2.2.1] at hg
    exact (le_max_right _ _).trans hg
  · exact le_rfl

theorem stepNetGain_norm_bound {n : ℕ} (k : ℕ) (f : Objective n) (q : PricingCore n)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale) (i : Fin n) (raw coin : ℝ) :
    ‖stepNetGain k f q i raw coin‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (stepNetGain_nonnegative k f q hM i raw coin)]
  have h₁ : ‖f (insert i q.1.accepted)‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have h₂ : ‖f q.1.accepted‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have hp := snapshot_price_nonnegative q.1 hM k ((raw-sampleCutoff k)/(1-sampleCutoff k))
  have ha := le_abs_self (f (insert i q.1.accepted))
  have hb := neg_le_abs (f q.1.accepted)
  rw [Real.norm_eq_abs] at h₁ h₂
  have hB : 0 ≤ ∑ A : Finset (Fin n), ‖f A‖ := by positivity
  unfold stepNetGain arrivalNetGain
  simp only [objectiveObservation, Observation.value, inter_univ, hv]
  split_ifs <;> linarith

theorem measurable_stepNetGain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (f : Objective n) (q : Ω → PricingCore n) (hq : MeasurableCore q)
    (i : Fin n) (raw coin : Ω → ℝ) (hr : Measurable raw) (hc : Measurable coin) :
    Measurable (fun ω => stepNetGain k f (q ω) i (raw ω) (coin ω)) := by
  let t := fun ω => (raw ω-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  have ht : Measurable t := (hr.sub measurable_const).div_const _
  have he : MeasurableSet {ω | (pricingStepAt n k (raw ω) (coin ω)
      (q ω).1 (q ω).2.1 (q ω).2.2 o).2 = true} := by
    simp only [pricingStepAt_true_iff]
    exact (measurableSet_le measurable_const hr).inter
      ((measurableSet_le ht measurable_const).inter
        ((hq.current.eligible k o ht).inter (measurableSet_le hc (hq.exposure k o ht).neg.exp)))
  have hval : Measurable (fun ω => o.value (insert o.current (q ω).1.accepted)) :=
    (show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A)) from
      Measurable.of_discrete).comp hq.current.accepted
  have hprice : Measurable (fun ω => if (q ω).1.scale < o.value {o.current} then (0 : ℝ)
      else (q ω).1.price k (t ω)) :=
    Measurable.ite (measurableSet_lt hq.current.scale measurable_const) measurable_const (hq.current.price k ht)
  exact Measurable.ite he ((hval.sub hq.current.value).sub hprice) measurable_const

end SubmodularSecretary
end

/-! ## DeletedHistory -/
section
/-! The deleted completed history gives exactly the state and exposure used by
an element's actual arrival test. -/
namespace SubmodularSecretary
open Finset

noncomputable def coreExposure {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingCore n) (t : ℝ) : ℝ :=
  exposure k o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t

theorem sorted_filter_partition_lt {E : Type*} (r : E → ℝ) (l : List E)
    (hl : l.Pairwise (fun a b => r a ≤ r b)) (u : ℝ) :
    l.filter (fun e => r e < u) ++ l.filter (fun e => u ≤ r e) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hs := List.pairwise_cons.mp hl
    by_cases ha : r a < u
    · simpa [ha, not_le.mpr ha] using congrArg (List.cons a) (ih hs.2)
    · have ha' : u ≤ r a := le_of_not_gt ha
      have hleft : l.filter (fun e => r e < u) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simpa only [decide_eq_true_eq] using not_lt.mpr (ha'.trans (hs.1 e he))
      have hright : l.filter (fun e => u ≤ r e) = l := by
        apply List.filter_eq_self.mpr
        intro e he
        exact decide_eq_true (ha'.trans (hs.1 e he))
      simp [ha,ha',hleft,hright]

theorem coreBefore_exposure_completed {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (o : Observation n) (u : ℝ)
    (hu : sampleCutoff k ≤ u) (hpost : ∀ i ∈ S, sampleCutoff k ≤ times i) :
    coreExposure k o (coreBefore k f M times coins S u) ((u-sampleCutoff k)/(1-sampleCutoff k)) =
      coreExposure k o (coreActiveRun k f M times coins S) ((u-sampleCutoff k)/(1-sampleCutoff k)) := by
  let l := timedArrivals S times
  let pre := l.filter (fun i => times i < u)
  let post := l.filter (fun i => u ≤ times i)
  have hpart : pre ++ post = l := sorted_filter_partition_lt times l (timedArrivals_sorted S times) u
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  have hs : ∀ i ∈ post, sampleCutoff k ≤ times i := by
    intro i hi
    exact hpost i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))
  have hl : ∀ i ∈ post, (u-sampleCutoff k)/(1-sampleCutoff k) ≤
      (times i-sampleCutoff k)/(1-sampleCutoff k) := by
    intro i hi
    exact div_le_div_of_nonneg_right (sub_le_sub_right (of_decide_eq_true (List.mem_filter.mp hi).2) _) hp.le
  have h := coreRunList_exposure_append k f M times coins pre post o
    ((u-sampleCutoff k)/(1-sampleCutoff k)) (div_nonneg (sub_nonneg.mpr hu) hp.le) hs hl
  change coreExposure k o (coreRunList k f M times coins pre) _ =
    coreExposure k o (coreRunList k f M times coins (pre++post)) _ at h
  rw [hpart] at h
  exact h

theorem deleted_snapshot_at_arrival {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j) :
    coreSnapshot (coreActiveRun k f M times coins (S.erase i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) =
      (coreBefore k f M times coins S (times i)).1 := by
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  rw [coreBefore_delete k f M times coins S i (times i) hinj le_rfl]
  have hs : (timedArrivals (S.erase i) times).Pairwise (fun a b =>
      (times a-sampleCutoff k)/(1-sampleCutoff k) ≤ (times b-sampleCutoff k)/(1-sampleCutoff k)) :=
    (timedArrivals_sorted (S.erase i) times).imp (fun hab =>
      div_le_div_of_nonneg_right (sub_le_sub_right hab _) hp.le)
  have hh := coreRunList_snapshot_filtered k f M times coins (timedArrivals (S.erase i) times)
    ((times i-sampleCutoff k)/(1-sampleCutoff k)) (div_nonneg (sub_nonneg.mpr hi) hp.le)
    (fun j hj => hpost j (mem_erase.mp ((mem_timedArrivals _ _ _).mp hj)).2) hs
  have heq : (timedArrivals (S.erase i) times).filter (fun j =>
      (times j-sampleCutoff k)/(1-sampleCutoff k) ≤ (times i-sampleCutoff k)/(1-sampleCutoff k)) =
      (timedArrivals (S.erase i) times).filter (fun j => times j < times i) := by
    apply List.filter_congr
    intro j hj
    have hne : times j ≠ times i := fun he => (mem_erase.mp ((mem_timedArrivals _ _ _).mp hj)).1 (hinj he)
    apply Bool.decide_congr
    rw [div_le_div_iff_of_pos_right hp]
    constructor
    · intro h; exact lt_of_le_of_ne (by linarith) hne
    · intro h; linarith
  rw [heq] at hh
  exact hh

theorem deleted_exposure_at_arrival {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j) :
    coreExposure k (objectiveObservation f univ i) (coreBefore k f M times coins S (times i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) =
    coreExposure k (objectiveObservation f univ i) (coreActiveRun k f M times coins (S.erase i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) := by
  rw [coreBefore_delete k f M times coins S i (times i) hinj le_rfl]
  exact coreBefore_exposure_completed k hk f M times coins (S.erase i) _ (times i) hi
    (fun j hj => hpost j (mem_erase.mp hj).2)

end SubmodularSecretary
end

/-! ## CoreMembership -/
section
/-! Exact membership events of the deterministic uncapped run. -/
namespace SubmodularSecretary
open Finset

theorem coreStep_no_recall {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) :
    (coreStep k f times coins q i).1.accepted ⊆ insert i q.1.accepted := by
  have h := pricingStepAt_accepted k (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)
  change (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted ⊆ _
  rw [h]
  split <;> simp [objectiveObservation]

theorem coreFold_accepted_subset {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) :
    (l.foldl (coreStep k f times coins) q).1.accepted ⊆ q.1.accepted ∪ l.toFinset := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    have h := ih (coreStep k f times coins q i)
    intro e he
    have he' := h he
    rcases mem_union.mp he' with he' | he'
    · have hstep := coreStep_no_recall k f times coins q i he'
      simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto
    · simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto

theorem coreRunList_accepted_subset {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (coreRunList k f M times coins l).1.accepted ⊆ l.toFinset := by
  simpa only [coreRunList, coreInitial, empty_union] using coreFold_accepted_subset k f times coins (coreInitial f M) l

theorem coreFold_membership_of_absent {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) (i : Fin n) (hi : i ∉ l) :
    i ∈ (l.foldl (coreStep k f times coins) q).1.accepted ↔ i ∈ q.1.accepted := by
  constructor
  · intro h
    rcases mem_union.mp (coreFold_accepted_subset k f times coins q l h) with h | h
    · exact h
    · exact False.elim (hi (List.mem_toFinset.mp h))
  · exact fun h => coreFold_irrevocable k f times coins q l h

/-- For a list with no repeated labels, final membership of i is exactly the
decision made at its unique arrival. -/
theorem coreRunList_membership_iff {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (hpre : i ∉ pre) (hpost : i ∉ post) :
    let q := coreRunList k f M times coins pre
    i ∈ (coreRunList k f M times coins (pre ++ i::post)).1.accepted ↔
      (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2 = true := by
  dsimp only
  have hpre' : i ∉ (coreRunList k f M times coins pre).1.accepted := by
    intro h
    exact hpre (List.mem_toFinset.mp (coreRunList_accepted_subset k f M times coins pre h))
  rw [show coreRunList k f M times coins (pre ++ i::post) =
    post.foldl (coreStep k f times coins)
      (coreStep k f times coins (coreRunList k f M times coins pre) i) by
        simp only [coreRunList, List.foldl_append, List.foldl_cons]]
  rw [coreFold_membership_of_absent k f times coins _ post i hpost]
  have h := pricingStepAt_accepted k (times i) (coins i)
    (coreRunList k f M times coins pre).1 (coreRunList k f M times coins pre).2.1
    (coreRunList k f M times coins pre).2.2 (objectiveObservation f univ i)
  change i ∈ (pricingStepAt n k (times i) (coins i) _ _ _ _).1.1.accepted ↔ _
  rw [h]
  split <;> simp_all [objectiveObservation]

end SubmodularSecretary
end

/-! ## TimestampScore -/
section
/-! Lemma 4.1(c) for fixed-element timestamp prefixes. -/
namespace SubmodularSecretary
open Finset

theorem timedArrivals_erase {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ)
    (ht : Function.Injective times) (i : Fin n) :
    timedArrivals (S.erase i) times = (timedArrivals S times).filter (fun e => e ≠ i) := by
  rw [← S.filter_ne' i]
  exact timedArrivals_filter S times ht _

/-- For every fixed sample point with distinct timestamps, actual and deleted
scores differ only when the element has already been accepted. -/
theorem coreBefore_deletion_score {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (hMW : M ≤ optimum k f) (times coins : Fin n → ℝ) (S : Finset (Fin n))
    (ht : Function.Injective times) (i : Fin n) (hi : i ∈ S)
    (hsample : sampleCutoff k ≤ times i) (u t : ℝ) :
    let actual := coreBefore k f M times coins S u
    let deleted := coreBefore k f M times coins (S.erase i) u
    pricingScore f k actual.1 i t =
      if i ∈ actual.1.accepted then 0 else pricingScore f k deleted.1 i t := by
  classical
  dsimp only
  by_cases hu : u ≤ times i
  · have heq := coreBefore_delete k f M times coins S i u ht hu
    by_cases hmem : i ∈ (coreBefore k f M times coins S u).1.accepted
    · rw [if_pos hmem]
      exact pricingScore_zero_of_member f k _ i t hmem
        (coreRunList_invariants k hk f hn M hM hMW times coins _).2.1
    · rw [if_neg hmem, heq]
  · have himem : i ∈ (timedArrivals S times).filter (fun e => times e < u) := by
      simp [hi, lt_of_not_ge hu]
    obtain ⟨pre, post, heq⟩ := List.mem_iff_append.mp himem
    have hnodup := (timedArrivals_nodup S times).filter (fun e => times e < u)
    rw [heq] at hnodup
    have hparts := List.nodup_append.mp hnodup
    have hipre : i ∉ pre := fun h => hparts.2.2 i h i (by simp) rfl
    have hipost : i ∉ post := (List.nodup_cons.mp hparts.2.1).1
    have hpre : pre.filter (fun e => e ≠ i) = pre := by
      apply List.filter_eq_self.mpr
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hei => hipre (hei ▸ he)
    have hpost : post.filter (fun e => e ≠ i) = post := by
      apply List.filter_eq_self.mpr
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hei => hipost (hei ▸ he)
    have hdeleted : (timedArrivals (S.erase i) times).filter (fun e => times e < u) = pre ++ post := by
      rw [timedArrivals_erase S times ht i]
      have hcomm : ((timedArrivals S times).filter (fun e => e ≠ i)).filter (fun e => times e < u) =
          ((timedArrivals S times).filter (fun e => times e < u)).filter (fun e => e ≠ i) := by
        simp only [List.filter_filter, Bool.and_comm]
      rw [hcomm, heq]
      simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, hpre, hpost]
    simpa only [coreBefore, heq, hdeleted] using
      core_deletion_score k hk f hf hn M hM hMW times coins pre post i hsample t

end SubmodularSecretary
end

/-! ## ArrivalMembership -/
section
/-! Membership in an executed timestamp prefix is the single arrival test. -/
namespace SubmodularSecretary
open Finset

noncomputable def coreArrivalDecision {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) : Bool :=
  let q := coreBefore k f M times coins S (times i)
  (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2

theorem timedArrivals_split_at {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ)
    (hinj : Function.Injective times) (i : Fin n) (hi : i ∈ S) :
    ∃ pre post, timedArrivals S times = pre ++ i::post ∧
      (timedArrivals S times).filter (fun j => times j < times i) = pre ∧
      (∀ j ∈ pre, times j < times i) ∧ i ∉ pre ∧ i ∉ post := by
  obtain ⟨pre,post,heq⟩ := List.mem_iff_append.mp ((mem_timedArrivals S times i).mpr hi)
  have hn := timedArrivals_nodup S times
  have hs := timedArrivals_sorted S times
  rw [heq] at hn hs
  have hnparts := List.nodup_append.mp hn
  have hsparts := List.pairwise_append.mp hs
  have hipre : i ∉ pre := fun h => hnparts.2.2 i h i (by simp) rfl
  have hipost : i ∉ post := (List.nodup_cons.mp hnparts.2.1).1
  have hpre : ∀ j ∈ pre, times j < times i := by
    intro j hj
    exact lt_of_le_of_ne (hsparts.2.2 j hj i (by simp)) (fun he => hipre ((hinj he) ▸ hj))
  have hpost : ∀ j ∈ post, times i < times j := by
    intro j hj
    exact lt_of_le_of_ne ((List.pairwise_cons.mp hsparts.2.1).1 j hj)
      (fun he => hipost ((hinj he).symm ▸ hj))
  refine ⟨pre,post,heq,?_,hpre,hipre,hipost⟩
  have hpre' : pre.filter (fun j => times j < times i) = pre :=
    List.filter_eq_self.mpr (fun j hj => decide_eq_true (hpre j hj))
  have hpost' : post.filter (fun j => times j < times i) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    simpa only [decide_eq_true_eq] using not_lt.mpr (hpost j hj).le
  simp [heq,hpre',hpost']

theorem coreBefore_membership_iff {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (u : ℝ) :
    i ∈ (coreBefore k f M times coins S u).1.accepted ↔
      times i < u ∧ coreArrivalDecision k f M times coins S i = true := by
  by_cases hu : times i < u
  · obtain ⟨pre,post,heq,hprior,hpre,hipre,hipost⟩ := timedArrivals_split_at S times hinj i hi
    have hpreu : pre.filter (fun j => times j < u) = pre :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true ((hpre j hj).trans hu))
    have hbefore : coreBefore k f M times coins S (times i) = coreRunList k f M times coins pre := by
      simp only [coreBefore,hprior]
    have hquery : coreBefore k f M times coins S u =
        coreRunList k f M times coins (pre ++ i::post.filter (fun j => times j < u)) := by
      simp only [coreBefore,heq,List.filter_append,List.filter_cons,hu,decide_true,↓reduceIte,hpreu]
    simp only [hu,true_and,coreArrivalDecision,hbefore,hquery]
    exact coreRunList_membership_iff k f M times coins pre (post.filter (fun j => times j < u)) i hipre
      (fun h => hipost (List.mem_of_mem_filter h))
  · have hnot : i ∉ (coreBefore k f M times coins S u).1.accepted := by
      intro h
      have hm := coreRunList_accepted_subset k f M times coins
        ((timedArrivals S times).filter (fun j => times j < u)) h
      have ht := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      exact hu (of_decide_eq_true ht)
    simp [hu,hnot]

end SubmodularSecretary
end

/-! ## DeletedArrival -/
section
/-! Deterministic event equality needed for coordinate Fubini in Lemma 4.1. -/
namespace SubmodularSecretary
open Finset
open scoped Classical

theorem coreArrivalDecision_deleted {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j)
    (hstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k) :
    let d := coreActiveRun k f M times coins (S.erase i)
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    coreArrivalDecision k f M times coins S i =
      decide (eligible k (objectiveObservation f univ i) (coreSnapshot d t) t ∧
        coins i ≤ Real.exp (-coreExposure k (objectiveObservation f univ i) d t)) := by
  dsimp only
  have h := pricingStepAt_decision k (times i) (coins i)
    (coreBefore k f M times coins S (times i)).1
    (coreBefore k f M times coins S (times i)).2.1
    (coreBefore k f M times coins S (times i)).2.2 (objectiveObservation f univ i) hi hstop
  change coreArrivalDecision k f M times coins S i = decide
    (eligible k (objectiveObservation f univ i) (coreBefore k f M times coins S (times i)).1
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) ∧
    coins i ≤ Real.exp (-coreExposure k (objectiveObservation f univ i)
      (coreBefore k f M times coins S (times i)) ((times i-sampleCutoff k)/(1-sampleCutoff k)))) at h
  rw [deleted_exposure_at_arrival k hk f M times coins S i hinj hi hpost,
    ← deleted_snapshot_at_arrival k hk f M times coins S i hinj hi hpost] at h
  exact h

/-- Before any query time within the horizon, membership is exactly the
uniform-timestamp/private-coin survival event built from the deleted history. -/
theorem coreBefore_membership_deleted {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j)
    (u : ℝ) (hstop : (u-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k) :
    let d := coreActiveRun k f M times coins (S.erase i)
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    i ∈ (coreBefore k f M times coins S u).1.accepted ↔ times i < u ∧
      eligible k (objectiveObservation f univ i) (coreSnapshot d t) t ∧
      coins i ≤ Real.exp (-coreExposure k (objectiveObservation f univ i) d t) := by
  dsimp only
  rw [coreBefore_membership_iff k f M times coins S i hi hinj u]
  by_cases hu : times i < u
  · have ht : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ pricingStop k := by
      apply le_trans _ hstop
      exact div_le_div_of_nonneg_right (sub_le_sub_right hu.le _)
        (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)
    rw [coreArrivalDecision_deleted k hk f M times coins S i hinj (hpost i hi) hpost ht]
    simp only [decide_eq_true_eq]
  · simp [hu]

end SubmodularSecretary
end

/-! ## UniformSurvival -/
section
/-! The two-dimensional uniform integral behind Lemma 4.1(b), proved directly
by Fubini and the absolutely-continuous survival identity. -/
namespace SubmodularSecretary
open MeasureTheory Set

theorem unit_integral_truncate (g : ℝ → ℝ) (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ t, if t ≤ T then g t else 0 ∂unitLaw) = ∫ t in 0..T, g t := by
  classical
  change (∫ t, (Iic T).indicator g t ∂unitLaw) = _
  rw [integral_indicator measurableSet_Iic]
  have heq : Iic T ∩ Icc 0 1 = Icc 0 T := by
    ext t
    change (t ≤ T ∧ 0 ≤ t ∧ t ≤ 1) ↔ 0 ≤ t ∧ t ≤ T
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hT1⟩⟩
  rw [unitLaw, Measure.restrict_restrict measurableSet_Iic, heq,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hT0]

noncomputable def booleanExposure (I : ℝ → Bool) (t : ℝ) : ℝ :=
  ∫ u in 0..t, if I u then (1 : ℝ) else 0

theorem booleanIndicator_measurable (I : ℝ → Bool) (hI : Measurable I) :
    Measurable (fun t => if I t then (1 : ℝ) else 0) :=
  Measurable.ite (hI (measurableSet_singleton true)) measurable_const measurable_const

theorem booleanIndicator_integrable (I : ℝ → Bool) (hI : Measurable I) (T : ℝ) :
    IntervalIntegrable (fun t => if I t then (1 : ℝ) else 0) volume 0 T := by
  apply IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
    (booleanIndicator_measurable I hI).aestronglyMeasurable
  filter_upwards with t
  split_ifs <;> norm_num

theorem booleanExposure_bounds (I : ℝ → Bool) (hI : Measurable I) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ booleanExposure I t ∧ booleanExposure I t ≤ t := by
  apply Attenuation.exposure_bounds _ t ht (booleanIndicator_integrable I hI t)
  all_goals intro u hu; split_ifs <;> norm_num

theorem booleanExposure_measurable (I : ℝ → Bool) (hI : Measurable I) :
    Measurable (booleanExposure I) :=
  measurable_variable_intervalIntegral _ ((booleanIndicator_measurable I hI).comp measurable_snd)
    id measurable_id

theorem uniform_test_integrable (I : ℝ → Bool) (hI : Measurable I) (T : ℝ) :
    Integrable (fun x : ℝ × ℝ => if x.1 ≤ T ∧ I x.1 = true ∧
      x.2 ≤ Real.exp (-booleanExposure I x.1) then (1 : ℝ) else 0) (unitLaw.prod unitLaw) := by
  classical
  have hexposure := booleanExposure_measurable I hI
  have hmem : MeasurableSet {x : ℝ × ℝ | x.1 ≤ T ∧ I x.1 = true ∧
      x.2 ≤ Real.exp (-booleanExposure I x.1)} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (((hI.comp measurable_fst) (measurableSet_singleton true)).inter
        (measurableSet_le measurable_snd (hexposure.neg.exp.comp measurable_fst)))
  apply Integrable.of_bound (Measurable.ite hmem measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with x
  split_ifs <;> norm_num

/-- The private arrival/coin pair has the exact survival probability, not just
an upper bound. The eligibility history is fixed while these coordinates vary. -/
theorem uniform_survival_identity (I : ℝ → Bool) (hI : Measurable I)
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ x : ℝ × ℝ, if x.1 ≤ T ∧ I x.1 = true ∧ x.2 ≤ Real.exp (-booleanExposure I x.1)
      then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) = 1-Real.exp (-booleanExposure I T) := by
  classical
  have hint := uniform_test_integrable I hI T
  rw [integral_prod _ hint]
  calc
    _ = ∫ t, if t ≤ T then (if I t then (1 : ℝ) else 0)*Real.exp (-booleanExposure I t) else 0 ∂unitLaw := by
      apply integral_congr_ae
      have hae : ∀ᵐ t ∂unitLaw, t ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [hae] with t ht
      by_cases htime : t ≤ T
      · by_cases he : I t = true
        · simp only [htime, he, true_and, ↓reduceIte, one_mul]
          exact uniform_coin_test _ (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (booleanExposure_bounds I hI t ht.1).1))
        · simp [htime, he]
      · simp [htime]
    _ = _ := by
      rw [unit_integral_truncate _ T hT0 hT1]
      exact Attenuation.survival_identity _ T hT0 (booleanIndicator_integrable I hI T)
        (by intro t ht; split_ifs <;> norm_num)

/-- The complementary survival factor multiplies any fixed deleted-run score. -/
theorem uniform_score_survival (I : ℝ → Bool) (hI : Measurable I)
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (z : ℝ) :
    (∫ x : ℝ × ℝ, if x.1 ≤ T ∧ I x.1 = true ∧ x.2 ≤ Real.exp (-booleanExposure I x.1)
      then 0 else z ∂unitLaw.prod unitLaw) = Real.exp (-booleanExposure I T)*z := by
  classical
  have heq : (fun x : ℝ × ℝ => if x.1 ≤ T ∧ I x.1 = true ∧
      x.2 ≤ Real.exp (-booleanExposure I x.1) then 0 else z) =
      (fun x => z - (if x.1 ≤ T ∧ I x.1 = true ∧
        x.2 ≤ Real.exp (-booleanExposure I x.1) then (1 : ℝ) else 0)*z) := by
    funext x; split_ifs <;> ring
  rw [heq, integral_sub (integrable_const z) ((uniform_test_integrable I hI T).mul_const z),
    integral_mul_const, uniform_survival_identity I hI T hT0 hT1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem uniform_inclusion_bound (I : ℝ → Bool) (hI : Measurable I)
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (∫ x : ℝ × ℝ, if x.1 ≤ T ∧ I x.1 = true ∧ x.2 ≤ Real.exp (-booleanExposure I x.1)
      then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) ≤ 1-Real.exp (-T) := by
  rw [uniform_survival_identity I hI T hT0 hT1]
  have h := (booleanExposure_bounds I hI T hT0).2
  have he := Real.exp_le_exp.mpr (neg_le_neg h)
  linarith

end SubmodularSecretary
end

/-! ## PostEligibility -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def historyEligibility {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingCore n) (u : ℝ) : Bool :=
  decide (eligible k o (coreSnapshot q u) u)

theorem historyEligibility_true {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingCore n) (u : ℝ) :
    historyEligibility k o q u = true ↔ eligible k o (coreSnapshot q u) u := by
  unfold historyEligibility
  exact decide_eq_true_iff

theorem historyEligibility_measurable {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingCore n) :
    Measurable (historyEligibility k o q) := by
  apply measurable_to_bool
  have h := (historical_eligibility_measurable k o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩)
    (measurableSet_singleton (1 : ℝ))
  convert h using 1
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, historyEligibility, Bool.decide_eq_true,
    eligibilityIndicator, coreSnapshot]
  split_ifs <;> simp_all

theorem historyEligibility_exposure {n : ℕ} (k : ℕ) (o : Observation n) (q : PricingCore n) (t : ℝ) :
    booleanExposure (historyEligibility k o q) t = coreExposure k o q t := by
  unfold booleanExposure coreExposure exposure
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  simp only [historyEligibility_true, coreSnapshot]

theorem postCoreBefore_membership_survival {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu : u ≤ pricingStop k) :
    let I := historyEligibility k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed)
    i ∈ (postCoreBefore k f M S u seed).1.accepted ↔ seed.1 i < u ∧ I (seed.1 i) = true ∧
      seed.2 i ≤ Real.exp (-booleanExposure I (seed.1 i)) := by
  dsimp only
  have h := coreBefore_membership_deleted k hk f M (postTimes k seed.1) seed.2 S i hi
    (postTimes_injective k hk seed.1 hinj)
    (fun j hj => postRawTime_ge_sample k hk (seed.1 j) (hpos j)) (postRawTime k u)
    (by simpa only [postRawTime_rescale k hk] using hu)
  simpa [postCoreBefore, postCoreRun, postTimes, postRawTime_rescale k hk,
    (postRawTime_strictMono k hk).lt_iff_lt, historyEligibility_true,
    historyEligibility_exposure] using h

end SubmodularSecretary
end

/-! ## PostHistory -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Away from an arrival timestamp, the completed history and strict prefix
have exactly the same snapshot. -/
theorem post_snapshot_before {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu : 0 ≤ u) (hne : ∀ j ∈ S, seed.1 j ≠ u) :
    coreSnapshot (postCoreRun k f M S seed) u = (postCoreBefore k f M S u seed).1 := by
  have hs := timedArrivals_sorted S (postTimes k seed.1)
  have hsorted : (timedArrivals S (postTimes k seed.1)).Pairwise (fun a b =>
      (postTimes k seed.1 a-sampleCutoff k)/(1-sampleCutoff k) ≤
      (postTimes k seed.1 b-sampleCutoff k)/(1-sampleCutoff k)) :=
    hs.imp (fun h => div_le_div_of_nonneg_right (sub_le_sub_right h _)
      (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le))
  have h := coreRunList_snapshot_filtered k f M (postTimes k seed.1) seed.2
    (timedArrivals S (postTimes k seed.1)) u hu
    (fun j _ => postRawTime_ge_sample k hk (seed.1 j) (hpos j)) hsorted
  have heq : (timedArrivals S (postTimes k seed.1)).filter (fun j =>
      (postTimes k seed.1 j-sampleCutoff k)/(1-sampleCutoff k) ≤ u) =
      (timedArrivals S (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k u) := by
    apply List.filter_congr
    intro j hj
    apply Bool.decide_congr
    dsimp only [postTimes]
    rw [postRawTime_rescale k hk, (postRawTime_strictMono k hk).lt_iff_lt]
    exact ⟨fun hjle => lt_of_le_of_ne hjle (hne j ((mem_timedArrivals _ _ _).mp hj)), le_of_lt⟩
  rw [heq] at h
  exact h

/-- The prefix exposure is the exposure of the completed execution. -/
theorem post_exposure_before {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (o : Observation n) (u : ℝ) (hu : 0 ≤ u) :
    coreExposure k o (postCoreBefore k f M S u seed) u = coreExposure k o (postCoreRun k f M S seed) u := by
  have h := coreBefore_exposure_completed k hk f M (postTimes k seed.1) seed.2 S o (postRawTime k u)
    (postRawTime_ge_sample k hk u hu) (fun j _ => postRawTime_ge_sample k hk _ (hpos j))
  simpa only [postCoreBefore, postCoreRun, postRawTime_rescale k hk] using h

theorem pricing_timestamps_avoid (n : ℕ) (u : ℝ) :
    ∀ᵐ seed ∂pricingLaw n, ∀ j, seed.1 j ≠ u := by
  have hp := measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)
  have ht : ∀ᵐ times ∂uniformClocks n, ∀ j, times j ≠ u :=
    Filter.eventually_all.mpr (fun j =>
      (measurePreserving_eval (fun _ : Fin n => unitLaw) j).quasiMeasurePreserving.ae (unitLaw.ae_ne u))
  exact hp.quasiMeasurePreserving.ae ht

end SubmodularSecretary
end

/-! ## CoordinateResampling -/
section
/-! Refreshing one fixed element's timestamp and coin preserves the official
product law. This permits Fubini using a full seed as the frozen background. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def refreshPricingSeed {n : ℕ} (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) : PricingSeed n :=
  (Function.update seed.1 i pair.1, Function.update seed.2 i pair.2)

theorem splitPricingSeed_refresh {n : ℕ} (i : Fin (n+1)) (seed : PricingSeed (n+1)) (pair : ℝ × ℝ) :
    splitPricingSeed i (refreshPricingSeed i seed pair) = ((splitPricingSeed i seed).1,pair) := by
  ext j <;> simp [splitPricingSeed, refreshPricingSeed,
    MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
    MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, MeasurableEquiv.prodComm, Fin.removeNth, Fin.succAbove_ne]

theorem splitPricingSeed_replace {n : ℕ} (i : Fin (n+1)) (seed : PricingSeed (n+1)) (pair : ℝ × ℝ) :
    (splitPricingSeed i).symm ((splitPricingSeed i seed).1,pair) = refreshPricingSeed i seed pair := by
  apply (splitPricingSeed i).injective
  simp only [MeasurableEquiv.apply_symm_apply, splitPricingSeed_refresh]

theorem replace_second_preserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (η : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    MeasurePreserving (fun x : (A × B) × B => (x.1.1,x.2)) ((ν.prod η).prod η) (ν.prod η) := by
  have hp := (MeasurePreserving.id ν).prod (measurePreserving_snd (μ := η) (ν := η))
  exact hp.comp (measurePreserving_prodAssoc ν η η)

theorem refreshPricingSeed_preserving {n : ℕ} (i : Fin (n+1)) :
    MeasurePreserving (fun x : PricingSeed (n+1) × (ℝ × ℝ) => refreshPricingSeed i x.1 x.2)
      ((pricingLaw (n+1)).prod (unitLaw.prod unitLaw)) (pricingLaw (n+1)) := by
  haveI := pricingLaw_probability (n+1)
  have hp1 := (splitPricingSeed_preserving i).prod (MeasurePreserving.id (unitLaw.prod unitLaw))
  have hp2 := replace_second_preserving (coordinateLaw n) (unitLaw.prod unitLaw)
  have hp3 := (splitPricingSeed_preserving i).symm
  have h := hp3.comp (hp2.comp hp1)
  convert h using 1
  funext x
  exact (splitPricingSeed_replace i x.1 x.2).symm

/-- Averaging a freshly resampled coordinate gives the original expectation. -/
theorem pricing_integral_refresh {n : ℕ} (i : Fin (n+1)) (F : PricingSeed (n+1) → ℝ)
    (hF : Integrable F (pricingLaw (n+1))) :
    (∫ seed, ∫ pair, F (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw ∂pricingLaw (n+1)) =
      ∫ seed, F seed ∂pricingLaw (n+1) := by
  haveI := pricingLaw_probability (n+1)
  have hp := refreshPricingSeed_preserving i
  have hi := hp.integrable_comp_of_integrable hF
  have hfub := integral_prod _ hi
  dsimp only [Function.comp_def] at hfub
  rw [← hfub]
  have hm : AEStronglyMeasurable F
      (((pricingLaw (n+1)).prod (unitLaw.prod unitLaw)).map (fun x => refreshPricingSeed i x.1 x.2)) := by
    rw [hp.map_eq]
    exact hF.aestronglyMeasurable
  have h := integral_map hp.aemeasurable hm
  rw [hp.map_eq] at h
  exact h.symm

end SubmodularSecretary
end

/-! ## RefreshRegularity -/
section
namespace SubmodularSecretary
open MeasureTheory

/-- Resampling one timestamp preserves distinctness almost surely, even with
all other timestamps fixed. -/
theorem refresh_timestamps_good {n : ℕ} (i : Fin n) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j) (u : ℝ) :
    ∀ᵐ pair ∂unitLaw.prod unitLaw,
      Function.Injective (refreshPricingSeed i seed pair).1 ∧
      (∀ j, 0 ≤ (refreshPricingSeed i seed pair).1 j) ∧ pair.1 ≠ u := by
  have hp := measurePreserving_fst (μ := unitLaw) (ν := unitLaw)
  have hne : ∀ᵐ pair ∂unitLaw.prod unitLaw, ∀ j, pair.1 ≠ seed.1 j :=
    Filter.eventually_all.mpr (fun j => hp.quasiMeasurePreserving.ae (unitLaw.ae_ne (seed.1 j)))
  have hu := hp.quasiMeasurePreserving.ae (unitLaw.ae_ne u)
  have hmem : ∀ᵐ pair ∂unitLaw.prod unitLaw, pair.1 ∈ Set.Icc (0 : ℝ) 1 :=
    hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hne, hu, hmem] with pair hn hu hm
  refine ⟨?_, ?_, hu⟩
  · intro a b hab
    change Function.update seed.1 i pair.1 a = Function.update seed.1 i pair.1 b at hab
    by_cases ha : a = i
    · by_cases hb : b = i
      · exact ha.trans hb.symm
      · simp only [ha, Function.update_self, Function.update_of_ne hb] at hab
        exact False.elim (hn b hab)
    · by_cases hb : b = i
      · simp only [hb, Function.update_self, Function.update_of_ne ha] at hab
        exact False.elim (hn a hab.symm)
      · simp only [Function.update_of_ne ha, Function.update_of_ne hb] at hab
        exact hinj hab
  · intro j
    change 0 ≤ Function.update seed.1 i pair.1 j
    by_cases hj : j = i
    · simpa [hj] using hm.1
    · simpa [Function.update_of_ne hj] using hpos j

theorem pricing_timestamps_good (n : ℕ) :
    ∀ᵐ seed ∂pricingLaw n, Function.Injective seed.1 ∧ ∀ j, 0 ≤ seed.1 j := by
  have hp := measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)
  have h := hp.quasiMeasurePreserving.ae
    ((uniform_timestamps_distinct n).and (uniform_timestamps_interior n))
  filter_upwards [h] with seed hs
  exact ⟨hs.1, fun j => (hs.2 j).1⟩

end SubmodularSecretary
end

/-! ## PostInclusion -/
section
/-! The actual post-sample execution has the inclusion bound of Lemma 4.1(b).
All averaging is under the independent timestamp/coin product law. -/
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

/-- Exact coordinate-averaged inclusion probability, with the deleted history
held fixed. No conditional-distribution hypothesis is assumed. -/
theorem post_inclusion_refresh {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (∫ pair, if i ∈ (postCoreBefore k f M S u (refreshPricingSeed i seed pair)).1.accepted
      then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) =
    1-Real.exp (-coreExposure k (objectiveObservation f univ i)
      (postCoreRun k f M (S.erase i) seed) u) := by
  let I := historyEligibility k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed)
  have hI : Measurable I := historyEligibility_measurable _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have h := postCoreBefore_membership_survival k hk f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : postCoreRun k f M (S.erase i) (refreshPricingSeed i seed pair) =
          postCoreRun k f M (S.erase i) seed :=
        (postCoreRun_deleted_update k f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simp only [refreshPricingSeed, h, I]
    _ = _ := by rw [uniform_survival_identity I hI u hu0 hu1, historyEligibility_exposure]

theorem post_membership_integrable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0)
      (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_postCoreBefore k f M S u).current.accepted
    (fun A => if i ∈ A then (1 : ℝ) else 0)

/-- Every element has inclusion probability at most 1-exp(-u), in the actual
uncapped post-sample run. -/
theorem post_inclusion_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (∫ seed, if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    let F := fun seed => if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0
    have hF : Integrable F (pricingLaw (n+1)) := post_membership_integrable k f M S i u
    rw [← pricing_integral_refresh i F hF]
    have hiF := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hF
    calc
      _ ≤ ∫ _seed : PricingSeed (n+1), (1-Real.exp (-u)) ∂pricingLaw (n+1) := by
        apply integral_mono_ae hiF.integral_prod_left (integrable_const _)
        filter_upwards [pricing_timestamps_good (n+1)] with seed hs
        change (∫ pair, F (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw) ≤ _
        rw [show F = (fun seed => if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0) from rfl,
          post_inclusion_refresh k hk f M S i hi seed hs.1 hs.2 u hu0 hu1 huT]
        have he := (booleanExposure_bounds _ (historyEligibility_measurable k
          (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed)) u hu0).2
        rw [historyEligibility_exposure] at he
        have hx := Real.exp_le_exp.mpr (neg_le_neg he)
        linarith
      _ = _ := by simp

end SubmodularSecretary
end

/-! ## PostScore -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem postCoreBefore_deleted_update {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (u t c : ℝ) :
    postCoreBefore k f M (S.erase i) u seed =
      postCoreBefore k f M (S.erase i) u (refreshPricingSeed i seed (t,c)) := by
  unfold postCoreBefore refreshPricingSeed
  dsimp only
  rw [postTimes_update]
  exact deleted_prefix_independent k f M (postTimes k seed.1) seed.2 S i (postRawTime k u) (postRawTime k t) c

/-- The score identity of Lemma 4.1(c), integrated over exactly the item's two
private coordinates. -/
theorem post_score_refresh {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (∫ pair, pricingScore f k (postCoreBefore k f M S u (refreshPricingSeed i seed pair)).1 i u
      ∂unitLaw.prod unitLaw) =
    Real.exp (-coreExposure k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed) u) *
      pricingScore f k (postCoreBefore k f M (S.erase i) u seed).1 i u := by
  let I := historyEligibility k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed)
  let z := pricingScore f k (postCoreBefore k f M (S.erase i) u seed).1 i u
  have hI : Measurable I := historyEligibility_measurable _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then 0 else z ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have hscore := coreBefore_deletion_score k (by omega) f hf hn M hM hMW
        (postTimes k (refreshPricingSeed i seed pair).1) (refreshPricingSeed i seed pair).2 S
        (postTimes_injective k hk _ hp.1) i hi
        (postRawTime_ge_sample k hk _ (hp.2.1 i)) (postRawTime k u) u
      change pricingScore f k (postCoreBefore k f M S u (refreshPricingSeed i seed pair)).1 i u =
        if i ∈ (postCoreBefore k f M S u (refreshPricingSeed i seed pair)).1.accepted then 0
        else pricingScore f k (postCoreBefore k f M (S.erase i) u (refreshPricingSeed i seed pair)).1 i u at hscore
      rw [← postCoreBefore_deleted_update k f M S seed i u pair.1 pair.2] at hscore
      have h := postCoreBefore_membership_survival k hk f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : postCoreRun k f M (S.erase i) (refreshPricingSeed i seed pair) =
          postCoreRun k f M (S.erase i) seed :=
        (postCoreRun_deleted_update k f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simpa only [refreshPricingSeed, h, I, z] using hscore
    _ = _ := by rw [uniform_score_survival I hI u hu0 hu1 z, historyEligibility_exposure]

end SubmodularSecretary
end

/-! ## PostScoreExpectation -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Unconditional score identity obtained by integrating the exact
coordinate-resampling identity. -/
theorem post_score_expectation {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) =
    ∫ seed, Real.exp (-coreExposure k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) seed) u) *
      pricingScore f k (postCoreBefore k f M (S.erase i) u seed).1 i u ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [← pricing_integral_refresh i _ (post_score_integrable k (by omega) f hn M hM hMW S i u)]
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    exact post_score_refresh k hk f hf hn M hM hMW S i hi seed hs.1 hs.2 u hu0 hu1 huT

end SubmodularSecretary
end

/-! ## PostNetGain -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem MeasurableCore.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    {q : Ω → PricingCore n} (hq : MeasurableCore q) {g : Ξ → Ω} (hg : Measurable g) :
    MeasurableCore (q ∘ g) := ⟨hq.current.comp hg, hq.history.comp hg, hq.resets.comp hg⟩

theorem measurable_postCoreBefore_joint {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) :
    MeasurableCore (fun x : PricingSeed n × ℝ => postCoreBefore k f M S x.2 x.1) := by
  exact measurable_coreBefore k f M (fun x : PricingSeed n × ℝ => postTimes k x.1.1) (fun x : PricingSeed n × ℝ => x.1.2)
    (postTimes_measurable k (fun x : PricingSeed n × ℝ => x.1.1) (fun i => (measurable_pi_apply i).comp measurable_fst.fst))
    (fun i => (measurable_pi_apply i).comp measurable_fst.snd) S
    (fun x : PricingSeed n × ℝ => postRawTime k x.2) (measurable_const.add (measurable_snd.const_mul _))

noncomputable def postItemNetGain {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) : ℝ :=
  if 0 ≤ seed.1 i ∧ seed.1 i ≤ pricingStop k then
    priceWeight k (seed.1 i)*stepNetGain k f (postCoreBefore k f M S (seed.1 i) seed) i
      (postRawTime k (seed.1 i)) (seed.2 i)
  else 0

theorem postItemNetGain_measurable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (postItemNetGain k f M S i) := by
  have ht : Measurable (fun seed : PricingSeed n => seed.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hc : Measurable (fun seed : PricingSeed n => seed.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hq := (measurable_postCoreBefore_joint k f M S).comp (measurable_id.prodMk ht)
  have hg := measurable_stepNetGain k f _ hq i (fun seed => postRawTime k (seed.1 i))
    (fun seed => seed.2 i) (measurable_const.add (ht.const_mul _)) hc
  have hw : Measurable (fun seed : PricingSeed n => priceWeight k (seed.1 i)) :=
    (ht.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const))
    (hw.mul hg) measurable_const

theorem postItemNetGain_bounds {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    0 ≤ postItemNetGain k f M S i seed ∧
      ‖postItemNetGain k f M S i seed‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := coreRunList_invariants k hk f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals S (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k (seed.1 i)))
  have hg := stepNetGain_nonnegative k f (postCoreBefore k f M S (seed.1 i) seed) hq.2.1 i
    (postRawTime k (seed.1 i)) (seed.2 i)
  have hb := stepNetGain_norm_bound k f (postCoreBefore k f M S (seed.1 i) seed) hq.1 hq.2.1 i
    (postRawTime k (seed.1 i)) (seed.2 i)
  unfold postItemNetGain
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight k (seed.1 i) := (Real.exp_pos _).le
    have hw1 : priceWeight k (seed.1 i) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    refine ⟨mul_nonneg hw0 hg, ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem postItemNetGain_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) : Integrable (postItemNetGain k f M S i) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (postItemNetGain_measurable k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun seed => (postItemNetGain_bounds k hk f hn M hM hMW S i seed).2)

end SubmodularSecretary
end

/-! ## PostNetLedger -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem list_strict_sorted_of_injective {E : Type*} (time : E → ℝ) (hinj : Function.Injective time)
    (l : List E) (hs : l.Pairwise (fun i j => time i ≤ time j)) (hn : l.Nodup) :
    l.Pairwise (fun i j => time i < time j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hs' := List.pairwise_cons.mp hs
    have hn' := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hs'.2 hn'.2⟩
    intro j hj
    exact lt_of_le_of_ne (hs'.1 j hj) (fun h => hn'.1 ((hinj h) ▸ hj))

theorem nodup_map_sum {E : Type*} [DecidableEq E] (l : List E) (hn : l.Nodup) (g : E → ℝ) :
    (l.map g).sum = ∑ i ∈ l.toFinset, g i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa using hn'.1), ih hn'.2]

/-- The finite ledger difference is exactly the sum of the implemented
weighted per-item net gains. -/
theorem post_net_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ i, 0 ≤ seed.1 i) :
    (valueTrace k f (postTimes k seed.1) seed.2 (coreInitial f M) 0
      (timedArrivals S (postTimes k seed.1))).1-
    (priceTrace k f (postTimes k seed.1) seed.2 (coreInitial f M) 0
      (timedArrivals S (postTimes k seed.1))).1 = ∑ i ∈ S, postItemNetGain k f M S i seed := by
  let l := timedArrivals S (postTimes k seed.1)
  have hs := list_strict_sorted_of_injective (postTimes k seed.1) (postTimes_injective k hk seed.1 hinj)
    l (timedArrivals_sorted S _) (timedArrivals_nodup S _)
  rw [ledgers_eq_foldPayments, foldPayments_eq_prefix_sum _ _ (postTimes k seed.1) _ _ hs,
    nodup_map_sum _ (timedArrivals_nodup S _)]
  have hl : l.toFinset = S := by ext i; simp [l]
  change (∑ i ∈ l.toFinset, _) = _
  rw [hl]
  apply sum_congr rfl
  intro i hi
  have hq := coreRunList_invariants k (by omega) f hn M hM hMW (postTimes k seed.1) seed.2
    (l.filter (fun j => postTimes k seed.1 j < postTimes k seed.1 i))
  have hp := coreStep_net_payment k f (postTimes k seed.1) seed.2
    (coreBefore k f M (postTimes k seed.1) seed.2 S (postTimes k seed.1 i)) i hq.1
    (postRawTime_ge_sample k hk _ (hpos i))
    (by simpa only [postTimes, postRawTime_rescale k hk] using hpos i)
  change priceWeight k (countTime k (postTimes k seed.1 i))*
      (f (coreStep k f (postTimes k seed.1) seed.2
        (postCoreBefore k f M S (seed.1 i) seed) i).1.accepted-
       f (postCoreBefore k f M S (seed.1 i) seed).1.accepted)-
    normalPricePayment k f (postTimes k seed.1) seed.2 (postCoreBefore k f M S (seed.1 i) seed) i = _
  erw [hp]
  simp only [postTimes, postRawTime_rescale k hk]
  change priceWeight k (seed.1 i)*stepNetGain k f (postCoreBefore k f M S (seed.1 i) seed) i
      (postRawTime k (seed.1 i)) (seed.2 i) = _
  unfold postItemNetGain
  by_cases ht : seed.1 i ≤ pricingStop k
  · simp [hpos i, ht]
  · have hs' := postRawTime_ge_sample k hk _ (hpos i)
    simp [hpos i, ht, stepNetGain, pricingStepAt, not_lt.mpr hs', postRawTime_rescale k hk, lt_of_not_ge ht]

end SubmodularSecretary
end

/-! ## PostPathIntegral -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- The completed historical integrand agrees almost everywhere in time with
the actual strict-prefix integrand. -/
theorem post_history_integrand_ae {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : PriceSnapshot n → ℝ → ℝ) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (pricingStop k) →
      H (coreSnapshot (postCoreRun k f M S seed) u) u = H (postCoreBefore k f M S u seed).1 u := by
  have ha : ∀ᵐ u : ℝ ∂volume, ∀ j, u ≠ seed.1 j :=
    Filter.eventually_all.mpr (fun j => volume.ae_ne (seed.1 j))
  filter_upwards [ha] with u hu hut
  rw [Set.uIoc_of_le hT] at hut
  rw [post_snapshot_before k hk f M S seed hpos u hut.1.le (fun j _ => (hu j).symm)]

theorem post_history_integral {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : PriceSnapshot n → ℝ → ℝ) :
    (∫ u in 0..pricingStop k, H (coreSnapshot (postCoreRun k f M S seed) u) u) =
      ∫ u in 0..pricingStop k, H (postCoreBefore k f M S u seed).1 u :=
  intervalIntegral.integral_congr_ae (post_history_integrand_ae k hk hT f M S seed hpos H)

theorem post_path_integrable {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : PriceSnapshot n → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) :
    IntervalIntegrable (fun u => H (postCoreBefore k f M S u seed).1 u) volume 0 (pricingStop k) := by
  have h := (postSample_path_integral k hk hT f M (postTimes k seed.1) seed.2
    (timedArrivals S (postTimes k seed.1))
    (fun j _ => postRawTime_ge_sample k hk _ (hpos j)) (timedArrivals_sorted S _) H hH).1
  exact h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (post_history_integrand_ae k hk hT f M S seed hpos H))

end SubmodularSecretary
end

/-! ## PostValueLedger -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- The nonmonotone pathwise residual bound, with no historical-price premise. -/
theorem score_sum_residual {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (O : Finset (Fin n)) (hO : O.card ≤ k) (u : ℝ) :
    f (O ∪ q.accepted) ≤ f q.accepted+k*q.price k u+∑ i ∈ O, pricingScore f k q i u := by
  have hp := snapshot_price_nonnegative q hM k u
  have h := union_gain_le_positive_marginals hf q.accepted O
  have hsum : (∑ i ∈ O, max (f (insert i q.accepted)-f q.accepted) 0) ≤
      ∑ i ∈ O, (pricingScore f k q i u+q.price k u) := by
    apply sum_le_sum
    intro i hi
    have hz : 0 ≤ pricingScore f k q i u := le_max_right _ _
    have hw : f (insert i q.accepted)-f q.accepted-q.price k u ≤ pricingScore f k q i u := le_max_left _ _
    apply max_le <;> linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcard : (O.card : ℝ)*q.price k u ≤ k*q.price k u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hO) hp
  rw [union_comm] at h
  linarith

/-- Combining the ledgers before expectation eliminates the need for a
separate random-price integrability argument. -/
theorem post_value_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f) (S O : Finset (Fin n)) (hO : O.card ≤ k)
    (seed : PricingSeed n) (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u in 0..pricingStop k, priceWeight k u*f (O ∪ (postCoreBefore k f M S u seed).1.accepted)) +
      (∑ i ∈ S, postItemNetGain k f M S i seed) -
      (∫ u in 0..pricingStop k, priceWeight k u*(∑ i ∈ O, pricingScore f k (postCoreBefore k f M S u seed).1 i u)) -
      ((postCoreRun k f M S seed).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤
      f (postCoreRun k f M S seed).1.accepted := by
  have hfi := post_path_integrable k hk hT f M S seed hpos
    (fun q u => priceWeight k u*f q.accepted) (fun q => by unfold priceWeight; fun_prop)
  have hpi := post_path_integrable k hk hT f M S seed hpos
    (fun q u => priceWeight k u*q.price k u) (fun q => by
      have hc := price_continuous k q
      unfold priceWeight
      fun_prop)
  have hsi := post_path_integrable k hk hT f M S seed hpos
    (fun q u => priceWeight k u*∑ i ∈ O, pricingScore f k q i u) (fun q => by
      have hc := price_continuous k q
      unfold pricingScore priceWeight
      fun_prop)
  have hui := post_path_integrable k hk hT f M S seed hpos
    (fun q u => priceWeight k u*f (O ∪ q.accepted)) (fun q => by unfold priceWeight; fun_prop)
  have hres := intervalIntegral.integral_mono_on hT hui ((hfi.add (hpi.const_mul k)).add hsi) (by
    intro u hu
    have hq := coreRunList_invariants k (by omega) f hn M hM hMW (postTimes k seed.1) seed.2
      ((timedArrivals S (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k u))
    have hr := mul_le_mul_of_nonneg_left
      (score_sum_residual k f hf (postCoreBefore k f M S u seed).1 hq.2.1 O hO u)
      (show 0 ≤ priceWeight k u from (Real.exp_pos _).le)
    nlinarith)
  rw [intervalIntegral.integral_add (hfi.add (hpi.const_mul k)) hsi,
    intervalIntegral.integral_add hfi (hpi.const_mul k), intervalIntegral.integral_const_mul] at hres
  have hg := historical_gain_ledger k hk hT f M (postTimes k seed.1) seed.2
    (timedArrivals S (postTimes k seed.1)) (fun j _ => postRawTime_ge_sample k hk _ (hpos j))
    (timedArrivals_sorted S _)
  have hp := historical_price_ledger k hk hT f hn M hM hMW (postTimes k seed.1) seed.2
    (timedArrivals S (postTimes k seed.1)) (fun j _ => postRawTime_ge_sample k hk _ (hpos j))
    (timedArrivals_sorted S _)
  have hnet := post_net_ledger k hk f hn M hM hMW S seed hinj hpos
  have hhistF := post_history_integral k hk hT f M S seed hpos (fun q u => priceWeight k u*f q.accepted)
  have hhistP := post_history_integral k hk hT f M S seed hpos (fun q u => priceWeight k u*q.price k u)
  unfold postCoreRun coreActiveRun at hhistF hhistP ⊢
  rw [hhistF] at hg
  rw [hhistP] at hp
  have hzero : 0 ≤ priceWeight k 0*f ∅ := mul_nonneg (Real.exp_pos _).le (hn ∅)
  linarith

end SubmodularSecretary
end

/-! ## PostScoreFubini -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def postWeightedScore {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  if 0 ≤ x.2 ∧ x.2 ≤ pricingStop k then
    priceWeight k x.2*pricingScore f k (postCoreBefore k f M S x.2 x.1).1 i x.2 else 0

theorem postWeightedScore_measurable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (postWeightedScore k f M S i) := by
  have hs := (measurable_postCoreBefore_joint k f M S).current.score k f i measurable_snd
  have hw : Measurable (fun x : PricingSeed n × ℝ => priceWeight k x.2) :=
    (measurable_snd.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)) (hw.mul hs) measurable_const

theorem postWeightedScore_bounds {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ postWeightedScore k f M S i x ∧
      ‖postWeightedScore k f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := coreRunList_invariants k hk f hn M hM hMW (postTimes k x.1.1) x.1.2
    ((timedArrivals S (postTimes k x.1.1)).filter (fun j => postTimes k x.1.1 j < postRawTime k x.2))
  have hb := pricingScore_norm_bound k f (postCoreBefore k f M S x.2 x.1).1 hq.2.1 i x.2
  unfold postWeightedScore
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight k x.2 := (Real.exp_pos _).le
    have hw1 : priceWeight k x.2 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    refine ⟨mul_nonneg hw0 (le_max_right _ _), ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem postWeightedScore_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (postWeightedScore k f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (postWeightedScore_measurable k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (postWeightedScore_bounds k hk f hn M hM hMW S i x).2)

/-- Time and execution expectation can be exchanged for the bounded weighted
score process. -/
theorem post_score_fubini {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hT0 : 0 ≤ pricingStop k) (hT1 : pricingStop k ≤ 1) :
    (∫ seed, ∫ u, postWeightedScore k f M S i (seed,u) ∂unitLaw ∂pricingLaw n) =
    ∫ u in 0..pricingStop k, priceWeight k u*
      (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  rw [integral_integral_swap (f := fun seed u => postWeightedScore k f M S i (seed,u))
    (postWeightedScore_integrable k hk f hn M hM hMW S i)]
  calc
    _ = ∫ u, if u ≤ pricingStop k then priceWeight k u*
        (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) else 0 ∂unitLaw := by
      apply integral_congr_ae
      have ha : ∀ᵐ u ∂unitLaw, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [ha] with u hu
      by_cases h : u ≤ pricingStop k
      · simp only [postWeightedScore, hu.1, h, and_self, ↓reduceIte, integral_const_mul]
      · simp only [postWeightedScore, h, and_false, ↓reduceIte, integral_zero]
    _ = _ := unit_integral_truncate _ _ hT0 hT1

end SubmodularSecretary
end

/-! ## TimeWindow -/
section
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

noncomputable def timeWindow {Ω : Type*} (T : ℝ) (G : Ω × ℝ → ℝ) (x : Ω × ℝ) : ℝ :=
  if 0 ≤ x.2 ∧ x.2 ≤ T then G x else 0

theorem timeWindow_integral {Ω : Type*} (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (G : Ω × ℝ → ℝ) (ω : Ω) :
    (∫ u, timeWindow T G (ω,u) ∂unitLaw) = ∫ u in 0..T, G (ω,u) := by
  calc
    _ = ∫ u, if u ≤ T then G (ω,u) else 0 ∂unitLaw := by
      apply integral_congr_ae
      have ha : ∀ᵐ u ∂unitLaw, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [ha] with u hu
      simp [timeWindow, hu.1]
    _ = _ := unit_integral_truncate _ T hT0 hT1

theorem timeWindow_path_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (G : Ω × ℝ → ℝ) (hG : Integrable (timeWindow T G) (ν.prod unitLaw)) :
    Integrable (fun ω => ∫ u in 0..T, G (ω,u)) ν := by
  have h := hG.integral_prod_left
  simp_rw [timeWindow_integral T hT0 hT1 G] at h
  exact h

theorem timeWindow_fubini {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (G : Ω × ℝ → ℝ) (hG : Integrable (timeWindow T G) (ν.prod unitLaw)) :
    (∫ ω, (∫ u in 0..T, G (ω,u)) ∂ν) = ∫ u in 0..T, ∫ ω, G (ω,u) ∂ν := by
  simp_rw [← timeWindow_integral T hT0 hT1 G]
  rw [integral_integral_swap (f := fun ω u => timeWindow T G (ω,u)) hG]
  have heq : (fun u => ∫ ω, timeWindow T G (ω,u) ∂ν) =
      (fun u => timeWindow T (fun x : Unit × ℝ => ∫ ω, G (ω,x.2) ∂ν) ((),u)) := by
    funext u
    dsimp only [timeWindow]
    split_ifs <;> simp
  rw [heq, timeWindow_integral T hT0 hT1]

end SubmodularSecretary
end

/-! ## TimeWindowIntegrability -/
section
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

theorem timeWindow_time_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [SFinite ν] (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (G : Ω × ℝ → ℝ) (hG : Integrable (timeWindow T G) (ν.prod unitLaw)) :
    IntervalIntegrable (fun u => ∫ ω, G (ω,u) ∂ν) volume 0 T := by
  have hm : Integrable (fun u => if 0 ≤ u ∧ u ≤ T then ∫ ω, G (ω,u) ∂ν else 0) unitLaw := by
    convert hG.integral_prod_right using 1
    funext u
    dsimp only [timeWindow]
    split_ifs <;> simp
  change IntegrableOn _ (Set.Icc (0 : ℝ) 1) volume at hm
  have hr := hm.mono_set (show Set.Icc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) 1 from
    fun u hu => ⟨hu.1, hu.2.trans hT1⟩)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mpr
  exact hr.congr_fun (fun u hu => by simp [hu.1,hu.2]) measurableSet_Icc

end SubmodularSecretary
end

/-! ## PostResidual -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem postCoreBefore_subset {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) :
    (postCoreBefore k f M S u seed).1.accepted ⊆ S := by
  intro i hi
  have h := coreRunList_accepted_subset k f M (postTimes k seed.1) seed.2 _ hi
  exact (mem_timedArrivals S (postTimes k seed.1) i).mp
    (List.mem_of_mem_filter (List.mem_toFinset.mp h))

theorem post_inclusion_bound_all {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (∫ seed, if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  by_cases hi : i ∈ S
  · exact post_inclusion_bound k hk f M S i hi u hu0 hu1 huT
  · have hzero : (fun seed => if i ∈ (postCoreBefore k f M S u seed).1.accepted then (1 : ℝ) else 0) =
        (fun _ : PricingSeed n => (0 : ℝ)) := by
      funext seed
      exact if_neg (fun h => hi (postCoreBefore_subset k f M S u seed h))
    rw [hzero, integral_zero]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))

/-- The random-set residual estimate in Lemma 4.3, for the executed prefix. -/
theorem post_residual_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (M : ℝ) (S O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ pricingStop k) :
    (μ+(1-μ)*Real.exp (-u))*f O ≤
      ∫ seed, f (O ∪ (postCoreBefore k f M S u seed).1.accepted) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have h := measure_union_monotonicity_bound (pricingLaw n)
    (fun seed => (postCoreBefore k f M S u seed).1.accepted)
    (measurable_postCoreBefore k f M S u).current.accepted f hf O μ hμ
    (1-Real.exp (-u))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)))
    (fun i => post_inclusion_bound_all k hk f M S i u hu0 hu1 huT)
  simpa only [sub_sub_cancel] using h

end SubmodularSecretary
end

/-! ## PostValueIntegrals -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def postUnionIntegrand {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) (x : PricingSeed n × ℝ) : ℝ :=
  priceWeight k x.2*f (O ∪ (postCoreBefore k f M S x.2 x.1).1.accepted)

theorem post_union_window_integrable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) :
    Integrable (timeWindow (pricingStop k) (postUnionIntegrand k f M S O)) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  have hv : Measurable (fun A : Finset (Fin n) => f (O ∪ A)) := Measurable.of_discrete
  have hw : Measurable (fun x : PricingSeed n × ℝ => priceWeight k x.2) :=
    (measurable_snd.sub measurable_const).exp
  have hg : Measurable (postUnionIntegrand k f M S O) :=
    hw.mul (hv.comp (measurable_postCoreBefore_joint k f M S).current.accepted)
  have hm : Measurable (timeWindow (pricingStop k) (postUnionIntegrand k f M S O)) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hg measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ A : Finset (Fin n), ‖f A‖)
  filter_upwards with x
  unfold timeWindow postUnionIntegrand
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight k x.2 := (Real.exp_pos _).le
    have hw1 : priceWeight k x.2 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans
      (by simpa only [one_mul] using
        (single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ
          (O ∪ (postCoreBefore k f M S x.2 x.1).1.accepted))))
  · simp; positivity

theorem priceWeight_mixture_integral (k : ℕ) (μ : ℝ) :
    (∫ u in 0..pricingStop k, priceWeight k u*(μ+(1-μ)*Real.exp (-u))) =
      μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k) := by
  have heq : (fun u => priceWeight k u*(μ+(1-μ)*Real.exp (-u))) =
      (fun u => μ*priceWeight k u+(1-μ)*Real.exp (-pricingStop k)) := by
    funext u
    have he : priceWeight k u*Real.exp (-u) = Real.exp (-pricingStop k) := by
      rw [priceWeight, ← Real.exp_add]
      congr 1; ring
    calc
      _ = μ*priceWeight k u+(1-μ)*(priceWeight k u*Real.exp (-u)) := by ring
      _ = _ := by rw [he]
  rw [heq, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, priceWeight_integral, intervalIntegral.integral_const]
  · simp only [priceWeight, sub_self, Real.exp_zero, zero_sub, sub_zero, smul_eq_mul]
    ring
  · exact ((show Continuous (priceWeight k) by unfold priceWeight; fun_prop).const_mul μ).intervalIntegrable _ _
  · exact intervalIntegrable_const

/-- Expected integrated residual value, with the exact μ-dependent leading term. -/
theorem post_union_integral_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (M : ℝ) (S O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B) :
    (μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k))*f O ≤
      ∫ seed, (∫ u in 0..pricingStop k, postUnionIntegrand k f M S O (seed,u)) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hT1 := (pricingStop_lt_one k (by omega)).le
  have hi := post_union_window_integrable k f M S O
  rw [timeWindow_fubini (pricingLaw n) _ hT hT1 _ hi]
  have hl : IntervalIntegrable (fun u => priceWeight k u*(μ+(1-μ)*Real.exp (-u))*f O) volume 0 (pricingStop k) :=
    (show Continuous (fun u => priceWeight k u*(μ+(1-μ)*Real.exp (-u))*f O) by unfold priceWeight; fun_prop).intervalIntegrable _ _
  have hb := intervalIntegral.integral_mono_on hT hl
    (timeWindow_time_integrable (pricingLaw n) _ hT hT1 _ hi) (by
      intro u hu
      have h := mul_le_mul_of_nonneg_left
        (post_residual_bound k hk f hf M S O μ hμ u hu.1 (hu.2.trans hT1) hu.2)
        (show 0 ≤ priceWeight k u from (Real.exp_pos _).le)
      simpa only [postUnionIntegrand, integral_const_mul, mul_assoc] using h)
  rw [intervalIntegral.integral_mul_const, priceWeight_mixture_integral] at hb
  exact hb

end SubmodularSecretary
end

/-! ## PostScoreIntegrals -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Integrability over executions of the weighted score's time integral. -/
theorem post_score_path_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (fun seed => ∫ u in 0..pricingStop k,
      priceWeight k u*pricingScore f k (postCoreBefore k f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact timeWindow_path_integrable (pricingLaw n) _ hT (pricingStop_lt_one k hk).le _
    (postWeightedScore_integrable k hk f hn M hM hMW S i)

theorem post_score_path_expectation {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    (∫ seed, (∫ u in 0..pricingStop k,
      priceWeight k u*pricingScore f k (postCoreBefore k f M S u seed).1 i u) ∂pricingLaw n) =
    ∫ u in 0..pricingStop k, priceWeight k u*
      (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  have h := timeWindow_fubini (pricingLaw n) _ hT (pricingStop_lt_one k hk).le _
    (postWeightedScore_integrable k hk f hn M hM hMW S i)
  simpa only [integral_const_mul] using h

/-- Integrating the finite score sum is the sum of the score integrals. -/
theorem post_score_sum_path {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (M : ℝ) (S O : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u in 0..pricingStop k, priceWeight k u*(∑ i ∈ O, pricingScore f k (postCoreBefore k f M S u seed).1 i u)) =
      ∑ i ∈ O, ∫ u in 0..pricingStop k, priceWeight k u*pricingScore f k (postCoreBefore k f M S u seed).1 i u := by
  simp_rw [mul_sum]
  apply intervalIntegral.integral_finset_sum
  intro i hi
  exact post_path_integrable k hk hT f M S seed hpos
    (fun q u => priceWeight k u*pricingScore f k q i u) (fun q => by
      have hc := price_continuous k q
      unfold priceWeight pricingScore
      fun_prop)

end SubmodularSecretary
end

/-! ## PostArrivalNet -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

/-- The arrival state after refreshing i is exactly the unchanged deleted
prefix at the fresh time. -/
theorem post_arrival_refresh_state {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ)
    (hinj : Function.Injective (refreshPricingSeed i seed pair).1) :
    postCoreBefore k f M S pair.1 (refreshPricingSeed i seed pair) =
      postCoreBefore k f M (S.erase i) pair.1 seed := by
  have h := coreBefore_delete k f M (postTimes k (refreshPricingSeed i seed pair).1)
    (refreshPricingSeed i seed pair).2 S i (postRawTime k pair.1)
    (postTimes_injective k hk _ hinj) (by simp [postTimes, refreshPricingSeed])
  change postCoreBefore k f M S pair.1 (refreshPricingSeed i seed pair) =
    postCoreBefore k f M (S.erase i) pair.1 (refreshPricingSeed i seed pair) at h
  rw [← postCoreBefore_deleted_update k f M S seed i pair.1 pair.1 pair.2] at h
  exact h

noncomputable def deletedArrivalNet {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) : ℝ :=
  if 0 ≤ pair.1 ∧ pair.1 ≤ pricingStop k then
    priceWeight k pair.1 * stepNetGain k f (postCoreBefore k f M (S.erase i) pair.1 seed) i
      (postRawTime k pair.1) pair.2 else 0

theorem postItemNetGain_refresh {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (fun pair => postItemNetGain k f M S i (refreshPricingSeed i seed pair)) =ᵐ[unitLaw.prod unitLaw]
      deletedArrivalNet k f M S i seed := by
  filter_upwards [refresh_timestamps_good i seed hinj hpos 0] with pair hp
  unfold postItemNetGain deletedArrivalNet
  simp only [refreshPricingSeed, Function.update_self]
  have h := post_arrival_refresh_state k hk f M S i seed pair hp.1
  simp only [refreshPricingSeed] at h
  rw [h]

/-- The fresh-coin gain comparison at a fixed rescaled arrival time. -/
theorem deletedArrivalNet_coin_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ pricingStop k) :
    priceWeight k u * (Real.exp (-coreExposure k (objectiveObservation f univ i)
      (postCoreRun k f M (S.erase i) seed) u) *
      pricingScore f k (postCoreBefore k f M (S.erase i) u seed).1 i u) ≤
    ∫ coin, deletedArrivalNet k f M S i seed (u,coin) ∂unitLaw := by
  let q := postCoreBefore k f M (S.erase i) u seed
  have hq := coreRunList_invariants k (by omega) f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals (S.erase i) (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k u))
  have h := coin_net_gain_bound k f q i (postRawTime k u)
    (postRawTime_ge_sample k hk u hu0)
    (by simpa only [postRawTime_rescale k hk] using huT)
    (by simpa only [postRawTime_rescale k hk] using hu0) hq.2.1 hq.1
  dsimp only at h
  simp only [postRawTime_rescale k hk] at h
  have hb : Real.exp (-coreExposure k (objectiveObservation f univ i) q u)*pricingScore f k q.1 i u ≤
      ∫ coin, stepNetGain k f q i (postRawTime k u) coin ∂unitLaw := by
    simpa only [stepNetGain, coreExposure, postRawTime_rescale k hk] using h
  have h' := mul_le_mul_of_nonneg_left hb (show 0 ≤ priceWeight k u from (Real.exp_pos _).le)
  dsimp only [q] at h'
  rw [post_exposure_before k hk f M (S.erase i) seed hpos _ u hu0] at h'
  simpa only [deletedArrivalNet, hu0, huT, and_self, ↓reduceIte, integral_const_mul] using h'

end SubmodularSecretary
end

/-! ## DeletedWeightedScore -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem measurable_postCoreRun {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) : MeasurableCore (postCoreRun k f M S) := by
  exact measurable_coreActiveRun k f M (fun seed => postTimes k seed.1) Prod.snd
    (postTimes_measurable k Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S

noncomputable def deletedWeightedScore {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  Real.exp (-coreExposure k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) x.1) x.2)*
    postWeightedScore k f M (S.erase i) i x

theorem deletedWeightedScore_measurable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (deletedWeightedScore k f M S i) := by
  have he := ((measurable_postCoreRun k f M (S.erase i)).comp measurable_fst).exposure k
    (objectiveObservation f univ i) measurable_snd
  exact he.neg.exp.mul (postWeightedScore_measurable k f M (S.erase i) i)

theorem deletedWeightedScore_bounds {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ deletedWeightedScore k f M S i x ∧
      ‖deletedWeightedScore k f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hb := postWeightedScore_bounds k hk f hn M hM hMW (S.erase i) i x
  refine ⟨mul_nonneg (Real.exp_pos _).le hb.1, ?_⟩
  by_cases ht : 0 ≤ x.2 ∧ x.2 ≤ pricingStop k
  · have he0 : 0 ≤ coreExposure k (objectiveObservation f univ i) (postCoreRun k f M (S.erase i) x.1) x.2 :=
      (actual_exposure_bounds k _ _ x.2 ht.1).1
    have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he0)
    unfold deletedWeightedScore
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by simpa using hb.2)
  · simp only [deletedWeightedScore, postWeightedScore, ht, ↓reduceIte, mul_zero, norm_zero]
    positivity

theorem deletedWeightedScore_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (deletedWeightedScore k f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (deletedWeightedScore_measurable k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (deletedWeightedScore_bounds k hk f hn M hM hMW S i x).2)

theorem deletedWeightedScore_expectation {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (u : ℝ) :
    (∫ seed, deletedWeightedScore k f M S i (seed,u) ∂pricingLaw n) =
      ∫ seed, postWeightedScore k f M S i (seed,u) ∂pricingLaw n := by
  by_cases ht : 0 ≤ u ∧ u ≤ pricingStop k
  · have h := post_score_expectation k hk f hf hn M hM hMW S i hi u ht.1
      (ht.2.trans (pricingStop_lt_one k (by omega)).le) ht.2
    calc
      _ = priceWeight k u * (∫ seed, Real.exp (-coreExposure k (objectiveObservation f univ i)
          (postCoreRun k f M (S.erase i) seed) u)*
          pricingScore f k (postCoreBefore k f M (S.erase i) u seed).1 i u ∂pricingLaw n) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [deletedWeightedScore, postWeightedScore]
        rw [if_pos ht]
        ring
      _ = priceWeight k u * (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) :=
        congrArg (fun x : ℝ => priceWeight k u*x) h.symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [postWeightedScore]
        rw [if_pos ht]

  · simp only [deletedWeightedScore, postWeightedScore, ht, ↓reduceIte, mul_zero, integral_zero]

end SubmodularSecretary
end

/-! ## DeletedArrivalIntegral -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem deletedArrivalNet_measurable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Measurable (deletedArrivalNet k f M S i seed) := by
  have hq := (measurable_postCoreBefore_joint k f M (S.erase i)).comp
    ((measurable_const (a := seed)).prodMk (measurable_fst : Measurable (fun x : ℝ × ℝ => x.1)))
  have hg := measurable_stepNetGain k f _ hq i (fun x : ℝ × ℝ => postRawTime k x.1) Prod.snd
    (measurable_const.add (measurable_fst.const_mul _)) measurable_snd
  have hw : Measurable (fun x : ℝ × ℝ => priceWeight k x.1) := (measurable_fst.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)) (hw.mul hg) measurable_const

theorem deletedArrivalNet_norm_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) :
    ‖deletedArrivalNet k f M S i seed pair‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := coreRunList_invariants k hk f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals (S.erase i) (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k pair.1))
  have hb := stepNetGain_norm_bound k f (postCoreBefore k f M (S.erase i) pair.1 seed) hq.1 hq.2.1 i
    (postRawTime k pair.1) pair.2
  unfold deletedArrivalNet
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight k pair.1 := (Real.exp_pos _).le
    have hw1 : priceWeight k pair.1 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · simp; positivity

theorem deletedArrivalNet_integrable {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Integrable (deletedArrivalNet k f M S i seed) (unitLaw.prod unitLaw) := by
  apply Integrable.of_bound (deletedArrivalNet_measurable k f M S i seed).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (deletedArrivalNet_norm_bound k hk f hn M hM hMW S i seed)

/-- Fubini over the two refreshed coordinates yields the one-item weighted
net-gain comparison for each fixed background execution. -/
theorem deletedArrivalNet_integral_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u, deletedWeightedScore k f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, deletedArrivalNet k f M S i seed pair ∂unitLaw.prod unitLaw := by
  have hg := deletedArrivalNet_integrable k (by omega) f hn M hM hMW S i seed
  have hd : Integrable (fun u => deletedWeightedScore k f M S i (seed,u)) unitLaw := by
    apply Integrable.of_bound
      ((deletedWeightedScore_measurable k f M S i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2*∑ A : Finset (Fin n), ‖f A‖)
    exact Filter.Eventually.of_forall (fun u => (deletedWeightedScore_bounds k (by omega) f hn M hM hMW S i (seed,u)).2)
  rw [integral_prod _ hg]
  apply integral_mono hd hg.integral_prod_left
  intro u
  by_cases hu : 0 ≤ u ∧ u ≤ pricingStop k
  · have h := deletedArrivalNet_coin_bound k hk f hn M hM hMW S i seed hpos u hu.1 hu.2
    simpa [deletedWeightedScore, postWeightedScore, hu, mul_assoc, mul_comm, mul_left_comm] using h
  · simp only [deletedWeightedScore, postWeightedScore, deletedArrivalNet, hu, ↓reduceIte,
      mul_zero, integral_zero, le_refl]

end SubmodularSecretary
end

/-! ## PostNetExpectation -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

/-- Lemma 4.2 for one actual item, with the paper's integrating factor. -/
theorem post_item_net_expectation {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hT : 0 ≤ pricingStop k) :
    (∫ u in 0..pricingStop k, priceWeight k u*
      (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, postItemNetGain k f M S i seed ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    have hW := postWeightedScore_integrable k (by omega) f hn M hM hMW S i
    have hD := deletedWeightedScore_integrable k (by omega) f hn M hM hMW S i
    have hG := postItemNetGain_integrable k (by omega) f hn M hM hMW S i
    have heq : (∫ seed, ∫ u, deletedWeightedScore k f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1)) =
        ∫ seed, ∫ u, postWeightedScore k f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1) := by
      rw [integral_integral_swap (f := fun seed u => deletedWeightedScore k f M S i (seed,u)) hD,
        integral_integral_swap (f := fun seed u => postWeightedScore k f M S i (seed,u)) hW]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (deletedWeightedScore_expectation k hk f hf hn M hM hMW S i hi)
    rw [← post_score_fubini k (by omega) f hn M hM hMW S i hT (pricingStop_lt_one k (by omega)).le,
      ← heq, ← pricing_integral_refresh i _ hG]
    have hrefresh := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hG
    apply integral_mono_ae hD.integral_prod_left hrefresh.integral_prod_left
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    change (∫ u, deletedWeightedScore k f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, postItemNetGain k f M S i (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw
    rw [integral_congr_ae (postItemNetGain_refresh k hk f M S i seed hs.1 hs.2)]
    exact deletedArrivalNet_integral_bound k hk f hn M hM hMW S i seed hs.2

/-- Sum the one-item inequalities and discard only nonnegative gains. -/
theorem post_net_expectation_sum {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S O : Finset (Fin n)) (hO : O ⊆ S) (hT : 0 ≤ pricingStop k) :
    (∑ i ∈ O, ∫ u in 0..pricingStop k, priceWeight k u*
      (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, ∑ i ∈ S, postItemNetGain k f M S i seed ∂pricingLaw n := by
  rw [integral_finset_sum _ (fun i hi => postItemNetGain_integrable k (by omega) f hn M hM hMW S i)]
  calc
    _ ≤ ∑ i ∈ O, ∫ seed, postItemNetGain k f M S i seed ∂pricingLaw n :=
      sum_le_sum (fun i hi => post_item_net_expectation k hk f hf hn M hM hMW S i (hO hi) hT)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hO (fun i hi hni =>
      integral_nonneg (fun seed => (postItemNetGain_bounds k (by omega) f hn M hM hMW S i seed).1))

end SubmodularSecretary
end

/-! ## PostValueTheorem -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

theorem post_resets_integrable {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ) (S : Finset (Fin n)) :
    Integrable (fun seed => ((postCoreRun k f M S seed).2.2 : ℝ)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have hm : Measurable (fun seed => ((postCoreRun k f M S seed).2.2 : ℝ)) :=
    (show Measurable (fun d : ℕ => (d : ℝ)) from Measurable.of_discrete).comp
      (measurable_postCoreRun k f M S).resets
  apply Integrable.of_bound hm.aestronglyMeasurable (S.card : ℝ)
  filter_upwards with seed
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h := coreRunList_resets_le k f M (postTimes k seed.1) seed.2 (timedArrivals S (postTimes k seed.1))
  have h' : (postCoreRun k f M S seed).2.2 ≤ S.card := by simpa [postCoreRun,coreActiveRun,timedArrivals] using h
  exact_mod_cast h'

/-- Lemma 4.3 and the price ledger, conditional on an arbitrary fixed sampled
set and initial scale. Every probabilistic premise has been discharged. -/
theorem post_value_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f) (S O : Finset (Fin n))
    (hOS : O ⊆ S) (hO : O.card ≤ k) (μ : ℝ) (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B) :
    (μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k))*f O -
      ((∫ seed, ((postCoreRun k f M S seed).2.2 : ℝ) ∂pricingLaw n)+1)*resetInjection k (optimum k f) ≤
      ∫ seed, f (postCoreRun k f M S seed).1.accepted ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  let U := fun seed => ∫ u in 0..pricingStop k, postUnionIntegrand k f M S O (seed,u)
  let N := fun seed => ∑ i ∈ S, postItemNetGain k f M S i seed
  let Z := fun seed => ∑ i ∈ O, ∫ u in 0..pricingStop k,
    priceWeight k u*pricingScore f k (postCoreBefore k f M S u seed).1 i u
  let C := fun seed => ((postCoreRun k f M S seed).2.2+1 : ℝ)*resetInjection k (optimum k f)
  let V := fun seed => f (postCoreRun k f M S seed).1.accepted
  have hU : Integrable U (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT
    (pricingStop_lt_one k (by omega)).le _ (post_union_window_integrable k f M S O)
  have hN : Integrable N (pricingLaw n) := integrable_finset_sum S
    (fun i _ => postItemNetGain_integrable k (by omega) f hn M hM hMW S i)
  have hz (i : Fin n) := post_score_path_integrable k (by omega) hT f hn M hM hMW S i
  have hZ : Integrable Z (pricingLaw n) := integrable_finset_sum O (fun i _ => hz i)
  have hD := post_resets_integrable k f M S
  have hC : Integrable C (pricingLaw n) := (hD.add (integrable_const 1)).mul_const _
  have hV : Integrable V (pricingLaw n) := finite_value_integrable (pricingLaw n) _
    (measurable_postCoreRun k f M S).current.accepted f
  have havg := integral_mono_ae (((hU.add hN).sub hZ).sub hC) hV (by
    filter_upwards [pricing_timestamps_good n] with seed hs
    have h := post_value_ledger k hk hT f hf hn M hM hMW S O hO seed hs.1 hs.2
    rw [post_score_sum_path k hk hT f M S O seed hs.2] at h
    exact h)
  erw [integral_sub ((hU.add hN).sub hZ) hC,
    integral_sub (hU.add hN) hZ, integral_add hU hN] at havg
  have hres := post_union_integral_bound k hk hT f hf M S O μ hμ
  have hnet : (∫ seed, Z seed ∂pricingLaw n) ≤ ∫ seed, N seed ∂pricingLaw n := by
    change (∫ seed, ∑ i ∈ O, _ ∂pricingLaw n) ≤ _
    rw [integral_finset_sum _ (fun i _ => hz i)]
    calc
      _ = ∑ i ∈ O, ∫ u in 0..pricingStop k, priceWeight k u*
          (∫ seed, pricingScore f k (postCoreBefore k f M S u seed).1 i u ∂pricingLaw n) := by
        apply sum_congr rfl
        intro i hi
        exact post_score_path_expectation k (by omega) hT f hn M hM hMW S i
      _ ≤ _ := post_net_expectation_sum k hk f hf hn M hM hMW S O hOS hT
  have hc : (∫ seed, C seed ∂pricingLaw n) =
      ((∫ seed, ((postCoreRun k f M S seed).2.2 : ℝ) ∂pricingLaw n)+1)*resetInjection k (optimum k f) := by
    dsimp only [C]
    rw [integral_mul_const, integral_add hD (integrable_const 1)]
    simp
  change (∫ seed, U seed ∂pricingLaw n)+(∫ seed, N seed ∂pricingLaw n)-
    (∫ seed, Z seed ∂pricingLaw n)-(∫ seed, C seed ∂pricingLaw n) ≤ ∫ seed, V seed ∂pricingLaw n at havg
  change _ ≤ ∫ seed, U seed ∂pricingLaw n at hres
  change _ ≤ ∫ seed, V seed ∂pricingLaw n
  rw [hc] at havg
  linarith

end SubmodularSecretary
end

/-! ## SampleScale -/
section
namespace SubmodularSecretary
open Finset
open scoped Classical

noncomputable def sampleScale {n : ℕ} (f : Objective n) (S : Finset (Fin n)) : ℝ :=
  (insert 0 (S.image (fun i => f {i}))).max' (by simp)

theorem sampleScale_nonnegative {n : ℕ} (f : Objective n) (S : Finset (Fin n)) : 0 ≤ sampleScale f S :=
  le_max' _ 0 (mem_insert_self _ _)

theorem singleton_le_sampleScale {n : ℕ} (f : Objective n) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    f {i} ≤ sampleScale f S :=
  le_max' (insert 0 (S.image (fun j => f {j}))) (f {i}) (mem_insert_of_mem (mem_image.mpr ⟨i,hi,rfl⟩))

theorem sampleScale_le {n : ℕ} (f : Objective n) (S : Finset (Fin n)) (W : ℝ)
    (h0 : 0 ≤ W) (hS : ∀ i ∈ S, f {i} ≤ W) : sampleScale f S ≤ W := by
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact h0
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hS i hi

theorem sampleScale_le_optimum {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (S : Finset (Fin n)) : sampleScale f S ≤ optimum k f := by
  apply sampleScale_le
  · exact (hn ∅).trans (le_optimum k f ∅ (by simp))
  · intro i hi
    exact le_optimum k f {i} (by simpa using hk)

@[simp] theorem sampleScale_empty {n : ℕ} (f : Objective n) : sampleScale f ∅ = 0 := by
  simp [sampleScale]

theorem sampleScale_insert {n : ℕ} (f : Objective n) (S : Finset (Fin n)) (i : Fin n) :
    sampleScale f (insert i S) = max (sampleScale f S) (f {i}) := by
  apply le_antisymm
  · apply sampleScale_le
    · exact (sampleScale_nonnegative f S).trans (le_max_left _ _)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_max_right _ _
      · exact (singleton_le_sampleScale f S j hj).trans (le_max_left _ _)
  · apply max_le
    · apply sampleScale_le
      · exact sampleScale_nonnegative f _
      · intro j hj
        exact singleton_le_sampleScale f _ j (mem_insert_of_mem hj)
    · exact singleton_le_sampleScale f _ i (mem_insert_self _ _)

/-- Every sampled arrival leaves an empty accepted set and only updates the
initial scale. -/
theorem coreStep_sample_initial {n : ℕ} (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (i : Fin n) (hi : times i < sampleCutoff k) :
    coreStep k f times coins (coreInitial f M) i = coreInitial f (max M (f {i})) := by
  simp [coreStep, pricingStepAt, hi, coreInitial, objectiveObservation, Observation.value]

theorem coreFold_sample {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, times i < sampleCutoff k) (S : Finset (Fin n)) :
    l.foldl (coreStep k f times coins) (coreInitial f (sampleScale f S)) =
      coreInitial f (sampleScale f (S ∪ l.toFinset)) := by
  induction l generalizing S with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, coreStep_sample_initial k f _ times coins i (hl i (by simp)), ← sampleScale_insert]
    rw [ih (fun j hj => hl j (by simp [hj]))]
    congr 2
    ext j
    simp only [mem_union, List.toFinset_cons, mem_insert]
    tauto

end SubmodularSecretary
end

/-! ## UniformSplice -/
section
/-! Independent selection of a sample/remaining interval followed by a fresh
uniform position within that interval reproduces a uniform timestamp. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

noncomputable def uniformSplice (p : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x.1 ≤ p then p*x.2 else p+(1-p)*x.2

theorem uniformSplice_measurable (p : ℝ) : Measurable (uniformSplice p) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_snd.const_mul p) (measurable_const.add (measurable_snd.const_mul (1-p)))

theorem unit_integral_eq_interval (g : ℝ → ℝ) :
    (∫ u, g u ∂unitLaw) = ∫ u in 0..1, g u := by
  rw [unitLaw, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

theorem uniform_binary_average (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    (∫ u, if u ≤ p then a else b ∂unitLaw) = p*a+(1-p)*b := by
  have heq : (fun u : ℝ => if u ≤ p then a else b) =
      (fun u => b+(if u ≤ p then (1 : ℝ) else 0)*(a-b)) := by
    funext u; split_ifs <;> ring
  have hm : Measurable (fun u : ℝ => if u ≤ p then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hi : Integrable (fun u : ℝ => if u ≤ p then (1 : ℝ) else 0) unitLaw := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    filter_upwards with u
    split_ifs <;> norm_num
  rw [heq, integral_add (integrable_const b) (hi.mul_const (a-b)), integral_mul_const,
    uniform_coin_test p hp0 hp1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

theorem uniformSplice_integral (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ u, ‖g u‖ ≤ B) :
    (∫ x, g (uniformSplice p x) ∂unitLaw.prod unitLaw) = ∫ u, g u ∂unitLaw := by
  have hi : Integrable (fun x => g (uniformSplice p x)) (unitLaw.prod unitLaw) :=
    Integrable.of_bound (hg.comp (uniformSplice_measurable p)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun x => hB _))
  have hlo : Integrable (fun u => g (p*u)) unitLaw :=
    Integrable.of_bound (hg.comp (measurable_id.const_mul p)).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun u => hB _))
  have hhi : Integrable (fun u => g (p+(1-p)*u)) unitLaw :=
    Integrable.of_bound (hg.comp (measurable_const.add (measurable_id.const_mul (1-p)))).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun u => hB _))
  have hinterval (a b : ℝ) : IntervalIntegrable g volume a b := by
    apply (intervalIntegrable_iff').mpr
    change Integrable g (volume.restrict (Set.Icc (min a b) (max a b)))
    exact Integrable.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [integral_prod_symm _ hi]
  have hinner (v : ℝ) : (∫ u, g (uniformSplice p (u,v)) ∂unitLaw) = p*g (p*v)+(1-p)*g (p+(1-p)*v) := by
    simp only [uniformSplice, apply_ite]
    exact uniform_binary_average p hp0 hp1 _ _
  simp_rw [hinner]
  rw [integral_add (hlo.const_mul p) (hhi.const_mul (1-p)), integral_const_mul, integral_const_mul,
    unit_integral_eq_interval, unit_integral_eq_interval, unit_integral_eq_interval]
  have hlow := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g p
  have hhigh := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) g (1-p) p
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero, add_sub_cancel] at hlow hhigh
  rw [hlow, hhigh]
  exact intervalIntegral.integral_add_adjacent_intervals (hinterval 0 p) (hinterval p 1)

end SubmodularSecretary
end

/-! ## SpliceLaw -/
section
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

theorem uniformSplice_preserving (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (uniformSplice p) (unitLaw.prod unitLaw) unitLaw := by
  refine ⟨uniformSplice_measurable p, ?_⟩
  apply Measure.ext
  intro s hs
  have hg : Measurable (s.indicator (fun _ : ℝ => (1 : ℝ))) := measurable_const.indicator hs
  have hb (u : ℝ) : ‖s.indicator (fun _ : ℝ => (1 : ℝ)) u‖ ≤ 1 := by
    by_cases hu : u ∈ s <;> simp [hu]
  have h := uniformSplice_integral p hp0 hp1 _ hg 1 hb
  change (∫ x, (uniformSplice p ⁻¹' s).indicator (fun _ => (1 : ℝ)) x ∂unitLaw.prod unitLaw) =
    ∫ u, s.indicator (fun _ => (1 : ℝ)) u ∂unitLaw at h
  rw [integral_indicator_const 1 ((uniformSplice_measurable p) hs), integral_indicator_const 1 hs] at h
  simp only [smul_eq_mul, mul_one, measureReal_def] at h
  rw [Measure.map_apply (uniformSplice_measurable p) hs]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

noncomputable def spliceTimes {n : ℕ} (p : ℝ) (flags times : Fin n → ℝ) : Fin n → ℝ :=
  fun i => uniformSplice p (flags i,times i)

theorem spliceTimes_preserving (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (fun x : (Fin n → ℝ) × (Fin n → ℝ) => spliceTimes p x.1 x.2)
      ((uniformClocks n).prod (uniformClocks n)) (uniformClocks n) := by
  have hcoord := measurePreserving_pi (fun _ : Fin n => unitLaw.prod unitLaw)
    (fun _ : Fin n => unitLaw) (fun _ => uniformSplice_preserving p hp0 hp1)
  have hpair := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => unitLaw) (fun _ => unitLaw)).symm
  exact hcoord.comp hpair

noncomputable def spliceSeed {n : ℕ} (p : ℝ) (flags : Fin n → ℝ) (seed : PricingSeed n) : PricingSeed n :=
  (spliceTimes p flags seed.1,seed.2)

theorem spliceSeed_preserving (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (fun x : (Fin n → ℝ) × PricingSeed n => spliceSeed p x.1 x.2)
      ((uniformClocks n).prod (pricingLaw n)) (pricingLaw n) := by
  have h := (spliceTimes_preserving n p hp0 hp1).prod (MeasurePreserving.id (uniformClocks n))
  exact h.comp (measurePreserving_prodAssoc (uniformClocks n) (uniformClocks n) (uniformClocks n)).symm

end SubmodularSecretary
end

/-! ## SampleValue -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def sampleSet {n : ℕ} (p : ℝ) (times : Fin n → ℝ) : Finset (Fin n) :=
  univ.filter (fun i => times i ≤ p)

theorem sampleSet_measurable (n : ℕ) (p : ℝ) : Measurable (sampleSet (n := n) p) := by
  have hm : Measurable (fun times : Fin n → ℝ => privateMarks p times) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_private_mark p).comp (measurable_pi_apply i)
  have hfin : Measurable (fun marks : Fin n → Bool => univ.filter (fun i => marks i = true)) := Measurable.of_discrete
  unfold sampleSet
  simpa only [Function.comp_def, privateMarks, decide_eq_true_eq] using hfin.comp hm

theorem sampleSet_inclusion (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    (∫ times, if i ∈ sampleSet p times then (1 : ℝ) else 0 ∂uniformClocks n) = p := by
  have hm : Measurable (fun u : ℝ => if u ≤ p then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have h := preserving_integral (measurePreserving_eval (fun _ : Fin n => unitLaw) i) _ hm.aestronglyMeasurable
  have hh : (∫ times, if times i ≤ p then (1 : ℝ) else 0 ∂uniformClocks n) =
      ∫ u, if u ≤ p then (1 : ℝ) else 0 ∂unitLaw := by
    simpa only [uniformClocks,unitLaw,Function.eval] using h
  simpa only [sampleSet,mem_filter,mem_univ,true_and] using hh.trans (uniform_coin_test p hp0 hp1)

theorem submodular_delete_from {n : ℕ} (f : Objective n) (hf : Submodular f) (O : Finset (Fin n)) :
    Submodular (fun A => f (O \ A)) := by
  intro A B
  have h := hf (O \ A) (O \ B)
  have hu : (O \ A) ∪ (O \ B) = O \ (A ∩ B) := by ext i; simp; tauto
  have hi : (O \ A) ∩ (O \ B) = O \ (A ∪ B) := by ext i; simp; tauto
  rw [hu,hi] at h
  dsimp only
  linarith

/-- Losing each optimal item to the sample with probability p loses at most
p of its expected value, including for nonmonotone objectives. -/
theorem sample_remaining_value {n : ℕ} (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (O : Finset (Fin n)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p)*f O ≤ ∫ times, f (O \ sampleSet p times) ∂uniformClocks n := by
  have h := measure_union_monotonicity_bound (uniformClocks n) (sampleSet p) (sampleSet_measurable n p)
    (fun A => f (O \ A)) (submodular_delete_from f hf O) ∅ 0
    (by intro B hB; simpa only [zero_mul] using hn (O \ B)) p hp0
    (fun i => (sampleSet_inclusion n p hp0 hp1 i).le)
  simpa only [zero_add, sub_zero, one_mul, sdiff_empty, empty_union] using h

end SubmodularSecretary
end


/-! ## SampleExecution -/
section
namespace SubmodularSecretary
open Finset MeasureTheory
open scoped Classical

/-- The initial sample is exactly an initial-scale update, followed by the
uncapped active-set execution. -/
theorem core_sample_decomposition {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (hinj : Function.Injective times) :
    let S₀ := univ.filter (fun i => times i < sampleCutoff k)
    coreActiveRun k f 0 times coins univ =
      coreActiveRun k f (sampleScale f S₀) times coins (univ \ S₀) := by
  let S₀ := univ.filter (fun i => times i < sampleCutoff k)
  let l := timedArrivals univ times
  let pre := l.filter (fun i => times i < sampleCutoff k)
  let post := l.filter (fun i => sampleCutoff k ≤ times i)
  have hpart : pre++post = l := sorted_filter_partition_lt times l (timedArrivals_sorted univ times) _
  have hpre : ∀ i ∈ pre, times i < sampleCutoff k := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hset : pre.toFinset = S₀ := by ext i; simp [pre,l,S₀]
  have hfold := coreFold_sample k f times coins pre hpre ∅
  simp only [sampleScale_empty, empty_union, hset] at hfold
  have hR : univ \ S₀ = univ.filter (fun i => sampleCutoff k ≤ times i) := by
    ext i
    simp [S₀,not_lt]
  have hpost : timedArrivals (univ \ S₀) times = post := by
    rw [hR, timedArrivals_filter univ times hinj]
  change coreRunList k f 0 times coins l = coreRunList k f (sampleScale f S₀) times coins _
  rw [hpost, ← hpart]
  unfold coreRunList
  rw [List.foldl_append, hfold]

theorem spliceTimes_sample_iff {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (flags times : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ times i ∧ times i < 1) (i : Fin n) :
    spliceTimes (sampleCutoff k) flags times i < sampleCutoff k ↔ i ∈ sampleSet (sampleCutoff k) flags := by
  have hp : 0 < sampleCutoff k := one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  have hp1 := sampleCutoff_lt_one k hk
  unfold spliceTimes uniformSplice sampleSet
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with hi
  · simp only [hi, iff_true]
    nlinarith [(ht i).2]
  · simp only [hi, iff_false]
    have hmul := mul_nonneg (sub_nonneg.mpr hp1.le) (ht i).1
    linarith

theorem spliceTimes_injective {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (flags times : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ times i ∧ times i < 1) (hinj : Function.Injective times) :
    Function.Injective (spliceTimes (sampleCutoff k) flags times) := by
  have hp : 0 < sampleCutoff k := one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega))
  have hp1 := sampleCutoff_lt_one k hk
  intro i j hij
  have hi := spliceTimes_sample_iff k hk flags times ht i
  have hj := spliceTimes_sample_iff k hk flags times ht j
  have hsame : flags i ≤ sampleCutoff k ↔ flags j ≤ sampleCutoff k := by
    rw [hij] at hi
    simpa only [sampleSet, mem_filter, mem_univ, true_and] using hi.symm.trans hj
  unfold spliceTimes uniformSplice at hij
  by_cases h : flags i ≤ sampleCutoff k
  · rw [if_pos h, if_pos (hsame.mp h)] at hij
    exact hinj (mul_left_cancel₀ hp.ne' hij)
  · rw [if_neg h, if_neg (fun hj => h (hsame.mpr hj))] at hij
    apply hinj
    nlinarith

/-- Under the mixture representation, the actual uncapped run is exactly the
fixed-sample run already analyzed. -/
theorem splice_execution {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n)
    (flags : Fin n → ℝ) (seed : PricingSeed n) (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1)
    (hinj : Function.Injective seed.1) :
    let S₀ := sampleSet (sampleCutoff k) flags
    coreActiveRun k f 0 (spliceSeed (sampleCutoff k) flags seed).1 seed.2 univ =
      postCoreRun k f (sampleScale f S₀) (univ \ S₀) seed := by
  have h := core_sample_decomposition k f (spliceTimes (sampleCutoff k) flags seed.1) seed.2
    (spliceTimes_injective k hk flags seed.1 ht hinj)
  have hS : univ.filter (fun i => spliceTimes (sampleCutoff k) flags seed.1 i < sampleCutoff k) =
      sampleSet (sampleCutoff k) flags := by
    ext i
    simp only [mem_filter, mem_univ, true_and, spliceTimes_sample_iff k hk flags seed.1 ht i]
  dsimp only at h ⊢
  rw [hS] at h
  change coreActiveRun k f 0 (spliceTimes (sampleCutoff k) flags seed.1) seed.2 univ = _
  rw [h]
  apply coreActiveRun_eq_of_eqOn
  · intro i hi
    have hnot : ¬flags i ≤ sampleCutoff k := by simpa [sampleSet] using (mem_sdiff.mp hi).2
    simp [spliceTimes, uniformSplice, hnot, postTimes, postRawTime]
  · intro i hi; rfl

end SubmodularSecretary
end

/-! ## CapCoupling -/
section
/-! Deterministic coupling of capped and uncapped executions. -/
namespace SubmodularSecretary
open Finset

theorem coreStep_card_le {n : ℕ} (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : (coreStep k f times coins q i).1.accepted.card ≤ q.1.accepted.card+1 := by
  have h := pricingStepAt_accepted k (times i) (coins i) q.1 q.2.1 q.2.2
    (objectiveObservation f univ i)
  change (pricingStepAt n k (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted.card ≤ _
  rw [h]
  split
  · exact card_insert_le _ _
  · omega

theorem cappedCoreFold_frozen {n : ℕ} (k cap : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (hcap : cap ≤ q.1.accepted.card) (l : List (Fin n)) :
    l.foldl (cappedCoreStep k cap f times coins) q = q := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [List.foldl_cons, cappedCoreStep, if_neg (not_lt.mpr hcap)] using ih

/-- Capping freezes exactly at the cap: its set is contained in the uncapped
set, and its size is the smaller of the cap and the uncapped size. -/
theorem cappedCoreFold_coupling {n : ℕ} (k cap : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (hq : q.1.accepted.card ≤ cap) (l : List (Fin n)) :
    (l.foldl (cappedCoreStep k cap f times coins) q).1.accepted ⊆
      (l.foldl (coreStep k f times coins) q).1.accepted ∧
    (l.foldl (cappedCoreStep k cap f times coins) q).1.accepted.card =
      min cap (l.foldl (coreStep k f times coins) q).1.accepted.card := by
  induction l generalizing q with
  | nil => exact ⟨Subset.rfl, (min_eq_right hq).symm⟩
  | cons i l ih =>
    by_cases hlt : q.1.accepted.card < cap
    · have hq' : (coreStep k f times coins q i).1.accepted.card ≤ cap :=
        (coreStep_card_le k f times coins q i).trans (by omega)
      simpa only [List.foldl_cons, cappedCoreStep, if_pos hlt] using ih _ hq'
    · have heq : q.1.accepted.card = cap := by omega
      rw [cappedCoreFold_frozen k cap f times coins q (by omega)]
      have hsub := coreFold_irrevocable k f times coins q (i::l)
      refine ⟨hsub, ?_⟩
      rw [heq, min_eq_left]
      exact heq ▸ card_le_card hsub

noncomputable def pricingUncappedOutput (n k : ℕ) (f : Objective n) (seed : PricingSeed n) : Finset (Fin n) :=
  (coreActiveRun k f 0 seed.1 seed.2 univ).1.accepted

theorem pricing_cap_coupling (n k : ℕ) (f : Objective n) (seed : PricingSeed n) :
    pricingOutput n k f seed ⊆ pricingUncappedOutput n k f seed ∧
    (pricingOutput n k f seed).card = min k (pricingUncappedOutput n k f seed).card := by
  rw [pricingOutput_eq_cappedCore]
  exact cappedCoreFold_coupling k k f seed.1 seed.2 (coreInitial f 0) (by simp [coreInitial])
    (timedArrivals univ seed.1)

theorem subset_value_gain_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (A B : Finset (Fin n)) (hAB : A ⊆ B) :
    f B-f A ≤ ((B.card-A.card : ℕ) : ℝ)*optimum k f := by
  have h := union_gain_le_positive_marginals hf A (B\A)
  have hu : A ∪ (B\A) = B := union_sdiff_of_subset hAB
  rw [hu] at h
  have hW : 0 ≤ optimum k f := (hn ∅).trans (le_optimum k f ∅ (by simp))
  have hsum : (∑ i ∈ B\A, max (f (insert i A)-f A) 0) ≤ (B\A).card*optimum k f := by
    calc
      _ ≤ ∑ i ∈ B\A, optimum k f := sum_le_sum (fun i hi =>
        max_le (marginal_le_optimum hf hn k hk A i) hW)
      _ = _ := by simp
  simpa only [card_sdiff_of_subset hAB] using h.trans hsum

/-- Exact pathwise cap loss in terms of excess uncapped acceptances. -/
theorem pricing_cap_loss (n k : ℕ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (seed : PricingSeed n) :
    f (pricingUncappedOutput n k f seed)-f (pricingOutput n k f seed) ≤
      (((pricingUncappedOutput n k f seed).card-k : ℕ) : ℝ)*optimum k f := by
  have h := pricing_cap_coupling n k f seed
  have hg := subset_value_gain_bound k hk f hf hn _ _ h.1
  rw [h.2] at hg
  have heq : (pricingUncappedOutput n k f seed).card -
      min k (pricingUncappedOutput n k f seed).card = (pricingUncappedOutput n k f seed).card-k := by omega
  simpa only [heq] using hg

end SubmodularSecretary
end

/-! ## CandidateMoments -/
section
/-! The chronological candidate trace has the predictable Bernoulli moment
under actual independent private coins, for every fixed timestamp vector. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

noncomputable def candidateDecision {α : Type*} (p : ℝ) (value times : α → ℝ)
    (_ : ℕ) (s : List α × ℝ) : Bool :=
  match s.1 with
  | [] => false
  | i::_ => decide (p ≤ times i ∧ s.2 < value i)

noncomputable def candidateUpdate {α : Type*} (value : α → ℝ)
    (_ : ℕ) (s : List α × ℝ) (mark : Bool) : List α × ℝ :=
  match s.1 with
  | [] => s
  | i::l => (l, if mark then max s.2 (value i) else s.2)

set_option backward.isDefEq.respectTransparency false in
theorem candidateLabels_predictable {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool) :
    ∀ (n : ℕ) (items : Fin n → α) (best : ℝ),
      predictableCounts (candidateDecision p value times) (candidateUpdate value) n
        (List.ofFn items, best) (marks ∘ items) =
      ((candidateLabels p value times marks best (List.ofFn items)).length,
       ((candidateLabels p value times marks best (List.ofFn items)).filter marks).length) := by
  intro n
  induction n with
  | zero => intro items best; simp [predictableCounts, candidateLabels]
  | succ n ih =>
    intro items best
    rw [List.ofFn_succ]
    dsimp only [predictableCounts, candidateDecision, candidateUpdate, Function.comp_apply]
    have h := ih (Fin.tail items) (nextMarkedMaximum value marks best (items 0))
    dsimp only [Fin.tail, Function.comp_def, nextMarkedMaximum] at h
    dsimp only [Fin.tail, Function.comp_def]
    erw [h]
    simp only [candidateLabels, nextMarkedMaximum]
    by_cases hc : p ≤ times (items 0) ∧ best < value (items 0)
    · simp only [hc, decide_true, ↓reduceIte, List.length_cons, Bool.true_and]
      cases hm : marks (items 0) <;> simp [hm, List.filter_cons, Nat.add_comm] <;> exact ⟨rfl,rfl⟩
    · simp [hc]; exact ⟨rfl,rfl⟩

end SubmodularSecretary
end

/-! ## CandidateRegularity -/
section
/-! Regularity of the chronological candidate counts. -/
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

noncomputable def candidateCounts {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool)
    (best : ℝ) (l : List α) : ℕ × ℕ :=
  let c := candidateLabels p value times marks best l
  (c.length, (c.filter marks).length)

theorem candidateCounts_cons {α : Type*} (p : ℝ) (value times : α → ℝ) (marks : α → Bool)
    (best : ℝ) (i : α) (l : List α) :
    candidateCounts p value times marks best (i::l) =
      let c := candidateCounts p value times marks (nextMarkedMaximum value marks best i) l
      (c.1 + if p ≤ times i ∧ best < value i then 1 else 0,
       c.2 + if p ≤ times i ∧ best < value i ∧ marks i = true then 1 else 0) := by
  by_cases hc : p ≤ times i ∧ best < value i <;>
    cases hm : marks i <;> simp [candidateCounts, candidateLabels, hc, hm, Nat.add_comm]
  all_goals aesop

theorem measurable_candidateCounts {Ω α : Type*} [MeasurableSpace Ω]
    (p : ℝ) (value : α → ℝ) (times : Ω → α → ℝ) (marks : Ω → α → Bool)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hm : ∀ i, Measurable (fun ω => marks ω i))
    (best : Ω → ℝ) (hb : Measurable best) (l : List α) :
    Measurable (fun ω => candidateCounts p value (times ω) (marks ω) (best ω) l) := by
  induction l generalizing best with
  | nil => simpa only [candidateCounts, candidateLabels, List.filter_nil, List.length_nil] using
      (measurable_const : Measurable (fun _ : Ω => ((0,0) : ℕ × ℕ)))
  | cons i l ih =>
    have hbest : Measurable (fun ω => nextMarkedMaximum value (marks ω) (best ω) i) :=
      Measurable.ite ((hm i) (measurableSet_singleton true)) (hb.max measurable_const) hb
    have htail := ih _ hbest
    have hc : MeasurableSet {ω | p ≤ times ω i ∧ best ω < value i} :=
      (measurableSet_le measurable_const (ht i)).inter (measurableSet_lt hb measurable_const)
    simp_rw [candidateCounts_cons]
    exact (htail.fst.add (Measurable.ite hc measurable_const measurable_const)).prodMk
      (htail.snd.add (Measurable.ite ((measurableSet_le measurable_const (ht i)).inter
        ((measurableSet_lt hb measurable_const).inter ((hm i) (measurableSet_singleton true))))
        measurable_const measurable_const))

theorem measurable_finite_select_nat {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (F : ι → Ω → ℕ) (hF : ∀ i, Measurable (F i)) (σ : Ω → ι) (hσ : Measurable σ) :
    Measurable (fun ω => F (σ ω) ω) := by
  classical
  have aux (s : Finset ι) : Measurable (fun ω => if σ ω ∈ s then F (σ ω) ω else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using (measurable_const : Measurable (fun _ : Ω => (0 : ℕ)))
    | @insert i s hi ih =>
      have h : Measurable (fun ω => if σ ω = i then F i ω else
          if σ ω ∈ s then F (σ ω) ω else 0) :=
        Measurable.ite (hσ (measurableSet_singleton i)) (hF i) ih
      convert h using 1
      funext ω
      by_cases he : σ ω = i <;> simp [he]
  simpa using aux univ

noncomputable def chronologicalCounts {n : ℕ} (p : ℝ) (value times : Fin n → ℝ)
    (marks : Fin n → Bool) : ℕ × ℕ :=
  candidateCounts p value times marks 0 (timedArrivals univ times)

theorem measurable_chronologicalCounts {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (p : ℝ) (value : Fin n → ℝ) (times : Ω → Fin n → ℝ) (marks : Ω → Fin n → Bool)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hm : ∀ i, Measurable (fun ω => marks ω i)) :
    Measurable (fun ω => chronologicalCounts p value (times ω) (marks ω)) := by
  let F : ((Fin n × Fin n) → Bool) → Ω → ℕ × ℕ := fun cmp ω =>
    candidateCounts p value (times ω) (marks ω) 0
      (univ.toList.mergeSort (fun i j => cmp (i,j)))
  have hF (cmp) : Measurable (F cmp) :=
    measurable_candidateCounts p value times marks ht hm _ measurable_const _
  exact (measurable_finite_select_nat (fun cmp ω => (F cmp ω).1) (fun cmp => (hF cmp).fst)
    _ (measurable_time_comparisons times ht)).prodMk
    (measurable_finite_select_nat (fun cmp ω => (F cmp ω).2) (fun cmp => (hF cmp).snd)
    _ (measurable_time_comparisons times ht))

theorem chronologicalCounts_bounds {n : ℕ} (p : ℝ) (value times : Fin n → ℝ) (marks : Fin n → Bool) :
    (chronologicalCounts p value times marks).2 ≤ (chronologicalCounts p value times marks).1 ∧
    (chronologicalCounts p value times marks).1 ≤ n := by
  refine ⟨List.length_filter_le _ _, ?_⟩
  have h := (candidateLabels_sublist p value times marks 0 (timedArrivals univ times)).length_le
  simpa [timedArrivals, chronologicalCounts, candidateCounts] using h

end SubmodularSecretary
end

/-! ## ExecutedCandidateMoments -/
section
/-! The predictable moment for the chronological execution, under the actual
uniform coin law and with no independence assumptions left as premises. -/
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem chronological_candidate_moment {n : ℕ} (p q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (value times : Fin n → ℝ) :
    (∫ coins, Real.exp ((5*q/8)*(chronologicalCounts p value times (privateMarks q coins)).1-
      (chronologicalCounts p value times (privateMarks q coins)).2) ∂uniformClocks n) ≤ 1 := by
  let e := arrivalEquiv times
  let F : (Fin n → ℝ) → ℝ := fun coins => Real.exp ((5*q/8)*
    (predictableCounts (candidateDecision p value times) (candidateUpdate value) n
      (List.ofFn e, 0) (privateMarks q coins)).1 -
    (predictableCounts (candidateDecision p value times) (candidateUpdate value) n
      (List.ofFn e, 0) (privateMarks q coins)).2)
  have heq (coins : Fin n → ℝ) : F (coins ∘ e) =
      Real.exp ((5*q/8)*(chronologicalCounts p value times (privateMarks q coins)).1-
        (chronologicalCounts p value times (privateMarks q coins)).2) := by
    have h := candidateLabels_predictable p value times (privateMarks q coins) n e 0
    rw [show List.ofFn e = timedArrivals univ times from arrivalEquiv_ofFn times] at h
    change predictableCounts (candidateDecision p value times) (candidateUpdate value) n
      (timedArrivals univ times, 0) (privateMarks q (coins ∘ e)) =
      chronologicalCounts p value times (privateMarks q coins) at h
    unfold F
    rw [show List.ofFn e = timedArrivals univ times from arrivalEquiv_ofFn times, h]
  calc
    _ = ∫ coins, F (coins ∘ e) ∂uniformClocks n := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun coins => (heq coins).symm)
    _ = ∫ coins, F coins ∂uniformClocks n := uniform_integral_reindex e F
    _ ≤ 1 := uniform_predictable_candidate_moment (candidateDecision p value times)
      (candidateUpdate value) q hq0 hq1 n (List.ofFn e, 0)

end SubmodularSecretary
end

/-! ## RecordPotential -/
section
/-! Marked-record generating functions by exposing singleton ranks from high to
low. The state a is the earliest timestamp of any higher-ranked marked item.
This avoids a permutation/rank-code independence argument. -/
namespace SubmodularSecretary
open MeasureTheory Set
open scoped Classical

noncomputable def recordPotential (p a : ℝ) : ℝ := max p a / p
noncomputable def recordFactor (p a t : ℝ) : ℝ := if p ≤ t ∧ t < a then 2 else 1

theorem unit_integral_suffix (g : ℝ → ℝ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ t, (Ici a).indicator g t ∂unitLaw) = ∫ t in a..1, g t := by
  rw [integral_indicator measurableSet_Ici]
  have heq : Ici a ∩ Icc 0 1 = Icc a 1 := by
    ext t
    change (a ≤ t ∧ 0 ≤ t ∧ t ≤ 1) ↔ a ≤ t ∧ t ≤ 1
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,ha0.trans h.1,h.2⟩⟩
  rw [unitLaw, Measure.restrict_restrict measurableSet_Ici, heq,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ha1]

/-- One marked item preserves the rank-exposure potential exactly. -/
theorem unit_record_potential (p a : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ t, recordFactor p a t * recordPotential p (min a t) ∂unitLaw) = recordPotential p a := by
  by_cases hap : a ≤ p
  · have heq (t : ℝ) : recordFactor p a t * recordPotential p (min a t) = 1 := by
      have hmin : min a t ≤ p := (min_le_left _ _).trans hap
      have hn : ¬(p ≤ t ∧ t < a) := by rintro ⟨h1,h2⟩; linarith
      simp [recordFactor, recordPotential, hn, max_eq_left hmin, hp.ne']
    simp_rw [heq]
    simp [recordPotential, max_eq_left hap, hp.ne']
  · have hpa : p ≤ a := (lt_of_not_ge hap).le
    have heq : (fun t => recordFactor p a t * recordPotential p (min a t)) =
        (fun t => 1 + (Ici p).indicator (fun u => (2/p)*u-1) t +
          (Ici a).indicator (fun u => a/p-(2/p)*u) t) := by
      funext t
      by_cases htp : t < p
      · have hta : t < a := htp.trans_le hpa
        simp [recordFactor, recordPotential, htp, not_le.mpr htp, not_le.mpr hta,
          min_eq_right hta.le, max_eq_left htp.le, hp.ne', Set.indicator_of_notMem]
      · have hpt : p ≤ t := le_of_not_gt htp
        by_cases hta : t < a
        · simp [recordFactor, recordPotential, hpt, hta, not_le.mpr hta, min_eq_right hta.le,
            max_eq_right hpt, Set.indicator_of_mem]
          ring
        · have hat : a ≤ t := le_of_not_gt hta
          simp [recordFactor, recordPotential, hpt, hta, hat, min_eq_left hat,
            max_eq_right hpa, Set.indicator_of_mem]
    have hi : Integrable (fun t : ℝ => t) unitLaw := continuous_id.integrableOn_Icc
    have h₁ : Integrable ((Ici p).indicator (fun u => (2/p)*u-1)) unitLaw :=
      ((hi.const_mul _).sub (integrable_const _)).indicator measurableSet_Ici
    have h₂ : Integrable ((Ici a).indicator (fun u => a/p-(2/p)*u)) unitLaw :=
      ((integrable_const _).sub (hi.const_mul _)).indicator measurableSet_Ici
    have hadd := integral_add ((integrable_const 1).add h₁) h₂
    simp only [Pi.add_apply] at hadd
    rw [heq, hadd,
      integral_add (integrable_const 1) h₁, unit_integral_suffix _ p hp.le hp1,
      unit_integral_suffix _ a ha0 ha1]
    have hlin (c x y : ℝ) : IntervalIntegrable (fun t => c*t) volume x y :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hlin _ _ _) intervalIntegrable_const,
      intervalIntegral.integral_sub intervalIntegrable_const (hlin _ _ _)]
    rw [intervalIntegral.integral_const_mul (2/p) (fun x : ℝ => x),
      intervalIntegral.integral_const_mul (2/p) (fun x : ℝ => x)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      integral_id, recordPotential, max_eq_right hpa]
    field_simp
    ring

end SubmodularSecretary
end

/-! ## RecordWeight -/
section
/-! Rank-by-rank marked-record potential and its elementary bounds. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

noncomputable def recordWeight (p : ℝ) : (n : ℕ) → (Fin n → Bool) → ℝ → (Fin n → ℝ) → ℝ
  | 0, _, a, _ => recordPotential p a
  | n+1, marks, a, times =>
    if marks 0 then recordFactor p a (times 0) *
      recordWeight p n (Fin.tail marks) (min a (times 0)) (Fin.tail times)
    else recordWeight p n (Fin.tail marks) a (Fin.tail times)

noncomputable def rankRecordCount (p : ℝ) : (n : ℕ) → (Fin n → Bool) → ℝ → (Fin n → ℝ) → ℕ
  | 0, _, _, _ => 0
  | n+1, marks, a, times =>
    if marks 0 then (if p ≤ times 0 ∧ times 0 < a then 1 else 0) +
      rankRecordCount p n (Fin.tail marks) (min a (times 0)) (Fin.tail times)
    else rankRecordCount p n (Fin.tail marks) a (Fin.tail times)

theorem recordPotential_ge_one (p a : ℝ) (hp : 0 < p) : 1 ≤ recordPotential p a := by
  exact (le_div_iff₀ hp).mpr (by simpa using le_max_left p a)

theorem recordPotential_mono (p a b : ℝ) (hp : 0 ≤ p) (hab : a ≤ b) :
    recordPotential p a ≤ recordPotential p b :=
  div_le_div_of_nonneg_right (max_le_max_left p hab) hp

theorem recordFactor_bounds (p a t : ℝ) : 1 ≤ recordFactor p a t ∧ recordFactor p a t ≤ 2 := by
  unfold recordFactor
  split_ifs <;> norm_num

theorem recordWeight_bounds (p : ℝ) (hp : 0 < p) (n : ℕ) (marks : Fin n → Bool)
    (a : ℝ) (times : Fin n → ℝ) :
    1 ≤ recordWeight p n marks a times ∧ recordWeight p n marks a times ≤ (2 : ℝ)^n*recordPotential p a := by
  induction n generalizing a with
  | zero => simpa [recordWeight] using recordPotential_ge_one p a hp
  | succ n ih =>
    by_cases hm : marks 0 = true
    · simp only [recordWeight, hm, Bool.false_eq_true, ↓reduceIte]
      have h := ih (Fin.tail marks) (min a (times 0)) (Fin.tail times)
      have hb := recordFactor_bounds p a (times 0)
      have hpot := recordPotential_mono p (min a (times 0)) a hp.le (min_le_left _ _)
      refine ⟨by nlinarith, ?_⟩
      calc
        _ ≤ 2*((2 : ℝ)^n*recordPotential p (min a (times 0))) := mul_le_mul hb.2 h.2 (by linarith) (by norm_num)
        _ ≤ 2*((2 : ℝ)^n*recordPotential p a) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · simp only [recordWeight, hm, Bool.false_eq_true, ↓reduceIte]
      have h := ih (Fin.tail marks) a (Fin.tail times)
      refine ⟨h.1, h.2.trans ?_⟩
      have hpot := recordPotential_ge_one p a hp
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n]

/-- The terminal potential is at least one, so it dominates the record MGF. -/
theorem rankRecordCount_weight_le (p : ℝ) (hp : 0 < p) (n : ℕ) (marks : Fin n → Bool)
    (a : ℝ) (times : Fin n → ℝ) :
    (2 : ℝ)^(rankRecordCount p n marks a times) ≤ recordWeight p n marks a times := by
  induction n generalizing a with
  | zero => simpa [rankRecordCount, recordWeight] using recordPotential_ge_one p a hp
  | succ n ih =>
    by_cases hm : marks 0 = true
    · simp only [recordWeight, rankRecordCount, hm, Bool.false_eq_true, ↓reduceIte]
      have h := ih (Fin.tail marks) (min a (times 0)) (Fin.tail times)
      unfold recordFactor
      split_ifs
      · simpa [pow_succ, pow_add, mul_comm] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
      · simpa using h
    · simpa only [recordWeight, rankRecordCount, hm, Bool.false_eq_true, ↓reduceIte] using ih (Fin.tail marks) a (Fin.tail times)

theorem recordWeight_measurable {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) :
    ∀ (n : ℕ) (marks : Fin n → Bool) (a : Ω → ℝ) (times : Ω → Fin n → ℝ),
      Measurable a → (∀ i, Measurable (fun ω => times ω i)) →
      Measurable (fun ω => recordWeight p n marks (a ω) (times ω))
  | 0, marks, a, times, ha, ht => by
    exact (measurable_const.max ha).div_const p
  | n+1, marks, a, times, ha, ht => by
    by_cases hm : marks 0 = true
    · simp only [recordWeight, hm, Bool.false_eq_true, ↓reduceIte]
      apply Measurable.mul
      · exact Measurable.ite ((measurableSet_le measurable_const (ht 0)).inter
          (measurableSet_lt (ht 0) ha)) measurable_const measurable_const
      · exact recordWeight_measurable p n (Fin.tail marks) _ _ (ha.min (ht 0)) (fun i => ht i.succ)
    · simpa only [recordWeight, hm, Bool.false_eq_true, ↓reduceIte] using
        recordWeight_measurable p n (Fin.tail marks) a (fun ω => Fin.tail (times ω)) ha (fun i => ht i.succ)

theorem recordWeight_integrable (p : ℝ) (hp : 0 < p) (n : ℕ) (marks : Fin n → Bool) (a : ℝ) :
    Integrable (recordWeight p n marks a) (uniformClocks n) := by
  haveI : IsProbabilityMeasure (uniformClocks n) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin n => unitLaw))
    infer_instance
  have hm := recordWeight_measurable p n marks (fun _ : Fin n → ℝ => a) id measurable_const
    (fun i => measurable_pi_apply i)
  apply Integrable.of_bound hm.aestronglyMeasurable ((2 : ℝ)^n*recordPotential p a)
  filter_upwards with times
  have hb := recordWeight_bounds p hp n marks a times
  change ‖recordWeight p n marks a times‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ recordWeight p n marks a times)]
  exact hb.2

end SubmodularSecretary
end

/-! ## RecordMoments -/
section
/-! The marked-record moment is obtained directly from independent timestamps,
for every fixed set of marks. -/
namespace SubmodularSecretary
open MeasureTheory
open scoped Classical

theorem recordWeight_uniform_moment (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∀ (n : ℕ) (marks : Fin n → Bool) (a : ℝ), 0 ≤ a → a ≤ 1 →
      (∫ times, recordWeight p n marks a times ∂uniformClocks n) = recordPotential p a := by
  intro n
  induction n with
  | zero => intro marks a ha0 ha1; simp [recordWeight]
  | succ n ih =>
    intro marks a ha0 ha1
    rw [uniform_integral_cons n _ (recordWeight_integrable p hp (n+1) marks a)]
    by_cases hm : marks 0 = true
    · calc
        _ = ∫ t, recordFactor p a t * recordPotential p (min a t) ∂unitLaw := by
          apply integral_congr_ae
          have hae : ∀ᵐ t ∂unitLaw, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
          filter_upwards [hae] with t ht
          simp only [recordWeight, Fin.cons_zero, Fin.tail_cons, hm, Bool.false_eq_true, ↓reduceIte]
          rw [integral_const_mul]
          rw [ih (Fin.tail marks) (min a t) (le_min ha0 ht.1) ((min_le_left _ _).trans ha1)]
        _ = _ := unit_record_potential p a hp hp1 ha0 ha1
    · simp only [recordWeight, Fin.cons_zero, Fin.tail_cons, hm, Bool.false_eq_true, ↓reduceIte,
        ih (Fin.tail marks) a ha0 ha1, integral_const, probReal_univ, smul_eq_mul, one_mul]

theorem rankRecordCount_measurable {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) :
    ∀ (n : ℕ) (marks : Fin n → Bool) (a : Ω → ℝ) (times : Ω → Fin n → ℝ),
      Measurable a → (∀ i, Measurable (fun ω => times ω i)) →
      Measurable (fun ω => rankRecordCount p n marks (a ω) (times ω))
  | 0, marks, a, times, ha, ht => measurable_const
  | n+1, marks, a, times, ha, ht => by
    by_cases hm : marks 0 = true
    · simp only [rankRecordCount, hm, Bool.false_eq_true, ↓reduceIte]
      apply Measurable.add
      · exact Measurable.ite ((measurableSet_le measurable_const (ht 0)).inter
          (measurableSet_lt (ht 0) ha)) measurable_const measurable_const
      · exact rankRecordCount_measurable p n (Fin.tail marks) _ _ (ha.min (ht 0)) (fun i => ht i.succ)
    · simpa only [rankRecordCount, hm, Bool.false_eq_true, ↓reduceIte] using
        rankRecordCount_measurable p n (Fin.tail marks) a (fun ω => Fin.tail (times ω)) ha (fun i => ht i.succ)

theorem rankRecordCount_le (p : ℝ) (n : ℕ) (marks : Fin n → Bool) (a : ℝ) (times : Fin n → ℝ) :
    rankRecordCount p n marks a times ≤ n := by
  induction n generalizing a with
  | zero => simp [rankRecordCount]
  | succ n ih =>
    have h₁ := ih (Fin.tail marks) (min a (times 0)) (Fin.tail times)
    have h₂ := ih (Fin.tail marks) a (Fin.tail times)
    simp only [rankRecordCount]
    split_ifs <;> omega

theorem rankRecordCount_mgf_integrable (p : ℝ) (n : ℕ) (marks : Fin n → Bool) (a : ℝ) :
    Integrable (fun times => (2 : ℝ)^rankRecordCount p n marks a times) (uniformClocks n) := by
  have hm := rankRecordCount_measurable p n marks (fun _ : Fin n → ℝ => a) id measurable_const
    (fun i => measurable_pi_apply i)
  have hm' : Measurable (fun times => (2 : ℝ)^rankRecordCount p n marks a times) :=
    (show Measurable (fun j : ℕ => (2 : ℝ)^j) from Measurable.of_discrete).comp hm
  apply Integrable.of_bound hm'.aestronglyMeasurable ((2 : ℝ)^n)
  filter_upwards with times
  change ‖(2 : ℝ)^rankRecordCount p n marks a times‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (rankRecordCount_le p n marks a times)

/-- The second moment input to Lemma 4.5, conditional on any fixed marks,
proved without a random-permutation record law. -/
theorem marked_record_mgf (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (n : ℕ) (marks : Fin n → Bool) :
    (∫ times, (2 : ℝ)^rankRecordCount p n marks 1 times ∂uniformClocks n) ≤ 1/p := by
  have h := integral_mono (rankRecordCount_mgf_integrable p n marks 1)
    (recordWeight_integrable p hp n marks 1) (rankRecordCount_weight_le p hp n marks 1)
  rw [recordWeight_uniform_moment p hp hp1 n marks 1 (by norm_num) le_rfl] at h
  simpa only [recordPotential, max_eq_right hp1] using h

end SubmodularSecretary
end

/-! ## RankRecords -/
section
/-! Deterministic rank-counting bridge. Ranks are ordered from larger to
smaller singleton values; equal values may be ordered arbitrarily. -/
namespace SubmodularSecretary
open Finset
open scoped Classical

/-- A selected item contributes a rank record if it is marked, arrives after
sampling, and precedes every marked item of higher rank. -/
theorem selected_le_rankRecordCount (p : ℝ) :
    ∀ (n : ℕ) (marks selected : Fin n → Bool) (a : ℝ) (times : Fin n → ℝ),
      (∀ i, selected i = true → marks i = true ∧ p ≤ times i ∧ times i < a ∧
        ∀ j, j < i → marks j = true → times i < times j) →
      (∑ i, if selected i then 1 else 0) ≤ rankRecordCount p n marks a times
  | 0, marks, selected, a, times, h => by simp [rankRecordCount]
  | n+1, marks, selected, a, times, h => by
    rw [Fin.sum_univ_succ]
    by_cases hm : marks 0 = true
    · simp only [rankRecordCount, hm, ↓reduceIte]
      have ht : ∀ i, Fin.tail selected i = true → Fin.tail marks i = true ∧
          p ≤ Fin.tail times i ∧ Fin.tail times i < min a (times 0) ∧
          ∀ j, j < i → Fin.tail marks j = true → Fin.tail times i < Fin.tail times j := by
        intro i hi
        have hh := h i.succ hi
        refine ⟨hh.1, hh.2.1, lt_min hh.2.2.1 (hh.2.2.2 0 (by change (0 : ℕ) < i.val+1; omega) hm), ?_⟩
        intro j hj hjm
        exact hh.2.2.2 j.succ (Fin.succ_lt_succ_iff.mpr hj) hjm
      have ih := selected_le_rankRecordCount p n (Fin.tail marks) (Fin.tail selected)
        (min a (times 0)) (Fin.tail times) ht
      have hhead : (if selected 0 then 1 else 0) ≤ (if p ≤ times 0 ∧ times 0 < a then 1 else 0) := by
        by_cases hs : selected 0 = true
        · simp [hs, (h 0 hs).2.1, (h 0 hs).2.2.1]
        · simp [hs]
      exact Nat.add_le_add hhead ih
    · have hs : selected 0 ≠ true := fun hs => hm (h 0 hs).1
      simp only [rankRecordCount, hm, hs, Bool.false_eq_true, ↓reduceIte, zero_add]
      apply selected_le_rankRecordCount p n (Fin.tail marks) (Fin.tail selected) a (Fin.tail times)
      intro i hi
      have hh := h i.succ hi
      refine ⟨hh.1, hh.2.1, hh.2.2.1, ?_⟩
      intro j hj hjm
      exact hh.2.2.2 j.succ (Fin.succ_lt_succ_iff.mpr hj) hjm

/-- Strict value records in arrival order are a subset of the rank records.
The strict comparison is exactly the candidate rule; ties in value cause no
problem. Timestamp ties are excluded here and later discarded almost surely. -/
theorem value_records_le_rank_records (p : ℝ) (n : ℕ) (marks selected : Fin n → Bool)
    (value times : Fin n → ℝ)
    (horder : Antitone value) (hinj : Function.Injective times)
    (hselected : ∀ i, selected i = true → marks i = true ∧ p ≤ times i ∧ times i < 1 ∧
      ∀ j, marks j = true → times j < times i → value j < value i) :
    (∑ i, if selected i then 1 else 0) ≤ rankRecordCount p n marks 1 times := by
  apply selected_le_rankRecordCount
  intro i hi
  have h := hselected i hi
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro j hj hjm
  have hne : times i ≠ times j := fun he => (ne_of_gt hj) (hinj he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exact False.elim ((not_lt_of_ge (horder hj.le)) (h.2.2.2 j hjm hgt))

end SubmodularSecretary
end

/-! ## ChronologicalRecords -/
section
/-! Chronological marked candidates are dominated by the rank records whose
uniform-timestamp moment was proved in RecordMoments. -/
namespace SubmodularSecretary
open Finset
open scoped Classical

theorem marked_candidates_le_rank_records {n : ℕ} (p : ℝ) (value times : Fin n → ℝ)
    (marks : Fin n → Bool) (best : ℝ) (e : Equiv.Perm (Fin n))
    (horder : Antitone (value ∘ e)) (hinj : Function.Injective times)
    (ht : ∀ i, times i < 1) :
    ((candidateLabels p value times marks best (timedArrivals univ times)).filter marks).length ≤
      rankRecordCount p n (marks ∘ e) 1 (times ∘ e) := by
  let c := candidateLabels p value times marks best (timedArrivals univ times)
  let r := c.filter marks
  have hc : c.Nodup := (timedArrivals_nodup univ times).sublist
    (candidateLabels_sublist p value times marks best (timedArrivals univ times))
  have hr : r.Nodup := hc.filter marks
  let selected : Fin n → Bool := fun i => decide (e i ∈ r)
  have hcount : (∑ i, if selected i then (1 : ℕ) else 0) = r.length := by
    simp only [selected, decide_eq_true_eq]
    rw [Equiv.sum_comp e (fun i => if i ∈ r then (1 : ℕ) else 0)]
    have hs : univ.filter (fun i => i ∈ r) = r.toFinset := by ext i; simp
    simpa only [sum_boole, hs, Nat.cast_id] using List.toFinset_card_of_nodup hr
  rw [← hcount]
  apply value_records_le_rank_records p n (marks ∘ e) selected (value ∘ e) (times ∘ e)
    horder (hinj.comp e.injective)
  intro i hi
  have hmem : e i ∈ r := of_decide_eq_true hi
  have hm := List.mem_filter.mp hmem
  have hv := candidateLabels_value p value times marks best (timedArrivals univ times) (e i) hm.1
  refine ⟨hm.2, hv.1, ht (e i), ?_⟩
  intro j hjm hjt
  exact candidateLabels_record p value times marks best (timedArrivals univ times)
    (timedArrivals_sorted univ times) (e i) hm.1 (e j) (by simp) hjm hjt

end SubmodularSecretary
end

/-! ## CandidateIntegrability -/
section
namespace SubmodularSecretary
open MeasureTheory

theorem chronological_function_integrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] (p : ℝ) (value : Fin n → ℝ)
    (times : Ω → Fin n → ℝ) (marks : Ω → Fin n → Bool)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hm : ∀ i, Measurable (fun ω => marks ω i))
    (g : ℕ × ℕ → ℝ) :
    Integrable (fun ω => g (chronologicalCounts p value (times ω) (marks ω))) ν := by
  apply bounded_natPair_integrable ν _ (measurable_chronologicalCounts p value times marks ht hm) n _ g
  intro ω
  have h := chronologicalCounts_bounds p value (times ω) (marks ω)
  exact ⟨h.2, h.1.trans h.2⟩

end SubmodularSecretary
end

/-! ## ExecutedRecordMoments -/
section
/-! The record exponential moment for chronological marked candidates,
under independent fixed-element timestamps. -/
namespace SubmodularSecretary
open MeasureTheory

theorem chronological_record_moment {n : ℕ} (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (value : Fin n → ℝ) (marks : Fin n → Bool) :
    (∫ times, (2 : ℝ)^(chronologicalCounts p value times marks).2 ∂uniformClocks n) ≤ 1/p := by
  obtain ⟨e,he⟩ := exists_value_ranking value
  have hC := chronological_function_integrable (uniformClocks n) p value id (fun _ => marks)
    (fun i => measurable_pi_apply i) (fun _ => measurable_const) (fun c => (2 : ℝ)^c.2)
  have hR := (uniform_reindex_preserving e).integrable_comp_of_integrable
    (rankRecordCount_mgf_integrable p n (marks ∘ e) 1)
  have hpoint : ∀ᵐ times ∂uniformClocks n,
      (2 : ℝ)^(chronologicalCounts p value times marks).2 ≤
        (2 : ℝ)^rankRecordCount p n (marks ∘ e) 1 (times ∘ e) := by
    filter_upwards [uniform_timestamps_distinct n, uniform_timestamps_interior n] with times hinj ht
    apply pow_le_pow_right₀ (by norm_num)
    exact marked_candidates_le_rank_records p value times marks 0 e he hinj (fun i => (ht i).2)
  have h := integral_mono_ae hC hR hpoint
  have heq := uniform_integral_reindex e (fun times => (2 : ℝ)^rankRecordCount p n (marks ∘ e) 1 times)
  change (∫ times, (2 : ℝ)^(chronologicalCounts p value times marks).2 ∂uniformClocks n) ≤
    (∫ times, (2 : ℝ)^rankRecordCount p n (marks ∘ e) 1 (times ∘ e) ∂uniformClocks n) at h
  rw [heq] at h
  exact h.trans (marked_record_mgf p hp hp1 n (marks ∘ e))

end SubmodularSecretary
end

/-! ## ResetTail -/
section
/-! Lemma 4.5's tail for the actual uncapped AttenuatedPricing execution.
The candidate moment integrates coins first; the record moment integrates
timestamps first. Both use the implementation's product probability law. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def pricingCandidateCounts {n : ℕ} (p q : ℝ) (value : Fin n → ℝ)
    (seed : PricingSeed n) : ℕ × ℕ :=
  chronologicalCounts p value seed.1 (privateMarks q seed.2)

theorem measurable_pricingCandidateCounts {n : ℕ} (p q : ℝ) (value : Fin n → ℝ) :
    Measurable (pricingCandidateCounts p q value) := by
  apply measurable_chronologicalCounts p value Prod.fst (fun seed => privateMarks q seed.2)
  · intro i; fun_prop
  · intro i
    exact (measurable_private_mark q).comp ((measurable_pi_apply i).comp measurable_snd)

theorem pricingCandidate_function_integrable {n : ℕ} (p q : ℝ) (value : Fin n → ℝ)
    (g : ℕ × ℕ → ℝ) : Integrable (fun seed => g (pricingCandidateCounts p q value seed)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  apply bounded_natPair_integrable (pricingLaw n) _ (measurable_pricingCandidateCounts p q value) n _ g
  intro seed
  have h := chronologicalCounts_bounds p value seed.1 (privateMarks q seed.2)
  exact ⟨h.2, h.1.trans h.2⟩

theorem pricing_candidate_moment {n : ℕ} (p q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (value : Fin n → ℝ) :
    (∫ seed, Real.exp ((5*q/8)*(pricingCandidateCounts p q value seed).1-
      (pricingCandidateCounts p q value seed).2) ∂pricingLaw n) ≤ 1 := by
  have hi := pricingCandidate_function_integrable p q value (fun c => Real.exp ((5*q/8)*c.1-c.2))
  change Integrable _ ((uniformClocks n).prod (uniformClocks n)) at hi
  change (∫ seed, Real.exp ((5*q/8)*(pricingCandidateCounts p q value seed).1-
      (pricingCandidateCounts p q value seed).2) ∂(uniformClocks n).prod (uniformClocks n)) ≤ 1
  rw [integral_prod _ hi]
  have h := integral_mono hi.integral_prod_left (integrable_const (1 : ℝ))
    (fun times => chronological_candidate_moment p q hq0 hq1 value times)
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

theorem pricing_record_moment {n : ℕ} (p q : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (value : Fin n → ℝ) :
    (∫ seed, (2 : ℝ)^(pricingCandidateCounts p q value seed).2 ∂pricingLaw n) ≤ 1/p := by
  have hi := pricingCandidate_function_integrable p q value (fun c => (2 : ℝ)^c.2)
  change Integrable _ ((uniformClocks n).prod (uniformClocks n)) at hi
  change (∫ seed, (2 : ℝ)^(pricingCandidateCounts p q value seed).2
    ∂(uniformClocks n).prod (uniformClocks n)) ≤ 1/p
  rw [integral_prod_symm _ hi]
  have h := integral_mono hi.integral_prod_right (integrable_const (1/p))
    (fun coins => chronological_record_moment p hp hp1 value (privateMarks q coins))
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h

/-- The source's reset tail, with no distributional or moment premises. -/
theorem pricing_reset_tail (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) (j : ℕ) :
    pricingResetTail n k j f ≤ Real.exp (-(j : ℝ)/(8*Real.exp 1)) +
      (k : ℝ)*(2 : ℝ)^(-(j : ℝ)/(2*Real.exp 1)) := by
  haveI := pricingLaw_probability n
  let p := sampleCutoff k
  let q := Real.exp (-1)
  let value : Fin n → ℝ := fun i => f {i}
  let X := pricingCandidateCounts p q value
  have hp : 0 < p := by dsimp [p, sampleCutoff]; positivity
  have hp1 : p ≤ 1 := (sampleCutoff_lt_one k hk).le
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have h := candidate_tail_of_moments (pricingLaw n) (pricingResetCount n k f)
    (fun seed => (X seed).1) (fun seed => (X seed).2)
    (measurable_pricingResetCount n k f)
    (pricingResetCount_le_candidates n k hk f) q (1/p) hq
    (pricingCandidate_function_integrable p q value (fun c => Real.exp ((5*q/8)*c.1-c.2)))
    (pricingCandidate_function_integrable p q value (fun c => (2 : ℝ)^c.2))
    (pricing_candidate_moment p q hq hq1 value) (pricing_record_moment p q hp hp1 value) j
  have hpInv : 1/p = (k : ℝ) := by simp [p, sampleCutoff]
  have heq (d : ℝ) : -q*j/d = -(j : ℝ)/(d*Real.exp 1) := by
    dsimp [q]
    rw [Real.exp_neg]
    ring
  change pricingResetTail n k j f ≤ _ at h
  simpa only [hpInv, heq 8, heq 2] using h

end SubmodularSecretary
end

/-! ## FiniteError -/
section
/-! Explicit finite-error arithmetic for Theorem 3.1. A slightly looser
intermediate price constant still gives the paper's stated constant 200. -/
namespace SubmodularSecretary

theorem logBudget_ge_half (k : ℕ) (hk : 1 ≤ k) : (1 : ℝ)/2 ≤ logBudget k := by
  have h : Real.log 2 ≤ logBudget k :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ k+1 by omega))
  have htwo := Real.log_two_gt_d9
  linarith

theorem epochWidth_le_budget_add_one (k : ℕ) (hk : 1 ≤ k) : (epochWidth k : ℝ) ≤ k+1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : Real.sqrt k ≤ k := (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (k : ℝ))
  dsimp [epochWidth]
  linarith

theorem resetAllowance_le (k : ℕ) (hk : 1 ≤ k) : (resetAllowance k : ℝ) ≤ 200*logBudget k+1 := by
  have hL := logBudget_ge_half k hk
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 200*logBudget k)).le

theorem priceLambda_mul_width (k : ℕ) (hk : 1 ≤ k) :
    priceLambda k * epochWidth k = 4*logBudget k := by
  have hb : (epochWidth k : ℝ) ≠ 0 := by exact_mod_cast (epochWidth_pos k hk).ne'
  exact div_mul_cancel₀ _ hb

theorem epoch_initial_decay (k : ℕ) (hk : 1 ≤ k) :
    Real.exp (-priceLambda k * epochWidth k) = 1/(k+1 : ℝ)^4 := by
  rw [neg_mul, priceLambda_mul_width k hk, Real.exp_neg]
  have he : Real.exp (4*logBudget k) = (k+1 : ℝ)^4 := by
    rw [show (4 : ℝ)*logBudget k = (4 : ℕ)*logBudget k by norm_num,
      Real.exp_nat_mul]
    rw [logBudget, Real.exp_log (by positivity)]
  rw [he, one_div]

theorem price_reset_error_le (k : ℕ) (hk : 1 ≤ k) (d : ℝ)
    (hd : d ≤ resetAllowance k+32) :
    (d+1)*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1) ≤
      67/(k+1 : ℝ)^3 := by
  have hL := logBudget_ge_half k hk
  have hm := resetAllowance_le k hk
  have hb := epochWidth_le_budget_add_one k hk
  have hb0 : (0 : ℝ) ≤ epochWidth k := Nat.cast_nonneg _
  have hlam := priceLambda_pos k hk
  have hden : priceLambda k ≤ Real.exp (priceLambda k)-1 := by
    have h := Real.add_one_le_exp (priceLambda k)
    linarith
  have hden0 : 0 < Real.exp (priceLambda k)-1 := hlam.trans_le hden
  have hD : d+1 ≤ 67*(epochWidth k : ℝ)*(Real.exp (priceLambda k)-1) := by
    have hlb := priceLambda_mul_width k hk
    have hmul := mul_le_mul_of_nonneg_left hden (show 0 ≤ 67*(epochWidth k : ℝ) by positivity)
    nlinarith
  have hK : (0 : ℝ) < k+1 := by positivity
  rw [epoch_initial_decay k hk]
  calc
    _ ≤ (67*(epochWidth k : ℝ)*(Real.exp (priceLambda k)-1))*(1/(k+1 : ℝ)^4)/
        (Real.exp (priceLambda k)-1) := by gcongr
    _ = 67*(epochWidth k : ℝ)/(k+1 : ℝ)^4 := by field_simp <;> ring
    _ ≤ 67*(k+1 : ℝ)/(k+1 : ℝ)^4 := by gcongr
    _ = 67/(k+1 : ℝ)^3 := by field_simp <;> ring

theorem cap_reset_error_le (k : ℕ) (hk : 1 ≤ k) (r : ℝ)
    (hr : r ≤ 32/(k+1 : ℝ)^9) :
    (epochWidth k+2)*r ≤ 96/(k+1 : ℝ)^3 := by
  have hb := epochWidth_le_budget_add_one k hk
  have hK : (0 : ℝ) < k+1 := by positivity
  have hK1 : (1 : ℝ) ≤ k+1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hb' : (epochWidth k : ℝ)+2 ≤ 3*(k+1) := by linarith
  calc
    _ ≤ ((epochWidth k : ℝ)+2)*(32/(k+1 : ℝ)^9) := by gcongr
    _ ≤ (3*(k+1 : ℝ))*(32/(k+1 : ℝ)^9) := by gcongr
    _ = 96/(k+1 : ℝ)^8 := by field_simp <;> ring
    _ ≤ 96/(k+1 : ℝ)^3 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hK1 (by norm_num))

/-- Once Lemma 4.5 supplies its two moments, all reset and truncation errors
fit the explicit error stated in Theorem 3.1. -/
theorem finite_error_le_200 (k : ℕ) (hk : 1 ≤ k) (d r : ℝ)
    (hd : d ≤ resetAllowance k+32) (hr : r ≤ 32/(k+1 : ℝ)^9) :
    (d+1)*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1) +
      (epochWidth k+2)*r ≤ 200/(k+1 : ℝ)^3 := by
  have hp := price_reset_error_le k hk d hd
  have hc := cap_reset_error_le k hk r hr
  have h := add_le_add hp hc
  calc
    _ ≤ 67/(k+1 : ℝ)^3 + 96/(k+1 : ℝ)^3 := h
    _ = 163/(k+1 : ℝ)^3 := by ring
    _ ≤ 200/(k+1 : ℝ)^3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end SubmodularSecretary
end

/-! ## ResetNumerics -/
section
/-! Explicit geometric-series constants used in Lemma 4.5. -/
namespace SubmodularSecretary

theorem exponential_geometric_denominator (d : ℝ) (hd : 0 < d) :
    1/(1-Real.exp (-d)) ≤ 1+1/d := by
  have he : Real.exp (-d) ≤ 1/(1+d) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by linarith)
    linarith [Real.add_one_le_exp d]
  have hg : d/(1+d) ≤ 1-Real.exp (-d) := by
    have heq : d/(1+d) = 1-1/(1+d) := by field_simp; ring
    rw [heq]
    linarith
  calc
    _ ≤ 1/(d/(1+d)) := one_div_le_one_div_of_le (by positivity) hg
    _ = 1+1/d := by field_simp; ring

theorem first_geometric_denominator :
    1/(1-Real.exp (-(1/(8*Real.exp 1)))) ≤ 23 := by
  have h := exponential_geometric_denominator (1/(8*Real.exp 1)) (by positivity)
  have he := Real.exp_one_lt_d9
  apply h.trans
  simp only [one_div_div, div_one]
  linarith

theorem second_geometric_denominator :
    1/(1-Real.exp (-(Real.log 2/(2*Real.exp 1)))) ≤ 9 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := exponential_geometric_denominator (Real.log 2/(2*Real.exp 1)) (by positivity)
  have hfrac : 1+1/(Real.log 2/(2*Real.exp 1)) ≤ 9 := by
    rw [one_div_div]
    have he := Real.exp_one_lt_d9
    have hl := Real.log_two_gt_d9
    have hh : 2*Real.exp 1 / Real.log 2 ≤ 8 := (div_le_iff₀ hlog).mpr (by linarith)
    linarith
  exact h.trans hfrac

theorem reset_decay_power (k a : ℕ) (hk : 1 ≤ k) (d : ℝ) (hd : 0 ≤ d)
    (ha : (a : ℝ) ≤ 200*d) :
    (Real.exp (-d))^(resetAllowance k) ≤ 1/((k : ℝ)+1)^a := by
  have hL : 0 ≤ logBudget k := (logBudget_ge_half k hk).trans' (by norm_num)
  have hm : 200*logBudget k ≤ (resetAllowance k : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_left hm hd
  have hamul := mul_le_mul_of_nonneg_right ha hL
  have h := Real.exp_le_exp.mpr
    (show (resetAllowance k : ℝ)*(-d) ≤ -(a : ℝ)*logBudget k by nlinarith)
  rw [Real.exp_nat_mul] at h
  have heq : Real.exp (-(a : ℝ)*logBudget k) = 1/((k : ℝ)+1)^a := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul]
    simp only [logBudget, Real.exp_log (by positivity : (0 : ℝ) < k+1), one_div]
  rwa [heq] at h

theorem first_reset_decay (k : ℕ) (hk : 1 ≤ k) :
    (Real.exp (-(1/(8*Real.exp 1))))^(resetAllowance k) ≤ 1/((k : ℝ)+1)^9 := by
  apply reset_decay_power k 9 hk _ (by positivity)
  have he := Real.exp_one_lt_d9
  rw [mul_one_div]
  apply (le_div_iff₀ (show 0 < 8*Real.exp 1 by positivity)).mpr
  norm_num
  linarith

theorem second_reset_decay (k : ℕ) (hk : 1 ≤ k) :
    (Real.exp (-(Real.log 2/(2*Real.exp 1))))^(resetAllowance k) ≤ 1/((k : ℝ)+1)^25 := by
  apply reset_decay_power k 25 hk _ (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
  have he := Real.exp_one_lt_d9
  have hl := Real.log_two_gt_d9
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (show 0 < 2*Real.exp 1 by positivity)).mpr
  norm_num
  linarith

end SubmodularSecretary
end

/-! ## ResetMoments -/
section
/-! The explicit reset moments in Lemma 4.5. -/
namespace SubmodularSecretary
open MeasureTheory

theorem pricingStop_positive_budget_two (k : ℕ) (hk : 1 ≤ k) (hT : 0 < pricingStop k) : 2 ≤ k := by
  by_contra h
  have hk1 : k = 1 := by omega
  have hb : (1 : ℝ) ≤ epochWidth k := by exact_mod_cast epochWidth_pos k hk
  have hm : (0 : ℝ) ≤ resetAllowance k := by positivity
  have hν := priceNu_ge_one k hk
  have hd : 0 < priceNu k * (k : ℝ) := by positivity
  have hn : 0 < (k : ℝ) - (resetAllowance k+1)*(epochWidth k+1)-resetAllowance k := by
    have h := (lt_div_iff₀ hd).mp hT
    simpa only [zero_mul] using h
  norm_num [hk1] at hn hb
  nlinarith

theorem pricing_reset_excess_geometric (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    pricingExpectedResetExcess n k f ≤
      (Real.exp (-(1/(8*Real.exp 1))))^(resetAllowance k)/(1-Real.exp (-(1/(8*Real.exp 1)))) +
      k*(Real.exp (-(Real.log 2/(2*Real.exp 1))))^(resetAllowance k)/(1-Real.exp (-(Real.log 2/(2*Real.exp 1)))) := by
  haveI := pricingLaw_probability n
  apply geometric_excess_bound (pricingLaw n) (pricingResetCount n k f)
    (measurable_pricingResetCount n k f) (resetAllowance k) n (pricingResetCount_le n k f)
    _ _ (k : ℝ) (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
    (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (Real.log_pos (by norm_num)) (by positivity))))
    (by positivity)
  intro j hj
  have h := pricing_reset_tail n k hk f j
  have hx : (Real.exp (-(1/(8*Real.exp 1))))^j = Real.exp (-(j : ℝ)/(8*Real.exp 1)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hy : (Real.exp (-(Real.log 2/(2*Real.exp 1))))^j = (2 : ℝ)^(-(j : ℝ)/(2*Real.exp 1)) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  simpa only [hx,hy,pricingResetTail] using h

/-- The quantitative excess moment in Lemma 4.5. -/
theorem pricing_reset_excess_bound (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    pricingExpectedResetExcess n k f ≤ 32/((k : ℝ)+1)^9 := by
  let K : ℝ := k+1
  let a := Real.exp (-(1/(8*Real.exp 1)))
  let b := Real.exp (-(Real.log 2/(2*Real.exp 1)))
  have hK : 1 ≤ K := by dsimp [K]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hKpos : 0 < K := by linarith
  have ha : 0 < 1-a := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hb : 0 < 1-b := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (Real.log_pos (by norm_num)) (by positivity))))
  have hfirst : a^(resetAllowance k)/(1-a) ≤ 23/K^9 := by
    calc
      _ = a^(resetAllowance k)*(1/(1-a)) := by ring
      _ ≤ (1/K^9)*23 := mul_le_mul (first_reset_decay k (by omega))
        first_geometric_denominator (by positivity) (by positivity)
      _ = _ := by ring
  have hsecond : (k : ℝ)*b^(resetAllowance k)/(1-b) ≤ 9/K^9 := by
    have hratio : (k : ℝ)/K^25 ≤ 1/K^9 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hx : (k : ℝ)*K^9 ≤ K^10 := by
        calc
          _ ≤ K*K^9 := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (by positivity)
          _ = _ := by ring
      have hy : K^10 ≤ K^25 := pow_le_pow_right₀ hK (by omega)
      simpa only [one_mul] using hx.trans hy
    calc
      _ = (k : ℝ)*(b^(resetAllowance k)*(1/(1-b))) := by ring
      _ ≤ (k : ℝ)*((1/K^25)*9) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (second_reset_decay k (by omega)) second_geometric_denominator
          (by positivity) (by positivity)
      _ = 9*((k : ℝ)/K^25) := by ring
      _ ≤ 9*(1/K^9) := mul_le_mul_of_nonneg_left hratio (by norm_num)
      _ = _ := by ring
  have h := pricing_reset_excess_geometric n k hk f
  calc
    _ ≤ a^(resetAllowance k)/(1-a)+(k : ℝ)*b^(resetAllowance k)/(1-b) := h
    _ ≤ 23/K^9+9/K^9 := add_le_add hfirst hsecond
    _ = 32/((k : ℝ)+1)^9 := by dsimp [K]; ring

theorem pricing_expected_resets_le_excess (n k : ℕ) (f : Objective n) :
    pricingExpectedResets n k f ≤ resetAllowance k + pricingExpectedResetExcess n k f := by
  haveI := pricingLaw_probability n
  have hi := pricingResetIntegrable n k f
  have h := integral_mono hi.1 ((integrable_const (resetAllowance k : ℝ)).add hi.2.1)
    (fun seed => show (pricingResetCount n k f seed : ℝ) ≤
      resetAllowance k + max ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0 by
        have hh := le_max_left ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0
        linarith)
  simpa only [Pi.add_apply, integral_add (integrable_const _) hi.2.1, integral_const,
    probReal_univ, smul_eq_mul, one_mul, pricingExpectedResets, pricingExpectedResetExcess] using h

theorem pricing_expected_resets_bound (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    pricingExpectedResets n k f ≤ resetAllowance k + 32 := by
  have he := pricing_reset_excess_bound n k hk f
  have hK : (1 : ℝ) ≤ ((k : ℝ)+1)^9 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hh : 32/((k : ℝ)+1)^9 ≤ 32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  exact (pricing_expected_resets_le_excess n k f).trans (add_le_add le_rfl (he.trans hh))

end SubmodularSecretary
end

/-! ## ExecutedCounts -/
section
/-! The epoch count bound for the actual uncapped run. -/
namespace SubmodularSecretary
open Finset

theorem coreFold_countBounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (times coins : Fin n → ℝ)
    (q : PricingCore n) (u : ℝ) (hq : CountBounds k q u)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale)
    (l : List (Fin n)) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (hbefore : ∀ i ∈ l, u ≤ countTime k (times i)) (hu : u ≤ pricingStop k) :
    CountBounds k (l.foldl (coreStep k f times coins) q) (pricingStop k) := by
  induction l generalizing q u with
  | nil => exact hq.mono k (by omega) q u (pricingStop k) hu
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hqi := hq.mono k (by omega) q u (countTime k (times i)) (hbefore i (by simp))
    have hstep := coreStep_countBounds k hk f hf hn times coins q i hv hM hqi
    simp only [List.foldl_cons]
    apply ih (q := coreStep k f times coins q i) (u := countTime k (times i)) hstep
      (coreStep_value k f times coins q i hv) (coreStep_scale_nonnegative k f hn times coins q i hM) hs.2
    · intro j hj
      exact countTime_mono k hk (hs.1 j hj)
    · exact countTime_le_stop k (times i)

theorem pricing_uncapped_count_bound (n k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (seed : PricingSeed n) :
    ((pricingUncappedOutput n k f seed).card : ℝ) ≤ priceNu k*k*pricingStop k+
      (pricingResetCount n k f seed+1)*(epochWidth k+1)+pricingResetCount n k f seed := by
  have hinit : CountBounds k (coreInitial f 0) 0 := by
    constructor <;> simp [coreInitial] <;> positivity
  have h := coreFold_countBounds k hk hT f hf hn seed.1 seed.2 (coreInitial f 0) 0 hinit rfl le_rfl
    (timedArrivals univ seed.1) (timedArrivals_sorted univ seed.1)
    (fun i hi => countTime_nonnegative k hT (seed.1 i)) hT
  rw [pricingResetCount_eq_core]
  change ((coreActiveRun k f 0 seed.1 seed.2 univ).1.accepted.card : ℝ) ≤ _
  change CountBounds k (coreActiveRun k f 0 seed.1 seed.2 univ) (pricingStop k) at h
  nlinarith [h.current,h.past]

theorem pricing_uncapped_count_excess (n k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (seed : PricingSeed n) :
    ((pricingUncappedOutput n k f seed).card : ℝ) ≤ k+
      (epochWidth k+2)*((pricingResetCount n k f seed : ℝ)-resetAllowance k) := by
  have hν := priceNu_ge_one k (by omega)
  have hd : priceNu k*(k : ℝ) ≠ 0 := by positivity
  apply Pricing.count_rearrangement _ k (epochWidth k) (resetAllowance k)
    (pricingResetCount n k f seed) (priceNu k) (pricingStop k)
  · unfold pricingStop
    exact mul_div_cancel₀ _ hd
  · exact pricing_uncapped_count_bound n k hk hT f hf hn seed

theorem pricing_cap_loss_by_resets (n k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (seed : PricingSeed n) :
    f (pricingUncappedOutput n k f seed)-f (pricingOutput n k f seed) ≤
      (epochWidth k+2)*max ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0*optimum k f := by
  have h := pricing_uncapped_count_excess n k hk hT f hf hn seed
  have hc := pricing_cap_loss n k (by omega) f hf hn seed
  have hW : 0 ≤ optimum k f := (hn ∅).trans (le_optimum k f ∅ (by simp))
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ hW
  have hm := le_max_left ((pricingResetCount n k f seed : ℝ)-resetAllowance k) 0
  by_cases hcard : k ≤ (pricingUncappedOutput n k f seed).card
  · rw [Nat.cast_sub hcard]
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ epochWidth k+2)]
  · rw [Nat.sub_eq_zero_of_le (by omega : (pricingUncappedOutput n k f seed).card ≤ k), Nat.cast_zero]
    positivity

end SubmodularSecretary
end

/-! ## CapExpectation -/
section
/-! Integrability of the uncapped output and the integrated hard-cap loss. -/
namespace SubmodularSecretary
open MeasureTheory

noncomputable def pricingExpectedUncappedValue (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ seed, f (pricingUncappedOutput n k f seed) ∂pricingLaw n

theorem measurable_pricingUncappedOutput (n k : ℕ) (f : Objective n) :
    Measurable (pricingUncappedOutput n k f) := by
  exact (measurable_coreActiveRun k f 0 Prod.fst Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) Finset.univ).current.accepted

theorem pricingUncappedValue_integrable (n k : ℕ) (f : Objective n) :
    Integrable (fun seed => f (pricingUncappedOutput n k f seed)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_pricingUncappedOutput n k f) f

theorem pricing_expected_cap_loss (n k : ℕ) (hk : 2 ≤ k) (hT : 0 ≤ pricingStop k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) :
    pricingExpectedUncappedValue n k f-pricingExpectedValue n k f ≤
      (epochWidth k+2)*pricingExpectedResetExcess n k f*optimum k f := by
  have hB := pricingUncappedValue_integrable n k f
  have hA := pricingAdmissible n k f
  have hR := (pricingResetIntegrable n k f).2.1
  have h := integral_mono (hB.sub hA) ((hR.const_mul (epochWidth k+2)).mul_const (optimum k f))
    (pricing_cap_loss_by_resets n k hk hT f hf hn)
  simpa only [Pi.sub_apply, integral_sub hB hA, integral_mul_const, integral_const_mul,
    pricingExpectedUncappedValue, pricingExpectedValue, pricingExpectedResetExcess] using h

end SubmodularSecretary
end

/-! ## ActualAssembly -/
section
/-! Assembly for the fixed-element timestamp model. The uncapped value
inequality is an explicit input to these algebraic lemmas; UncappedTheorem.lean
proves that input and both finite headline guarantees. -/
namespace SubmodularSecretary
open Finset

/-- The uncapped inequality after averaging over the initial sample.
Proved as `uncapped_value_bound` in UncappedTheorem.lean. -/
def UncappedValueBound (n k : ℕ) (f : Objective n) (μ : ℝ) : Prop :=
  optimum k f * ((1-sampleCutoff k) *
    (μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k)) -
    (pricingExpectedResets n k f+1)*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1)) ≤
    pricingExpectedUncappedValue n k f

theorem actual_reset_value_from_uncapped (n k : ℕ) (hk : 1 ≤ k) (hT : 0 < pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f) (μ : ℝ)
    (hvalue : UncappedValueBound n k f μ) :
    optimum k f * pricingAttenuationBound n k f μ ≤ pricingExpectedValue n k f := by
  have hk2 := pricingStop_positive_budget_two k hk hT
  have hcap := pricing_expected_cap_loss n k hk2 hT.le f hf hn
  unfold UncappedValueBound at hvalue
  unfold pricingAttenuationBound
  nlinarith

theorem actual_finite_value_from_uncapped (n k : ℕ) (hk : 1 ≤ k) (hT : 0 < pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f) (μ : ℝ)
    (hvalue : UncappedValueBound n k f μ) :
    optimum k f * ((1-sampleCutoff k) *
      (μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k))-
      200/(k+1 : ℝ)^3) ≤ pricingExpectedValue n k f := by
  have hk2 := pricingStop_positive_budget_two k hk hT
  have h := actual_reset_value_from_uncapped n k hk hT f hn hf μ hvalue
  have he := finite_error_le_200 k hk (pricingExpectedResets n k f) (pricingExpectedResetExcess n k f)
    (pricing_expected_resets_bound n k hk2 f) (pricing_reset_excess_bound n k hk2 f)
  have hW : 0 ≤ optimum k f := (hn ∅).trans (le_optimum k f ∅ (by simp))
  have heW := mul_le_mul_of_nonneg_left he hW
  unfold pricingAttenuationBound at h
  nlinarith

end SubmodularSecretary
end

/-! ## SampleExpectation -/
section
namespace SubmodularSecretary
open MeasureTheory Finset

noncomputable def sampleRun {n : ℕ} (k : ℕ) (f : Objective n) (flags : Fin n → ℝ) (seed : PricingSeed n) : PricingCore n :=
  postCoreRun k f (sampleScale f (sampleSet (sampleCutoff k) flags)) (univ \ sampleSet (sampleCutoff k) flags) seed

theorem pricing_timestamps_interior (n : ℕ) :
    ∀ᵐ seed ∂pricingLaw n, ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1 :=
  (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
    (uniform_timestamps_interior n)

/-- Exact averaging over the initial sample, for every integrable statistic of
the implemented uncapped execution. -/
theorem sample_average {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) (H : PricingCore n → ℝ)
    (hH : Integrable (fun seed : PricingSeed n => H (coreActiveRun k f 0 seed.1 seed.2 univ)) (pricingLaw n)) :
    Integrable (fun flags => ∫ seed, H (sampleRun k f flags seed) ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, H (sampleRun k f flags seed) ∂pricingLaw n ∂uniformClocks n) =
      ∫ seed, H (coreActiveRun k f 0 seed.1 seed.2 univ) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hp0 : 0 ≤ sampleCutoff k := le_of_lt (one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega)))
  have hp1 := (sampleCutoff_lt_one k hk).le
  let F := fun seed : PricingSeed n => H (coreActiveRun k f 0 seed.1 seed.2 univ)
  have hp := spliceSeed_preserving n (sampleCutoff k) hp0 hp1
  have hi : Integrable (fun x : (Fin n → ℝ) × PricingSeed n => F (spliceSeed (sampleCutoff k) x.1 x.2))
      ((uniformClocks n).prod (pricingLaw n)) := hp.integrable_comp_of_integrable hH
  have hinner (flags : Fin n → ℝ) :
      (∫ seed, F (spliceSeed (sampleCutoff k) flags seed) ∂pricingLaw n) =
        ∫ seed, H (sampleRun k f flags seed) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good n, pricing_timestamps_interior n] with seed hs ht
    change H (coreActiveRun k f 0 (spliceSeed (sampleCutoff k) flags seed).1 seed.2 univ) = _
    rw [splice_execution k hk f flags seed ht hs.1]
    rfl
  constructor
  · have h := hi.integral_prod_left
    simp_rw [hinner] at h
    exact h
  · calc
      _ = ∫ flags, ∫ seed, F (spliceSeed (sampleCutoff k) flags seed) ∂pricingLaw n ∂uniformClocks n := by
        simp_rw [hinner]
      _ = ∫ x, F (spliceSeed (sampleCutoff k) x.1 x.2) ∂(uniformClocks n).prod (pricingLaw n) :=
        (integral_prod _ hi).symm
      _ = _ := preserving_integral hp F hH.aestronglyMeasurable

theorem sample_value_average {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    Integrable (fun flags => ∫ seed, f (sampleRun k f flags seed).1.accepted ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, f (sampleRun k f flags seed).1.accepted ∂pricingLaw n ∂uniformClocks n) =
      pricingExpectedUncappedValue n k f :=
  sample_average k hk f (fun q => f q.1.accepted) (pricingUncappedValue_integrable n k f)

theorem sample_resets_average {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    Integrable (fun flags => ∫ seed, ((sampleRun k f flags seed).2.2 : ℝ) ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, ((sampleRun k f flags seed).2.2 : ℝ) ∂pricingLaw n ∂uniformClocks n) =
      pricingExpectedResets n k f := by
  have hi := (pricingResetIntegrable n k f).1
  simp_rw [pricingResetCount_eq_core] at hi
  have h := sample_average k hk f (fun q => (q.2.2 : ℝ)) hi
  simpa only [pricingExpectedResets, pricingResetCount_eq_core] using h

end SubmodularSecretary
end

/-! ## UncappedTheorem -/
section
namespace SubmodularSecretary
open MeasureTheory Finset
open scoped Classical

theorem exists_optimum_value {n : ℕ} (k : ℕ) (f : Objective n) :
    ∃ O : Finset (Fin n), O.card ≤ k ∧ f O = optimum k f := by
  let s := (univ : Finset (Fin n)).powerset.filter (fun S => S.card ≤ k)
  have hs : s.Nonempty := ⟨∅,by simp [s]⟩
  obtain ⟨O,hO,hval⟩ := s.exists_mem_eq_sup' hs f
  exact ⟨O, (mem_filter.mp hO).2, hval.symm⟩

/-- The uncapped value inequality for the official independent timestamp
model, including the actual initial sample. -/
theorem uncapped_value_bound (n k : ℕ) (hk : 1 ≤ k) (hT : 0 < pricingStop k)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f) (μ : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hμ : MonotonicityRatio μ f) :
    UncappedValueBound n k f μ := by
  haveI := pricingLaw_probability n
  have hk2 := pricingStop_positive_budget_two k hk hT
  have hp0 : 0 ≤ sampleCutoff k := le_of_lt (one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega)))
  have hp1 := (sampleCutoff_lt_one k hk2).le
  obtain ⟨O,hOk,hOW⟩ := exists_optimum_value k f
  let L := μ*(1-Real.exp (-pricingStop k))+(1-μ)*pricingStop k*Real.exp (-pricingStop k)
  let I := resetInjection k (optimum k f)
  let R := fun flags : Fin n → ℝ => f (O \ sampleSet (sampleCutoff k) flags)
  let D := fun flags : Fin n → ℝ => ∫ seed, ((sampleRun k f flags seed).2.2 : ℝ) ∂pricingLaw n
  let V := fun flags : Fin n → ℝ => ∫ seed, f (sampleRun k f flags seed).1.accepted ∂pricingLaw n
  have hR : Integrable R (uniformClocks n) := finite_value_integrable (uniformClocks n) _
    (sampleSet_measurable n (sampleCutoff k)) (fun B => f (O \ B))
  have hDa := sample_resets_average k hk2 f
  have hVa := sample_value_average k hk2 f
  have hD : Integrable D (uniformClocks n) := hDa.1
  have hV : Integrable V (uniformClocks n) := hVa.1
  have hpoint (flags : Fin n → ℝ) : L*R flags-(D flags+1)*I ≤ V flags := by
    let S₀ := sampleSet (sampleCutoff k) flags
    have hOS : O \ S₀ ⊆ univ \ S₀ := sdiff_subset_sdiff (subset_univ _) Subset.rfl
    have hcard : (O \ S₀).card ≤ k := (card_le_card sdiff_subset).trans hOk
    exact post_value_bound k hk2 hT.le f hf hn (sampleScale f S₀)
      (sampleScale_nonnegative f S₀) (sampleScale_le_optimum k hk f hn S₀)
      (univ \ S₀) (O \ S₀) hOS hcard μ (fun B hB => hμ _ _ hB)
  have hleft := (hR.const_mul L).sub ((hD.add (integrable_const 1)).mul_const I)
  have havg := integral_mono hleft hV hpoint
  erw [integral_sub (hR.const_mul L) ((hD.add (integrable_const 1)).mul_const I),
    integral_const_mul, integral_mul_const, integral_add hD (integrable_const 1)] at havg
  have hDeq : (∫ flags, D flags ∂uniformClocks n) = pricingExpectedResets n k f := hDa.2
  have hVeq : (∫ flags, V flags ∂uniformClocks n) = pricingExpectedUncappedValue n k f := hVa.2
  rw [hDeq,hVeq] at havg
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at havg
  have hsample := sample_remaining_value f hf hn O (sampleCutoff k) hp0 hp1
  rw [hOW] at hsample
  have hL : 0 ≤ L := by
    have he : Real.exp (-pricingStop k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT.le)
    dsimp only [L]
    exact add_nonneg (mul_nonneg hμ0 (sub_nonneg.mpr he))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ1) hT.le) (Real.exp_pos _).le)
  have hlead := mul_le_mul_of_nonneg_left hsample hL
  change L*((1-sampleCutoff k)*optimum k f) ≤ L*(∫ flags, R flags ∂uniformClocks n) at hlead
  unfold UncappedValueBound
  change optimum k f*((1-sampleCutoff k)*L-
    (pricingExpectedResets n k f+1)*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1)) ≤ _
  have heq : optimum k f*((1-sampleCutoff k)*L-
      (pricingExpectedResets n k f+1)*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1)) =
      L*((1-sampleCutoff k)*optimum k f)-(pricingExpectedResets n k f+1)*I := by
    dsimp only [I,resetInjection]
    ring
  rw [heq]
  linarith

/-- The reset-dependent guarantee, including the exact tail, for every μ. -/
theorem attenuatedPricingResetGuarantee : AttenuatedPricingResetGuarantee := by
  intro n k hk hkn hT f hn hf μ hμ0 hμ1 hμ
  have hk2 := pricingStop_positive_budget_two k hk hT
  refine ⟨pricingAdmissible n k, pricingResetIntegrable n k f, pricingOutput_cap n k f, ?_, ?_⟩
  · exact actual_reset_value_from_uncapped n k hk hT f hn hf μ
      (uncapped_value_bound n k hk hT f hn hf μ hμ0 hμ1 hμ)
  · exact pricing_reset_tail n k hk2 f

/-- Theorem 3.1, finite guarantee, for the single AttenuatedPricing algorithm
and every monotonicity parameter μ. -/
theorem attenuatedPricingGuarantee : AttenuatedPricingGuarantee := by
  intro n k hk hkn hT f hn hf μ hμ0 hμ1 hμ
  refine ⟨pricingAdmissible n k, pricingOutput_cap n k f, ?_⟩
  exact actual_finite_value_from_uncapped n k hk hT f hn hf μ
    (uncapped_value_bound n k hk hT f hn hf μ hμ0 hμ1 hμ)

end SubmodularSecretary
end

/-! ## Beyond.Assembly -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory

/-- Comparison of the actual bounded query algorithm to the timestamp algorithm.
This proposition is discharged by the exact law and truncation proofs assembled
in `ProbeExecutionLaw.lean`. -/
def ProbeComparison : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < pricingStop k →
    ∀ f : Objective n, Nonnegative f → Submodular f →
      pricingExpectedValue n k f -
        Real.exp (-(2*Real.log 2-1)*n)*optimum k f ≤
          expectedValue (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k f

/-- Conditional assembly of `prop:queries`. Both premises are discharged in
the unconditional headline theorem `poissonProbeGuarantee`. -/
theorem poissonProbeGuarantee_of_comparison (comparison : ProbeComparison)
    (admissible : ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < pricingStop k →
      Admissible (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k) :
    PoissonProbeGuarantee := by
  intro n k hk hkn hT
  refine ⟨admissible n k hk hkn hT, poissonProbe_query_bound n k,
    poissonProbe_cap n k, ?_⟩
  intro f hf hs μ hμ hμ1 hmono
  have hbase := (attenuatedPricingGuarantee n k hk hkn hT f hf hs μ hμ hμ1 hmono).2.2
  have hcomp := comparison n k hk hkn hT f hf hs
  nlinarith

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeTruncation -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory Finset

/-- The actual bounded policy loses at most the stated Chernoff-tail charge
relative to its unlimited counterpart. All coupling, cap, integrability, and
probability premises are discharged for these implemented policies. -/
theorem poissonProbe_expected_truncation (n k : ℕ) (f : Objective n)
    (hf : Nonnegative f) :
    expectedValue (poissonProbeLaw n) (unlimitedProbePolicy n k).toPolicy k f -
      Real.exp (-(2*Real.log 2-1)*n)*optimum k f ≤
      expectedValue (poissonProbeLaw n) (poissonProbePolicy n k).toPolicy k f := by
  classical
  letI := poissonProbeLaw_probability n
  let E : Set (ProbeSeed n) := {seed | 2*n < totalProbes seed.2.1}
  have hE : MeasurableSet E :=
    (measurable_fst.comp measurable_snd) ((Set.to_countable {counts | 2*n < totalProbes counts}).measurableSet)
  have htail := mul_le_mul_of_nonneg_right (poissonProbeLaw_total_tail n)
    (optimum_nonnegative k f hf)
  have hπ (π : Equiv.Perm (Fin n)) :
      (∫ seed, f (output (unlimitedProbePolicy n k).toPolicy k f seed π) ∂poissonProbeLaw n) -
        Real.exp (-(2*Real.log 2-1)*n)*optimum k f ≤
      ∫ seed, f (output (poissonProbePolicy n k).toPolicy k f seed π) ∂poissonProbeLaw n := by
    have h := truncation_expected_loss (poissonProbeLaw n) k f hf
      (fun seed => output (unlimitedProbePolicy n k).toPolicy k f seed π)
      (fun seed => output (poissonProbePolicy n k).toPolicy k f seed π)
      (fun seed => output_cap _ _ _ _ _)
      (unlimitedProbe_admissible n k f π) (poissonProbe_admissible n k f π)
      E hE (fun seed hseed =>
        (poissonProbe_output_eq_unlimited_of_total_le n k f seed π (Nat.le_of_not_gt hseed)).symm)
    dsimp only [E] at h
    linarith
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hπ π)
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := mul_le_mul_of_nonneg_left hsum
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Equiv.Perm (Fin n)))))
  simpa only [expectedValue, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul] using h

/-- Exact unlimited-law comparison with the round-1 uniform-coin policy.
Proved by `unlimitedProbeComparison` in `ProbeExecutionLaw.lean`. -/
def UnlimitedProbeComparison : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < pricingStop k →
    ∀ f : Objective n, Nonnegative f → Submodular f →
      expectedValue (poissonProbeLaw n) (unlimitedProbePolicy n k).toPolicy k f =
        pricingExpectedValue n k f

/-- Reduction of the bounded comparison to exact unlimited-law equality. -/
theorem probeComparison_of_unlimitedComparison (hlaw : UnlimitedProbeComparison) :
    ProbeComparison := by
  intro n k hk hkn hT f hf hs
  rw [← hlaw n k hk hkn hT f hf hs]
  exact poissonProbe_expected_truncation n k f hf

/-- Conditional headline assembly with admissibility discharged. The exact-law
premise is proved and instantiated in `ProbeExecutionLaw.lean`. -/
theorem poissonProbeGuarantee_of_unlimitedComparison (hlaw : UnlimitedProbeComparison) :
    PoissonProbeGuarantee :=
  poissonProbeGuarantee_of_comparison (probeComparison_of_unlimitedComparison hlaw)
    (fun n k _ _ _ => poissonProbe_admissible n k)

end SubmodularSecretary.Beyond
end

/-! ## AsymptoticAlgebra -/
section
/-! Quantitative endpoint bounds underlying the distinct asymptotic errors.
These do not yet establish the parameter estimates or reset-tail summations. -/
namespace SubmodularSecretary

/-- The derivative at T=1 vanishes: the loss is at most quadratic in 1-T. -/
theorem nonmonotone_endpoint_loss (T : ℝ) (hT0 : 0 ≤ T) (_hT1 : T ≤ 1) :
    Real.exp (-1) * (1-(1-T)^2) ≤ T*Real.exp (-T) := by
  have hexp := Real.add_one_le_exp (1-T)
  have hmul := mul_le_mul_of_nonneg_left hexp hT0
  have hfactor : Real.exp (-T) = Real.exp (-1)*Real.exp (1-T) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfactor]
  nlinarith [mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg (-1))]

/-- A direct linear loss bound for the monotone endpoint. -/
theorem monotone_endpoint_loss (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    1-Real.exp (-1)-(1-T) ≤ 1-Real.exp (-T) := by
  have h := Attenuation.exp_lipschitz_nonpositive.dist_le_mul
    (-T) (by simp; linarith) (-1) (by norm_num)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  have habs : |(-T)-(-1)| = 1-T := by rw [abs_of_nonneg]; ring; linarith
  rw [habs] at h
  have h' := (abs_le.mp h).2
  linarith

/-- The source uses exp(-λb)=(k+1)^(-4), exactly, before estimating losses. -/
theorem attenuation_scale_identity (k : ℕ) (hb : (epochWidth k : ℝ) ≠ 0) :
    Real.exp (-priceLambda k * epochWidth k) = 1 / ((k : ℝ)+1)^4 := by
  have hk : 0 < (k : ℝ)+1 := by positivity
  unfold priceLambda logBudget
  rw [neg_mul, div_mul_cancel₀ _ hb, Real.exp_neg]
  rw [show 4*Real.log ((k : ℝ)+1) = Real.log (((k : ℝ)+1)^4) by
    rw [Real.log_pow]; norm_num]
  rw [Real.exp_log (pow_pos hk _)]
  simp [one_div]

end SubmodularSecretary
end

/-! ## HorizonBounds -/
section
namespace SubmodularSecretary

/-- A coarse explicit first-order bound suffices for both headline rates. -/
theorem priceNu_upper (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (Real.exp x-1)/x ≤ 1+3*x := by
  have hn := Real.add_one_le_exp (-x)
  have hprod : Real.exp x*Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hm := mul_le_mul_of_nonneg_left hn (Real.exp_pos x).le
  have hnu : (Real.exp x-1)/x ≤ Real.exp x := (div_le_iff₀ hx0).mpr (by nlinarith)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0.le
    (Real.continuous_exp.intervalIntegrable 0 x) (intervalIntegrable_const (c := Real.exp 1))
    (by intro t ht; exact Real.exp_le_exp.mpr (ht.2.trans hx1))
  rw [integral_exp, intervalIntegral.integral_const] at hi
  simp only [Real.exp_zero, sub_zero, smul_eq_mul] at hi
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hx := mul_le_mul_of_nonneg_left he hx0.le
  linarith

theorem sampleCost_bound (k : ℕ) (hk : 1 ≤ k) :
    ((resetAllowance k+1 : ℝ)*(epochWidth k+1)+(resetAllowance k : ℝ)) ≤
      820*logBudget k*Real.sqrt k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ Real.sqrt (k : ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg k)).mpr (by simpa using hk')
  have hL := logBudget_ge_half k hk
  have hm := resetAllowance_le k hk
  have hb : (epochWidth k : ℝ) ≤ Real.sqrt k+1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (k : ℝ))).le
  have hm' : (resetAllowance k : ℝ)+1 ≤ 204*logBudget k := by linarith
  have hb' : (epochWidth k : ℝ)+1 ≤ 3*Real.sqrt k := by linarith
  have hprod := mul_le_mul hm' hb' (by positivity : 0 ≤ (epochWidth k : ℝ)+1) (by positivity : 0 ≤ 204*logBudget k)
  have hm'' : (resetAllowance k : ℝ) ≤ 202*logBudget k*Real.sqrt k := by
    have hm0 : (resetAllowance k : ℝ) ≤ 202*logBudget k := by linarith
    have hx := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 202*logBudget k)
    nlinarith
  nlinarith

/-- If L/sqrt(k) is small, the source horizon is positive and its loss from 1
is bounded explicitly. -/
theorem pricingStop_bounds (k : ℕ) (hk : 1 ≤ k)
    (hsmall : logBudget k / Real.sqrt k ≤ 1/1680) :
    0 < pricingStop k ∧ 1-pricingStop k ≤ 840*logBudget k/Real.sqrt k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hsq := Real.sq_sqrt hk0.le
  have hL := logBudget_ge_half k hk
  have hb : Real.sqrt (k : ℝ) ≤ epochWidth k := Nat.le_ceil _
  have hl0 := priceLambda_pos k hk
  have hl : priceLambda k ≤ 4*logBudget k/Real.sqrt k :=
    div_le_div_of_nonneg_left (by positivity) hs0 hb
  have hl1 : priceLambda k ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 4)
    simp only [mul_div_assoc] at hl
    linarith
  have hν := priceNu_ge_one k hk
  have hνu : priceNu k ≤ 1+12*logBudget k/Real.sqrt k := by
    have h := priceNu_upper (priceLambda k) hl0 hl1
    change priceNu k ≤ _ at h
    simp only [mul_div_assoc] at hl ⊢
    linarith
  let A : ℝ := (resetAllowance k+1 : ℝ)*(epochWidth k+1)+resetAllowance k
  have hA : A ≤ 820*logBudget k*Real.sqrt k := sampleCost_bound k hk
  have hsmall' : logBudget k ≤ Real.sqrt k/1680 := by
    have h := (div_le_iff₀ hs0).mp hsmall
    linarith
  have hAk : A < k := by nlinarith
  have hd : 0 < priceNu k*k := mul_pos (by linarith) hk0
  have hpos : 0 < pricingStop k := by
    unfold pricingStop
    apply div_pos _ hd
    dsimp only [A] at hAk
    linarith
  refine ⟨hpos, ?_⟩
  have hloss : 1-pricingStop k ≤ (priceNu k-1)+A/k := by
    have heq : 1-pricingStop k = ((priceNu k-1)*k+A)/(priceNu k*k) := by
      unfold pricingStop
      dsimp only [A]
      field_simp
      ring
    rw [heq]
    apply (div_le_iff₀ hd).mpr
    have heq' : ((priceNu k-1)+A/k)*(priceNu k*k) =
        (priceNu k-1)*priceNu k*k+A*priceNu k := by field_simp <;> ring
    rw [heq']
    have hA0 : 0 ≤ A := by dsimp only [A]; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hν) hA0,
      mul_nonneg (sq_nonneg (priceNu k-1)) hk0.le]
  have hdiv : A/k ≤ 820*logBudget k/Real.sqrt k := by
    apply (div_le_div_iff₀ hk0 hs0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hA hs0.le]
  have hq : 0 ≤ logBudget k/Real.sqrt k := div_nonneg (by linarith) hs0.le
  simp only [mul_div_assoc] at hνu hdiv ⊢
  linarith

end SubmodularSecretary
end

/-! ## RateBounds -/
section
namespace SubmodularSecretary

theorem finite_remainder_crude (k : ℕ) (hk : 1 ≤ k) : (200 : ℝ)/(k+1 : ℝ)^3 ≤ 200/(k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hden : (k : ℝ) ≤ (k+1 : ℝ)^3 := by nlinarith [sq_nonneg (k : ℝ), pow_nonneg hk0.le 3]
  exact div_le_div_of_nonneg_left (by norm_num) hk0 hden

theorem sampling_loss_bound (k : ℕ) (z : ℝ) (hz : z ≤ 1) :
    z-1/(k : ℝ) ≤ (1-sampleCutoff k)*z := by
  have h := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1/(k : ℝ) by positivity)
  unfold sampleCutoff
  nlinarith

theorem nonmonotone_rate_coefficient (k : ℕ) (hk : 1 ≤ k)
    (hsmall : logBudget k/Real.sqrt k ≤ 1/1680) :
    Real.exp (-1)-707000*(logBudget k)^2/k ≤
      (1-sampleCutoff k)*pricingStop k*Real.exp (-pricingStop k)-200/(k+1 : ℝ)^3 := by
  have hT := pricingStop_bounds k hk hsmall
  have hT1 := (pricingStop_lt_one k hk).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hL := logBudget_ge_half k hk
  have he1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have heT : Real.exp (-pricingStop k) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT.1.le)
  have hz : pricingStop k*Real.exp (-pricingStop k) ≤ 1 := by
    nlinarith [mul_le_mul hT1 heT (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1)]
  have hep := nonmonotone_endpoint_loss (pricingStop k) hT.1.le hT1
  have heδ := mul_le_mul_of_nonneg_right he1 (sq_nonneg (1-pricingStop k))
  have hδ : (1-pricingStop k)^2 ≤ 840^2*((logBudget k)^2/k) := by
    calc
      _ ≤ (840*logBudget k/Real.sqrt k)^2 := by
        nlinarith [mul_le_mul hT.2 hT.2 (sub_nonneg.mpr hT1) (by positivity : 0 ≤ 840*logBudget k/Real.sqrt k)]
      _ = _ := by rw [div_pow, Real.sq_sqrt hk0.le]; ring
  have hp := sampling_loss_bound k _ hz
  have herr := finite_remainder_crude k hk
  rw [show (200 : ℝ)/k = 200*(1/(k : ℝ)) by ring] at herr
  have hlog : 1/(k : ℝ) ≤ 4*((logBudget k)^2/k) := by
    have h := div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 4*(logBudget k)^2 by nlinarith) hk0.le
    simpa only [mul_div_assoc] using h
  simp only [mul_div_assoc] at herr ⊢
  nlinarith [div_nonneg (sq_nonneg (logBudget k)) hk0.le]

theorem monotone_rate_coefficient (k : ℕ) (hk : 1 ≤ k)
    (hsmall : logBudget k/Real.sqrt k ≤ 1/1680) :
    1-Real.exp (-1)-1300*logBudget k/Real.sqrt k ≤
      (1-sampleCutoff k)*(1-Real.exp (-pricingStop k))-200/(k+1 : ℝ)^3 := by
  have hT := pricingStop_bounds k hk hsmall
  have hT1 := (pricingStop_lt_one k hk).le
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hs0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk0
  have hs1 : 1 ≤ Real.sqrt (k : ℝ) := (Real.le_sqrt (by norm_num) hk0.le).mpr (by exact_mod_cast hk)
  have hsq := Real.sq_sqrt hk0.le
  have hL := logBudget_ge_half k hk
  have hep := monotone_endpoint_loss (pricingStop k) hT.1.le hT1
  have hp := sampling_loss_bound k (1-Real.exp (-pricingStop k)) (by linarith [Real.exp_pos (-pricingStop k)])
  have herr := finite_remainder_crude k hk
  rw [show (200 : ℝ)/k = 200*(1/(k : ℝ)) by ring] at herr
  have hlog : 1/(k : ℝ) ≤ 2*(logBudget k/Real.sqrt k) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hk0 hs0).mpr
    nlinarith [mul_le_mul_of_nonneg_right hL hk0.le]
  have hq : 0 ≤ logBudget k/Real.sqrt k := div_nonneg (by linarith) hs0.le
  simp only [mul_div_assoc] at hT herr ⊢
  linarith

end SubmodularSecretary
end

/-! ## HorizonAsymptotic -/
section
namespace SubmodularSecretary
open Filter
open scoped Topology

/-- The logarithmic budget loss is eventually small, with a threshold that is
independent of the number of elements and objective. -/
theorem eventually_small_horizon_ratio :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k → logBudget k/Real.sqrt k ≤ 1/1680 := by
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)/Real.sqrt k) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ)/2) (by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hg : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ)/Real.sqrt k < 1/3360 :=
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/3360))
  have he : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ logBudget k/Real.sqrt k ≤ 1/1680 := by
    filter_upwards [hg, eventually_ge_atTop 2] with k hg hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog : logBudget k ≤ 2*Real.log (k : ℝ) := by
      have h := Real.log_le_log (by positivity : 0 < (k : ℝ)+1)
        (show (k : ℝ)+1 ≤ (k : ℝ)^2 by nlinarith)
      simpa only [logBudget, Real.log_pow, Nat.cast_ofNat] using h
    have hdiv := div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg (k : ℝ))
    refine ⟨hk, ?_⟩
    simp only [mul_div_assoc] at hdiv
    linarith
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp he
  exact ⟨max k₀ 2, by omega, fun k hk => (hk₀ k (le_trans (le_max_left _ _) hk)).2⟩

end SubmodularSecretary
end

/-! ## MainAsymptotics -/
section
namespace SubmodularSecretary

/-- Uniform nonmonotone 1/e - O(log²(k+1)/k), with no normalization assumption. -/
theorem nonmonotoneAsymptoticGuarantee : NonmonotoneAsymptoticGuarantee := by
  obtain ⟨k₀,hk₀,hsmall⟩ := eventually_small_horizon_ratio
  refine ⟨707000,k₀,by norm_num,hk₀,?_⟩
  intro k n hk hkn f hn hf
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hT := (pricingStop_bounds k hk1 (hsmall k hk)).1
  have hμ : MonotonicityRatio 0 f := by intro A B hAB; simpa using hn B
  have hmain := (attenuatedPricingGuarantee n k hk1 hkn hT f hn hf 0 (by norm_num) (by norm_num) hμ).2.2
  have hcoef := mul_le_mul_of_nonneg_left (nonmonotone_rate_coefficient k hk1 (hsmall k hk))
    (optimum_nonnegative k f hn)
  apply hcoef.trans
  simpa only [zero_mul, zero_add, sub_zero, one_mul, mul_assoc] using hmain

/-- Uniform monotone 1-1/e - O(log(k+1)/√k) for the same algorithm. -/
theorem monotoneAsymptoticGuarantee : MonotoneAsymptoticGuarantee := by
  obtain ⟨k₀,hk₀,hsmall⟩ := eventually_small_horizon_ratio
  refine ⟨1300,k₀,by norm_num,hk₀,?_⟩
  intro k n hk hkn f hn hf hm
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hT := (pricingStop_bounds k hk1 (hsmall k hk)).1
  have hμ : MonotonicityRatio 1 f := by intro A B hAB; simpa using hm A B hAB
  have hmain := (attenuatedPricingGuarantee n k hk1 hkn hT f hn hf 1 (by norm_num) (by norm_num) hμ).2.2
  have hcoef := mul_le_mul_of_nonneg_left (monotone_rate_coefficient k hk1 (hsmall k hk))
    (optimum_nonnegative k f hn)
  apply hcoef.trans
  simpa only [one_mul, sub_self, zero_mul, add_zero] using hmain

end SubmodularSecretary
end

/-! ## MuAsymptotics -/
section
namespace SubmodularSecretary

/-- Theorem 1.1(c): the constant and budget threshold are uniform in μ. -/
def MuMonotoneAsymptoticGuarantee : Prop :=
  ∃ (c : ℝ) (k₀ : ℕ), 0 ≤ c ∧ 1 ≤ k₀ ∧
    ∀ k n, k₀ ≤ k → k ≤ n → ∀ f : Objective n,
      Nonnegative f → Submodular f → ∀ μ : ℝ,
      0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
      optimum k f * (Real.exp (-1) + μ*(1-2*Real.exp (-1)) -
        c*logBudget k/Real.sqrt k) ≤ pricingExpectedValue n k f

/-- A common error bound for the two endpoints, hence for every convex mixture. -/
theorem mu_rate_coefficient (k : ℕ) (hk : 1 ≤ k)
    (hsmall : logBudget k/Real.sqrt k ≤ 1/1680)
    (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    Real.exp (-1)+μ*(1-2*Real.exp (-1))-707000*logBudget k/Real.sqrt k ≤
      (1-sampleCutoff k)*(μ*(1-Real.exp (-pricingStop k))+
        (1-μ)*pricingStop k*Real.exp (-pricingStop k))-200/(k+1 : ℝ)^3 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL := logBudget_ge_half k hk
  have hq : 0 ≤ logBudget k/Real.sqrt k := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hq2 : (logBudget k)^2/k ≤ logBudget k/Real.sqrt k := by
    calc
      _ = (logBudget k/Real.sqrt k)^2 := by rw [div_pow, Real.sq_sqrt hk0.le]
      _ ≤ _ := by nlinarith
  have hn := nonmonotone_rate_coefficient k hk hsmall
  have hm := monotone_rate_coefficient k hk hsmall
  simp only [mul_div_assoc] at hn hm ⊢
  have hn' : Real.exp (-1)-707000*(logBudget k/Real.sqrt k) ≤
      (1-sampleCutoff k)*pricingStop k*Real.exp (-pricingStop k)-200/(k+1 : ℝ)^3 := by
    linarith
  have hm' : 1-Real.exp (-1)-707000*(logBudget k/Real.sqrt k) ≤
      (1-sampleCutoff k)*(1-Real.exp (-pricingStop k))-200/(k+1 : ℝ)^3 := by
    linarith
  have h₀ := mul_le_mul_of_nonneg_left hn' (sub_nonneg.mpr hμ1)
  have h₁ := mul_le_mul_of_nonneg_left hm' hμ0
  nlinarith

theorem muMonotoneAsymptoticGuarantee : MuMonotoneAsymptoticGuarantee := by
  obtain ⟨k₀,hk₀,hsmall⟩ := eventually_small_horizon_ratio
  refine ⟨707000,k₀,by norm_num,hk₀,?_⟩
  intro k n hk hkn f hn hf μ hμ0 hμ1 hμ
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hT := (pricingStop_bounds k hk1 (hsmall k hk)).1
  have hmain := (attenuatedPricingGuarantee n k hk1 hkn hT f hn hf μ hμ0 hμ1 hμ).2.2
  exact (mul_le_mul_of_nonneg_left (mu_rate_coefficient k hk1 (hsmall k hk) μ hμ0 hμ1)
    (optimum_nonnegative k f hn)).trans hmain

end SubmodularSecretary
end

/-! ## Beyond.MainQueryAssembly -/
section
namespace SubmodularSecretary.Beyond

/-- A uniform elementary bound sufficient to absorb the Chernoff loss into
both error rates of thm:main. -/
theorem probe_tail_le_three_div (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Real.exp (-(2*Real.log 2-1)*n) ≤ 3/(k : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (1 : ℝ)/3 ≤ 2*Real.log 2-1 := by linarith [Real.log_two_gt_d9]
  have hden : (k : ℝ)/3 ≤ Real.exp ((2*Real.log 2-1)*n) := by
    have he := Real.add_one_le_exp ((2*Real.log 2-1)*n)
    nlinarith
  calc
    Real.exp (-(2*Real.log 2-1)*n) = 1 / Real.exp ((2*Real.log 2-1)*n) := by
      rw [neg_mul, Real.exp_neg, one_div]
    _ ≤ 1 / ((k : ℝ)/3) := one_div_le_one_div_of_le (by positivity) hden
    _ = 3/(k : ℝ) := by ring

/-- Conditional only on prop:queries: the exact exponential error is absorbed
uniformly in n≥k and μ, with the explicit common constant 707012. -/
theorem mainWithQueries_of_queries (hq : PoissonProbeGuarantee) : MainWithQueries := by
  obtain ⟨k₀,hk₀,hsmall⟩ := eventually_small_horizon_ratio
  refine ⟨707012,k₀,by norm_num,hk₀,?_⟩
  intro k n hk hkn
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hT := (pricingStop_bounds k hk1 (hsmall k hk)).1
  obtain ⟨had,hqueries,hcap,hvalue⟩ := hq n k hk1 hkn hT
  refine ⟨had,hqueries,hcap,?_⟩
  intro f hf hs
  have hL := logBudget_ge_half k hk1
  have htail : Real.exp (-(2*Real.log 2-1)*n) ≤ 12*(logBudget k)^2/k := by
    apply (probe_tail_le_three_div n k hk1 hkn).trans
    exact div_le_div_of_nonneg_right (by nlinarith) hkR.le
  have hr0 : 0 ≤ logBudget k/Real.sqrt k := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hrate : (logBudget k)^2/k ≤ logBudget k/Real.sqrt k := by
    have hr := hsmall k hk
    calc
      _ = (logBudget k/Real.sqrt k)^2 := by rw [div_pow, Real.sq_sqrt hkR.le]
      _ ≤ _ := by nlinarith
  have htailμ : Real.exp (-(2*Real.log 2-1)*n) ≤ 12*logBudget k/Real.sqrt k := by
    simp only [mul_div_assoc] at htail ⊢
    nlinarith
  constructor
  · have hμ : MonotonicityRatio 0 f := by intro A B hAB; simpa using hf B
    have hfinite := hvalue f hf hs 0 (by norm_num) (by norm_num) hμ
    have hbase := nonmonotone_rate_coefficient k hk1 (hsmall k hk)
    have hcoef : Real.exp (-1)-707012*(logBudget k)^2/k ≤
        (1-sampleCutoff k)*pricingStop k*Real.exp (-pricingStop k) -
          200/(k+1 : ℝ)^3-Real.exp (-(2*Real.log 2-1)*n) := by
      simp only [mul_div_assoc] at htail hbase ⊢
      linarith
    apply (mul_le_mul_of_nonneg_left hcoef (optimum_nonnegative k f hf)).trans
    simpa only [zero_mul, zero_add, sub_zero, one_mul, mul_assoc] using hfinite
  · intro μ hμ0 hμ1 hm
    have hfinite := hvalue f hf hs μ hμ0 hμ1 hm
    have hbase := mu_rate_coefficient k hk1 (hsmall k hk) μ hμ0 hμ1
    have hcoef : Real.exp (-1)+μ*(1-2*Real.exp (-1))-707012*logBudget k/Real.sqrt k ≤
        (1-sampleCutoff k)*(μ*(1-Real.exp (-pricingStop k))+
          (1-μ)*pricingStop k*Real.exp (-pricingStop k))-200/(k+1 : ℝ)^3 -
          Real.exp (-(2*Real.log 2-1)*n) := by
      simp only [mul_div_assoc] at htailμ hbase ⊢
      linarith
    exact (mul_le_mul_of_nonneg_left hcoef (optimum_nonnegative k f hf)).trans hfinite

end SubmodularSecretary.Beyond
end

/-! ## Beyond.ProbeExecutionLaw -/
section
namespace SubmodularSecretary.Beyond
open MeasureTheory Finset

theorem attenuatedPricing_output_eq_coinTree (n k : ℕ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    output (attenuatedPricing n k) k f seed π =
      (coinDecisionTree k f ((List.finRange n).map π) (initialProbePublic n f seed.1)).eval
        (decisionTape ((List.finRange n).map π) seed.2) := by
  have h := coinDecisionTree_eq_policyFold f ((List.finRange n).map π) seed.2
    (⟨pricingInitial seed (f ∅), ∅, ∅⟩ : ExecutionState (attenuatedPricing n k)) rfl
  simpa only [output, runList, attenuatedPricing, coinPublic, pricingInitial, initialProbePublic] using h.symm

/-- Exact equality of the actual per-permutation output expectations, obtained
from pathwise runner refinements, independent-tape reindexing, and the adaptive
Boolean-law induction. -/
theorem unlimitedProbe_integral_eq_pricing (n k : ℕ) (hk : 2 ≤ k)
    (f : Objective n) (π : Equiv.Perm (Fin n)) :
    (∫ seed, f (output (unlimitedProbePolicy n k).toPolicy k f seed π) ∂poissonProbeLaw n) =
      ∫ seed, f (output (attenuatedPricing n k) k f seed π) ∂pricingLaw n := by
  letI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  letI : IsProbabilityMeasure (uniformClocks n) := by unfold uniformClocks; infer_instance
  let U := fun seed => f (output (unlimitedProbePolicy n k).toPolicy k f seed π)
  let C := fun seed => f (output (attenuatedPricing n k) k f seed π)
  have hU : Integrable U (poissonProbeLaw n) := unlimitedProbe_admissible n k f π
  have hC : Integrable C (pricingLaw n) := attenuatedPricing_admissible n k f π
  have hp := probe_process_seed_preserving n
  have hUp := hp.integrable_comp_of_integrable hU
  calc
    _ = ∫ r : (Fin n → ℝ) × (Fin n → ProbeProcess),
        U (r.1, (fun i => (r.2 i).1), (fun i => (r.2 i).2))
          ∂(uniformClocks n).prod (Measure.pi (fun _ : Fin n => probeProcessLaw)) :=
      (preserving_integral hp U hU.aestronglyMeasurable).symm
    _ = ∫ clocks, ∫ processes, U (clocks, (fun i => (processes i).1), (fun i => (processes i).2))
        ∂Measure.pi (fun _ : Fin n => probeProcessLaw) ∂uniformClocks n := integral_prod _ hUp
    _ = ∫ clocks, ∫ coins, C (clocks,coins) ∂uniformClocks n ∂uniformClocks n := by
      apply integral_congr_ae
      filter_upwards [] with clocks
      simp only [U, C, unlimitedProbe_output_eq_tree, attenuatedPricing_output_eq_coinTree]
      change (∫ processes, f ((probeDecisionTree k f ((List.finRange n).map π)
          (initialProbePublic n f clocks)).eval (decisionTape ((List.finRange n).map π) processes))
          ∂Measure.pi (fun _ : Fin n => probeProcessLaw)) =
        ∫ coins, f ((coinDecisionTree k f ((List.finRange n).map π)
          (initialProbePublic n f clocks)).eval (decisionTape ((List.finRange n).map π) coins))
          ∂Measure.pi (fun _ : Fin n => unitProbeLaw)
      rw [decisionTape_integral, decisionTape_integral]
      exact probeDecisionTrees_expectation_eq k hk f _ _
    _ = _ := (integral_prod C hC).symm

/-- Full unlimited implementation law comparison, uniform in the objective. -/
theorem unlimitedProbe_expectedValue (n k : ℕ) (hk : 2 ≤ k) (f : Objective n) :
    expectedValue (poissonProbeLaw n) (unlimitedProbePolicy n k).toPolicy k f =
      pricingExpectedValue n k f := by
  rw [← attenuatedPricing_expectedValue n k f]
  unfold expectedValue
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact unlimitedProbe_integral_eq_pricing n k hk f π

theorem pricingStop_pos_two_le (k : ℕ) (hk : 1 ≤ k) (hT : 0 < pricingStop k) : 2 ≤ k := by
  by_contra h
  have he : k = 1 := by omega
  subst k
  have hν := priceNu_ge_one 1 (by omega)
  have hden : 0 < priceNu 1 * (1 : ℝ) := by nlinarith
  unfold pricingStop at hT
  norm_num only [Nat.cast_one] at hT
  have hnum := (div_pos_iff_of_pos_right hden).mp hT
  norm_num [pricingStop, epochWidth] at hnum
  have hm : 0 ≤ (resetAllowance 1 : ℝ) := Nat.cast_nonneg _
  linarith

/-- The exact unlimited-law premise is fully discharged for the target range. -/
theorem unlimitedProbeComparison : UnlimitedProbeComparison := by
  intro n k hk hkn hT f hf hs
  exact unlimitedProbe_expectedValue n k (pricingStop_pos_two_le k hk hT) f

/-- `prop:queries`, including the actual oracle-call cap and the complete
finite expected guarantee, with no remaining execution or regularity premise. -/
theorem poissonProbeGuarantee : PoissonProbeGuarantee :=
  poissonProbeGuarantee_of_unlimitedComparison unlimitedProbeComparison

/-- `thm:main` with the same algorithm's linear query bound and both uniform
error rates, with the explicit common constant 707012. -/
theorem mainWithQueries : MainWithQueries := mainWithQueries_of_queries poissonProbeGuarantee

end SubmodularSecretary.Beyond
end
