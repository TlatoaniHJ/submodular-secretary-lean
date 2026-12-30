import SubmodularSecretary.Cardinality
import SubmodularSecretary.Coverage
import SubmodularSecretary.Pricing
import SubmodularSecretary.Pruned
import SubmodularSecretary.Shared

/-! ## BeyondMain.SwitchedCore -/
section
/-! Deterministic uncapped analysis transition. The separate oracle-locality
lemma identifies this with the implemented transition on observed histories. -/
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

/-- Exact accepted-set effect of the switched transition. -/
theorem switchedStepAt_accepted {n : ℕ} (k : ℕ) (ζ rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) :
    let out := switchedStepAt n k ζ rawTime coin current history resets o
    out.1.1.accepted = if out.2 then insert o.current current.accepted else current.accepted := by
  classical
  unfold switchedStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp_all [switchedEligible]
  all_goals exfalso; linarith

/-- Only nonpositive exceptional rejections may change retained state. -/
theorem switchedStepAt_rejection {n : ℕ} (k : ℕ) (ζ rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) (hsample : sampleCutoff k ≤ rawTime)
    (hreject : (switchedStepAt n k ζ rawTime coin current history resets o).2 = false) :
    (switchedStepAt n k ζ rawTime coin current history resets o).1 = (current, history, resets) ∨
      o.value (insert o.current current.accepted)-current.value ≤ 0 := by
  classical
  simp only [switchedStepAt, if_neg (not_lt.mpr hsample)] at *
  split_ifs at * <;> simp_all
  all_goals split_ifs at * <;> simp_all

/-- The post-sample in-horizon decision is precisely the attenuation test. -/
theorem switchedStepAt_decision {n : ℕ} (k : ℕ) (ζ rawTime coin : ℝ)
    (current : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (resets : ℕ)
    (o : Observation n) (hsample : sampleCutoff k ≤ rawTime)
    (hstop : (rawTime-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ) :
    (switchedStepAt n k ζ rawTime coin current history resets o).2 =
      decide (switchedEligible k ζ o current ((rawTime-sampleCutoff k)/(1-sampleCutoff k)) ∧
        coin ≤ Real.exp (-switchedExposure k ζ o ⟨[], fun _ => 0, current, history, resets⟩
          ((rawTime-sampleCutoff k)/(1-sampleCutoff k)))) := by
  classical
  simp only [switchedStepAt, if_neg (not_lt.mpr hsample), if_neg (not_lt.mpr hstop)]
  split_ifs <;> simp_all

theorem switchedPrice_nonnegative {n : ℕ} (q : PriceSnapshot n) (hq : 0 ≤ q.scale)
    (k : ℕ) (ζ t : ℝ) : 0 ≤ switchedPrice q k ζ t := by
  unfold switchedPrice switchedWeight
  positivity

noncomputable def switchedCoreStep {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : PricingCore n :=
  (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).1

noncomputable def switchedCoreRunList {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) : PricingCore n :=
  l.foldl (switchedCoreStep k ζ f times coins) (coreInitial f M)

noncomputable def switchedPricingScore {n : ℕ} (f : Objective n) (k : ℕ) (ζ : ℝ) (q : PriceSnapshot n)
    (i : Fin n) (t : ℝ) : ℝ := max (f (insert i q.accepted)-f q.accepted-switchedPrice q k ζ t) 0

theorem switchedCoreStep_irrevocable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : q.1.accepted ⊆ (switchedCoreStep k ζ f times coins q i).1.accepted := by
  have h := switchedStepAt_accepted k ζ (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)
  change q.1.accepted ⊆ (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted
  rw [h]
  split <;> simp

theorem switchedCoreFold_irrevocable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) :
    q.1.accepted ⊆ (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted := by
  induction l generalizing q with
  | nil => exact Subset.rfl
  | cons i l ih => exact (switchedCoreStep_irrevocable k ζ f times coins q i).trans (ih _)

/-- A rejection that leaves retained state unchanged can be deleted from the
rest of the deterministic execution, regardless of future decisions. -/
theorem switchedCoreRunList_delete_unchanged {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (h : switchedCoreStep k ζ f times coins (switchedCoreRunList k ζ f M times coins pre) i =
      switchedCoreRunList k ζ f M times coins pre) :
    switchedCoreRunList k ζ f M times coins (pre ++ i::post) = switchedCoreRunList k ζ f M times coins (pre ++ post) := by
  simp only [switchedCoreRunList, List.foldl_append, List.foldl_cons] at h ⊢
  rw [h]

/-- An accepted item's score is zero. -/
theorem switchedPricingScore_zero_of_member {n : ℕ} (f : Objective n) (k : ℕ) (ζ : ℝ)
    (q : PriceSnapshot n) (i : Fin n) (t : ℝ) (hi : i ∈ q.accepted) (hM : 0 ≤ q.scale) :
    switchedPricingScore f k ζ q i t = 0 := by
  have hp := switchedPrice_nonnegative q hM k ζ t
  simp only [switchedPricingScore, insert_eq_of_mem hi, sub_self, zero_sub]
  exact max_eq_right (by linarith)

/-- A nonpositive marginal remains nonpositive as the accepted set grows, even
if an exceptional rejection changes prices and future acceptance decisions. -/
theorem switchedPricingScore_zero_of_nonpositive {n : ℕ} (f : Objective n) (hf : Submodular f)
    (k : ℕ) (ζ : ℝ) (q : PriceSnapshot n) (i : Fin n) (t : ℝ) (A : Finset (Fin n))
    (hA : A ⊆ q.accepted) (hgain : f (insert i A)-f A ≤ 0) (hM : 0 ≤ q.scale) :
    switchedPricingScore f k ζ q i t = 0 := by
  have h := positive_marginal_antitone hf hA i
  rw [max_eq_right hgain] at h
  have hgain' := (le_max_left (f (insert i q.accepted)-f q.accepted) 0).trans h
  have hp := switchedPrice_nonnegative q hM k ζ t
  apply max_eq_right
  linarith

/-- The analysis transition's cached value matches its accepted set. -/
theorem switchedCoreStep_value {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hq : q.1.value = f q.1.accepted) :
    (switchedCoreStep k ζ f times coins q i).1.value = f (switchedCoreStep k ζ f times coins q i).1.accepted := by
  classical
  unfold switchedCoreStep switchedStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- Nonnegative objective values preserve the nonnegative scale. -/
theorem switchedCoreStep_scale_nonnegative {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (hf : Nonnegative f)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) (hq : 0 ≤ q.1.scale) :
    0 ≤ (switchedCoreStep k ζ f times coins q i).1.scale := by
  classical
  have hi := hf {i}
  unfold switchedCoreStep switchedStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals positivity

/-- Every scale is bounded by the optimum whenever the initial scale is. -/
theorem switchedCoreStep_scale_le_optimum {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) (hq : q.1.scale ≤ optimum k f) :
    (switchedCoreStep k ζ f times coins q i).1.scale ≤ optimum k f := by
  classical
  have hi : f {i} ≤ optimum k f := le_optimum k f {i} (by simpa using hk)
  unfold switchedCoreStep switchedStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

/-- At all deterministic prefixes, values are exact and scales lie in [0,W]. -/
theorem switchedCoreRunList_invariants {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) (f : Objective n) (hf : Nonnegative f)
    (M : ℝ) (hM0 : 0 ≤ M) (hMW : M ≤ optimum k f)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    let q := switchedCoreRunList k ζ f M times coins l
    q.1.value = f q.1.accepted ∧ 0 ≤ q.1.scale ∧ q.1.scale ≤ optimum k f := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n),
      q.1.value = f q.1.accepted → 0 ≤ q.1.scale → q.1.scale ≤ optimum k f →
      let out := l.foldl (switchedCoreStep k ζ f times coins) q
      out.1.value = f out.1.accepted ∧ 0 ≤ out.1.scale ∧ out.1.scale ≤ optimum k f := by
    intro l
    induction l with
    | nil => intro q hv h0 hW; exact ⟨hv, h0, hW⟩
    | cons i l ih =>
      intro q hv h0 hW
      exact ih _ (switchedCoreStep_value k ζ f times coins q i hv)
        (switchedCoreStep_scale_nonnegative k ζ f hf times coins q i h0)
        (switchedCoreStep_scale_le_optimum k ζ hk f times coins q i hW)
  exact aux l (coreInitial f M) rfl hM0 hMW

/-- The uncapped retained execution depends only on coordinates of items it
actually processes; it does not store the unused private coordinates. -/
theorem switchedCoreRunList_congr_on {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (l : List (Fin n))
    (ht : ∀ i ∈ l, times i = times' i) (hc : ∀ i ∈ l, coins i = coins' i) :
    switchedCoreRunList k ζ f M times coins l = switchedCoreRunList k ζ f M times' coins' l := by
  apply List.foldl_ext
  intro q i hi
  exact congrArg₂ (fun t c =>
    (switchedStepAt n k ζ t c q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).1)
    (ht i hi) (hc i hi)

noncomputable def switchedCoreActiveRun {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) : PricingCore n :=
  switchedCoreRunList k ζ f M times coins (timedArrivals S times)

/-- Changing an inactive timestamp or private coin cannot affect the deleted
retained run. This is the coordinate independence needed by Fubini. -/
theorem switchedCoreActiveRun_congr_on {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n))
    (hinj : Function.Injective times)
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    switchedCoreActiveRun k ζ f M times coins S = switchedCoreActiveRun k ζ f M times' coins' S := by
  unfold switchedCoreActiveRun
  rw [← timedArrivals_congr_on S times times' hinj ht]
  exact switchedCoreRunList_congr_on k ζ f M times coins times' coins' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
    (fun i hi => hc i ((mem_timedArrivals S times i).mp hi))

theorem switchedCoreActiveRun_deleted_coordinate {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t c : ℝ)
    (hinj : Function.Injective times) :
    switchedCoreActiveRun k ζ f M times coins (S.erase i) =
      switchedCoreActiveRun k ζ f M (Function.update times i t) (Function.update coins i c) (S.erase i) := by
  apply switchedCoreActiveRun_congr_on k ζ f M times coins _ _ (S.erase i) hinj
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedDeletion -/
section
/-! Pointwise deletion, before any integration over timestamps or private coins.
These statements use the uncapped retained execution and keep every other
coordinate and the initial scale fixed. -/
namespace SubmodularSecretary.BeyondMain
open Finset

/-- Lemma 4.1(c), deterministic part: after an eligible-window arrival, its
actual score equals its deleted-run score until acceptance, and is zero after
acceptance. An exceptional nonpositive reset makes both scores zero. -/
theorem switchedCore_deletion_score {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (hMW : M ≤ optimum k f) (times coins : Fin n → ℝ) (pre post : List (Fin n))
    (i : Fin n) (hsample : sampleCutoff k ≤ times i) (t : ℝ) :
    let actual := switchedCoreRunList k ζ f M times coins (pre ++ i::post)
    let deleted := switchedCoreRunList k ζ f M times coins (pre ++ post)
    switchedPricingScore f k ζ actual.1 i t =
      if i ∈ actual.1.accepted then 0 else switchedPricingScore f k ζ deleted.1 i t := by
  classical
  dsimp only
  let q := switchedCoreRunList k ζ f M times coins pre
  let out := switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2
    (objectiveObservation f univ i)
  have hactual := switchedCoreRunList_invariants k ζ hk f hn M hM hMW times coins (pre ++ i::post)
  have hdeleted := switchedCoreRunList_invariants k ζ hk f hn M hM hMW times coins (pre ++ post)
  by_cases hi : i ∈ (switchedCoreRunList k ζ f M times coins (pre ++ i::post)).1.accepted
  · rw [if_pos hi]
    exact switchedPricingScore_zero_of_member f k ζ _ i t hi hactual.2.1
  · rw [if_neg hi]
    have hprefix : out.1.1.accepted ⊆
        (switchedCoreRunList k ζ f M times coins (pre ++ i::post)).1.accepted := by
      simpa only [out, q, switchedCoreStep, switchedCoreRunList, List.foldl_append, List.foldl_cons] using
        switchedCoreFold_irrevocable k ζ f times coins (switchedCoreStep k ζ f times coins q i) post
    have hreject : out.2 = false := by
      cases hb : out.2 with
      | false => rfl
      | true =>
        have ha := switchedStepAt_accepted k ζ (times i) (coins i) q.1 q.2.1 q.2.2
          (objectiveObservation f univ i)
        change out.1.1.accepted = (if out.2 then _ else _) at ha
        rw [hb] at ha
        have hm : i ∈ out.1.1.accepted := by rw [ha]; simp [objectiveObservation]
        exact False.elim (hi (hprefix hm))
    have hr := switchedStepAt_rejection k ζ (times i) (coins i) q.1 q.2.1 q.2.2
      (objectiveObservation f univ i) hsample hreject
    rcases hr with heq | hgain
    · have heq' : switchedCoreStep k ζ f times coins q i = q := heq
      rw [switchedCoreRunList_delete_unchanged k ζ f M times coins pre post i heq']
    · have hq := switchedCoreRunList_invariants k ζ hk f hn M hM hMW times coins pre
      have hv : q.1.value = f q.1.accepted := hq.1
      have hg : f (insert i q.1.accepted)-f q.1.accepted ≤ 0 := by
        simpa only [objectiveObservation, Observation.value, inter_univ, hv] using hgain
      have hA : q.1.accepted ⊆
          (switchedCoreRunList k ζ f M times coins (pre ++ i::post)).1.accepted := by
        simpa only [q, switchedCoreRunList, List.foldl_append] using
          switchedCoreFold_irrevocable k ζ f times coins q (i::post)
      have hD : q.1.accepted ⊆
          (switchedCoreRunList k ζ f M times coins (pre ++ post)).1.accepted := by
        simpa only [q, switchedCoreRunList, List.foldl_append] using
          switchedCoreFold_irrevocable k ζ f times coins q post
      rw [switchedPricingScore_zero_of_nonpositive f hf k ζ _ i t q.1.accepted hA hg hactual.2.1,
        switchedPricingScore_zero_of_nonpositive f hf k ζ _ i t q.1.accepted hD hg hdeleted.2.1]

noncomputable def switchedCoreBefore {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ) : PricingCore n :=
  switchedCoreRunList k ζ f M times coins ((timedArrivals S times).filter (fun e => times e < u))

/-- Lemma 4.1(a): the entire retained history before an item's timestamp is
unchanged when that item is deleted. -/
theorem switchedCoreBefore_delete {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u : ℝ)
    (hinj : Function.Injective times) (hu : u ≤ times i) :
    switchedCoreBefore k ζ f M times coins S u = switchedCoreBefore k ζ f M times coins (S.erase i) u := by
  unfold switchedCoreBefore
  rw [timedArrivals_before_delete S times hinj i u hu]

/-- For every fixed sample point with distinct timestamps, actual and deleted
scores differ only when the element has already been accepted. -/
theorem switchedCoreBefore_deletion_score {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (hMW : M ≤ optimum k f) (times coins : Fin n → ℝ) (S : Finset (Fin n))
    (ht : Function.Injective times) (i : Fin n) (hi : i ∈ S)
    (hsample : sampleCutoff k ≤ times i) (u t : ℝ) :
    let actual := switchedCoreBefore k ζ f M times coins S u
    let deleted := switchedCoreBefore k ζ f M times coins (S.erase i) u
    switchedPricingScore f k ζ actual.1 i t =
      if i ∈ actual.1.accepted then 0 else switchedPricingScore f k ζ deleted.1 i t := by
  classical
  dsimp only
  by_cases hu : u ≤ times i
  · have heq := switchedCoreBefore_delete k ζ f M times coins S i u ht hu
    by_cases hmem : i ∈ (switchedCoreBefore k ζ f M times coins S u).1.accepted
    · rw [if_pos hmem]
      exact switchedPricingScore_zero_of_member f k ζ _ i t hmem
        (switchedCoreRunList_invariants k ζ hk f hn M hM hMW times coins _).2.1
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
    simpa only [switchedCoreBefore, heq, hdeleted] using
      switchedCore_deletion_score k ζ hk f hf hn M hM hMW times coins pre post i hsample t

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedHistory -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

theorem switchedCoreStep_covers {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u) (hq : HistoryCovers q u) :
    HistoryCovers (switchedCoreStep k ζ f times coins q i) u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold switchedCoreStep switchedStepAt HistoryCovers
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals by_cases htu : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u <;> simp_all
  all_goals aesop

theorem switchedCoreRunList_covers {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) :
    HistoryCovers (switchedCoreRunList k ζ f M times coins l) u := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n), HistoryCovers q u →
      HistoryCovers (l.foldl (switchedCoreStep k ζ f times coins) q) u := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih => intro q hq; exact ih _ (switchedCoreStep_covers k ζ f times coins q i u hu hq)
  exact aux l _ (coreInitial_covers f M u hu)

/-- A post-sample transition cannot change an earlier historical snapshot,
even when it starts a new epoch or changes the current accepted set. -/
theorem switchedCoreStep_snapshot_before {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hq : HistoryCovers q u)
    (hsample : sampleCutoff k ≤ times i)
    (hu : u < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    coreSnapshot (switchedCoreStep k ζ f times coins q i) u = coreSnapshot q u := by
  classical
  obtain ⟨⟨stamp, snap⟩, hevent⟩ := hq
  unfold coreSnapshot snapshotAt switchedCoreStep switchedStepAt
  simp only [if_neg (not_lt.mpr hsample)]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [not_le.mpr hu, hevent]

/-- Every snapshot at a given time survives an arbitrary suffix of strictly
later arrivals. -/
theorem switchedCoreFold_snapshot_before {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u) (hq : HistoryCovers q u)
    (hsample : ∀ i ∈ l, sampleCutoff k ≤ times i)
    (hlater : ∀ i ∈ l, u < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    coreSnapshot (l.foldl (switchedCoreStep k ζ f times coins) q) u = coreSnapshot q u := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (switchedCoreStep_covers k ζ f times coins q i u hu hq)
      (fun j hj => hsample j (by simp [hj])) (fun j hj => hlater j (by simp [hj]))]
    exact switchedCoreStep_snapshot_before k ζ f times coins q i u hq (hsample i (by simp)) (hlater i (by simp))

/-- After a transition at or before u, lookup at u returns the current state
provided it did so before the transition. -/
theorem switchedCoreStep_snapshot_after {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (u : ℝ) (hu : 0 ≤ u)
    (hq : coreSnapshot q u = q.1)
    (htime : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) :
    coreSnapshot (switchedCoreStep k ζ f times coins q i) u = (switchedCoreStep k ζ f times coins q i).1 := by
  classical
  unfold coreSnapshot snapshotAt switchedCoreStep switchedStepAt at *
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals simp [htime]

theorem switchedCoreRunList_snapshot_after {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (htime : ∀ i ∈ l, (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) :
    coreSnapshot (switchedCoreRunList k ζ f M times coins l) u = (switchedCoreRunList k ζ f M times coins l).1 := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n), coreSnapshot q u = q.1 →
      (∀ i ∈ l, (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ u) →
      coreSnapshot (l.foldl (switchedCoreStep k ζ f times coins) q) u = (l.foldl (switchedCoreStep k ζ f times coins) q).1 := by
    intro l
    induction l with
    | nil => intro q hq ht; exact hq
    | cons i l ih =>
      intro q hq ht
      exact ih _ (switchedCoreStep_snapshot_after k ζ f times coins q i u hu hq (ht i (by simp)))
        (fun j hj => ht j (by simp [hj]))
  apply aux l (coreInitial f M) _ htime
  simp [coreSnapshot, snapshotAt, coreInitial, hu]

/-- Lookup in a completed execution returns the state after all arrivals at or
before the queried analysis time. -/
theorem switchedCoreRunList_snapshot_filtered {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (hsample : ∀ i ∈ l, sampleCutoff k ≤ times i)
    (hsorted : l.Pairwise (fun a b =>
      (times a-sampleCutoff k)/(1-sampleCutoff k) ≤ (times b-sampleCutoff k)/(1-sampleCutoff k))) :
    coreSnapshot (switchedCoreRunList k ζ f M times coins l) u =
      (switchedCoreRunList k ζ f M times coins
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
  have hhist := switchedCoreFold_snapshot_before k ζ f times coins (switchedCoreRunList k ζ f M times coins pre)
    post u hu (switchedCoreRunList_covers k ζ f M times coins pre u hu) hs hpost
  have heq : switchedCoreRunList k ζ f M times coins l =
      post.foldl (switchedCoreStep k ζ f times coins) (switchedCoreRunList k ζ f M times coins pre) := by
    rw [← hpartition]
    exact List.foldl_append
  rw [heq, hhist]
  exact switchedCoreRunList_snapshot_after k ζ f M times coins pre u hu hpre

/-- Appending arrivals at or after t leaves the integral of historical
eligibility through t unchanged. Equality at the endpoint itself is unnecessary. -/
theorem switchedCoreRunList_exposure_append {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (o : Observation n) (t : ℝ) (ht : 0 ≤ t)
    (hsample : ∀ i ∈ post, sampleCutoff k ≤ times i)
    (hlater : ∀ i ∈ post, t ≤ (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    let q := switchedCoreRunList k ζ f M times coins pre
    let full := switchedCoreRunList k ζ f M times coins (pre ++ post)
    switchedExposure k ζ o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t =
      switchedExposure k ζ o ⟨[],fun _ => 0,full.1,full.2.1,full.2.2⟩ t := by
  classical
  dsimp only
  unfold switchedExposure
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ t := volume.ae_ne t
  filter_upwards [hae] with u hut hu
  rw [Set.uIoc_of_le ht] at hu
  have hult : u < t := lt_of_le_of_ne hu.2 hut
  have hhist := switchedCoreFold_snapshot_before k ζ f times coins
    (switchedCoreRunList k ζ f M times coins pre) post u hu.1.le
    (switchedCoreRunList_covers k ζ f M times coins pre u hu.1.le) hsample
    (fun i hi => hult.trans_le (hlater i hi))
  have heq : switchedCoreRunList k ζ f M times coins (pre ++ post) =
      post.foldl (switchedCoreStep k ζ f times coins) (switchedCoreRunList k ζ f M times coins pre) := List.foldl_append
  change (if switchedEligible k ζ o (coreSnapshot (switchedCoreRunList k ζ f M times coins pre) u) u then (1 : ℝ) else 0) =
    (if switchedEligible k ζ o (coreSnapshot (switchedCoreRunList k ζ f M times coins (pre ++ post)) u) u then 1 else 0)
  rw [heq, hhist]

noncomputable def switchedCoreExposure {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PricingCore n) (t : ℝ) : ℝ :=
  switchedExposure k ζ o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t

theorem switchedCoreBefore_exposure_completed {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (o : Observation n) (u : ℝ)
    (hu : sampleCutoff k ≤ u) (hpost : ∀ i ∈ S, sampleCutoff k ≤ times i) :
    switchedCoreExposure k ζ o (switchedCoreBefore k ζ f M times coins S u) ((u-sampleCutoff k)/(1-sampleCutoff k)) =
      switchedCoreExposure k ζ o (switchedCoreActiveRun k ζ f M times coins S) ((u-sampleCutoff k)/(1-sampleCutoff k)) := by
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
  have h := switchedCoreRunList_exposure_append k ζ f M times coins pre post o
    ((u-sampleCutoff k)/(1-sampleCutoff k)) (div_nonneg (sub_nonneg.mpr hu) hp.le) hs hl
  change switchedCoreExposure k ζ o (switchedCoreRunList k ζ f M times coins pre) _ =
    switchedCoreExposure k ζ o (switchedCoreRunList k ζ f M times coins (pre++post)) _ at h
  rw [hpart] at h
  exact h

theorem switchedDeleted_snapshot_at_arrival {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j) :
    coreSnapshot (switchedCoreActiveRun k ζ f M times coins (S.erase i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) =
      (switchedCoreBefore k ζ f M times coins S (times i)).1 := by
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  rw [switchedCoreBefore_delete k ζ f M times coins S i (times i) hinj le_rfl]
  have hs : (timedArrivals (S.erase i) times).Pairwise (fun a b =>
      (times a-sampleCutoff k)/(1-sampleCutoff k) ≤ (times b-sampleCutoff k)/(1-sampleCutoff k)) :=
    (timedArrivals_sorted (S.erase i) times).imp (fun hab =>
      div_le_div_of_nonneg_right (sub_le_sub_right hab _) hp.le)
  have hh := switchedCoreRunList_snapshot_filtered k ζ f M times coins (timedArrivals (S.erase i) times)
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

theorem switchedDeleted_exposure_at_arrival {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j) :
    switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedCoreBefore k ζ f M times coins S (times i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) =
    switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedCoreActiveRun k ζ f M times coins (S.erase i))
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) := by
  rw [switchedCoreBefore_delete k ζ f M times coins S i (times i) hinj le_rfl]
  exact switchedCoreBefore_exposure_completed k ζ hk f M times coins (S.erase i) _ (times i) hi
    (fun j hj => hpost j (mem_erase.mp hj).2)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedMembership -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

theorem switchedCoreStep_no_recall {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) :
    (switchedCoreStep k ζ f times coins q i).1.accepted ⊆ insert i q.1.accepted := by
  have h := switchedStepAt_accepted k ζ (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)
  change (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted ⊆ _
  rw [h]
  split <;> simp [objectiveObservation]

theorem switchedCoreFold_accepted_subset {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) :
    (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted ⊆ q.1.accepted ∪ l.toFinset := by
  induction l generalizing q with
  | nil => simp
  | cons i l ih =>
    have h := ih (switchedCoreStep k ζ f times coins q i)
    intro e he
    have he' := h he
    rcases mem_union.mp he' with he' | he'
    · have hstep := switchedCoreStep_no_recall k ζ f times coins q i he'
      simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto
    · simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto

theorem switchedCoreRunList_accepted_subset {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (switchedCoreRunList k ζ f M times coins l).1.accepted ⊆ l.toFinset := by
  simpa only [switchedCoreRunList, coreInitial, empty_union] using switchedCoreFold_accepted_subset k ζ f times coins (coreInitial f M) l

theorem switchedCoreFold_membership_of_absent {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (l : List (Fin n)) (i : Fin n) (hi : i ∉ l) :
    i ∈ (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted ↔ i ∈ q.1.accepted := by
  constructor
  · intro h
    rcases mem_union.mp (switchedCoreFold_accepted_subset k ζ f times coins q l h) with h | h
    · exact h
    · exact False.elim (hi (List.mem_toFinset.mp h))
  · exact fun h => switchedCoreFold_irrevocable k ζ f times coins q l h

/-- For a list with no repeated labels, final membership of i is exactly the
decision made at its unique arrival. -/
theorem switchedCoreRunList_membership_iff {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (hpre : i ∉ pre) (hpost : i ∉ post) :
    let q := switchedCoreRunList k ζ f M times coins pre
    i ∈ (switchedCoreRunList k ζ f M times coins (pre ++ i::post)).1.accepted ↔
      (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2 = true := by
  dsimp only
  have hpre' : i ∉ (switchedCoreRunList k ζ f M times coins pre).1.accepted := by
    intro h
    exact hpre (List.mem_toFinset.mp (switchedCoreRunList_accepted_subset k ζ f M times coins pre h))
  rw [show switchedCoreRunList k ζ f M times coins (pre ++ i::post) =
    post.foldl (switchedCoreStep k ζ f times coins)
      (switchedCoreStep k ζ f times coins (switchedCoreRunList k ζ f M times coins pre) i) by
        simp only [switchedCoreRunList, List.foldl_append, List.foldl_cons]]
  rw [switchedCoreFold_membership_of_absent k ζ f times coins _ post i hpost]
  have h := switchedStepAt_accepted k ζ (times i) (coins i)
    (switchedCoreRunList k ζ f M times coins pre).1 (switchedCoreRunList k ζ f M times coins pre).2.1
    (switchedCoreRunList k ζ f M times coins pre).2.2 (objectiveObservation f univ i)
  change i ∈ (switchedStepAt n k ζ (times i) (coins i) _ _ _ _).1.1.accepted ↔ _
  rw [h]
  split <;> simp_all [objectiveObservation]

noncomputable def switchedCoreArrivalDecision {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) : Bool :=
  let q := switchedCoreBefore k ζ f M times coins S (times i)
  (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2

theorem switchedCoreBefore_membership_iff {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (u : ℝ) :
    i ∈ (switchedCoreBefore k ζ f M times coins S u).1.accepted ↔
      times i < u ∧ switchedCoreArrivalDecision k ζ f M times coins S i = true := by
  by_cases hu : times i < u
  · obtain ⟨pre,post,heq,hprior,hpre,hipre,hipost⟩ := timedArrivals_split_at S times hinj i hi
    have hpreu : pre.filter (fun j => times j < u) = pre :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true ((hpre j hj).trans hu))
    have hbefore : switchedCoreBefore k ζ f M times coins S (times i) = switchedCoreRunList k ζ f M times coins pre := by
      simp only [switchedCoreBefore,hprior]
    have hquery : switchedCoreBefore k ζ f M times coins S u =
        switchedCoreRunList k ζ f M times coins (pre ++ i::post.filter (fun j => times j < u)) := by
      simp only [switchedCoreBefore,heq,List.filter_append,List.filter_cons,hu,decide_true,↓reduceIte,hpreu]
    simp only [hu,true_and,switchedCoreArrivalDecision,hbefore,hquery]
    exact switchedCoreRunList_membership_iff k ζ f M times coins pre (post.filter (fun j => times j < u)) i hipre
      (fun h => hipost (List.mem_of_mem_filter h))
  · have hnot : i ∉ (switchedCoreBefore k ζ f M times coins S u).1.accepted := by
      intro h
      have hm := switchedCoreRunList_accepted_subset k ζ f M times coins
        ((timedArrivals S times).filter (fun j => times j < u)) h
      have ht := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      exact hu (of_decide_eq_true ht)
    simp [hu,hnot]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedArrival -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

theorem switchedCoreArrivalDecision_deleted {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : sampleCutoff k ≤ times i)
    (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j)
    (hstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ) :
    let d := switchedCoreActiveRun k ζ f M times coins (S.erase i)
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    switchedCoreArrivalDecision k ζ f M times coins S i =
      decide (switchedEligible k ζ (objectiveObservation f univ i) (coreSnapshot d t) t ∧
        coins i ≤ Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) d t)) := by
  dsimp only
  have h := switchedStepAt_decision k ζ (times i) (coins i)
    (switchedCoreBefore k ζ f M times coins S (times i)).1
    (switchedCoreBefore k ζ f M times coins S (times i)).2.1
    (switchedCoreBefore k ζ f M times coins S (times i)).2.2 (objectiveObservation f univ i) hi hstop
  change switchedCoreArrivalDecision k ζ f M times coins S i = decide
    (switchedEligible k ζ (objectiveObservation f univ i) (switchedCoreBefore k ζ f M times coins S (times i)).1
      ((times i-sampleCutoff k)/(1-sampleCutoff k)) ∧
    coins i ≤ Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i)
      (switchedCoreBefore k ζ f M times coins S (times i)) ((times i-sampleCutoff k)/(1-sampleCutoff k)))) at h
  rw [switchedDeleted_exposure_at_arrival k ζ hk f M times coins S i hinj hi hpost,
    ← switchedDeleted_snapshot_at_arrival k ζ hk f M times coins S i hinj hi hpost] at h
  exact h

/-- Before any query time within the horizon, membership is exactly the
uniform-timestamp/private-coin survival event built from the deleted history. -/
theorem switchedCoreBefore_membership_deleted {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (hpost : ∀ j ∈ S, sampleCutoff k ≤ times j)
    (u : ℝ) (hstop : (u-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ) :
    let d := switchedCoreActiveRun k ζ f M times coins (S.erase i)
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    i ∈ (switchedCoreBefore k ζ f M times coins S u).1.accepted ↔ times i < u ∧
      switchedEligible k ζ (objectiveObservation f univ i) (coreSnapshot d t) t ∧
      coins i ≤ Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) d t) := by
  dsimp only
  rw [switchedCoreBefore_membership_iff k ζ f M times coins S i hi hinj u]
  by_cases hu : times i < u
  · have ht : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ := by
      apply le_trans _ hstop
      exact div_le_div_of_nonneg_right (sub_le_sub_right hu.le _)
        (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)
    rw [switchedCoreArrivalDecision_deleted k ζ hk f M times coins S i hinj (hpost i hi) hpost ht]
    simp only [decide_eq_true_eq]
  · simp [hu]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedRegularity -/
section
/-! Joint measurability for the actual AP_zeta transition and admissibility of
its independent-seed, uniform-permutation online policy. -/
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

theorem measurable_switchedPrice {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (ζ : ℝ)
    {t : Ω → ℝ} (ht : Measurable t) : Measurable (fun ω => switchedPrice (q ω) k ζ (t ω)) := by
  have hM := hq.scale
  have hs := hq.epochStart
  have hj := hq.normalCount
  unfold switchedPrice switchedWeight switchClock
  fun_prop

theorem measurable_switchedEligible {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (ζ : ℝ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) : MeasurableSet {ω | switchedEligible k ζ o (q ω) (t ω)} := by
  have hw : Measurable (fun ω => o.value (insert o.current (q ω).accepted)-(q ω).value) :=
    ((show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A))
      from Measurable.of_discrete).comp hq.accepted).sub hq.value
  convert (measurableSet_lt hq.scale (measurable_const (a := o.value {o.current}))).ite
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) hw)
    (measurableSet_lt (measurable_switchedPrice hq k ζ ht) hw) using 1
  ext ω
  change (if (q ω).scale < o.value {o.current} then
      0 < o.value (insert o.current (q ω).accepted)-(q ω).value
    else switchedPrice (q ω) k ζ (t ω) < o.value (insert o.current (q ω).accepted)-(q ω).value) ↔
    ((0 < o.value (insert o.current (q ω).accepted)-(q ω).value ∧
      (q ω).scale < o.value {o.current}) ∨
     (switchedPrice (q ω) k ζ (t ω) < o.value (insert o.current (q ω).accepted)-(q ω).value ∧
       ¬(q ω).scale < o.value {o.current}))
  split_ifs <;> tauto


theorem measurable_switchedExposure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PricingCore n} (hq : MeasurableCore q) (k : ℕ) (ζ : ℝ) (o : Observation n)
    {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => switchedExposure k ζ o
      ⟨[], fun _ => 0, (q ω).1, (q ω).2.1, (q ω).2.2⟩ (t ω)) := by
  classical
  have hlookup := (hq.history.comp measurable_fst).lookup measurable_snd
    (hq.current.comp measurable_fst)
  exact measurable_variable_intervalIntegral _
    (Measurable.ite (measurable_switchedEligible hlookup k ζ o measurable_snd)
      measurable_const measurable_const) t ht

theorem measurable_switchedStepAt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (o : Observation n) (q : Ω → PricingCore n) (hq : MeasurableCore q)
    (raw coin : Ω → ℝ) (hr : Measurable raw) (hc : Measurable coin) :
    MeasurableCore (fun ω => (switchedStepAt n k ζ (raw ω) (coin ω)
      (q ω).1 (q ω).2.1 (q ω).2.2 o).1) ∧
    Measurable (fun ω => (switchedStepAt n k ζ (raw ω) (coin ω)
      (q ω).1 (q ω).2.1 (q ω).2.2 o).2) := by
  classical
  let t : Ω → ℝ := fun ω => (raw ω-sampleCutoff k)/(1-sampleCutoff k)
  have ht : Measurable t := (hr.sub measurable_const).div_const _
  let nextValue : Ω → ℝ := fun ω => o.value (insert o.current (q ω).1.accepted)
  have hnext : Measurable nextValue :=
    (show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A)) from
      Measurable.of_discrete).comp hq.current.accepted
  let w : Ω → ℝ := fun ω => nextValue ω-(q ω).1.value
  have hw : Measurable w := hnext.sub hq.current.value
  let accept : Ω → Bool := fun ω => decide (switchedEligible k ζ o (q ω).1 (t ω) ∧
    coin ω ≤ Real.exp (-switchedExposure k ζ o ⟨[],fun _ => 0,(q ω).1,(q ω).2.1,(q ω).2.2⟩ (t ω)))
  have haccept : MeasurableSet {ω | accept ω = true} := by
    simp only [accept, decide_eq_true_eq]
    exact (measurable_switchedEligible hq.current k ζ o ht).inter
      (measurableSet_le hc ((measurable_switchedExposure hq k ζ o ht).neg.exp))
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
    (MeasurableCore.ite (measurableSet_lt (measurable_const (a := switchedHorizon k ζ)) ht) hq
      (MeasurableCore.ite (p := fun ω => accept ω = true ∨ reset ω) (haccept.union hreset) hrecorded hq))
  have fst_ite (p : Prop) [Decidable p] (a b : PricingCore n × Bool) :
      (if p then a else b).1 = if p then a.1 else b.1 := by split <;> rfl
  constructor
  · simpa only [switchedStepAt, t, w, nextValue, accept, reset, acceptedSnap, snap,
      resetSnap, finalSnap, recorded, sampleSnap, sampled, fst_ite, Prod.eta] using h
  · have ha : Measurable accept := measurable_to_bool haccept
    have hd : Measurable (fun ω => if raw ω < sampleCutoff k then false
        else if switchedHorizon k ζ < t ω then false else accept ω) :=
      Measurable.ite (measurableSet_lt hr (measurable_const (a := sampleCutoff k)))
      (measurable_const (a := false))
      (Measurable.ite (measurableSet_lt (measurable_const (a := switchedHorizon k ζ)) ht)
        (measurable_const (a := false)) ha)
    convert hd using 1
    funext ω
    dsimp only [switchedStepAt, t, accept]
    split_ifs <;> simp_all


end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedMeasurableCore -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

theorem measurable_switchedCoreRunList {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) : MeasurableCore (fun ω => switchedCoreRunList k ζ f M (times ω) (coins ω) l) := by
  have aux : ∀ (l : List (Fin n)) (q : Ω → PricingCore n), MeasurableCore q →
      MeasurableCore (fun ω => l.foldl (switchedCoreStep k ζ f (times ω) (coins ω)) (q ω)) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih =>
      intro q hq
      exact ih _ (measurable_switchedStepAt k ζ (objectiveObservation f Finset.univ i) q hq
        (fun ω => times ω i) (fun ω => coins ω i) (ht i) (hc i)).1
  exact aux l _ (measurableCore_initial f M)

/-- The full retained active-set execution is jointly measurable in its
fixed-element timestamps and private coins. -/
theorem measurable_switchedCoreActiveRun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) :
    MeasurableCore (fun ω => switchedCoreActiveRun k ζ f M (times ω) (coins ω) S) := by
  exact MeasurableCore.select
    (fun cmp ω => switchedCoreRunList k ζ f M (times ω) (coins ω)
      (S.toList.mergeSort (fun a b => cmp (a,b))))
    (fun _ => measurable_switchedCoreRunList k ζ f M times coins ht hc _)
    (fun ω ij => decide (times ω ij.1 ≤ times ω ij.2)) (measurable_time_comparisons times ht)

/-- The same result holds jointly with a variable observation time. -/
theorem measurable_switchedCoreBefore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (S : Finset (Fin n)) (u : Ω → ℝ) (hu : Measurable u) :
    MeasurableCore (fun ω => switchedCoreRunList k ζ f M (times ω) (coins ω)
      ((timedArrivals S (times ω)).filter (fun e => times ω e < u ω))) := by
  classical
  have hbefore : Measurable (fun ω i => decide (times ω i < u ω)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (ht i) hu
  exact MeasurableCore.select
    (fun (choice : ((Fin n × Fin n) → Bool) × (Fin n → Bool)) ω =>
      switchedCoreRunList k ζ f M (times ω) (coins ω)
        ((S.toList.mergeSort (fun a b => choice.1 (a,b))).filter choice.2))
    (fun _ => measurable_switchedCoreRunList k ζ f M times coins ht hc _)
    (fun ω => ((fun ij => decide (times ω ij.1 ≤ times ω ij.2)),
      (fun i => decide (times ω i < u ω))))
    ((measurable_time_comparisons times ht).prodMk hbefore)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedScoreProcess -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
open scoped Classical

theorem switchedCoreActiveRun_eq_of_eqOn {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n))
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    switchedCoreActiveRun k ζ f M times coins S = switchedCoreActiveRun k ζ f M times' coins' S := by
  unfold switchedCoreActiveRun
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  exact switchedCoreRunList_congr_on k ζ f M times coins times' coins' _
    (fun i hi => ht i ((mem_timedArrivals S times i).mp hi))
    (fun i hi => hc i ((mem_timedArrivals S times i).mp hi))

theorem switchedCoreBefore_eq_of_eqOn {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins times' coins' : Fin n → ℝ) (S : Finset (Fin n)) (u : ℝ)
    (ht : ∀ i ∈ S, times i = times' i) (hc : ∀ i ∈ S, coins i = coins' i) :
    switchedCoreBefore k ζ f M times coins S u = switchedCoreBefore k ζ f M times' coins' S u := by
  unfold switchedCoreBefore
  rw [← timedArrivals_eq_of_eqOn S times times' ht]
  have hf : (timedArrivals S times).filter (fun i => times i < u) =
      (timedArrivals S times).filter (fun i => times' i < u) := by
    apply List.filter_congr
    intro i hi
    rw [ht i ((mem_timedArrivals S times i).mp hi)]
  rw [← hf]
  apply switchedCoreRunList_congr_on
  · intro i hi
    exact ht i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))
  · intro i hi
    exact hc i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))

/-- Unconditional pointwise independence of both removed coordinates. -/
theorem switchedDeleted_core_independent {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (t c : ℝ) :
    switchedCoreActiveRun k ζ f M times coins (S.erase i) =
      switchedCoreActiveRun k ζ f M (Function.update times i t) (Function.update coins i c) (S.erase i) := by
  apply switchedCoreActiveRun_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

theorem switchedDeleted_prefix_independent {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (u t c : ℝ) :
    switchedCoreBefore k ζ f M times coins (S.erase i) u =
      switchedCoreBefore k ζ f M (Function.update times i t) (Function.update coins i c) (S.erase i) u := by
  apply switchedCoreBefore_eq_of_eqOn
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]
  · intro j hj; simp [Function.update_of_ne (mem_erase.mp hj).1]

noncomputable def switchedPostCoreBefore {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) : PricingCore n :=
  switchedCoreBefore k ζ f M (postTimes k seed.1) seed.2 S (postRawTime k u)

noncomputable def switchedPostCoreRun {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) : PricingCore n :=
  switchedCoreActiveRun k ζ f M (postTimes k seed.1) seed.2 S

theorem measurable_switchedPostCoreBefore {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) : MeasurableCore (switchedPostCoreBefore k ζ f M S u) := by
  exact measurable_switchedCoreBefore k ζ f M (fun seed => postTimes k seed.1) Prod.snd
    (postTimes_measurable k Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S (fun _ => postRawTime k u) measurable_const

theorem switchedPostCoreRun_deleted_update {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (t c : ℝ) :
    switchedPostCoreRun k ζ f M (S.erase i) seed =
      switchedPostCoreRun k ζ f M (S.erase i) (Function.update seed.1 i t, Function.update seed.2 i c) := by
  unfold switchedPostCoreRun
  rw [postTimes_update]
  exact switchedDeleted_core_independent k ζ f M (postTimes k seed.1) seed.2 S i (postRawTime k t) c

noncomputable def switchedHistoryEligibility {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PricingCore n) (u : ℝ) : Bool :=
  decide (switchedEligible k ζ o (coreSnapshot q u) u)

theorem switchedHistoryEligibility_true {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PricingCore n) (u : ℝ) :
    switchedHistoryEligibility k ζ o q u = true ↔ switchedEligible k ζ o (coreSnapshot q u) u := by
  unfold switchedHistoryEligibility
  exact decide_eq_true_iff

theorem switchedHistoryEligibility_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PricingCore n) :
    Measurable (switchedHistoryEligibility k ζ o q) := by
  apply measurable_to_bool
  simp only [Set.preimage, Set.mem_singleton_iff, switchedHistoryEligibility, decide_eq_true_eq]
  have hhist : MeasurableHistory (fun _ : ℝ => q.2.1) := by
    induction q.2.1 with
    | nil => exact .nil
    | cons a l ih =>
      exact .cons measurable_const
        ⟨measurable_const,measurable_const,measurable_const,measurable_const,measurable_const⟩ ih
  exact measurable_switchedEligible
    (hhist.lookup measurable_id
      ⟨measurable_const,measurable_const,measurable_const,measurable_const,measurable_const⟩)
    k ζ o measurable_id

theorem switchedHistoryEligibility_exposure {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PricingCore n) (t : ℝ) :
    booleanExposure (switchedHistoryEligibility k ζ o q) t = switchedCoreExposure k ζ o q t := by
  unfold booleanExposure switchedCoreExposure switchedExposure
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  simp only [switchedHistoryEligibility_true, coreSnapshot]

theorem switchedPostCoreBefore_membership_survival {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu : u ≤ switchedHorizon k ζ) :
    let I := switchedHistoryEligibility k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed)
    i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted ↔ seed.1 i < u ∧ I (seed.1 i) = true ∧
      seed.2 i ≤ Real.exp (-booleanExposure I (seed.1 i)) := by
  dsimp only
  have h := switchedCoreBefore_membership_deleted k ζ hk f M (postTimes k seed.1) seed.2 S i hi
    (postTimes_injective k hk seed.1 hinj)
    (fun j hj => postRawTime_ge_sample k hk (seed.1 j) (hpos j)) (postRawTime k u)
    (by simpa only [postRawTime_rescale k hk] using hu)
  simpa [switchedPostCoreBefore, switchedPostCoreRun, postTimes, postRawTime_rescale k hk,
    (postRawTime_strictMono k hk).lt_iff_lt, switchedHistoryEligibility_true,
    switchedHistoryEligibility_exposure] using h

/-- Exact coordinate-averaged inclusion probability, with the deleted history
held fixed. No conditional-distribution hypothesis is assumed. -/
theorem switchedPost_inclusion_refresh {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (∫ pair, if i ∈ (switchedPostCoreBefore k ζ f M S u (refreshPricingSeed i seed pair)).1.accepted
      then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) =
    1-Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i)
      (switchedPostCoreRun k ζ f M (S.erase i) seed) u) := by
  let I := switchedHistoryEligibility k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed)
  have hI : Measurable I := switchedHistoryEligibility_measurable _ _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have h := switchedPostCoreBefore_membership_survival k ζ hk f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : switchedPostCoreRun k ζ f M (S.erase i) (refreshPricingSeed i seed pair) =
          switchedPostCoreRun k ζ f M (S.erase i) seed :=
        (switchedPostCoreRun_deleted_update k ζ f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simp only [refreshPricingSeed, h, I]
    _ = _ := by rw [uniform_survival_identity I hI u hu0 hu1, switchedHistoryEligibility_exposure]

theorem switchedPost_membership_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0)
      (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_switchedPostCoreBefore k ζ f M S u).current.accepted
    (fun A => if i ∈ A then (1 : ℝ) else 0)

/-- Every element has inclusion probability at most 1-exp(-u), in the actual
uncapped post-sample run. -/
theorem switchedPost_inclusion_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (∫ seed, if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    let F := fun seed => if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0
    have hF : Integrable F (pricingLaw (n+1)) := switchedPost_membership_integrable k ζ f M S i u
    rw [← pricing_integral_refresh i F hF]
    have hiF := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hF
    calc
      _ ≤ ∫ _seed : PricingSeed (n+1), (1-Real.exp (-u)) ∂pricingLaw (n+1) := by
        apply integral_mono_ae hiF.integral_prod_left (integrable_const _)
        filter_upwards [pricing_timestamps_good (n+1)] with seed hs
        change (∫ pair, F (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw) ≤ _
        rw [show F = (fun seed => if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0) from rfl,
          switchedPost_inclusion_refresh k ζ hk f M S i hi seed hs.1 hs.2 u hu0 hu1 huT]
        have he := (booleanExposure_bounds _ (switchedHistoryEligibility_measurable k ζ
          (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed)) u hu0).2
        rw [switchedHistoryEligibility_exposure] at he
        have hx := Real.exp_le_exp.mpr (neg_le_neg he)
        linarith
      _ = _ := by simp

theorem switchedPostCoreBefore_deleted_update {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (u t c : ℝ) :
    switchedPostCoreBefore k ζ f M (S.erase i) u seed =
      switchedPostCoreBefore k ζ f M (S.erase i) u (refreshPricingSeed i seed (t,c)) := by
  unfold switchedPostCoreBefore refreshPricingSeed
  dsimp only
  rw [postTimes_update]
  exact switchedDeleted_prefix_independent k ζ f M (postTimes k seed.1) seed.2 S i (postRawTime k u) (postRawTime k t) c

/-- The score identity of Lemma 4.1(c), integrated over exactly the item's two
private coordinates. -/
theorem switchedPost_score_refresh {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (∫ pair, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u (refreshPricingSeed i seed pair)).1 i u
      ∂unitLaw.prod unitLaw) =
    Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed) u) *
      switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u seed).1 i u := by
  let I := switchedHistoryEligibility k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed)
  let z := switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u seed).1 i u
  have hI : Measurable I := switchedHistoryEligibility_measurable _ _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then 0 else z ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have hscore := switchedCoreBefore_deletion_score k ζ (by omega) f hf hn M hM hMW
        (postTimes k (refreshPricingSeed i seed pair).1) (refreshPricingSeed i seed pair).2 S
        (postTimes_injective k hk _ hp.1) i hi
        (postRawTime_ge_sample k hk _ (hp.2.1 i)) (postRawTime k u) u
      change switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u (refreshPricingSeed i seed pair)).1 i u =
        if i ∈ (switchedPostCoreBefore k ζ f M S u (refreshPricingSeed i seed pair)).1.accepted then 0
        else switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u (refreshPricingSeed i seed pair)).1 i u at hscore
      rw [← switchedPostCoreBefore_deleted_update k ζ f M S seed i u pair.1 pair.2] at hscore
      have h := switchedPostCoreBefore_membership_survival k ζ hk f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : switchedPostCoreRun k ζ f M (S.erase i) (refreshPricingSeed i seed pair) =
          switchedPostCoreRun k ζ f M (S.erase i) seed :=
        (switchedPostCoreRun_deleted_update k ζ f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simpa only [refreshPricingSeed, h, I, z] using hscore
    _ = _ := by rw [uniform_score_survival I hI u hu0 hu1 z, switchedHistoryEligibility_exposure]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedScoreRegularity -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- Scores are jointly measurable in a measurable state and query time. -/
theorem measurable_switchedScore {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {q : Ω → PriceSnapshot n} (hq : MeasurableSnapshot q) (k : ℕ) (ζ : ℝ) (f : Objective n)
    (i : Fin n) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => switchedPricingScore f k ζ (q ω) i (t ω)) := by
  have h₁ : Measurable (fun A : Finset (Fin n) => f (insert i A)) := Measurable.of_discrete
  have h₂ : Measurable f := Measurable.of_discrete
  exact (((h₁.comp hq.accepted).sub (h₂.comp hq.accepted)).sub (measurable_switchedPrice hq k ζ ht)).max measurable_const

/-- A finite objective gives a uniform score bound independent of prices and
timestamps, provided the scale is nonnegative. -/
theorem switchedPricingScore_norm_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (i : Fin n) (t : ℝ) :
    ‖switchedPricingScore f k ζ q i t‖ ≤ 2 * ∑ A : Finset (Fin n), ‖f A‖ := by
  have hp := switchedPrice_nonnegative q hM k ζ t
  have h₁ : ‖f (insert i q.accepted)‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have h₂ : ‖f q.accepted‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ switchedPricingScore f k ζ q i t from le_max_right _ _)]
  apply max_le
  · have ha := le_abs_self (f (insert i q.accepted))
    have hb := neg_le_abs (f q.accepted)
    rw [Real.norm_eq_abs] at h₁ h₂
    linarith
  · positivity

theorem switchedScore_integrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] {q : Ω → PriceSnapshot n}
    (hq : MeasurableSnapshot q) (k : ℕ) (ζ : ℝ) (f : Objective n) (i : Fin n)
    (t : Ω → ℝ) (ht : Measurable t) (hM : ∀ ω, 0 ≤ (q ω).scale) :
    Integrable (fun ω => switchedPricingScore f k ζ (q ω) i (t ω)) ν := by
  apply Integrable.of_bound (measurable_switchedScore hq k ζ f i ht).aestronglyMeasurable (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun ω => switchedPricingScore_norm_bound k ζ f (q ω) (hM ω) i (t ω))

theorem switchedPost_score_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact switchedScore_integrable (pricingLaw n) (measurable_switchedPostCoreBefore k ζ f M S u).current k ζ f i
    (fun _ => u) measurable_const (fun seed =>
      (switchedCoreRunList_invariants k ζ hk f hn M hM hMW (postTimes k seed.1) seed.2 _).2.1)

/-- Unconditional score identity obtained by integrating the exact
coordinate-resampling identity. -/
theorem switchedPost_score_expectation {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) =
    ∫ seed, Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) seed) u) *
      switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u seed).1 i u ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [← pricing_integral_refresh i _ (switchedPost_score_integrable k ζ (by omega) f hn M hM hMW S i u)]
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    exact switchedPost_score_refresh k ζ hk f hf hn M hM hMW S i hi seed hs.1 hs.2 u hu0 hu1 huT

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedNetGain -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
open scoped Classical

theorem switchedCoreExposure_nonnegative {n : ℕ} (k : ℕ) (ζ : ℝ)
    (o : Observation n) (q : PricingCore n) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ switchedCoreExposure k ζ o q t := by
  have h := (booleanExposure_bounds (switchedHistoryEligibility k ζ o q)
    (switchedHistoryEligibility_measurable k ζ o q) t ht).1
  simpa only [switchedHistoryEligibility_exposure] using h

noncomputable def switchedArrivalNetGain {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PriceSnapshot n)
    (t : ℝ) : ℝ :=
  (o.value (insert o.current q.accepted)-q.value) -
    if q.scale < o.value {o.current} then 0 else switchedPrice q k ζ t

/-- An eligible arrival's net gain is nonnegative and dominates its positive
price-adjusted score; an ineligible one has zero positive score. -/
theorem switchedEligible_net_gain {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n) (q : PriceSnapshot n)
    (t : ℝ) (hM : 0 ≤ q.scale) :
    (if switchedEligible k ζ o q t then switchedArrivalNetGain k ζ o q t else 0) ≥
      max (o.value (insert o.current q.accepted)-q.value-switchedPrice q k ζ t) 0 := by
  classical
  have hp := switchedPrice_nonnegative q hM k ζ t
  unfold switchedArrivalNetGain switchedEligible
  split_ifs <;> apply max_le <;> linarith

/-- Integrating the fresh private coin supplies the survival factor multiplying
the deleted-run score. The timestamp is held fixed in this step. -/
theorem switchedCoin_net_gain_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (q : PricingCore n)
    (i : Fin n) (raw : ℝ) (hsample : sampleCutoff k ≤ raw)
    (hstop : (raw-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ)
    (ht0 : 0 ≤ (raw-sampleCutoff k)/(1-sampleCutoff k))
    (hM : 0 ≤ q.1.scale) (hv : q.1.value = f q.1.accepted) :
    let t := (raw-sampleCutoff k)/(1-sampleCutoff k)
    let o := objectiveObservation f Finset.univ i
    let τ := switchedExposure k ζ o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t
    Real.exp (-τ)*switchedPricingScore f k ζ q.1 i t ≤
      ∫ coin, if (switchedStepAt n k ζ raw coin q.1 q.2.1 q.2.2 o).2 then
        switchedArrivalNetGain k ζ o q.1 t else 0 ∂unitLaw := by
  classical
  dsimp only
  let t := (raw-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f Finset.univ i
  let τ := switchedExposure k ζ o ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ t
  have hτ : 0 ≤ τ := switchedCoreExposure_nonnegative k ζ o q t ht0
  have hn := switchedEligible_net_gain k ζ o q.1 t hM
  have hscore : max (o.value (insert o.current q.1.accepted)-q.1.value-switchedPrice q.1 k ζ t) 0 =
      switchedPricingScore f k ζ q.1 i t := by simp [o, objectiveObservation, Observation.value, switchedPricingScore, hv]
  rw [hscore] at hn
  have heq : (fun coin => if (switchedStepAt n k ζ raw coin q.1 q.2.1 q.2.2 o).2 then
      switchedArrivalNetGain k ζ o q.1 t else 0) =
      (fun coin => if coin ≤ Real.exp (-τ) then (if switchedEligible k ζ o q.1 t then switchedArrivalNetGain k ζ o q.1 t else 0) else 0) := by
    funext coin
    rw [switchedStepAt_decision k ζ raw coin q.1 q.2.1 q.2.2 o hsample hstop]
    by_cases he : switchedEligible k ζ o q.1 t <;> by_cases hc : coin ≤ Real.exp (-τ) <;>
      simp only [decide_eq_true_eq, t, o, τ] at * <;> simp_all
  change Real.exp (-τ)*switchedPricingScore f k ζ q.1 i t ≤ _
  rw [heq, uniform_attenuation_test τ _ hτ]
  exact mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le

noncomputable def switchedStepNetGain {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (q : PricingCore n)
    (i : Fin n) (raw coin : ℝ) : ℝ :=
  if (switchedStepAt n k ζ raw coin q.1 q.2.1 q.2.2 (objectiveObservation f univ i)).2 then
    switchedArrivalNetGain k ζ (objectiveObservation f univ i) q.1 ((raw-sampleCutoff k)/(1-sampleCutoff k)) else 0

theorem switchedStepAt_true_iff {n : ℕ} (k : ℕ) (ζ : ℝ) (raw coin : ℝ)
    (q : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (D : ℕ) (o : Observation n) :
    (switchedStepAt n k ζ raw coin q history D o).2 = true ↔
      sampleCutoff k ≤ raw ∧ (raw-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ ∧
      switchedEligible k ζ o q ((raw-sampleCutoff k)/(1-sampleCutoff k)) ∧
      coin ≤ Real.exp (-switchedExposure k ζ o ⟨[],fun _ => 0,q,history,D⟩ ((raw-sampleCutoff k)/(1-sampleCutoff k))) := by
  unfold switchedStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem switchedStepNetGain_nonnegative {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (q : PricingCore n)
    (hM : 0 ≤ q.1.scale) (i : Fin n) (raw coin : ℝ) : 0 ≤ switchedStepNetGain k ζ f q i raw coin := by
  unfold switchedStepNetGain
  split_ifs with ha
  · have he := (switchedStepAt_true_iff k ζ raw coin q.1 q.2.1 q.2.2 _).mp ha
    have hg := switchedEligible_net_gain k ζ (objectiveObservation f univ i) q.1
      ((raw-sampleCutoff k)/(1-sampleCutoff k)) hM
    rw [if_pos he.2.2.1] at hg
    exact (le_max_right _ _).trans hg
  · exact le_rfl

theorem switchedStepNetGain_norm_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (q : PricingCore n)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale) (i : Fin n) (raw coin : ℝ) :
    ‖switchedStepNetGain k ζ f q i raw coin‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg (switchedStepNetGain_nonnegative k ζ f q hM i raw coin)]
  have h₁ : ‖f (insert i q.1.accepted)‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have h₂ : ‖f q.1.accepted‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have hp := switchedPrice_nonnegative q.1 hM k ζ ((raw-sampleCutoff k)/(1-sampleCutoff k))
  have ha := le_abs_self (f (insert i q.1.accepted))
  have hb := neg_le_abs (f q.1.accepted)
  rw [Real.norm_eq_abs] at h₁ h₂
  have hB : 0 ≤ ∑ A : Finset (Fin n), ‖f A‖ := by positivity
  unfold switchedStepNetGain switchedArrivalNetGain
  simp only [objectiveObservation, Observation.value, inter_univ, hv]
  split_ifs <;> linarith

theorem switchedMeasurable_stepNetGain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (f : Objective n) (q : Ω → PricingCore n) (hq : MeasurableCore q)
    (i : Fin n) (raw coin : Ω → ℝ) (hr : Measurable raw) (hc : Measurable coin) :
    Measurable (fun ω => switchedStepNetGain k ζ f (q ω) i (raw ω) (coin ω)) := by
  let t := fun ω => (raw ω-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  have ht : Measurable t := (hr.sub measurable_const).div_const _
  have he : MeasurableSet {ω | (switchedStepAt n k ζ (raw ω) (coin ω)
      (q ω).1 (q ω).2.1 (q ω).2.2 o).2 = true} := by
    simp only [switchedStepAt_true_iff]
    exact (measurableSet_le measurable_const hr).inter
      ((measurableSet_le ht measurable_const).inter
        ((measurable_switchedEligible hq.current k ζ o ht).inter (measurableSet_le hc (measurable_switchedExposure hq k ζ o ht).neg.exp)))
  have hval : Measurable (fun ω => o.value (insert o.current (q ω).1.accepted)) :=
    (show Measurable (fun A : Finset (Fin n) => o.value (insert o.current A)) from
      Measurable.of_discrete).comp hq.current.accepted
  have hprice : Measurable (fun ω => if (q ω).1.scale < o.value {o.current} then (0 : ℝ)
      else switchedPrice (q ω).1 k ζ (t ω)) :=
    Measurable.ite (measurableSet_lt hq.current.scale measurable_const) measurable_const (measurable_switchedPrice hq.current k ζ ht)
  exact Measurable.ite he ((hval.sub hq.current.value).sub hprice) measurable_const

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedNetExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
open scoped Classical

/-- Admissible test weights for the net-gain inequality. The boundedness is
required only on the active time interval, allowing either comparator cutoff. -/
structure SwitchedTestWeight (k : ℕ) (ζ : ℝ) where
  toFun : ℝ → ℝ
  measurable : Measurable toFun
  nonnegative : ∀ t, 0 ≤ t → t ≤ switchedHorizon k ζ → 0 ≤ toFun t
  le_one : ∀ t, 0 ≤ t → t ≤ switchedHorizon k ζ → toFun t ≤ 1

instance (k : ℕ) (ζ : ℝ) : CoeFun (SwitchedTestWeight k ζ) (fun _ => ℝ → ℝ) := ⟨SwitchedTestWeight.toFun⟩

theorem switchedWeight_le_one (k : ℕ) (ζ t : ℝ) (ht : t ≤ switchedHorizon k ζ) :
    switchedWeight k ζ t ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hm := min_le_right t ζ
  unfold switchClock switchedHorizon at *
  linarith

noncomputable def switchedFullTestWeight (k : ℕ) (ζ : ℝ) : SwitchedTestWeight k ζ where
  toFun := switchedWeight k ζ
  measurable := ((measurable_id.add (measurable_id.min measurable_const)).sub measurable_const).exp
  nonnegative := fun _ _ _ => (Real.exp_pos _).le
  le_one := fun t _ ht => switchedWeight_le_one k ζ t ht

noncomputable def switchedEarlyTestWeight (k : ℕ) (ζ : ℝ) : SwitchedTestWeight k ζ where
  toFun := fun t => if t < ζ then switchedWeight k ζ t else 0
  measurable := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (switchedFullTestWeight k ζ).measurable measurable_const
  nonnegative := by intro t _ _; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  le_one := by intro t _ ht; split_ifs; exact switchedWeight_le_one k ζ t ht; norm_num

noncomputable def switchedLateTestWeight (k : ℕ) (ζ : ℝ) : SwitchedTestWeight k ζ where
  toFun := fun t => if t < ζ then 0 else switchedWeight k ζ t
  measurable := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (switchedFullTestWeight k ζ).measurable
  nonnegative := by intro t _ _; split_ifs; exact le_rfl; exact (Real.exp_pos _).le
  le_one := by intro t _ ht; split_ifs; norm_num; exact switchedWeight_le_one k ζ t ht

/-- The prefix exposure is the exposure of the completed execution. -/
theorem switchedPost_exposure_before {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (o : Observation n) (u : ℝ) (hu : 0 ≤ u) :
    switchedCoreExposure k ζ o (switchedPostCoreBefore k ζ f M S u seed) u = switchedCoreExposure k ζ o (switchedPostCoreRun k ζ f M S seed) u := by
  have h := switchedCoreBefore_exposure_completed k ζ hk f M (postTimes k seed.1) seed.2 S o (postRawTime k u)
    (postRawTime_ge_sample k hk u hu) (fun j _ => postRawTime_ge_sample k hk _ (hpos j))
  simpa only [switchedPostCoreBefore, switchedPostCoreRun, postRawTime_rescale k hk] using h

theorem measurable_switchedPostCoreBefore_joint {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) :
    MeasurableCore (fun x : PricingSeed n × ℝ => switchedPostCoreBefore k ζ f M S x.2 x.1) := by
  exact measurable_switchedCoreBefore k ζ f M (fun x : PricingSeed n × ℝ => postTimes k x.1.1) (fun x : PricingSeed n × ℝ => x.1.2)
    (postTimes_measurable k (fun x : PricingSeed n × ℝ => x.1.1) (fun i => (measurable_pi_apply i).comp measurable_fst.fst))
    (fun i => (measurable_pi_apply i).comp measurable_fst.snd) S
    (fun x : PricingSeed n × ℝ => postRawTime k x.2) (measurable_const.add (measurable_snd.const_mul _))

noncomputable def switchedPostItemNetGain {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) : ℝ :=
  if 0 ≤ seed.1 i ∧ seed.1 i ≤ switchedHorizon k ζ then
    ψ (seed.1 i)*switchedStepNetGain k ζ f (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) i
      (postRawTime k (seed.1 i)) (seed.2 i)
  else 0

/-- The two cutoff weights partition every arrival's net payment exactly. -/
theorem switchedPostItemNetGain_split {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    switchedPostItemNetGain k ζ (switchedEarlyTestWeight k ζ) f M S i seed +
      switchedPostItemNetGain k ζ (switchedLateTestWeight k ζ) f M S i seed =
      switchedPostItemNetGain k ζ (switchedFullTestWeight k ζ) f M S i seed := by
  unfold switchedPostItemNetGain
  change (if _ then (if seed.1 i < ζ then switchedWeight k ζ (seed.1 i) else 0) * _ else 0) +
    (if _ then (if seed.1 i < ζ then 0 else switchedWeight k ζ (seed.1 i)) * _ else 0) =
    (if _ then switchedWeight k ζ (seed.1 i) * _ else 0)
  split_ifs <;> ring

theorem switchedPostItemNetGain_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (switchedPostItemNetGain k ζ ψ f M S i) := by
  have ht : Measurable (fun seed : PricingSeed n => seed.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hc : Measurable (fun seed : PricingSeed n => seed.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hq := (measurable_switchedPostCoreBefore_joint k ζ f M S).comp (measurable_id.prodMk ht)
  have hg := switchedMeasurable_stepNetGain k ζ f _ hq i (fun seed => postRawTime k (seed.1 i))
    (fun seed => seed.2 i) (measurable_const.add (ht.const_mul _)) hc
  have hw : Measurable (fun seed : PricingSeed n => ψ (seed.1 i)) :=
    ψ.measurable.comp ht
  exact Measurable.ite ((measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const))
    (hw.mul hg) measurable_const

theorem switchedPostItemNetGain_bounds {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    0 ≤ switchedPostItemNetGain k ζ ψ f M S i seed ∧
      ‖switchedPostItemNetGain k ζ ψ f M S i seed‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := switchedCoreRunList_invariants k ζ hk f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals S (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k (seed.1 i)))
  have hg := switchedStepNetGain_nonnegative k ζ f (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) hq.2.1 i
    (postRawTime k (seed.1 i)) (seed.2 i)
  have hb := switchedStepNetGain_norm_bound k ζ f (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) hq.1 hq.2.1 i
    (postRawTime k (seed.1 i)) (seed.2 i)
  unfold switchedPostItemNetGain
  split_ifs with ht
  · have hw0 : 0 ≤ ψ (seed.1 i) := ψ.nonnegative _ ht.1 ht.2
    have hw1 : ψ (seed.1 i) ≤ 1 := ψ.le_one _ ht.1 ht.2
    refine ⟨mul_nonneg hw0 hg, ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem switchedPostItemNetGain_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) : Integrable (switchedPostItemNetGain k ζ ψ f M S i) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (switchedPostItemNetGain_measurable k ζ ψ f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun seed => (switchedPostItemNetGain_bounds k ζ ψ hk f hn M hM hMW S i seed).2)

noncomputable def switchedPostWeightedScore {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  if 0 ≤ x.2 ∧ x.2 ≤ switchedHorizon k ζ then
    ψ x.2*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S x.2 x.1).1 i x.2 else 0

theorem switchedPostWeightedScore_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (switchedPostWeightedScore k ζ ψ f M S i) := by
  have hs := measurable_switchedScore (measurable_switchedPostCoreBefore_joint k ζ f M S).current k ζ f i measurable_snd
  have hw : Measurable (fun x : PricingSeed n × ℝ => ψ x.2) :=
    ψ.measurable.comp measurable_snd
  exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)) (hw.mul hs) measurable_const

theorem switchedPostWeightedScore_bounds {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ switchedPostWeightedScore k ζ ψ f M S i x ∧
      ‖switchedPostWeightedScore k ζ ψ f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := switchedCoreRunList_invariants k ζ hk f hn M hM hMW (postTimes k x.1.1) x.1.2
    ((timedArrivals S (postTimes k x.1.1)).filter (fun j => postTimes k x.1.1 j < postRawTime k x.2))
  have hb := switchedPricingScore_norm_bound k ζ f (switchedPostCoreBefore k ζ f M S x.2 x.1).1 hq.2.1 i x.2
  unfold switchedPostWeightedScore
  split_ifs with ht
  · have hw0 : 0 ≤ ψ x.2 := ψ.nonnegative _ ht.1 ht.2
    have hw1 : ψ x.2 ≤ 1 := ψ.le_one _ ht.1 ht.2
    refine ⟨mul_nonneg hw0 (le_max_right _ _), ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem switchedPostWeightedScore_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (switchedPostWeightedScore k ζ ψ f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (switchedPostWeightedScore_measurable k ζ ψ f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (switchedPostWeightedScore_bounds k ζ ψ hk f hn M hM hMW S i x).2)

/-- Time and execution expectation can be exchanged for the bounded weighted
score process. -/
theorem switchedPost_score_fubini {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hT0 : 0 ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1) :
    (∫ seed, ∫ u, switchedPostWeightedScore k ζ ψ f M S i (seed,u) ∂unitLaw ∂pricingLaw n) =
    ∫ u in 0..switchedHorizon k ζ, ψ u*
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  rw [integral_integral_swap (f := fun seed u => switchedPostWeightedScore k ζ ψ f M S i (seed,u))
    (switchedPostWeightedScore_integrable k ζ ψ hk f hn M hM hMW S i)]
  calc
    _ = ∫ u, if u ≤ switchedHorizon k ζ then ψ u*
        (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) else 0 ∂unitLaw := by
      apply integral_congr_ae
      have ha : ∀ᵐ u ∂unitLaw, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [ha] with u hu
      by_cases h : u ≤ switchedHorizon k ζ
      · simp only [switchedPostWeightedScore, hu.1, h, and_self, ↓reduceIte, integral_const_mul]
      · simp only [switchedPostWeightedScore, h, and_false, ↓reduceIte, integral_zero]
    _ = _ := unit_integral_truncate _ _ hT0 hT1

/-- The arrival state after refreshing i is exactly the unchanged deleted
prefix at the fresh time. -/
theorem switchedPost_arrival_refresh_state {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ)
    (hinj : Function.Injective (refreshPricingSeed i seed pair).1) :
    switchedPostCoreBefore k ζ f M S pair.1 (refreshPricingSeed i seed pair) =
      switchedPostCoreBefore k ζ f M (S.erase i) pair.1 seed := by
  have h := switchedCoreBefore_delete k ζ f M (postTimes k (refreshPricingSeed i seed pair).1)
    (refreshPricingSeed i seed pair).2 S i (postRawTime k pair.1)
    (postTimes_injective k hk _ hinj) (by simp [postTimes, refreshPricingSeed])
  change switchedPostCoreBefore k ζ f M S pair.1 (refreshPricingSeed i seed pair) =
    switchedPostCoreBefore k ζ f M (S.erase i) pair.1 (refreshPricingSeed i seed pair) at h
  rw [← switchedPostCoreBefore_deleted_update k ζ f M S seed i pair.1 pair.1 pair.2] at h
  exact h

noncomputable def switchedDeletedArrivalNet {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) : ℝ :=
  if 0 ≤ pair.1 ∧ pair.1 ≤ switchedHorizon k ζ then
    ψ pair.1 * switchedStepNetGain k ζ f (switchedPostCoreBefore k ζ f M (S.erase i) pair.1 seed) i
      (postRawTime k pair.1) pair.2 else 0

theorem switchedPostItemNetGain_refresh {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (fun pair => switchedPostItemNetGain k ζ ψ f M S i (refreshPricingSeed i seed pair)) =ᵐ[unitLaw.prod unitLaw]
      switchedDeletedArrivalNet k ζ ψ f M S i seed := by
  filter_upwards [refresh_timestamps_good i seed hinj hpos 0] with pair hp
  unfold switchedPostItemNetGain switchedDeletedArrivalNet
  simp only [refreshPricingSeed, Function.update_self]
  have h := switchedPost_arrival_refresh_state k ζ hk f M S i seed pair hp.1
  simp only [refreshPricingSeed] at h
  rw [h]

/-- The fresh-coin gain comparison at a fixed rescaled arrival time. -/
theorem switchedDeletedArrivalNet_coin_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ switchedHorizon k ζ) :
    ψ u * (Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i)
      (switchedPostCoreRun k ζ f M (S.erase i) seed) u) *
      switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u seed).1 i u) ≤
    ∫ coin, switchedDeletedArrivalNet k ζ ψ f M S i seed (u,coin) ∂unitLaw := by
  let q := switchedPostCoreBefore k ζ f M (S.erase i) u seed
  have hq := switchedCoreRunList_invariants k ζ (by omega) f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals (S.erase i) (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k u))
  have h := switchedCoin_net_gain_bound k ζ f q i (postRawTime k u)
    (postRawTime_ge_sample k hk u hu0)
    (by simpa only [postRawTime_rescale k hk] using huT)
    (by simpa only [postRawTime_rescale k hk] using hu0) hq.2.1 hq.1
  dsimp only at h
  simp only [postRawTime_rescale k hk] at h
  have hb : Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) q u)*switchedPricingScore f k ζ q.1 i u ≤
      ∫ coin, switchedStepNetGain k ζ f q i (postRawTime k u) coin ∂unitLaw := by
    simpa only [switchedStepNetGain, switchedCoreExposure, postRawTime_rescale k hk] using h
  have h' := mul_le_mul_of_nonneg_left hb (ψ.nonnegative u hu0 huT)
  dsimp only [q] at h'
  rw [switchedPost_exposure_before k ζ hk f M (S.erase i) seed hpos _ u hu0] at h'
  simpa only [switchedDeletedArrivalNet, hu0, huT, and_self, ↓reduceIte, integral_const_mul] using h'

theorem measurable_switchedPostCoreRun {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) : MeasurableCore (switchedPostCoreRun k ζ f M S) := by
  exact measurable_switchedCoreActiveRun k ζ f M (fun seed => postTimes k seed.1) Prod.snd
    (postTimes_measurable k Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S

noncomputable def switchedDeletedWeightedScore {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) x.1) x.2)*
    switchedPostWeightedScore k ζ ψ f M (S.erase i) i x

theorem switchedDeletedWeightedScore_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (switchedDeletedWeightedScore k ζ ψ f M S i) := by
  have he := measurable_switchedExposure ((measurable_switchedPostCoreRun k ζ f M (S.erase i)).comp measurable_fst) k ζ
    (objectiveObservation f univ i) measurable_snd
  exact he.neg.exp.mul (switchedPostWeightedScore_measurable k ζ ψ f M (S.erase i) i)

theorem switchedDeletedWeightedScore_bounds {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ switchedDeletedWeightedScore k ζ ψ f M S i x ∧
      ‖switchedDeletedWeightedScore k ζ ψ f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hb := switchedPostWeightedScore_bounds k ζ ψ hk f hn M hM hMW (S.erase i) i x
  refine ⟨mul_nonneg (Real.exp_pos _).le hb.1, ?_⟩
  by_cases ht : 0 ≤ x.2 ∧ x.2 ≤ switchedHorizon k ζ
  · have he0 : 0 ≤ switchedCoreExposure k ζ (objectiveObservation f univ i) (switchedPostCoreRun k ζ f M (S.erase i) x.1) x.2 :=
      switchedCoreExposure_nonnegative k ζ _ _ x.2 ht.1
    have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he0)
    unfold switchedDeletedWeightedScore
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by simpa using hb.2)
  · simp only [switchedDeletedWeightedScore, switchedPostWeightedScore, ht, ↓reduceIte, mul_zero, norm_zero]
    positivity

theorem switchedDeletedWeightedScore_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (switchedDeletedWeightedScore k ζ ψ f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (switchedDeletedWeightedScore_measurable k ζ ψ f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (switchedDeletedWeightedScore_bounds k ζ ψ hk f hn M hM hMW S i x).2)

theorem switchedDeletedWeightedScore_expectation {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (hT1 : switchedHorizon k ζ ≤ 1) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (u : ℝ) :
    (∫ seed, switchedDeletedWeightedScore k ζ ψ f M S i (seed,u) ∂pricingLaw n) =
      ∫ seed, switchedPostWeightedScore k ζ ψ f M S i (seed,u) ∂pricingLaw n := by
  by_cases ht : 0 ≤ u ∧ u ≤ switchedHorizon k ζ
  · have h := switchedPost_score_expectation k ζ hk f hf hn M hM hMW S i hi u ht.1
      (ht.2.trans hT1) ht.2
    calc
      _ = ψ u * (∫ seed, Real.exp (-switchedCoreExposure k ζ (objectiveObservation f univ i)
          (switchedPostCoreRun k ζ f M (S.erase i) seed) u)*
          switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M (S.erase i) u seed).1 i u ∂pricingLaw n) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [switchedDeletedWeightedScore, switchedPostWeightedScore]
        rw [if_pos ht]
        ring
      _ = ψ u * (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) :=
        congrArg (fun x : ℝ => ψ u*x) h.symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [switchedPostWeightedScore]
        rw [if_pos ht]

  · simp only [switchedDeletedWeightedScore, switchedPostWeightedScore, ht, ↓reduceIte, mul_zero, integral_zero]

theorem switchedDeletedArrivalNet_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Measurable (switchedDeletedArrivalNet k ζ ψ f M S i seed) := by
  have hq := (measurable_switchedPostCoreBefore_joint k ζ f M (S.erase i)).comp
    ((measurable_const (a := seed)).prodMk (measurable_fst : Measurable (fun x : ℝ × ℝ => x.1)))
  have hg := switchedMeasurable_stepNetGain k ζ f _ hq i (fun x : ℝ × ℝ => postRawTime k x.1) Prod.snd
    (measurable_const.add (measurable_fst.const_mul _)) measurable_snd
  have hw : Measurable (fun x : ℝ × ℝ => ψ x.1) := ψ.measurable.comp measurable_fst
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)) (hw.mul hg) measurable_const

theorem switchedDeletedArrivalNet_norm_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) :
    ‖switchedDeletedArrivalNet k ζ ψ f M S i seed pair‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hq := switchedCoreRunList_invariants k ζ hk f hn M hM hMW (postTimes k seed.1) seed.2
    ((timedArrivals (S.erase i) (postTimes k seed.1)).filter (fun j => postTimes k seed.1 j < postRawTime k pair.1))
  have hb := switchedStepNetGain_norm_bound k ζ f (switchedPostCoreBefore k ζ f M (S.erase i) pair.1 seed) hq.1 hq.2.1 i
    (postRawTime k pair.1) pair.2
  unfold switchedDeletedArrivalNet
  split_ifs with ht
  · have hw0 : 0 ≤ ψ pair.1 := ψ.nonnegative _ ht.1 ht.2
    have hw1 : ψ pair.1 ≤ 1 := ψ.le_one _ ht.1 ht.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · simp; positivity

theorem switchedDeletedArrivalNet_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 1 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Integrable (switchedDeletedArrivalNet k ζ ψ f M S i seed) (unitLaw.prod unitLaw) := by
  apply Integrable.of_bound (switchedDeletedArrivalNet_measurable k ζ ψ f M S i seed).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (switchedDeletedArrivalNet_norm_bound k ζ ψ hk f hn M hM hMW S i seed)

/-- Fubini over the two refreshed coordinates yields the one-item weighted
net-gain comparison for each fixed background execution. -/
theorem switchedDeletedArrivalNet_integral_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u, switchedDeletedWeightedScore k ζ ψ f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, switchedDeletedArrivalNet k ζ ψ f M S i seed pair ∂unitLaw.prod unitLaw := by
  have hg := switchedDeletedArrivalNet_integrable k ζ ψ (by omega) f hn M hM hMW S i seed
  have hd : Integrable (fun u => switchedDeletedWeightedScore k ζ ψ f M S i (seed,u)) unitLaw := by
    apply Integrable.of_bound
      ((switchedDeletedWeightedScore_measurable k ζ ψ f M S i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2*∑ A : Finset (Fin n), ‖f A‖)
    exact Filter.Eventually.of_forall (fun u => (switchedDeletedWeightedScore_bounds k ζ ψ (by omega) f hn M hM hMW S i (seed,u)).2)
  rw [integral_prod _ hg]
  apply integral_mono hd hg.integral_prod_left
  intro u
  by_cases hu : 0 ≤ u ∧ u ≤ switchedHorizon k ζ
  · have h := switchedDeletedArrivalNet_coin_bound k ζ ψ hk f hn M hM hMW S i seed hpos u hu.1 hu.2
    simpa [switchedDeletedWeightedScore, switchedPostWeightedScore, hu, mul_assoc, mul_comm, mul_left_comm] using h
  · simp only [switchedDeletedWeightedScore, switchedPostWeightedScore, switchedDeletedArrivalNet, hu, ↓reduceIte,
      mul_zero, integral_zero, le_refl]

/-- Lemma 4.2 for one actual item, with the paper's integrating factor. -/
theorem switchedPost_item_net_expectation {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (hT1 : switchedHorizon k ζ ≤ 1) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hT : 0 ≤ switchedHorizon k ζ) :
    (∫ u in 0..switchedHorizon k ζ, ψ u*
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, switchedPostItemNetGain k ζ ψ f M S i seed ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    have hW := switchedPostWeightedScore_integrable k ζ ψ (by omega) f hn M hM hMW S i
    have hD := switchedDeletedWeightedScore_integrable k ζ ψ (by omega) f hn M hM hMW S i
    have hG := switchedPostItemNetGain_integrable k ζ ψ (by omega) f hn M hM hMW S i
    have heq : (∫ seed, ∫ u, switchedDeletedWeightedScore k ζ ψ f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1)) =
        ∫ seed, ∫ u, switchedPostWeightedScore k ζ ψ f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1) := by
      rw [integral_integral_swap (f := fun seed u => switchedDeletedWeightedScore k ζ ψ f M S i (seed,u)) hD,
        integral_integral_swap (f := fun seed u => switchedPostWeightedScore k ζ ψ f M S i (seed,u)) hW]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (switchedDeletedWeightedScore_expectation k ζ ψ hk hT1 f hf hn M hM hMW S i hi)
    rw [← switchedPost_score_fubini k ζ ψ (by omega) f hn M hM hMW S i hT hT1,
      ← heq, ← pricing_integral_refresh i _ hG]
    have hrefresh := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hG
    apply integral_mono_ae hD.integral_prod_left hrefresh.integral_prod_left
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    change (∫ u, switchedDeletedWeightedScore k ζ ψ f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, switchedPostItemNetGain k ζ ψ f M S i (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw
    rw [integral_congr_ae (switchedPostItemNetGain_refresh k ζ ψ hk f M S i seed hs.1 hs.2)]
    exact switchedDeletedArrivalNet_integral_bound k ζ ψ hk f hn M hM hMW S i seed hs.2

/-- Sum the one-item inequalities and discard only nonnegative gains. -/
theorem switchedPost_net_expectation_sum {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (hk : 2 ≤ k) (hT1 : switchedHorizon k ζ ≤ 1) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S O : Finset (Fin n)) (hO : O ⊆ S) (hT : 0 ≤ switchedHorizon k ζ) :
    (∑ i ∈ O, ∫ u in 0..switchedHorizon k ζ, ψ u*
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, ∑ i ∈ S, switchedPostItemNetGain k ζ ψ f M S i seed ∂pricingLaw n := by
  rw [integral_finset_sum _ (fun i hi => switchedPostItemNetGain_integrable k ζ ψ (by omega) f hn M hM hMW S i)]
  calc
    _ ≤ ∑ i ∈ O, ∫ seed, switchedPostItemNetGain k ζ ψ f M S i seed ∂pricingLaw n :=
      sum_le_sum (fun i hi => switchedPost_item_net_expectation k ζ ψ hk hT1 f hf hn M hM hMW S i (hO hi) hT)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hO (fun i hi hni =>
      integral_nonneg (fun seed => (switchedPostItemNetGain_bounds k ζ ψ (by omega) f hn M hM hMW S i seed).1))

/-- The paper's early two-comparator and late optimum net inequalities share
exactly one total weighted net-payment budget. -/
theorem switchedTwoComparator_net_expectation {n : ℕ} (k : ℕ) (ζ : ℝ)
    (hk : 2 ≤ k) (hT0 : 0 ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (M : ℝ)
    (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S O₁ O₂ : Finset (Fin n)) (hO₁ : O₁ ⊆ S) (hO₂ : O₂ ⊆ S) :
    (∑ i ∈ O₁, ∫ u in 0..switchedHorizon k ζ, switchedEarlyTestWeight k ζ u *
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n)) +
    (∑ i ∈ O₂, ∫ u in 0..switchedHorizon k ζ, switchedLateTestWeight k ζ u *
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n)) ≤
    ∫ seed, ∑ i ∈ S, switchedPostItemNetGain k ζ (switchedFullTestWeight k ζ) f M S i seed ∂pricingLaw n := by
  have he := switchedPost_net_expectation_sum k ζ (switchedEarlyTestWeight k ζ) hk hT1 f hf hn M hM hMW S O₁ hO₁ hT0
  have hl := switchedPost_net_expectation_sum k ζ (switchedLateTestWeight k ζ) hk hT1 f hf hn M hM hMW S O₂ hO₂ hT0
  have hie := integrable_finset_sum S (fun i _ =>
    switchedPostItemNetGain_integrable k ζ (switchedEarlyTestWeight k ζ) (by omega) f hn M hM hMW S i)
  have hil := integrable_finset_sum S (fun i _ =>
    switchedPostItemNetGain_integrable k ζ (switchedLateTestWeight k ζ) (by omega) f hn M hM hMW S i)
  have h := add_le_add he hl
  rw [← integral_add hie hil] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with seed
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl (fun i _ => switchedPostItemNetGain_split k ζ f M S i seed)).symm

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedResidual -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
open scoped Classical

theorem switchedPostCoreBefore_subset {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) :
    (switchedPostCoreBefore k ζ f M S u seed).1.accepted ⊆ S := by
  intro i hi
  have h := switchedCoreRunList_accepted_subset k ζ f M (postTimes k seed.1) seed.2 _ hi
  exact (mem_timedArrivals S (postTimes k seed.1) i).mp
    (List.mem_of_mem_filter (List.mem_toFinset.mp h))

theorem switchedPost_inclusion_bound_all {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (∫ seed, if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  by_cases hi : i ∈ S
  · exact switchedPost_inclusion_bound k ζ hk f M S i hi u hu0 hu1 huT
  · have hzero : (fun seed => if i ∈ (switchedPostCoreBefore k ζ f M S u seed).1.accepted then (1 : ℝ) else 0) =
        (fun _ : PricingSeed n => (0 : ℝ)) := by
      funext seed
      exact if_neg (fun h => hi (switchedPostCoreBefore_subset k ζ f M S u seed h))
    rw [hzero, integral_zero]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))

/-- The random-set residual estimate in Lemma 4.3, for the executed prefix. -/
theorem switchedPost_residual_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n)
    (hf : Submodular f) (M : ℝ) (S O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ switchedHorizon k ζ) :
    (μ+(1-μ)*Real.exp (-u))*f O ≤
      ∫ seed, f (O ∪ (switchedPostCoreBefore k ζ f M S u seed).1.accepted) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have h := measure_union_monotonicity_bound (pricingLaw n)
    (fun seed => (switchedPostCoreBefore k ζ f M S u seed).1.accepted)
    (measurable_switchedPostCoreBefore k ζ f M S u).current.accepted f hf O μ hμ
    (1-Real.exp (-u))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)))
    (fun i => switchedPost_inclusion_bound_all k ζ hk f M S i u hu0 hu1 huT)
  simpa only [sub_sub_cancel] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedLedger -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

noncomputable def switchRate (ζ t : ℝ) : ℝ := if t < ζ then 2 else 1

theorem switchClock_continuous (ζ : ℝ) : Continuous (switchClock ζ) := by
  unfold switchClock
  fun_prop

theorem switchClock_right_derivative (ζ t : ℝ) :
    HasDerivWithinAt (switchClock ζ) (switchRate ζ t) (Set.Ioi t) t := by
  by_cases ht : t < ζ
  · have he : switchClock ζ =ᶠ[𝓝 t] (fun u => u+u) := by
      filter_upwards [gt_mem_nhds ht] with u hu
      simp [switchClock, min_eq_left hu.le]
    have hd := ((hasDerivAt_id t).add (hasDerivAt_id t)).congr_of_eventuallyEq he
    convert hd.hasDerivWithinAt (s := Set.Ioi t) using 1 <;> norm_num [switchRate, ht]
  · have hge : ζ ≤ t := le_of_not_gt ht
    have hd := ((hasDerivAt_id t).add_const ζ).hasDerivWithinAt (s := Set.Ioi t)
    have h : HasDerivWithinAt (switchClock ζ) 1 (Set.Ioi t) t := hd.congr
      (fun u hu => by simp [switchClock, min_eq_right (hge.trans hu.le)])
      (by simp [switchClock, min_eq_right hge])
    simpa [switchRate, ht] using h

theorem switchRate_integrable (ζ s t : ℝ) :
    IntervalIntegrable (switchRate ζ) volume s t := by
  have hm : Measurable (switchRate ζ) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hi (a b : ℝ) : Integrable (switchRate ζ) (volume.restrict (Set.Ioc a b)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable 2
    exact Eventually.of_forall (fun u => by unfold switchRate; split_ifs <;> norm_num)
  exact ⟨hi s t, hi t s⟩

theorem switchedWeight_continuous (k : ℕ) (ζ : ℝ) : Continuous (switchedWeight k ζ) :=
  ((switchClock_continuous ζ).sub continuous_const).rexp

theorem switchedWeight_right_derivative (k : ℕ) (ζ t : ℝ) :
    HasDerivWithinAt (switchedWeight k ζ)
      (switchRate ζ t * switchedWeight k ζ t) (Set.Ioi t) t := by
  have h := ((switchClock_right_derivative ζ t).sub_const (pricingStop k)).exp
  convert h using 1
  · rfl
  · unfold switchedWeight
    ring

/-- Exact integration of chi*h across the nondifferentiable switch time.
Right derivatives suffice, so no unproved exceptional-point argument is used. -/
theorem switchedWeight_integral (k : ℕ) (ζ s t : ℝ) :
    (∫ u in s..t, switchRate ζ u * switchedWeight k ζ u) =
      switchedWeight k ζ t - switchedWeight k ζ s := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (switchedWeight_continuous k ζ).continuousOn
    (fun u _ => switchedWeight_right_derivative k ζ u)
  exact (switchRate_integrable ζ s t).mul_continuousOn
    (switchedWeight_continuous k ζ).continuousOn

noncomputable def switchedPotential {n : ℕ} (k : ℕ) (ζ : ℝ)
    (q : PriceSnapshot n) (t : ℝ) : ℝ :=
  Pricing.potential q.scale (priceLambda k) (epochWidth k) k
    (switchClock ζ q.epochStart) (switchClock ζ t) q.normalCount

noncomputable def switchedWeightedPrice {n : ℕ} (k : ℕ) (ζ : ℝ)
    (q : PriceSnapshot n) (t : ℝ) : ℝ :=
  Pricing.weightedPrice q.scale (priceLambda k) (epochWidth k) k
    (switchClock ζ q.epochStart) (switchClock ζ t) q.normalCount

theorem switchedWeightedPrice_eq {n : ℕ} (k : ℕ) (ζ : ℝ)
    (q : PriceSnapshot n) (t : ℝ) :
    switchedWeightedPrice k ζ q t = switchedWeight k ζ t * switchedPrice q k ζ t := by
  unfold switchedWeightedPrice Pricing.weightedPrice switchedPrice priceKappa switchedWeight
  rw [mul_div_cancel₀ _ (Real.exp_ne_zero _)]

theorem switchedPotential_nonnegative {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (q : PriceSnapshot n) (hq : 0 ≤ q.scale) (t : ℝ) :
    0 ≤ switchedPotential k ζ q t :=
  Pricing.potential_nonnegative _ _ _ _ _ _ _ hq (priceLambda_pos k hk)

theorem switchedPotential_normal_jump {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (q : PriceSnapshot n) (t : ℝ) :
    switchedPotential k ζ {q with normalCount := q.normalCount+1} t -
      switchedPotential k ζ q t = switchedWeightedPrice k ζ q t := by
  simpa [switchedPotential, switchedWeightedPrice, Nat.cast_add, Nat.cast_one] using
    Pricing.normal_jump q.scale (priceLambda k) (epochWidth k) k
      (switchClock ζ q.epochStart) (switchClock ζ t) q.normalCount (priceLambda_pos k hk).ne'

theorem switchedPotential_decay {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (q : PriceSnapshot n) (s t : ℝ) :
    switchedPotential k ζ q t - switchedPotential k ζ q s =
      -(k : ℝ) * ∫ u in s..t, switchRate ζ u * switchedWeightedPrice k ζ q u := by
  have hd (u : ℝ) : HasDerivWithinAt (switchedPotential k ζ q)
      (-(k : ℝ) * (switchRate ζ u * switchedWeightedPrice k ζ q u)) (Set.Ioi u) u := by
    have h := (Pricing.potential_derivative q.scale (priceLambda k) (epochWidth k) k
      (switchClock ζ q.epochStart) q.normalCount (switchClock ζ u)
      (priceLambda_pos k hk).ne').comp_hasDerivWithinAt u (switchClock_right_derivative ζ u)
    convert h using 1
    · rfl
    · unfold switchedWeightedPrice
      ring
  have hc : Continuous (switchedPotential k ζ q) := by
    unfold switchedPotential Pricing.potential
    have hclock := switchClock_continuous ζ
    fun_prop
  have hp : Continuous (switchedWeightedPrice k ζ q) := by
    unfold switchedWeightedPrice Pricing.weightedPrice
    have hclock := switchClock_continuous ζ
    fun_prop
  have hi := ((switchRate_integrable ζ s t).mul_continuousOn hp.continuousOn).const_mul (-(k : ℝ))
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hc.continuousOn (fun u _ => hd u) hi
  rw [intervalIntegral.integral_const_mul] at h
  exact h.symm

/-- Exact epoch reset injection, unchanged by the clock modification. -/
theorem switchedPotential_reset_bound {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ W t : ℝ)
    (q : PriceSnapshot n) (hM : q.scale ≤ W) :
    switchedPotential k ζ {q with epochStart := t, normalCount := 0} t ≤
      W*Real.exp (-priceLambda k*epochWidth k)/(Real.exp (priceLambda k)-1) :=
  by
    simpa only [switchedPotential, Nat.cast_zero] using
      Pricing.reset_injection q.scale W (priceLambda k) (epochWidth k) k
        (switchClock ζ t) hM (priceLambda_pos k hk)

/-- The unchanged normal-count barrier measured in integrated chi time. -/
theorem switchedPrice_barrier {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (t : ℝ)
    (hζ : ζ ≤ switchedHorizon k ζ) (ht : t ≤ switchedHorizon k ζ)
    (hj : (epochWidth k : ℝ) + priceNu k*k*
      (switchClock ζ t-switchClock ζ q.epochStart) ≤ q.normalCount) :
    q.scale ≤ switchedPrice q k ζ t := by
  have hclock : switchClock ζ t ≤ pricingStop k := by
    rw [← switchClock_horizon k ζ hζ]
    exact switchClock_mono ζ ht
  have h := Pricing.price_barrier q.scale (priceLambda k) (epochWidth k) k
    (switchClock ζ q.epochStart) (switchClock ζ t) (pricingStop k) q.normalCount
    hM (priceLambda_pos k hk) hclock hj
  exact h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedComparatorIntegrals -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- Exact early comparator coefficient, before any asymptotic relaxation. -/
theorem switchedComparator_early_integral (k : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ) :
    (∫ t in 0..ζ, switchedWeight k ζ t * Real.exp (-t)) =
      Real.exp (-switchedHorizon k ζ) * (1-Real.exp (-ζ)) := by
  have heq : (∫ t in 0..ζ, switchedWeight k ζ t * Real.exp (-t)) =
      ∫ t in 0..ζ, Real.exp (t-ζ-switchedHorizon k ζ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hζ] at ht
    exact switchedWeight_before k ζ t ht.2
  rw [heq]
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (t-ζ-switchedHorizon k ζ))
      (Real.exp (t-ζ-switchedHorizon k ζ)) t := by
    simpa using (((hasDerivAt_id t).sub_const ζ).sub_const (switchedHorizon k ζ)).exp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t => Real.exp (t-ζ-switchedHorizon k ζ)) from by fun_prop).intervalIntegrable 0 ζ)]
  simp only [sub_self, zero_sub]
  rw [sub_eq_add_neg (-ζ), Real.exp_add]
  ring

/-- Exact late comparator coefficient on the physical-time interval. -/
theorem switchedComparator_late_integral (k : ℕ) (ζ : ℝ)
    (hζ : ζ ≤ switchedHorizon k ζ) :
    (∫ t in ζ..switchedHorizon k ζ, switchedWeight k ζ t * Real.exp (-t)) =
      Real.exp (-switchedHorizon k ζ) * (switchedHorizon k ζ-ζ) := by
  have heq : (∫ t in ζ..switchedHorizon k ζ, switchedWeight k ζ t * Real.exp (-t)) =
      ∫ _t in ζ..switchedHorizon k ζ, Real.exp (-switchedHorizon k ζ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hζ] at ht
    exact switchedWeight_after k ζ t ht.1
  rw [heq, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedPostValueIntegrals -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset
open scoped Classical

theorem switched_intervalIntegrable_ite {f g : ℝ → ℝ} (ζ a b : ℝ)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => if t < ζ then f t else g t) volume a b := by
  exact ⟨Integrable.piecewise measurableSet_Iio hf.1.integrableOn hg.1.integrableOn,
    Integrable.piecewise measurableSet_Iio hf.2.integrableOn hg.2.integrableOn⟩

theorem switchedEarlyWeight_mul_integrable (k : ℕ) (ζ a b : ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) : IntervalIntegrable (fun t => switchedEarlyTestWeight k ζ t * g t) volume a b := by
  have h := switched_intervalIntegrable_ite ζ a b
    (((switchedWeight_continuous k ζ).mul hg).intervalIntegrable a b) (intervalIntegrable_const (c := (0 : ℝ)))
  simpa only [switchedEarlyTestWeight, ite_mul, zero_mul, Pi.mul_apply] using h

theorem switchedLateWeight_mul_integrable (k : ℕ) (ζ a b : ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) : IntervalIntegrable (fun t => switchedLateTestWeight k ζ t * g t) volume a b := by
  have h := switched_intervalIntegrable_ite ζ a b (intervalIntegrable_const (c := (0 : ℝ)))
    (((switchedWeight_continuous k ζ).mul hg).intervalIntegrable a b)
  simpa only [switchedLateTestWeight, ite_mul, zero_mul, Pi.mul_apply] using h

theorem switchedEarlyWeight_exp_integral (k : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hζT : ζ ≤ switchedHorizon k ζ) :
    (∫ t in 0..switchedHorizon k ζ, switchedEarlyTestWeight k ζ t * Real.exp (-t)) =
      Real.exp (-switchedHorizon k ζ)*(1-Real.exp (-ζ)) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (switchedEarlyWeight_mul_integrable k ζ 0 ζ _ hc)
    (switchedEarlyWeight_mul_integrable k ζ ζ (switchedHorizon k ζ) _ hc)]
  have he : (∫ t in 0..ζ, switchedEarlyTestWeight k ζ t * Real.exp (-t)) =
      ∫ t in 0..ζ, switchedWeight k ζ t * Real.exp (-t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hζ
    intro t ht
    simp [switchedEarlyTestWeight, ht.2]
  have hz : (∫ t in ζ..switchedHorizon k ζ, switchedEarlyTestWeight k ζ t * Real.exp (-t)) = 0 := by
    calc
      _ = ∫ _t in ζ..switchedHorizon k ζ, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hζT
        intro t ht
        simp [switchedEarlyTestWeight, not_lt.mpr ht.1.le]
      _ = 0 := by simp
  rw [he, hz, add_zero, switchedComparator_early_integral k ζ hζ]

theorem switchedLateWeight_exp_integral (k : ℕ) (ζ : ℝ) (hζ : 0 ≤ ζ)
    (hζT : ζ ≤ switchedHorizon k ζ) :
    (∫ t in 0..switchedHorizon k ζ, switchedLateTestWeight k ζ t * Real.exp (-t)) =
      Real.exp (-switchedHorizon k ζ)*(switchedHorizon k ζ-ζ) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (switchedLateWeight_mul_integrable k ζ 0 ζ _ hc)
    (switchedLateWeight_mul_integrable k ζ ζ (switchedHorizon k ζ) _ hc)]
  have hz : (∫ t in 0..ζ, switchedLateTestWeight k ζ t * Real.exp (-t)) = 0 := by
    calc
      _ = ∫ _t in 0..ζ, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hζ
        intro t ht
        simp [switchedLateTestWeight, ht.2]
      _ = 0 := by simp
  have he : (∫ t in ζ..switchedHorizon k ζ, switchedLateTestWeight k ζ t * Real.exp (-t)) =
      ∫ t in ζ..switchedHorizon k ζ, switchedWeight k ζ t * Real.exp (-t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hζT
    intro t ht
    simp [switchedLateTestWeight, not_lt.mpr ht.1.le]
  rw [he, hz, zero_add, switchedComparator_late_integral k ζ hζT]

noncomputable def switchedPostUnionIntegrand {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) (x : PricingSeed n × ℝ) : ℝ :=
  ψ x.2*f (O ∪ (switchedPostCoreBefore k ζ f M S x.2 x.1).1.accepted)

theorem switchedPost_union_window_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) :
    Integrable (timeWindow (switchedHorizon k ζ) (switchedPostUnionIntegrand k ζ ψ f M S O)) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  have hv : Measurable (fun A : Finset (Fin n) => f (O ∪ A)) := Measurable.of_discrete
  have hw : Measurable (fun x : PricingSeed n × ℝ => ψ x.2) :=
    ψ.measurable.comp measurable_snd
  have hg : Measurable (switchedPostUnionIntegrand k ζ ψ f M S O) :=
    hw.mul (hv.comp (measurable_switchedPostCoreBefore_joint k ζ f M S).current.accepted)
  have hm : Measurable (timeWindow (switchedHorizon k ζ) (switchedPostUnionIntegrand k ζ ψ f M S O)) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hg measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ A : Finset (Fin n), ‖f A‖)
  filter_upwards with x
  unfold timeWindow switchedPostUnionIntegrand
  split_ifs with ht
  · have hw0 : 0 ≤ ψ x.2 := ψ.nonnegative _ ht.1 ht.2
    have hw1 : ψ x.2 ≤ 1 := ψ.le_one _ ht.1 ht.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans
      (by simpa only [one_mul] using
        (single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ
          (O ∪ (switchedPostCoreBefore k ζ f M S x.2 x.1).1.accepted))))
  · simp; positivity

/-- The random-set lower bound integrated against any admissible test weight. -/
theorem switchedPost_union_integral_bound {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ)
    (hk : 2 ≤ k) (hT : 0 ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (hψi : IntervalIntegrable (fun u => ψ u*Real.exp (-u)) volume 0 (switchedHorizon k ζ))
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (S O : Finset (Fin n)) :
    (∫ u in 0..switchedHorizon k ζ, ψ u*Real.exp (-u))*f O ≤
      ∫ seed, (∫ u in 0..switchedHorizon k ζ, switchedPostUnionIntegrand k ζ ψ f M S O (seed,u)) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hi := switchedPost_union_window_integrable k ζ ψ f M S O
  rw [timeWindow_fubini (pricingLaw n) _ hT hT1 _ hi]
  have hb := intervalIntegral.integral_mono_on hT (hψi.mul_const (f O))
    (timeWindow_time_integrable (pricingLaw n) _ hT hT1 _ hi) (by
      intro u hu
      have hr := switchedPost_residual_bound k ζ hk f hf M S O 0
        (fun B _ => by simpa using hn B) u hu.1 (hu.2.trans hT1) hu.2
      simp only [zero_add, sub_zero, one_mul] at hr
      have h := mul_le_mul_of_nonneg_left hr (ψ.nonnegative u hu.1 hu.2)
      simpa only [switchedPostUnionIntegrand, integral_const_mul, mul_assoc] using h)
  rw [intervalIntegral.integral_mul_const] at hb
  exact hb

/-- Both expectation and time integration are legitimate for each weighted score. -/
theorem switchedPost_score_path_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ)
    (hk : 1 ≤ k) (hT : 0 ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (f : Objective n) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (fun seed => ∫ u in 0..switchedHorizon k ζ,
      ψ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact timeWindow_path_integrable (pricingLaw n) _ hT hT1 _
    (switchedPostWeightedScore_integrable k ζ ψ hk f hn M hM hMW S i)

theorem switchedPost_score_path_expectation {n : ℕ} (k : ℕ) (ζ : ℝ) (ψ : SwitchedTestWeight k ζ)
    (hk : 1 ≤ k) (hT : 0 ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (f : Objective n) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (i : Fin n) :
    (∫ seed, (∫ u in 0..switchedHorizon k ζ,
      ψ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) ∂pricingLaw n) =
    ∫ u in 0..switchedHorizon k ζ, ψ u*
      (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  have h := timeWindow_fubini (pricingLaw n) _ hT hT1 _
    (switchedPostWeightedScore_integrable k ζ ψ hk f hn M hM hMW S i)
  simpa only [integral_const_mul] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedCountTransitions -/
section
/-! The three possible changes to the count state: no change, normal
acceptance, or an epoch reset. -/
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

theorem switchedCoreStep_count_cases {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) :
    let r := switchedCoreStep k ζ f times coins q i
    let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
    (r.1.accepted.card ≤ q.1.accepted.card ∧ r.1.normalCount = q.1.normalCount ∧
      r.1.epochStart = q.1.epochStart ∧ r.2.2 = q.2.2) ∨
    (r.1.accepted.card ≤ q.1.accepted.card+1 ∧ r.1.normalCount = q.1.normalCount+1 ∧
      r.1.epochStart = q.1.epochStart ∧ r.2.2 = q.2.2 ∧
      switchedPrice q.1 k ζ t < f (insert i q.1.accepted)-q.1.value ∧ f {i} ≤ q.1.scale ∧
      sampleCutoff k ≤ times i ∧ t ≤ switchedHorizon k ζ) ∨
    (r.1.accepted.card ≤ q.1.accepted.card+1 ∧ r.1.normalCount = 0 ∧
      r.1.epochStart = t ∧ r.2.2 = q.2.2+1 ∧ sampleCutoff k ≤ times i ∧ t ≤ switchedHorizon k ζ) := by
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  let past : PricingMemory n := ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩
  have hval : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
    simp [o, objectiveObservation, Observation.value]
  have hsing : o.value {o.current} = f {i} := by simp [o, objectiveObservation, Observation.value]
  by_cases hs : times i < sampleCutoff k
  · left
    simp [switchedCoreStep, switchedStepAt, hs]
  · by_cases ht : switchedHorizon k ζ < t
    · left
      simp [switchedCoreStep, switchedStepAt, hs, ht, t]
    · have hs' := le_of_not_gt hs
      have ht' := le_of_not_gt ht
      by_cases he : q.1.scale < f {i}
      · by_cases ha : switchedEligible k ζ o q.1 t ∧ coins i ≤ Real.exp (-switchedExposure k ζ o past t)
        · right; right
          simp only [switchedCoreStep, switchedStepAt, hs, ↓reduceIte]
          simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, decide_true, Bool.true_eq, hsing, he, true_or, true_and]
          exact ⟨card_insert_le _ _,hs',ht'⟩
        · by_cases hw : f (insert i q.1.accepted)-q.1.value ≤ 0
          · right; right
            simp only [switchedCoreStep, switchedStepAt, hs, ↓reduceIte]
            simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
              show objectiveObservation f univ i = o from rfl,
              show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
              ha, decide_false, Bool.false_eq_true, hsing, hval, he, hw, false_or, true_and]
            exact ⟨by omega,hs',ht'⟩
          · left
            simp only [switchedCoreStep, switchedStepAt, hs, ↓reduceIte]
            simp [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht,
              show objectiveObservation f univ i = o from rfl,
              show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
              ha, hsing, hval, he, hw]
      · by_cases ha : switchedEligible k ζ o q.1 t ∧ coins i ≤ Real.exp (-switchedExposure k ζ o past t)
        · right; left
          have hel : switchedPrice q.1 k ζ t < f (insert i q.1.accepted)-q.1.value := by
            simpa only [switchedEligible, hsing, hval, if_neg he] using ha.1
          simp only [switchedCoreStep, switchedStepAt, hs, ↓reduceIte]
          simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht, ↓reduceIte,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, decide_true, Bool.true_eq, hsing, he, false_and, true_or, Nat.add_zero]
          exact ⟨card_insert_le _ _,rfl,rfl,rfl,hel,le_of_not_gt he,hs',ht'⟩
        · left
          simp only [switchedCoreStep, switchedStepAt, hs, ↓reduceIte]
          simp [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl, ht,
            show objectiveObservation f univ i = o from rfl,
            show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
            ha, hsing, he]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedCounts -/
section
/-! Count bounds for the actual switched transition. The price clock is
`switchClock ζ`; attenuation and arrivals retain their physical time. -/
namespace SubmodularSecretary.BeyondMain
open Finset

structure SwitchedCountBounds {n : ℕ} (k : ℕ) (ζ : ℝ) (q : PricingCore n) (t : ℝ) : Prop where
  start_le : q.1.epochStart ≤ t
  current : (q.1.normalCount : ℝ) ≤ epochWidth k+1+
    priceNu k*k*(switchClock ζ t-switchClock ζ q.1.epochStart)
  past : (q.1.accepted.card : ℝ) ≤ q.1.normalCount+
    priceNu k*k*switchClock ζ q.1.epochStart+q.2.2*(epochWidth k+2)

theorem SwitchedCountBounds.mono {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (q : PricingCore n) (s t : ℝ) (h : SwitchedCountBounds k ζ q s) (hst : s ≤ t) :
    SwitchedCountBounds k ζ q t := by
  have hrate : 0 ≤ priceNu k*k :=
    mul_nonneg ((priceNu_ge_one k hk).trans' (by norm_num)) (by positivity)
  refine ⟨h.start_le.trans hst, ?_, h.past⟩
  have hh := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (switchClock_mono ζ hst) (switchClock ζ q.1.epochStart)) hrate
  linarith [h.current]

noncomputable def switchedCountTime (k : ℕ) (ζ raw : ℝ) : ℝ :=
  min (switchedHorizon k ζ) (max 0 ((raw-sampleCutoff k)/(1-sampleCutoff k)))

theorem switchedCountTime_mono (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) :
    Monotone (switchedCountTime k ζ) := by
  intro s t hst
  apply min_le_min_left
  apply max_le_max_left
  exact div_le_div_of_nonneg_right (sub_le_sub_right hst _)
    (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)

theorem switchedCountTime_nonnegative (k : ℕ) (ζ : ℝ)
    (hT : 0 ≤ switchedHorizon k ζ) (raw : ℝ) : 0 ≤ switchedCountTime k ζ raw :=
  le_min hT (le_max_left _ _)

theorem switchedCountTime_le_stop (k : ℕ) (ζ raw : ℝ) :
    switchedCountTime k ζ raw ≤ switchedHorizon k ζ := min_le_left _ _

theorem switchedCoreStep_countBounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ : ζ ≤ switchedHorizon k ζ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale)
    (hq : SwitchedCountBounds k ζ q (switchedCountTime k ζ (times i))) :
    SwitchedCountBounds k ζ (switchedCoreStep k ζ f times coins q i)
      (switchedCountTime k ζ (times i)) := by
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  have hcases := switchedCoreStep_count_cases k ζ f times coins q i
  change _ ∨ _ ∨ _ at hcases
  rcases hcases with hsame | hnormal | hreset
  · rcases hsame with ⟨hcard,hj,hs,hD⟩
    refine ⟨by simpa only [hs] using hq.start_le,
      by simpa only [hj,hs] using hq.current, ?_⟩
    rw [hj,hs,hD]
    exact (show ((switchedCoreStep k ζ f times coins q i).1.accepted.card : ℝ) ≤
      q.1.accepted.card by exact_mod_cast hcard).trans hq.past
  · rcases hnormal with ⟨hcard,hj,hs,hD,hprice,hscale,hsample,hstop⟩
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsample) hp.le
    have ht : switchedCountTime k ζ (times i) = t := by
      change min (switchedHorizon k ζ) (max 0 t) = t
      rw [max_eq_right ht0, min_eq_right hstop]
    rw [ht] at hq ⊢
    have hw : f (insert i q.1.accepted)-q.1.value ≤ q.1.scale := by
      rw [hv]
      exact (marginal_le_singleton hf hn q.1.accepted i).trans hscale
    have hbar : (q.1.normalCount : ℝ) < epochWidth k+
        priceNu k*k*(switchClock ζ t-switchClock ζ q.1.epochStart) := by
      by_contra! h
      have hb := switchedPrice_barrier k (by omega) ζ q.1 hM t hζ hstop h
      linarith
    refine ⟨by simpa only [hs] using hq.start_le, ?_, ?_⟩
    · rw [hj,hs, Nat.cast_add, Nat.cast_one]
      linarith
    · rw [hj,hs,hD, Nat.cast_add, Nat.cast_one]
      have hc : ((switchedCoreStep k ζ f times coins q i).1.accepted.card : ℝ) ≤
          q.1.accepted.card+1 := by exact_mod_cast hcard
      linarith [hq.past]
  · rcases hreset with ⟨hcard,hj,hs,hD,hsample,hstop⟩
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsample) hp.le
    have ht : switchedCountTime k ζ (times i) = t := by
      change min (switchedHorizon k ζ) (max 0 t) = t
      rw [max_eq_right ht0, min_eq_right hstop]
    rw [ht] at hq ⊢
    refine ⟨by rw [hs], ?_, ?_⟩
    · rw [hj,hs, Nat.cast_zero, sub_self, mul_zero, add_zero]
      positivity
    · rw [hj,hs,hD, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
      have hc : ((switchedCoreStep k ζ f times coins q i).1.accepted.card : ℝ) ≤
          q.1.accepted.card+1 := by exact_mod_cast hcard
      nlinarith [hq.current,hq.past]

theorem switchedCoreFold_countBounds {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ : ζ ≤ switchedHorizon k ζ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (times coins : Fin n → ℝ)
    (q : PricingCore n) (u : ℝ) (hq : SwitchedCountBounds k ζ q u)
    (hv : q.1.value = f q.1.accepted) (hM : 0 ≤ q.1.scale)
    (l : List (Fin n)) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (hbefore : ∀ i ∈ l, u ≤ switchedCountTime k ζ (times i))
    (hu : u ≤ switchedHorizon k ζ) :
    SwitchedCountBounds k ζ (l.foldl (switchedCoreStep k ζ f times coins) q)
      (switchedHorizon k ζ) := by
  induction l generalizing q u with
  | nil => exact hq.mono k (by omega) ζ q u (switchedHorizon k ζ) hu
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    have hqi := hq.mono k (by omega) ζ q u (switchedCountTime k ζ (times i))
      (hbefore i (by simp))
    have hstep := switchedCoreStep_countBounds k hk ζ hζ f hf hn times coins q i hv hM hqi
    simp only [List.foldl_cons]
    apply ih (q := switchedCoreStep k ζ f times coins q i)
      (u := switchedCountTime k ζ (times i)) hstep
      (switchedCoreStep_value k ζ f times coins q i hv)
      (switchedCoreStep_scale_nonnegative k ζ f hn times coins q i hM) hs.2
    · intro j hj
      exact switchedCountTime_mono k hk ζ (hs.1 j hj)
    · exact switchedCountTime_le_stop k ζ (times i)

/-- The switched horizon has the same integrated service clock as the original
algorithm, so the actual uncapped count has exactly the original reset bound. -/
theorem switchedCore_count_excess {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ switchedHorizon k ζ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) :
    let q := switchedCoreActiveRun k ζ f 0 times coins S
    (q.1.accepted.card : ℝ) ≤ k + (epochWidth k+2)*((q.2.2 : ℝ)-resetAllowance k) := by
  have hT : 0 ≤ switchedHorizon k ζ := hζ0.trans hζ
  have hclock0 : switchClock ζ 0 = 0 := by simp [switchClock, min_eq_left hζ0]
  have hinit : SwitchedCountBounds k ζ (coreInitial f 0) 0 := by
    constructor <;> simp [coreInitial, hclock0] <;> positivity
  have h := switchedCoreFold_countBounds k hk ζ hζ f hf hn times coins
    (coreInitial f 0) 0 hinit rfl le_rfl
    (timedArrivals S times) (timedArrivals_sorted S times)
    (fun i _ => switchedCountTime_nonnegative k ζ hT (times i)) hT
  change SwitchedCountBounds k ζ (switchedCoreActiveRun k ζ f 0 times coins S)
    (switchedHorizon k ζ) at h
  dsimp only
  have hc := h.current
  rw [switchClock_horizon k ζ hζ] at hc
  have hν := priceNu_ge_one k (by omega)
  have hd : priceNu k*(k : ℝ) ≠ 0 := by positivity
  apply Pricing.count_rearrangement _ k (epochWidth k) (resetAllowance k)
    (switchedCoreActiveRun k ζ f 0 times coins S).2.2 (priceNu k) (pricingStop k)
  · unfold pricingStop
    exact mul_div_cancel₀ _ hd
  · nlinarith [hc,h.past]

end SubmodularSecretary.BeyondMain
end


/-! ## BeyondMain.SwitchedSnapshotJump -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

theorem switchedCoreStep_scale_no_reset_post {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hs : sampleCutoff k ≤ times i)
    (hD : (switchedCoreStep k ζ f times coins q i).2.2 = q.2.2) :
    (switchedCoreStep k ζ f times coins q i).1.scale = q.1.scale := by
  classical
  unfold switchedCoreStep switchedStepAt at hD ⊢
  simp only [not_lt.mpr hs, ↓reduceIte] at hD ⊢
  split_ifs at hD ⊢ <;> simp_all
  all_goals omega

noncomputable def switchedNormalPricePayment {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : ℝ :=
  if q.1.normalCount < (switchedCoreStep k ζ f times coins q i).1.normalCount
  then switchedWeightedPrice k ζ q.1 (switchedCountTime k ζ (times i)) else 0

/-- A normal jump is exactly its weighted price. A reset injects at most one
bounded epoch potential; all other post-sample transitions preserve it. -/
theorem switchedCoreStep_potential_jump {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n)
    (hM : 0 ≤ q.1.scale) (hW : q.1.scale ≤ optimum k f) (hsample : sampleCutoff k ≤ times i) :
    switchedPotential k ζ (switchedCoreStep k ζ f times coins q i).1 (switchedCountTime k ζ (times i))-
      switchedPotential k ζ q.1 (switchedCountTime k ζ (times i)) ≤ switchedNormalPricePayment k ζ f times coins q i +
      ((switchedCoreStep k ζ f times coins q i).2.2-q.2.2 : ℝ)*resetInjection k (optimum k f) := by
  have hcases := switchedCoreStep_count_cases k ζ f times coins q i
  rcases hcases with hsame | hnormal | hreset
  · rcases hsame with ⟨hcard,hj,hs,hD⟩
    have hscale := switchedCoreStep_scale_no_reset_post k ζ f times coins q i hsample hD
    simp [switchedPotential, hscale, hj, hs, hD, switchedNormalPricePayment]
  · rcases hnormal with ⟨hcard,hj,hs,hD,hprice,hscale,hsamp,hstop⟩
    have hscale' := switchedCoreStep_scale_no_reset_post k ζ f times coins q i hsample hD
    have heq := Pricing.normal_jump q.1.scale (priceLambda k) (epochWidth k) k (switchClock ζ q.1.epochStart)
      (switchClock ζ (switchedCountTime k ζ (times i))) q.1.normalCount (priceLambda_pos k (by omega)).ne'
    simp only [switchedPotential, switchedNormalPricePayment, hj, hs, hD, hscale', Nat.lt_succ_self,
      ↓reduceIte, sub_self, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact heq.le
  · rcases hreset with ⟨hcard,hj,hs,hD,hsamp,hstop⟩
    have ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k) :=
      div_nonneg (sub_nonneg.mpr hsample) (sub_nonneg.mpr (sampleCutoff_lt_one k hk).le)
    have ht : switchedCountTime k ζ (times i) = (times i-sampleCutoff k)/(1-sampleCutoff k) := by
      unfold switchedCountTime
      rw [max_eq_right ht0, min_eq_right hstop]
    have hinj := Pricing.reset_injection (switchedCoreStep k ζ f times coins q i).1.scale (optimum k f)
      (priceLambda k) (epochWidth k) k (switchClock ζ ((times i-sampleCutoff k)/(1-sampleCutoff k)))
      (switchedCoreStep_scale_le_optimum k ζ (by omega) f times coins q i hW) (priceLambda_pos k (by omega))
    have hpos := switchedPotential_nonnegative k (by omega) ζ q.1 hM (switchedCountTime k ζ (times i))
    simp only [switchedNormalPricePayment, hj, Nat.not_lt_zero, ↓reduceIte, hD, Nat.cast_add, Nat.cast_one]
    change switchedPotential k ζ (switchedCoreStep k ζ f times coins q i).1 (switchedCountTime k ζ (times i))-
      switchedPotential k ζ q.1 (switchedCountTime k ζ (times i)) ≤ _
    have hr : switchedPotential k ζ (switchedCoreStep k ζ f times coins q i).1 (switchedCountTime k ζ (times i)) ≤
        resetInjection k (optimum k f) := by
      simpa only [switchedPotential, hj, hs, ht, Nat.cast_zero, resetInjection] using hinj
    linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedPriceTrace -/
section
/-! Finite-arrival price ledger. The integral is split into the intervals
between consecutive retained states, making potential telescoping finite. -/
namespace SubmodularSecretary.BeyondMain

noncomputable def switchedPriceTrace {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ) :
    PricingCore n → ℝ → List (Fin n) → ℝ × ℝ
  | q, s, [] => (0, ∫ u in s..switchedHorizon k ζ, switchRate ζ u * switchedWeightedPrice k ζ q.1 u)
  | q, s, i::l =>
    let t := switchedCountTime k ζ (times i)
    let r := switchedCoreStep k ζ f times coins q i
    let rest := switchedPriceTrace k ζ f times coins r t l
    (switchedNormalPricePayment k ζ f times coins q i + rest.1,
      (∫ u in s..t, switchRate ζ u * switchedWeightedPrice k ζ q.1 u) + rest.2)

/-- Finite telescoping: every post-sample reset adds at most one injection. -/
theorem switchedPriceTrace_potential_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (f : Objective n)
    (hn : Nonnegative f) (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ)
    (hM : 0 ≤ q.1.scale) (hW : q.1.scale ≤ optimum k f)
    (l : List (Fin n)) (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) :
    switchedPotential k ζ (l.foldl (switchedCoreStep k ζ f times coins) q).1 (switchedHorizon k ζ) ≤
      switchedPotential k ζ q.1 s + (switchedPriceTrace k ζ f times coins q s l).1 -
      k*(switchedPriceTrace k ζ f times coins q s l).2 +
      ((l.foldl (switchedCoreStep k ζ f times coins) q).2.2-q.2.2 : ℝ)*resetInjection k (optimum k f) := by
  induction l generalizing q s with
  | nil =>
    have h := switchedPotential_decay k (by omega) ζ q.1 s (switchedHorizon k ζ)
    simp only [List.foldl_nil, switchedPriceTrace, add_zero, sub_self, zero_mul]
    linarith
  | cons i l ih =>
    have hstep := switchedCoreStep_potential_jump k hk ζ f times coins q i hM hW (hpost i (by simp))
    have hdecay := switchedPotential_decay k (by omega) ζ q.1 s (switchedCountTime k ζ (times i))
    have htail := ih (switchedCoreStep k ζ f times coins q i) (switchedCountTime k ζ (times i))
      (switchedCoreStep_scale_nonnegative k ζ f hn times coins q i hM)
      (switchedCoreStep_scale_le_optimum k ζ (by omega) f times coins q i hW)
      (fun j hj => hpost j (by simp [hj]))
    simp only [List.foldl_cons, switchedPriceTrace]
    linarith

/-- Price balance from a fixed initial sample scale. This is the finite-sum
form of Lemma 4.4(a); exposure/history identification is separate. -/
theorem switchedPostSample_price_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hW : M ≤ optimum k f)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, sampleCutoff k ≤ times i) :
    -((switchedCoreRunList k ζ f M times coins l).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤
      (switchedPriceTrace k ζ f times coins (coreInitial f M) 0 l).1-
        k*(switchedPriceTrace k ζ f times coins (coreInitial f M) 0 l).2 := by
  have h := switchedPriceTrace_potential_bound k hk ζ f hn times coins (coreInitial f M) 0 hM hW l hpost
  have hinit := Pricing.reset_injection M (optimum k f) (priceLambda k) (epochWidth k) k (switchClock ζ 0)
    hW (priceLambda_pos k (by omega))
  have hlast := (switchedCoreRunList_invariants k ζ (by omega) f hn M hM hW times coins l).2.1
  have hnonneg := switchedPotential_nonnegative k (by omega) ζ
    (switchedCoreRunList k ζ f M times coins l).1 hlast (switchedHorizon k ζ)
  change switchedPotential k ζ (switchedCoreRunList k ζ f M times coins l).1 (switchedHorizon k ζ) ≤ _ at h
  have hinit' : switchedPotential k ζ (coreInitial f M).1 0 ≤ resetInjection k (optimum k f) := by
    simpa only [switchedPotential, coreInitial, Nat.cast_zero, resetInjection] using hinit
  rw [show (coreInitial f M).2.2 = 0 from rfl, Nat.cast_zero, sub_zero] at h
  change switchedPotential k ζ (switchedCoreRunList k ζ f M times coins l).1 (switchedHorizon k ζ) ≤
    switchedPotential k ζ (coreInitial f M).1 0 + (switchedPriceTrace k ζ f times coins (coreInitial f M) 0 l).1-
    k*(switchedPriceTrace k ζ f times coins (coreInitial f M) 0 l).2+
    (switchedCoreRunList k ζ f M times coins l).2.2*resetInjection k (optimum k f) at h
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedValueTrace -/
section
namespace SubmodularSecretary.BeyondMain

noncomputable def switchedValueTrace {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) : PricingCore n → ℝ → List (Fin n) → ℝ × ℝ
  | q, s, [] => (0, ∫ u in s..switchedHorizon k ζ,
      (switchRate ζ u * switchedWeight k ζ u)*f q.1.accepted)
  | q, s, i::l =>
    let t := switchedCountTime k ζ (times i)
    let r := switchedCoreStep k ζ f times coins q i
    let rest := switchedValueTrace k ζ f times coins r t l
    (switchedWeight k ζ t*(f r.1.accepted-f q.1.accepted)+rest.1,
      (∫ u in s..t, (switchRate ζ u * switchedWeight k ζ u)*f q.1.accepted)+rest.2)

/-- Exact integration by parts for the finite switched execution, including
the change in derivative at zeta. No stochastic or history premises. -/
theorem switchedValueTrace_identity {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (switchedValueTrace k ζ f times coins q s l).1 =
      switchedWeight k ζ (switchedHorizon k ζ)*
        f (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted -
      switchedWeight k ζ s*f q.1.accepted-(switchedValueTrace k ζ f times coins q s l).2 := by
  induction l generalizing q s with
  | nil =>
    simp only [switchedValueTrace, List.foldl_nil, intervalIntegral.integral_mul_const,
      switchedWeight_integral]
    ring
  | cons i l ih =>
    have h := ih (switchedCoreStep k ζ f times coins q i) (switchedCountTime k ζ (times i))
    simp only [switchedValueTrace, List.foldl_cons, intervalIntegral.integral_mul_const,
      switchedWeight_integral]
    linarith

theorem switchedValueTrace_identity_at_horizon {n : ℕ} (k : ℕ) (ζ : ℝ)
    (hζ : ζ ≤ switchedHorizon k ζ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (switchedValueTrace k ζ f times coins q s l).1 =
      f (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted -
      switchedWeight k ζ s*f q.1.accepted-(switchedValueTrace k ζ f times coins q s l).2 := by
  simpa only [switchedWeight, switchClock_horizon k ζ hζ, sub_self, Real.exp_zero,
    one_mul] using switchedValueTrace_identity k ζ f times coins q s l

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedPathIntegral -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- Exact identification of finite trace integrals with the actual
strict-prefix execution. Only finitely many arrival endpoints are discarded;
the switching discontinuity is retained and handled by integrability. -/
theorem switchedPost_path_integral {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hT : 0 ≤ switchedHorizon k ζ) (f : Objective n) (M : ℝ) (S : Finset (Fin n))
    (seed : PricingSeed n) (H : PriceSnapshot n → ℝ → ℝ)
    (hH : ∀ q s t, IntervalIntegrable (H q) volume s t) :
    IntervalIntegrable (fun u => H (switchedPostCoreBefore k ζ f M S u seed).1 u)
        volume 0 (switchedHorizon k ζ) ∧
    pathIntegral (switchedCoreStep k ζ f (postTimes k seed.1) seed.2)
      (fun i => switchedCountTime k ζ (postTimes k seed.1 i)) (fun q u => H q.1 u)
      (switchedHorizon k ζ) (coreInitial f M) 0 (timedArrivals S (postTimes k seed.1)) =
      ∫ u in 0..switchedHorizon k ζ, H (switchedPostCoreBefore k ζ f M S u seed).1 u := by
  let times := postTimes k seed.1
  let l := timedArrivals S times
  let step := switchedCoreStep k ζ f times seed.2
  let clipped := fun i => switchedCountTime k ζ (times i)
  have hsorted : l.Pairwise (fun i j => clipped i ≤ clipped j) :=
    (timedArrivals_sorted S times).imp (fun hij => switchedCountTime_mono k hk ζ hij)
  have h := pathIntegral_eq_integral_of_integrable step clipped (fun q u => H q.1 u)
    (fun q => hH q.1) (switchedHorizon k ζ) (coreInitial f M) 0 l hT hsorted
    (fun i _ => ⟨switchedCountTime_nonnegative k ζ hT (times i),
      switchedCountTime_le_stop k ζ (times i)⟩)
  have hne : ∀ᵐ u : ℝ ∂volume, (∀ i, u ≠ seed.1 i) ∧ u ≠ 0 ∧ u ≠ switchedHorizon k ζ := by
    filter_upwards [Filter.eventually_all.mpr (fun i => volume.ae_ne (seed.1 i)),
      volume.ae_ne 0, volume.ae_ne (switchedHorizon k ζ)] with u hi h0 hT
    exact ⟨hi,h0,hT⟩
  have heq : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (switchedHorizon k ζ) →
      H (pathAt step clipped (coreInitial f M) l u).1 u =
        H (switchedPostCoreBefore k ζ f M S u seed).1 u := by
    filter_upwards [hne] with u hu hut
    rw [Set.uIoc_of_le hT] at hut
    have huT : u < switchedHorizon k ζ := lt_of_le_of_ne hut.2 hu.2.2
    rw [pathAt_eq_fold_filter step clipped _ l hsorted]
    have hfilter : l.filter (fun i => clipped i ≤ u) =
        l.filter (fun i => times i < postRawTime k u) := by
      apply List.filter_congr
      intro i hi
      have hiu : seed.1 i ≠ u := (hu.1 i).symm
      have he : clipped i ≤ u ↔ seed.1 i < u := by
        simp only [clipped, switchedCountTime, times, postTimes, postRawTime_rescale k hk,
          min_le_iff, max_le_iff, not_le.mpr huT, hut.1.le, false_or, true_and]
        exact ⟨fun h => lt_of_le_of_ne h hiu, le_of_lt⟩
      have hr : times i < postRawTime k u ↔ seed.1 i < u :=
        (postRawTime_strictMono k hk).lt_iff_lt
      simp only [he, hr]
    rw [hfilter]
    rfl
  exact ⟨h.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr heq),
    h.2.trans (intervalIntegral.integral_congr_ae heq)⟩

theorem switchedPriceTrace_integral_eq_pathIntegral {n : ℕ} (k : ℕ) (ζ : ℝ)
    (f : Objective n) (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (switchedPriceTrace k ζ f times coins q s l).2 =
      pathIntegral (switchedCoreStep k ζ f times coins) (fun i => switchedCountTime k ζ (times i))
        (fun q u => switchRate ζ u*switchedWeightedPrice k ζ q.1 u)
        (switchedHorizon k ζ) q s l := by
  induction l generalizing q s with
  | nil => rfl
  | cons i l ih => simp only [switchedPriceTrace, pathIntegral, ih]

theorem switchedValueTrace_integral_eq_pathIntegral {n : ℕ} (k : ℕ) (ζ : ℝ)
    (f : Objective n) (times coins : Fin n → ℝ) (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (switchedValueTrace k ζ f times coins q s l).2 =
      pathIntegral (switchedCoreStep k ζ f times coins) (fun i => switchedCountTime k ζ (times i))
        (fun q u => (switchRate ζ u*switchedWeight k ζ u)*f q.1.accepted)
        (switchedHorizon k ζ) q s l := by
  induction l generalizing q s with
  | nil => rfl
  | cons i l ih => simp only [switchedValueTrace, pathIntegral, ih]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedNetLedger -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

theorem switchedStepAt_normal_increase {n : ℕ} (k : ℕ) (ζ : ℝ) (raw coin : ℝ)
    (q : PriceSnapshot n) (history : List (ℝ × PriceSnapshot n)) (D : ℕ) (o : Observation n) :
    q.normalCount < (switchedStepAt n k ζ raw coin q history D o).1.1.normalCount ↔
      (switchedStepAt n k ζ raw coin q history D o).2 = true ∧ ¬q.scale < o.value {o.current} := by
  unfold switchedStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals omega

/-- The ledger's weighted value jump minus normal price is exactly the
weighted net gain of this executed arrival. -/
theorem switchedCoreStep_net_payment {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (hv : q.1.value = f q.1.accepted)
    (hs : sampleCutoff k ≤ times i)
    (ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    switchedWeight k ζ (switchedCountTime k ζ (times i))*(f (switchedCoreStep k ζ f times coins q i).1.accepted-f q.1.accepted)-
      switchedNormalPricePayment k ζ f times coins q i =
    switchedWeight k ζ ((times i-sampleCutoff k)/(1-sampleCutoff k))*switchedStepNetGain k ζ f q i (times i) (coins i) := by
  let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
  let o := objectiveObservation f univ i
  by_cases ht : switchedHorizon k ζ < t
  · simp [switchedNormalPricePayment, switchedCoreStep, switchedStepAt, not_lt.mpr hs, ht, t, switchedStepNetGain]
  · have hclip : switchedCountTime k ζ (times i) = t := by
      change min (switchedHorizon k ζ) (max 0 t) = t
      rw [max_eq_right (show 0 ≤ t from ht0), min_eq_right (le_of_not_gt ht)]
    have ha := switchedStepAt_accepted k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o
    have hj := switchedStepAt_normal_increase k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o
    unfold switchedNormalPricePayment
    change switchedWeight k ζ (switchedCountTime k ζ (times i))*
      (f (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.accepted-f q.1.accepted)-
      (if q.1.normalCount < (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.normalCount
       then switchedWeightedPrice k ζ q.1 (switchedCountTime k ζ (times i)) else 0) = _
    rw [hclip, ha]
    simp only [hj, switchedWeightedPrice_eq, switchedStepNetGain, switchedArrivalNetGain]
    have ho : o.current = i := rfl
    have hval : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
      simp [o, objectiveObservation, Observation.value]
    change _ = switchedWeight k ζ t*(if (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o).2 then
      o.value (insert o.current q.1.accepted)-q.1.value-(if q.1.scale < o.value {o.current} then 0 else switchedPrice q.1 k ζ t) else 0)
    rw [hval, hv, ho]
    split_ifs <;> simp_all <;> ring

/-- The difference of the two ledgers is the additive weighted net payment. -/
theorem switchedLedgers_eq_foldPayments {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (s : ℝ) (l : List (Fin n)) :
    (switchedValueTrace k ζ f times coins q s l).1-(switchedPriceTrace k ζ f times coins q s l).1 =
    foldPayments (switchedCoreStep k ζ f times coins)
      (fun q i => switchedWeight k ζ (switchedCountTime k ζ (times i))*
        (f (switchedCoreStep k ζ f times coins q i).1.accepted-f q.1.accepted)-switchedNormalPricePayment k ζ f times coins q i) q l := by
  induction l generalizing q s with
  | nil => simp [switchedValueTrace, switchedPriceTrace, foldPayments]
  | cons i l ih =>
    simp only [switchedValueTrace, switchedPriceTrace, foldPayments]
    rw [← ih _ (switchedCountTime k ζ (times i))]
    ring

/-- The finite ledger difference is exactly the sum of the implemented
weighted per-item net gains. -/
theorem switchedPost_net_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (f : Objective n)
    (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S : Finset (Fin n)) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ i, 0 ≤ seed.1 i) :
    (switchedValueTrace k ζ f (postTimes k seed.1) seed.2 (coreInitial f M) 0
      (timedArrivals S (postTimes k seed.1))).1-
    (switchedPriceTrace k ζ f (postTimes k seed.1) seed.2 (coreInitial f M) 0
      (timedArrivals S (postTimes k seed.1))).1 = ∑ i ∈ S, switchedPostItemNetGain k ζ (switchedFullTestWeight k ζ) f M S i seed := by
  let l := timedArrivals S (postTimes k seed.1)
  have hs := list_strict_sorted_of_injective (postTimes k seed.1) (postTimes_injective k hk seed.1 hinj)
    l (timedArrivals_sorted S _) (timedArrivals_nodup S _)
  rw [switchedLedgers_eq_foldPayments, foldPayments_eq_prefix_sum _ _ (postTimes k seed.1) _ _ hs,
    nodup_map_sum _ (timedArrivals_nodup S _)]
  have hl : l.toFinset = S := by ext i; simp [l]
  change (∑ i ∈ l.toFinset, _) = _
  rw [hl]
  apply sum_congr rfl
  intro i hi
  have hq := switchedCoreRunList_invariants k ζ (by omega) f hn M hM hMW (postTimes k seed.1) seed.2
    (l.filter (fun j => postTimes k seed.1 j < postTimes k seed.1 i))
  have hp := switchedCoreStep_net_payment k ζ f (postTimes k seed.1) seed.2
    (switchedCoreBefore k ζ f M (postTimes k seed.1) seed.2 S (postTimes k seed.1 i)) i hq.1
    (postRawTime_ge_sample k hk _ (hpos i))
    (by simpa only [postTimes, postRawTime_rescale k hk] using hpos i)
  change switchedWeight k ζ (switchedCountTime k ζ (postTimes k seed.1 i))*
      (f (switchedCoreStep k ζ f (postTimes k seed.1) seed.2
        (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) i).1.accepted-
       f (switchedPostCoreBefore k ζ f M S (seed.1 i) seed).1.accepted)-
    switchedNormalPricePayment k ζ f (postTimes k seed.1) seed.2 (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) i = _
  erw [hp]
  simp only [postTimes, postRawTime_rescale k hk]
  change switchedWeight k ζ (seed.1 i)*switchedStepNetGain k ζ f (switchedPostCoreBefore k ζ f M S (seed.1 i) seed) i
      (postRawTime k (seed.1 i)) (seed.2 i) = _
  unfold switchedPostItemNetGain switchedFullTestWeight
  by_cases ht : seed.1 i ≤ switchedHorizon k ζ
  · simp [hpos i, ht]
  · have hs' := postRawTime_ge_sample k hk _ (hpos i)
    simp [hpos i, ht, switchedStepNetGain, switchedStepAt, not_lt.mpr hs', postRawTime_rescale k hk, lt_of_not_ge ht]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedEligibility -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Set

noncomputable def switchedEligibilityIndicator {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PriceSnapshot n) (u : ℝ) : ℝ := by
  classical
  exact if switchedEligible k ζ o q u then 1 else 0

theorem switchedPrice_continuous {n : ℕ} (k : ℕ) (ζ : ℝ) (q : PriceSnapshot n) :
    Continuous (switchedPrice q k ζ) := by
  unfold switchedPrice switchedWeight switchClock
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => Real.exp_ne_zero _)

theorem switchedEligibilityIndicator_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PriceSnapshot n) : Measurable (switchedEligibilityIndicator k ζ o q) := by
  classical
  apply Measurable.ite _ measurable_const measurable_const
  unfold switchedEligible
  by_cases he : q.scale < o.value {o.current}
  · simp only [he, ↓reduceIte]
    by_cases hw : 0 < o.value (insert o.current q.accepted)-q.value <;> simp [hw]
  · simp only [he, ↓reduceIte]
    exact measurableSet_lt (switchedPrice_continuous k ζ q).measurable measurable_const

/-- Any finite retained history defines measurable historical eligibility. -/
theorem switched_historical_eligibility_measurable {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PricingMemory n) :
    Measurable (fun u => switchedEligibilityIndicator k ζ o (snapshotAt q u) u) := by
  classical
  suffices ∀ (l : List (ℝ × PriceSnapshot n)) (fallback : PriceSnapshot n),
      Measurable (fun u => switchedEligibilityIndicator k ζ o
        (((l.find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u) from
    this q.history q.current
  intro l
  induction l with
  | nil => intro fallback; simpa using switchedEligibilityIndicator_measurable k ζ o fallback
  | cons event l ih =>
    intro fallback
    have heq : (fun u => switchedEligibilityIndicator k ζ o
        ((((event::l).find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u) =
        (fun u => if u < event.1 then switchedEligibilityIndicator k ζ o
          (((l.find? (fun event => event.1 ≤ u)).getD (0,fallback)).2) u
          else switchedEligibilityIndicator k ζ o event.2 u) := by
      funext u
      by_cases hu : event.1 ≤ u
      · simp [hu, not_lt.mpr hu]
      · simp [hu, lt_of_not_ge hu]
    rw [heq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (ih fallback) (switchedEligibilityIndicator_measurable k ζ o event.2)

/-- Historical eligibility is integrable, so exposure is never a totalized
nonintegrable integral. This is a property of the actual implementation. -/
theorem switched_historical_eligibility_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) :
    IntervalIntegrable (fun u => switchedEligibilityIndicator k ζ o (snapshotAt q u) u) volume 0 t := by
  classical
  apply IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
    (switched_historical_eligibility_measurable k ζ o q).aestronglyMeasurable
  filter_upwards with u
  unfold switchedEligibilityIndicator
  split_ifs <;> norm_num

/-- The implemented private-coin exposure lies in [0,t]. -/
theorem switched_actual_exposure_bounds {n : ℕ} (k : ℕ) (ζ : ℝ) (o : Observation n)
    (q : PricingMemory n) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ switchedExposure k ζ o q t ∧ switchedExposure k ζ o q t ≤ t := by
  classical
  apply Attenuation.exposure_bounds _ t ht (switched_historical_eligibility_integrable k ζ o q t)
  · intro u _; unfold switchedEligibilityIndicator; split_ifs <;> norm_num
  · intro u _; unfold switchedEligibilityIndicator; split_ifs <;> norm_num

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedPostValueLedger -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- The nonmonotone pathwise residual bound, with no historical-price premise. -/
theorem switchedScore_sum_residual {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (hf : Submodular f)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (O : Finset (Fin n)) (hO : O.card ≤ k) (u : ℝ) :
    f (O ∪ q.accepted) ≤ f q.accepted+k*switchedPrice q k ζ u+∑ i ∈ O, switchedPricingScore f k ζ q i u := by
  have hp := switchedPrice_nonnegative q hM k ζ u
  have h := union_gain_le_positive_marginals hf q.accepted O
  have hsum : (∑ i ∈ O, max (f (insert i q.accepted)-f q.accepted) 0) ≤
      ∑ i ∈ O, (switchedPricingScore f k ζ q i u+switchedPrice q k ζ u) := by
    apply sum_le_sum
    intro i hi
    have hz : 0 ≤ switchedPricingScore f k ζ q i u := le_max_right _ _
    have hw : f (insert i q.accepted)-f q.accepted-switchedPrice q k ζ u ≤ switchedPricingScore f k ζ q i u := le_max_left _ _
    apply max_le <;> linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcard : (O.card : ℝ)*switchedPrice q k ζ u ≤ k*switchedPrice q k ζ u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hO) hp
  rw [union_comm] at h
  linarith

noncomputable def switchedComparatorUnion {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (X Y O : Finset (Fin n)) (q : PriceSnapshot n) (u : ℝ) : ℝ :=
  switchedEarlyTestWeight k ζ u*f (X ∪ q.accepted) +
  switchedEarlyTestWeight k ζ u*f (Y ∪ q.accepted) +
  switchedLateTestWeight k ζ u*f (O ∪ q.accepted)

noncomputable def switchedComparatorScore {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (X Y O : Finset (Fin n)) (q : PriceSnapshot n) (u : ℝ) : ℝ :=
  switchedEarlyTestWeight k ζ u*(∑ i ∈ X ∪ Y, switchedPricingScore f k ζ q i u) +
  switchedLateTestWeight k ζ u*(∑ i ∈ O, switchedPricingScore f k ζ q i u)

theorem switchedScore_continuous {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (q : PriceSnapshot n) (i : Fin n) : Continuous (switchedPricingScore f k ζ q i) := by
  unfold switchedPricingScore
  exact (continuous_const.sub (switchedPrice_continuous k ζ q)).max continuous_const

theorem switchedComparatorUnion_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (X Y O : Finset (Fin n)) (q : PriceSnapshot n) (a b : ℝ) :
    IntervalIntegrable (switchedComparatorUnion k ζ f X Y O q) volume a b :=
  ((switchedEarlyWeight_mul_integrable k ζ a b _ continuous_const).add
    (switchedEarlyWeight_mul_integrable k ζ a b _ continuous_const)).add
    (switchedLateWeight_mul_integrable k ζ a b _ continuous_const)

theorem switchedComparatorScore_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (X Y O : Finset (Fin n)) (q : PriceSnapshot n) (a b : ℝ) :
    IntervalIntegrable (switchedComparatorScore k ζ f X Y O q) volume a b := by
  have hs (R : Finset (Fin n)) : Continuous (fun u => ∑ i ∈ R, switchedPricingScore f k ζ q i u) :=
    continuous_finset_sum R (fun i _ => switchedScore_continuous k ζ f q i)
  exact (switchedEarlyWeight_mul_integrable k ζ a b _ (hs (X ∪ Y))).add
    (switchedLateWeight_mul_integrable k ζ a b _ (hs O))

/-- Both comparator regimes use exactly chi copies of the value and price terms. -/
theorem switchedComparator_residual {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (hf : Submodular f) (X Y O : Finset (Fin n)) (hXY : Disjoint X Y)
    (hX : X.card ≤ k) (hY : Y.card ≤ k) (hO : O.card ≤ k)
    (q : PriceSnapshot n) (hM : 0 ≤ q.scale) (u : ℝ) :
    switchedComparatorUnion k ζ f X Y O q u ≤
      (switchRate ζ u*switchedWeight k ζ u)*f q.accepted +
      k*(switchRate ζ u*switchedWeightedPrice k ζ q u) +
      switchedComparatorScore k ζ f X Y O q u := by
  have hh : 0 ≤ switchedWeight k ζ u := (Real.exp_pos _).le
  rw [switchedWeightedPrice_eq]
  by_cases hu : u < ζ
  · have hr := two_comparator_residual hf q.accepted X Y hXY (switchedPrice q k ζ u)
      (switchedPrice_nonnegative q hM k ζ u) k hX hY
    have hw := mul_le_mul_of_nonneg_left hr hh
    simp only [switchedComparatorUnion, switchedComparatorScore, switchedEarlyTestWeight,
      switchedLateTestWeight, switchRate, hu, ↓reduceIte, zero_mul, add_zero]
    simp only [Finset.union_comm q.accepted X, Finset.union_comm q.accepted Y] at hw
    change switchedWeight k ζ u * f (X ∪ q.accepted) + switchedWeight k ζ u * f (Y ∪ q.accepted) ≤ _
    unfold switchedPricingScore
    nlinarith only [hw]
  · have hr := switchedScore_sum_residual k ζ f hf q hM O hO u
    have hw := mul_le_mul_of_nonneg_left hr hh
    simp only [switchedComparatorUnion, switchedComparatorScore, switchedEarlyTestWeight,
      switchedLateTestWeight, switchRate, hu, ↓reduceIte, zero_mul, zero_add, one_mul]
    change switchedWeight k ζ u*f (O ∪ q.accepted) ≤ _
    nlinarith only [hw]

/-- Complete deterministic value ledger for the switched run, before expectation. -/
theorem switchedPost_value_ledger {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hT : 0 ≤ switchedHorizon k ζ) (hζT : ζ ≤ switchedHorizon k ζ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S X Y O : Finset (Fin n)) (hXY : Disjoint X Y)
    (hX : X.card ≤ k) (hY : Y.card ≤ k) (hO : O.card ≤ k)
    (seed : PricingSeed n) (hinj : Function.Injective seed.1) (hpos : ∀ i, 0 ≤ seed.1 i) :
    (∫ u in 0..switchedHorizon k ζ, switchedComparatorUnion k ζ f X Y O
      (switchedPostCoreBefore k ζ f M S u seed).1 u) +
    (∑ i ∈ S, switchedPostItemNetGain k ζ (switchedFullTestWeight k ζ) f M S i seed) -
    (∫ u in 0..switchedHorizon k ζ, switchedComparatorScore k ζ f X Y O
      (switchedPostCoreBefore k ζ f M S u seed).1 u) -
    ((switchedPostCoreRun k ζ f M S seed).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤
      f (switchedPostCoreRun k ζ f M S seed).1.accepted := by
  let V := fun q : PriceSnapshot n => fun u => (switchRate ζ u*switchedWeight k ζ u)*f q.accepted
  let P := fun q : PriceSnapshot n => fun u => switchRate ζ u*switchedWeightedPrice k ζ q u
  have hvI (q : PriceSnapshot n) (a b : ℝ) : IntervalIntegrable (V q) volume a b :=
    ((switchRate_integrable ζ a b).mul_continuousOn (switchedWeight_continuous k ζ).continuousOn).mul_const _
  have hpI (q : PriceSnapshot n) (a b : ℝ) : IntervalIntegrable (P q) volume a b := by
    apply (switchRate_integrable ζ a b).mul_continuousOn
    have hc : Continuous (switchedWeightedPrice k ζ q) := by
      unfold switchedWeightedPrice Pricing.weightedPrice switchClock
      fun_prop
    exact hc.continuousOn
  have hv := switchedPost_path_integral k hk ζ hT f M S seed V hvI
  have hp := switchedPost_path_integral k hk ζ hT f M S seed P hpI
  have hu := switchedPost_path_integral k hk ζ hT f M S seed
    (switchedComparatorUnion k ζ f X Y O) (switchedComparatorUnion_integrable k ζ f X Y O)
  have hz := switchedPost_path_integral k hk ζ hT f M S seed
    (switchedComparatorScore k ζ f X Y O) (switchedComparatorScore_integrable k ζ f X Y O)
  have hr := intervalIntegral.integral_mono_on hT hu.1 ((hv.1.add (hp.1.const_mul k)).add hz.1) (by
    intro u _
    exact switchedComparator_residual k ζ f hf X Y O hXY hX hY hO _
      (switchedCoreRunList_invariants k ζ (by omega) f hn M hM hMW (postTimes k seed.1) seed.2 _).2.1 u)
  rw [intervalIntegral.integral_add (hv.1.add (hp.1.const_mul k)) hz.1,
    intervalIntegral.integral_add hv.1 (hp.1.const_mul k), intervalIntegral.integral_const_mul] at hr
  have hprice := switchedPostSample_price_ledger k hk ζ f hn M hM hMW (postTimes k seed.1) seed.2
    (timedArrivals S (postTimes k seed.1)) (fun i _ => postRawTime_ge_sample k hk _ (hpos i))
  have hvalue := switchedValueTrace_identity_at_horizon k ζ hζT f (postTimes k seed.1) seed.2
    (coreInitial f M) 0 (timedArrivals S (postTimes k seed.1))
  have hnet := switchedPost_net_ledger k hk ζ f hn M hM hMW S seed hinj hpos
  rw [switchedPriceTrace_integral_eq_pathIntegral, hp.2] at hprice
  rw [switchedValueTrace_integral_eq_pathIntegral, hv.2] at hvalue
  have hzero : 0 ≤ switchedWeight k ζ 0*f ∅ := mul_nonneg (Real.exp_pos _).le (hn ∅)
  change _ = f (switchedPostCoreRun k ζ f M S seed).1.accepted - switchedWeight k ζ 0*f ∅ - _ at hvalue
  change -((switchedPostCoreRun k ζ f M S seed).2.2+1 : ℝ)*resetInjection k (optimum k f) ≤ _ at hprice
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedMarkedScale -/
section
/-! The deterministic invariant behind reset domination: before the horizon,
the scale dominates every arrived marked singleton. -/
namespace SubmodularSecretary.BeyondMain
open Finset

theorem switchedCoreStep_scale_mono {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : q.1.scale ≤ (switchedCoreStep k ζ f times coins q i).1.scale := by
  classical
  unfold switchedCoreStep switchedStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals linarith

theorem switchedCoreStep_resets_of_normal {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) (h : f {i} ≤ q.1.scale) :
    (switchedCoreStep k ζ f times coins q i).2.2 = q.2.2 := by
  classical
  unfold switchedCoreStep switchedStepAt objectiveObservation Observation.value
  simp only [inter_univ]
  split_ifs <;> simp_all
  all_goals linarith

/-- A marked post-sample item either was already below the scale, passes the
positive-marginal test, or triggers the nonpositive-marginal reset. -/
theorem switchedCoreStep_marked_scale {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n)
    (hmark : coins i ≤ Real.exp (-1))
    (ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k))
    (ht1 : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ 1)
    (hstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ) :
    f {i} ≤ (switchedCoreStep k ζ f times coins q i).1.scale := by
  classical
  by_cases hs : times i < sampleCutoff k
  · simp [switchedCoreStep, switchedStepAt, hs, objectiveObservation, Observation.value]
  · by_cases hn : f {i} ≤ q.1.scale
    · exact hn.trans (switchedCoreStep_scale_mono k ζ f times coins q i)
    · have he : q.1.scale < f {i} := lt_of_not_ge hn
      let t := (times i-sampleCutoff k)/(1-sampleCutoff k)
      let o := objectiveObservation f univ i
      let past : PricingMemory n := ⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩
      have hx : switchedExposure k ζ o past t ≤ 1 := (switched_actual_exposure_bounds k ζ o past t ht0).2.trans ht1
      have hc := Attenuation.marked_passes (coins i) (switchedExposure k ζ o past t) hmark hx
      have hs' : ¬switchedHorizon k ζ < t := not_lt.mpr hstop
      have hsingleton : o.value {o.current} = f {i} := by simp [o, objectiveObservation, Observation.value]
      have hgain : o.value (insert o.current q.1.accepted) = f (insert i q.1.accepted) := by
        simp [o, objectiveObservation, Observation.value]
      by_cases hw : 0 < f (insert i q.1.accepted)-q.1.value
      · have hel : switchedEligible k ζ o q.1 t := by simp only [switchedEligible, hsingleton, hgain, if_pos he]; exact hw
        change f {i} ≤ (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.scale
        simp only [switchedStepAt, if_neg hs, hs', ↓reduceIte, hsingleton, hgain]
        simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl,
          show (⟨[],fun _ => 0,q.1,q.2.1,q.2.2⟩ : PricingMemory n) = past from rfl,
          hs', hel, hc, he, and_self, decide_true, Bool.true_eq, true_or, ↓reduceIte]
        exact le_rfl
      · have hw' : f (insert i q.1.accepted) ≤ q.1.value := by linarith
        change f {i} ≤ (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 o).1.1.scale
        have hel : ¬switchedEligible k ζ o q.1 t := by simp only [switchedEligible, hsingleton, hgain, if_pos he]; exact hw
        simp only [switchedStepAt, if_neg hs, hs', ↓reduceIte, hsingleton, hgain]
        simp only [show (times i-sampleCutoff k)/(1-sampleCutoff k) = t from rfl,
          hs', hel, he, sub_nonpos.mpr hw', false_and, decide_false, Bool.false_eq_true,
          true_or, false_or, and_self, ↓reduceIte]
        exact le_rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedResetDomination -/
section
/-! Pathwise domination of executed resets by predictable candidates. -/
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

noncomputable def switchedResetCount (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) : ℕ :=
  (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).2.2

theorem switchedCoreStep_resets_le {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) :
    (switchedCoreStep k ζ f times coins q i).2.2 ≤ q.2.2+1 := by
  classical
  unfold switchedCoreStep switchedStepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals omega

theorem switchedCoreRunList_resets_le {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (switchedCoreRunList k ζ f M times coins l).2.2 ≤ l.length := by
  have aux : ∀ (l : List (Fin n)) (q : PricingCore n),
      (l.foldl (switchedCoreStep k ζ f times coins) q).2.2 ≤ q.2.2+l.length := by
    intro l
    induction l with
    | nil => intro q; simp
    | cons i l ih =>
      intro q
      have h := ih (switchedCoreStep k ζ f times coins q i)
      have hs := switchedCoreStep_resets_le k ζ f times coins q i
      simp only [List.foldl_cons, List.length_cons]
      omega
  simpa only [switchedCoreRunList, coreInitial, Nat.zero_add] using aux l (coreInitial f M)

theorem switchedResetCount_le (n k : ℕ) (ζ : ℝ) (f : Objective n) (seed : PricingSeed n) :
    switchedResetCount n k ζ f seed ≤ n := by
  have h := switchedCoreRunList_resets_le k ζ f 0 seed.1 seed.2 (timedArrivals univ seed.1)
  simpa [switchedResetCount, switchedCoreActiveRun, timedArrivals] using h

theorem measurable_switchedResetCount (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Measurable (switchedResetCount n k ζ f) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  exact (measurable_switchedCoreActiveRun k ζ f 0 Prod.fst Prod.snd ht hc univ).resets

theorem switchedCoreStep_resets_le_candidate {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (best : ℝ) (hbest : best ≤ q.1.scale) (i : Fin n) :
    (switchedCoreStep k ζ f times coins q i).2.2 ≤ q.2.2 +
      if sampleCutoff k ≤ times i ∧ best < f {i} then 1 else 0 := by
  by_cases hc : sampleCutoff k ≤ times i ∧ best < f {i}
  · simpa only [if_pos hc] using switchedCoreStep_resets_le k ζ f times coins q i
  · rw [if_neg hc, Nat.add_zero]
    by_cases hs : times i < sampleCutoff k
    · simp [switchedCoreStep, switchedStepAt, hs]
    · have hv : f {i} ≤ best := by
        exact le_of_not_gt (fun h => hc ⟨le_of_not_gt hs,h⟩)
      rw [switchedCoreStep_resets_of_normal k ζ f times coins q i (hv.trans hbest)]

theorem switchedCoreFold_resets_after_stop {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (l : List (Fin n))
    (h : ∀ i ∈ l, sampleCutoff k ≤ times i ∧
      switchedHorizon k ζ < (times i-sampleCutoff k)/(1-sampleCutoff k)) :
    (l.foldl (switchedCoreStep k ζ f times coins) q).2.2 = q.2.2 := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih =>
    have hi := h i (by simp)
    have he : switchedCoreStep k ζ f times coins q i = q := by
      simp [switchedCoreStep, switchedStepAt, not_lt.mpr hi.1, hi.2]
    simp only [List.foldl_cons, he]
    exact ih q (fun j hj => h j (by simp [hj]))

/-- The best previously marked singleton is below the actual scale until the
horizon. After the horizon the reset count is constant. -/
theorem switchedCoreFold_resets_le_candidates {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (best : ℝ) (hbest : best ≤ q.1.scale)
    (l : List (Fin n)) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    (l.foldl (switchedCoreStep k ζ f times coins) q).2.2 ≤ q.2.2 +
      (candidateLabels (sampleCutoff k) (fun i => f {i}) times (privateMarks (Real.exp (-1)) coins) best l).length := by
  have hp : 0 < 1-sampleCutoff k := sub_pos.mpr (sampleCutoff_lt_one k hk)
  induction l generalizing q best with
  | nil => simp [candidateLabels]
  | cons i l ih =>
    have hs := List.pairwise_cons.mp hsort
    let marks := privateMarks (Real.exp (-1)) coins
    let b' := nextMarkedMaximum (fun i => f {i}) marks best i
    by_cases hafter : sampleCutoff k ≤ times i ∧
        switchedHorizon k ζ < (times i-sampleCutoff k)/(1-sampleCutoff k)
    · have hall : ∀ j ∈ i::l, sampleCutoff k ≤ times j ∧
          switchedHorizon k ζ < (times j-sampleCutoff k)/(1-sampleCutoff k) := by
        intro j hj
        have ht : times i ≤ times j := by
          rcases List.mem_cons.mp hj with rfl | hj
          · rfl
          · exact hs.1 j hj
        refine ⟨hafter.1.trans ht, hafter.2.trans_le ?_⟩
        exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) hp.le
      rw [switchedCoreFold_resets_after_stop k ζ f times coins q (i::l) hall]
      exact Nat.le_add_right _ _
    · have hb : b' ≤ (switchedCoreStep k ζ f times coins q i).1.scale := by
        unfold b' nextMarkedMaximum
        by_cases hm : marks i = true
        · simp only [hm, ↓reduceIte]
          apply max_le
          · exact hbest.trans (switchedCoreStep_scale_mono k ζ f times coins q i)
          · by_cases hsample : times i < sampleCutoff k
            · simp [switchedCoreStep, switchedStepAt, hsample, objectiveObservation, Observation.value]
            · have ht0 : 0 ≤ (times i-sampleCutoff k)/(1-sampleCutoff k) :=
                div_nonneg (sub_nonneg.mpr (le_of_not_gt hsample)) hp.le
              have htstop : (times i-sampleCutoff k)/(1-sampleCutoff k) ≤ switchedHorizon k ζ :=
                le_of_not_gt (fun ht => hafter ⟨le_of_not_gt hsample,ht⟩)
              apply switchedCoreStep_marked_scale k ζ f times coins q i _ ht0
                (htstop.trans (by unfold switchedHorizon; linarith [pricingStop_lt_one k (by omega)])) htstop
              simpa [marks, privateMarks] using hm
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact hbest.trans (switchedCoreStep_scale_mono k ζ f times coins q i)
      have htail := ih (switchedCoreStep k ζ f times coins q i) b' hb hs.2
      have hhead := switchedCoreStep_resets_le_candidate k ζ f times coins q best hbest i
      dsimp only [b', marks] at htail
      simp only [List.foldl_cons, candidateLabels]
      by_cases hc : sampleCutoff k ≤ times i ∧ best < f {i}
      · simp only [hc, true_and, ↓reduceIte, List.length_cons] at hhead ⊢
        omega
      · simp only [hc, ↓reduceIte] at hhead ⊢
        omega

theorem switchedResetCount_le_candidates (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n) (seed : PricingSeed n) :
    switchedResetCount n k ζ f seed ≤
      (candidateLabels (sampleCutoff k) (fun i => f {i}) seed.1
        (privateMarks (Real.exp (-1)) seed.2) 0 (timedArrivals univ seed.1)).length := by
  change (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).2.2 ≤ _
  simpa only [switchedCoreActiveRun, switchedCoreRunList, coreInitial, Nat.zero_add] using
    switchedCoreFold_resets_le_candidates k hk ζ hζ0 f seed.1 seed.2 (coreInitial f 0) 0 le_rfl
    (timedArrivals univ seed.1) (timedArrivals_sorted univ seed.1)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedPostValueTheorem -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- Splitting the comparator-union integral uses actual interval integrability. -/
theorem switchedPost_union_split {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hT : 0 ≤ switchedHorizon k ζ) (f : Objective n) (M : ℝ)
    (S X Y O : Finset (Fin n)) (seed : PricingSeed n) :
    (∫ u in 0..switchedHorizon k ζ, switchedComparatorUnion k ζ f X Y O
      (switchedPostCoreBefore k ζ f M S u seed).1 u) =
    (∫ u in 0..switchedHorizon k ζ, switchedPostUnionIntegrand k ζ (switchedEarlyTestWeight k ζ) f M S X (seed,u)) +
    (∫ u in 0..switchedHorizon k ζ, switchedPostUnionIntegrand k ζ (switchedEarlyTestWeight k ζ) f M S Y (seed,u)) +
    (∫ u in 0..switchedHorizon k ζ, switchedPostUnionIntegrand k ζ (switchedLateTestWeight k ζ) f M S O (seed,u)) := by
  have hx := (switchedPost_path_integral k hk ζ hT f M S seed
    (fun q u => switchedEarlyTestWeight k ζ u*f (X ∪ q.accepted))
    (fun q a b => switchedEarlyWeight_mul_integrable k ζ a b _ continuous_const)).1
  have hy := (switchedPost_path_integral k hk ζ hT f M S seed
    (fun q u => switchedEarlyTestWeight k ζ u*f (Y ∪ q.accepted))
    (fun q a b => switchedEarlyWeight_mul_integrable k ζ a b _ continuous_const)).1
  have ho := (switchedPost_path_integral k hk ζ hT f M S seed
    (fun q u => switchedLateTestWeight k ζ u*f (O ∪ q.accepted))
    (fun q a b => switchedLateWeight_mul_integrable k ζ a b _ continuous_const)).1
  unfold switchedComparatorUnion switchedPostUnionIntegrand
  rw [intervalIntegral.integral_add (hx.add hy) ho, intervalIntegral.integral_add hx hy]

/-- Splitting and summing the two weighted comparator score integrals. -/
theorem switchedPost_score_split {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hT : 0 ≤ switchedHorizon k ζ) (f : Objective n) (M : ℝ)
    (S X Y O : Finset (Fin n)) (seed : PricingSeed n) :
    (∫ u in 0..switchedHorizon k ζ, switchedComparatorScore k ζ f X Y O
      (switchedPostCoreBefore k ζ f M S u seed).1 u) =
    (∑ i ∈ X ∪ Y, ∫ u in 0..switchedHorizon k ζ, switchedEarlyTestWeight k ζ u*
      switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) +
    (∑ i ∈ O, ∫ u in 0..switchedHorizon k ζ, switchedLateTestWeight k ζ u*
      switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) := by
  have he (i : Fin n) := (switchedPost_path_integral k hk ζ hT f M S seed
    (fun q u => switchedEarlyTestWeight k ζ u*switchedPricingScore f k ζ q i u)
    (fun q a b => switchedEarlyWeight_mul_integrable k ζ a b _ (switchedScore_continuous k ζ f q i))).1
  have hl (i : Fin n) := (switchedPost_path_integral k hk ζ hT f M S seed
    (fun q u => switchedLateTestWeight k ζ u*switchedPricingScore f k ζ q i u)
    (fun q a b => switchedLateWeight_mul_integrable k ζ a b _ (switchedScore_continuous k ζ f q i))).1
  unfold switchedComparatorScore
  simp_rw [mul_sum]
  have heS : IntervalIntegrable (fun u => ∑ i ∈ X ∪ Y,
      switchedEarlyTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u)
      volume 0 (switchedHorizon k ζ) := by
    convert IntervalIntegrable.sum (X ∪ Y) (fun i _ => he i) using 1
    funext u
    simp only [Finset.sum_apply]
  have hlS : IntervalIntegrable (fun u => ∑ i ∈ O,
      switchedLateTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u)
      volume 0 (switchedHorizon k ζ) := by
    convert IntervalIntegrable.sum O (fun i _ => hl i) using 1
    funext u
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_add heS hlS]
  rw [intervalIntegral.integral_finset_sum (fun i _ => he i),
    intervalIntegral.integral_finset_sum (fun i _ => hl i)]

theorem switchedPost_resets_integrable {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (M : ℝ) (S : Finset (Fin n)) :
    Integrable (fun seed => ((switchedPostCoreRun k ζ f M S seed).2.2 : ℝ)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have hm : Measurable (fun seed => ((switchedPostCoreRun k ζ f M S seed).2.2 : ℝ)) :=
    (show Measurable (fun d : ℕ => (d : ℝ)) from Measurable.of_discrete).comp
      (measurable_switchedPostCoreRun k ζ f M S).resets
  apply Integrable.of_bound hm.aestronglyMeasurable (S.card : ℝ)
  filter_upwards with seed
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h := switchedCoreRunList_resets_le k ζ f M (postTimes k seed.1) seed.2 (timedArrivals S (postTimes k seed.1))
  have h' : (switchedPostCoreRun k ζ f M S seed).2.2 ≤ S.card := by
    simpa [switchedPostCoreRun, switchedCoreActiveRun, timedArrivals] using h
  exact_mod_cast h'

/-- `lem:two-comparators`, fixed-sample uncapped value bound. All execution,
deletion, net-gain, and potential premises have been discharged. Sample averaging
and the hard-cap loss are separate steps toward the policy theorem. -/
theorem switchedPost_value_bound {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζT : ζ ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (hMW : M ≤ optimum k f)
    (S X Y O : Finset (Fin n)) (hXS : X ⊆ S) (hYS : Y ⊆ S) (hOS : O ⊆ S)
    (hXY : Disjoint X Y) (hX : X.card ≤ k) (hY : Y.card ≤ k) (hO : O.card ≤ k) :
    Real.exp (-switchedHorizon k ζ)*
      ((1-Real.exp (-ζ))*(f X+f Y)+(switchedHorizon k ζ-ζ)*f O) -
    ((∫ seed, ((switchedPostCoreRun k ζ f M S seed).2.2 : ℝ) ∂pricingLaw n)+1)*
      resetInjection k (optimum k f) ≤
    ∫ seed, f (switchedPostCoreRun k ζ f M S seed).1.accepted ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hT := hζ0.trans hζT
  let UX := fun seed => ∫ u in 0..switchedHorizon k ζ,
    switchedPostUnionIntegrand k ζ (switchedEarlyTestWeight k ζ) f M S X (seed,u)
  let UY := fun seed => ∫ u in 0..switchedHorizon k ζ,
    switchedPostUnionIntegrand k ζ (switchedEarlyTestWeight k ζ) f M S Y (seed,u)
  let UO := fun seed => ∫ u in 0..switchedHorizon k ζ,
    switchedPostUnionIntegrand k ζ (switchedLateTestWeight k ζ) f M S O (seed,u)
  let ZE := fun seed => ∑ i ∈ X ∪ Y, ∫ u in 0..switchedHorizon k ζ,
    switchedEarlyTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u
  let ZL := fun seed => ∑ i ∈ O, ∫ u in 0..switchedHorizon k ζ,
    switchedLateTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u
  let N := fun seed => ∑ i ∈ S, switchedPostItemNetGain k ζ (switchedFullTestWeight k ζ) f M S i seed
  let C := fun seed => ((switchedPostCoreRun k ζ f M S seed).2.2+1 : ℝ)*resetInjection k (optimum k f)
  let V := fun seed => f (switchedPostCoreRun k ζ f M S seed).1.accepted
  have hUX : Integrable UX (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT hT1 _
    (switchedPost_union_window_integrable k ζ (switchedEarlyTestWeight k ζ) f M S X)
  have hUY : Integrable UY (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT hT1 _
    (switchedPost_union_window_integrable k ζ (switchedEarlyTestWeight k ζ) f M S Y)
  have hUO : Integrable UO (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT hT1 _
    (switchedPost_union_window_integrable k ζ (switchedLateTestWeight k ζ) f M S O)
  have hN : Integrable N (pricingLaw n) := integrable_finset_sum S
    (fun i _ => switchedPostItemNetGain_integrable k ζ (switchedFullTestWeight k ζ) (by omega) f hn M hM hMW S i)
  have he (i : Fin n) := switchedPost_score_path_integrable k ζ (switchedEarlyTestWeight k ζ)
    (by omega) hT hT1 f hn M hM hMW S i
  have hl (i : Fin n) := switchedPost_score_path_integrable k ζ (switchedLateTestWeight k ζ)
    (by omega) hT hT1 f hn M hM hMW S i
  have hZE : Integrable ZE (pricingLaw n) := integrable_finset_sum (X ∪ Y) (fun i _ => he i)
  have hZL : Integrable ZL (pricingLaw n) := integrable_finset_sum O (fun i _ => hl i)
  have hD := switchedPost_resets_integrable k ζ f M S
  have hC : Integrable C (pricingLaw n) := (hD.add (integrable_const 1)).mul_const _
  have hV : Integrable V (pricingLaw n) := finite_value_integrable (pricingLaw n) _
    (measurable_switchedPostCoreRun k ζ f M S).current.accepted f
  have havg := integral_mono_ae
    (((((hUX.add hUY).add hUO).add hN).sub (hZE.add hZL)).sub hC) hV (by
      filter_upwards [pricing_timestamps_good n] with seed hs
      have h := switchedPost_value_ledger k hk ζ hT hζT f hf hn M hM hMW S X Y O hXY hX hY hO seed hs.1 hs.2
      rw [switchedPost_union_split k hk ζ hT f M S X Y O seed,
        switchedPost_score_split k hk ζ hT f M S X Y O seed] at h
      exact h)
  have hnet := switchedTwoComparator_net_expectation k ζ hk hT hT1 f hf hn M hM hMW S (X ∪ Y) O
    (union_subset hXS hYS) hOS
  have hZEeq : (∫ seed, ZE seed ∂pricingLaw n) =
      ∑ i ∈ X ∪ Y, ∫ u in 0..switchedHorizon k ζ, switchedEarlyTestWeight k ζ u*
        (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) := by
    rw [show ZE = (fun seed => ∑ i ∈ X ∪ Y, ∫ u in 0..switchedHorizon k ζ,
      switchedEarlyTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) from rfl,
      integral_finset_sum _ (fun i _ => he i)]
    apply sum_congr rfl
    intro i _
    exact switchedPost_score_path_expectation k ζ (switchedEarlyTestWeight k ζ) (by omega) hT hT1 f hn M hM hMW S i
  have hZLeq : (∫ seed, ZL seed ∂pricingLaw n) =
      ∑ i ∈ O, ∫ u in 0..switchedHorizon k ζ, switchedLateTestWeight k ζ u*
        (∫ seed, switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u ∂pricingLaw n) := by
    rw [show ZL = (fun seed => ∑ i ∈ O, ∫ u in 0..switchedHorizon k ζ,
      switchedLateTestWeight k ζ u*switchedPricingScore f k ζ (switchedPostCoreBefore k ζ f M S u seed).1 i u) from rfl,
      integral_finset_sum _ (fun i _ => hl i)]
    apply sum_congr rfl
    intro i _
    exact switchedPost_score_path_expectation k ζ (switchedLateTestWeight k ζ) (by omega) hT hT1 f hn M hM hMW S i
  rw [← hZEeq, ← hZLeq] at hnet
  have hc : (∫ seed, C seed ∂pricingLaw n) =
      ((∫ seed, ((switchedPostCoreRun k ζ f M S seed).2.2 : ℝ) ∂pricingLaw n)+1)*resetInjection k (optimum k f) := by
    dsimp only [C]
    rw [integral_mul_const, integral_add hD (integrable_const 1)]
    simp
  have hxe := switchedPost_union_integral_bound k ζ (switchedEarlyTestWeight k ζ) hk hT hT1
    (switchedEarlyWeight_mul_integrable k ζ 0 _ _ (by fun_prop)) f hf hn M S X
  have hye := switchedPost_union_integral_bound k ζ (switchedEarlyTestWeight k ζ) hk hT hT1
    (switchedEarlyWeight_mul_integrable k ζ 0 _ _ (by fun_prop)) f hf hn M S Y
  have hoe := switchedPost_union_integral_bound k ζ (switchedLateTestWeight k ζ) hk hT hT1
    (switchedLateWeight_mul_integrable k ζ 0 _ _ (by fun_prop)) f hf hn M S O
  rw [switchedEarlyWeight_exp_integral k ζ hζ0 hζT] at hxe hye
  rw [switchedLateWeight_exp_integral k ζ hζ0 hζT] at hoe
  change _ ≤ ∫ seed, UX seed ∂pricingLaw n at hxe
  change _ ≤ ∫ seed, UY seed ∂pricingLaw n at hye
  change _ ≤ ∫ seed, UO seed ∂pricingLaw n at hoe
  erw [integral_sub ((((hUX.add hUY).add hUO).add hN).sub (hZE.add hZL)) hC,
    integral_sub (((hUX.add hUY).add hUO).add hN) (hZE.add hZL),
    integral_add ((hUX.add hUY).add hUO) hN, integral_add (hUX.add hUY) hUO,
    integral_add hUX hUY, integral_add hZE hZL, hc] at havg
  change _ ≤ ∫ seed, V seed ∂pricingLaw n
  linarith

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedSampleScale -/
section
namespace SubmodularSecretary.BeyondMain
open Finset
open scoped Classical

/-- Every sampled arrival leaves an empty accepted set and only updates the
initial scale. -/
theorem switchedCoreStep_sample_initial {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (i : Fin n) (hi : times i < sampleCutoff k) :
    switchedCoreStep k ζ f times coins (coreInitial f M) i = coreInitial f (max M (f {i})) := by
  simp [switchedCoreStep, switchedStepAt, hi, coreInitial, objectiveObservation, Observation.value]

theorem switchedCoreFold_sample {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, times i < sampleCutoff k) (S : Finset (Fin n)) :
    l.foldl (switchedCoreStep k ζ f times coins) (coreInitial f (sampleScale f S)) =
      coreInitial f (sampleScale f (S ∪ l.toFinset)) := by
  induction l generalizing S with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, switchedCoreStep_sample_initial k ζ f _ times coins i (hl i (by simp)), ← sampleScale_insert]
    rw [ih (fun j hj => hl j (by simp [hj]))]
    congr 2
    ext j
    simp only [mem_union, List.toFinset_cons, mem_insert]
    tauto

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedSampleExecution -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory
open scoped Classical

/-- The initial sample is exactly an initial-scale update, followed by the
uncapped active-set execution. -/
theorem switchedCore_sample_decomposition {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (hinj : Function.Injective times) :
    let S₀ := univ.filter (fun i => times i < sampleCutoff k)
    switchedCoreActiveRun k ζ f 0 times coins univ =
      switchedCoreActiveRun k ζ f (sampleScale f S₀) times coins (univ \ S₀) := by
  let S₀ := univ.filter (fun i => times i < sampleCutoff k)
  let l := timedArrivals univ times
  let pre := l.filter (fun i => times i < sampleCutoff k)
  let post := l.filter (fun i => sampleCutoff k ≤ times i)
  have hpart : pre++post = l := sorted_filter_partition_lt times l (timedArrivals_sorted univ times) _
  have hpre : ∀ i ∈ pre, times i < sampleCutoff k := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hset : pre.toFinset = S₀ := by ext i; simp [pre,l,S₀]
  have hfold := switchedCoreFold_sample k ζ f times coins pre hpre ∅
  simp only [sampleScale_empty, empty_union, hset] at hfold
  have hR : univ \ S₀ = univ.filter (fun i => sampleCutoff k ≤ times i) := by
    ext i
    simp [S₀,not_lt]
  have hpost : timedArrivals (univ \ S₀) times = post := by
    rw [hR, timedArrivals_filter univ times hinj]
  change switchedCoreRunList k ζ f 0 times coins l = switchedCoreRunList k ζ f (sampleScale f S₀) times coins _
  rw [hpost, ← hpart]
  unfold switchedCoreRunList
  rw [List.foldl_append, hfold]

/-- Under the mixture representation, the actual uncapped run is exactly the
fixed-sample run already analyzed. -/
theorem switchedSplice_execution {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n)
    (flags : Fin n → ℝ) (seed : PricingSeed n) (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1)
    (hinj : Function.Injective seed.1) :
    let S₀ := sampleSet (sampleCutoff k) flags
    switchedCoreActiveRun k ζ f 0 (spliceSeed (sampleCutoff k) flags seed).1 seed.2 univ =
      switchedPostCoreRun k ζ f (sampleScale f S₀) (univ \ S₀) seed := by
  have h := switchedCore_sample_decomposition k ζ f (spliceTimes (sampleCutoff k) flags seed.1) seed.2
    (spliceTimes_injective k hk flags seed.1 ht hinj)
  have hS : univ.filter (fun i => spliceTimes (sampleCutoff k) flags seed.1 i < sampleCutoff k) =
      sampleSet (sampleCutoff k) flags := by
    ext i
    simp only [mem_filter, mem_univ, true_and, spliceTimes_sample_iff k hk flags seed.1 ht i]
  dsimp only at h ⊢
  rw [hS] at h
  change switchedCoreActiveRun k ζ f 0 (spliceTimes (sampleCutoff k) flags seed.1) seed.2 univ = _
  rw [h]
  apply switchedCoreActiveRun_eq_of_eqOn
  · intro i hi
    have hnot : ¬flags i ≤ sampleCutoff k := by simpa [sampleSet] using (mem_sdiff.mp hi).2
    simp [spliceTimes, uniformSplice, hnot, postTimes, postRawTime]
  · intro i hi; rfl

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedResetTail -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

/-- The source's reset tail, with no distributional or moment premises. -/
theorem switched_reset_tail (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n) (j : ℕ) :
    (∫ seed, if j ≤ switchedResetCount n k ζ f seed then (1 : ℝ) else 0 ∂pricingLaw n) ≤ Real.exp (-(j : ℝ)/(8*Real.exp 1)) +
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
  have h := candidate_tail_of_moments (pricingLaw n) (switchedResetCount n k ζ f)
    (fun seed => (X seed).1) (fun seed => (X seed).2)
    (measurable_switchedResetCount n k ζ f)
    (switchedResetCount_le_candidates n k hk ζ hζ0 f) q (1/p) hq
    (pricingCandidate_function_integrable p q value (fun c => Real.exp ((5*q/8)*c.1-c.2)))
    (pricingCandidate_function_integrable p q value (fun c => (2 : ℝ)^c.2))
    (pricing_candidate_moment p q hq hq1 value) (pricing_record_moment p q hp hp1 value) j
  have hpInv : 1/p = (k : ℝ) := by simp [p, sampleCutoff]
  have heq (d : ℝ) : -q*j/d = -(j : ℝ)/(d*Real.exp 1) := by
    dsimp [q]
    rw [Real.exp_neg]
    ring
  change (∫ seed, if j ≤ switchedResetCount n k ζ f seed then (1 : ℝ) else 0 ∂pricingLaw n) ≤ _ at h
  simpa only [hpInv, heq 8, heq 2] using h

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedResetMoments -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory

noncomputable def switchedExpectedResetExcess (n k : ℕ) (ζ : ℝ) (f : Objective n) : ℝ :=
  ∫ seed, max ((switchedResetCount n k ζ f seed : ℝ)-resetAllowance k) 0 ∂pricingLaw n

noncomputable def switchedExpectedResets (n k : ℕ) (ζ : ℝ) (f : Objective n) : ℝ :=
  ∫ seed, (switchedResetCount n k ζ f seed : ℝ) ∂pricingLaw n

theorem switchedResetIntegrable (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Integrable (fun seed => (switchedResetCount n k ζ f seed : ℝ)) (pricingLaw n) ∧
    Integrable (fun seed => max ((switchedResetCount n k ζ f seed : ℝ)-resetAllowance k) 0)
      (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have hm : Measurable (fun seed => (switchedResetCount n k ζ f seed : ℝ)) :=
    (show Measurable (fun x : ℕ => (x : ℝ)) from Measurable.of_discrete).comp
      (measurable_switchedResetCount n k ζ f)
  have hd : Integrable (fun seed => (switchedResetCount n k ζ f seed : ℝ)) (pricingLaw n) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (n : ℝ)
    filter_upwards with seed
    simpa only [Real.norm_natCast] using
      (Nat.cast_le (α := ℝ)).mpr (switchedResetCount_le n k ζ f seed)
  refine ⟨hd, ?_⟩
  apply Integrable.of_bound ((hm.sub measurable_const).max measurable_const).aestronglyMeasurable (n : ℝ)
  filter_upwards with seed
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  apply max_le
  · have h : (switchedResetCount n k ζ f seed : ℝ) ≤ n := by
      exact_mod_cast switchedResetCount_le n k ζ f seed
    have hm0 : (0 : ℝ) ≤ resetAllowance k := Nat.cast_nonneg _
    change (switchedResetCount n k ζ f seed : ℝ)-resetAllowance k ≤ n
    linarith
  · positivity

theorem switched_reset_excess_geometric (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n) :
    switchedExpectedResetExcess n k ζ f ≤
      (Real.exp (-(1/(8*Real.exp 1))))^(resetAllowance k)/(1-Real.exp (-(1/(8*Real.exp 1)))) +
      k*(Real.exp (-(Real.log 2/(2*Real.exp 1))))^(resetAllowance k)/(1-Real.exp (-(Real.log 2/(2*Real.exp 1)))) := by
  haveI := pricingLaw_probability n
  apply geometric_excess_bound (pricingLaw n) (switchedResetCount n k ζ f)
    (measurable_switchedResetCount n k ζ f) (resetAllowance k) n (switchedResetCount_le n k ζ f)
    _ _ (k : ℝ) (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
    (by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos (Real.log_pos (by norm_num)) (by positivity))))
    (by positivity)
  intro j hj
  have h := switched_reset_tail n k hk ζ hζ0 f j
  have hx : (Real.exp (-(1/(8*Real.exp 1))))^j = Real.exp (-(j : ℝ)/(8*Real.exp 1)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hy : (Real.exp (-(Real.log 2/(2*Real.exp 1))))^j = (2 : ℝ)^(-(j : ℝ)/(2*Real.exp 1)) := by
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  simpa only [hx,hy] using h

/-- The quantitative excess moment in Lemma 4.5. -/
theorem switched_reset_excess_bound (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n) :
    switchedExpectedResetExcess n k ζ f ≤ 32/((k : ℝ)+1)^9 := by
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
  have h := switched_reset_excess_geometric n k hk ζ hζ0 f
  calc
    _ ≤ a^(resetAllowance k)/(1-a)+(k : ℝ)*b^(resetAllowance k)/(1-b) := h
    _ ≤ 23/K^9+9/K^9 := add_le_add hfirst hsecond
    _ = 32/((k : ℝ)+1)^9 := by dsimp [K]; ring

theorem switched_expected_resets_le_excess (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    switchedExpectedResets n k ζ f ≤ resetAllowance k + switchedExpectedResetExcess n k ζ f := by
  haveI := pricingLaw_probability n
  have hi := switchedResetIntegrable n k ζ f
  have h := integral_mono hi.1 ((integrable_const (resetAllowance k : ℝ)).add hi.2)
    (fun seed => show (switchedResetCount n k ζ f seed : ℝ) ≤
      resetAllowance k + max ((switchedResetCount n k ζ f seed : ℝ)-resetAllowance k) 0 by
        have hh := le_max_left ((switchedResetCount n k ζ f seed : ℝ)-resetAllowance k) 0
        linarith)
  simpa only [Pi.add_apply, integral_add (integrable_const _) hi.2, integral_const,
    probReal_univ, smul_eq_mul, one_mul, switchedExpectedResets, switchedExpectedResetExcess] using h

theorem switched_expected_resets_bound (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ) (hζ0 : 0 ≤ ζ) (f : Objective n) :
    switchedExpectedResets n k ζ f ≤ resetAllowance k + 32 := by
  have he := switched_reset_excess_bound n k hk ζ hζ0 f
  have hK : (1 : ℝ) ≤ ((k : ℝ)+1)^9 := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have hh : 32/((k : ℝ)+1)^9 ≤ 32 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  exact (switched_expected_resets_le_excess n k ζ f).trans (add_le_add le_rfl (he.trans hh))

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedSampleExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

noncomputable def switchedSampleRun {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (flags : Fin n → ℝ) (seed : PricingSeed n) : PricingCore n :=
  switchedPostCoreRun k ζ f (sampleScale f (sampleSet (sampleCutoff k) flags)) (univ \ sampleSet (sampleCutoff k) flags) seed

/-- Exact averaging over the initial sample, for every integrable statistic of
the implemented uncapped execution. -/
theorem switchedSample_average {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) (H : PricingCore n → ℝ)
    (hH : Integrable (fun seed : PricingSeed n => H (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ)) (pricingLaw n)) :
    Integrable (fun flags => ∫ seed, H (switchedSampleRun k ζ f flags seed) ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, H (switchedSampleRun k ζ f flags seed) ∂pricingLaw n ∂uniformClocks n) =
      ∫ seed, H (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hp0 : 0 ≤ sampleCutoff k := le_of_lt (one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega)))
  have hp1 := (sampleCutoff_lt_one k hk).le
  let F := fun seed : PricingSeed n => H (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ)
  have hp := spliceSeed_preserving n (sampleCutoff k) hp0 hp1
  have hi : Integrable (fun x : (Fin n → ℝ) × PricingSeed n => F (spliceSeed (sampleCutoff k) x.1 x.2))
      ((uniformClocks n).prod (pricingLaw n)) := hp.integrable_comp_of_integrable hH
  have hinner (flags : Fin n → ℝ) :
      (∫ seed, F (spliceSeed (sampleCutoff k) flags seed) ∂pricingLaw n) =
        ∫ seed, H (switchedSampleRun k ζ f flags seed) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good n, pricing_timestamps_interior n] with seed hs ht
    change H (switchedCoreActiveRun k ζ f 0 (spliceSeed (sampleCutoff k) flags seed).1 seed.2 univ) = _
    rw [switchedSplice_execution k ζ hk f flags seed ht hs.1]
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

noncomputable def switchedExpectedUncappedValue (n k : ℕ) (ζ : ℝ) (f : Objective n) : ℝ :=
  ∫ seed : PricingSeed n, f (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).1.accepted ∂pricingLaw n

theorem switchedUncappedValue_integrable (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Integrable (fun seed : PricingSeed n =>
      f (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).1.accepted) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  exact finite_value_integrable (pricingLaw n) _
    (measurable_switchedCoreActiveRun k ζ f 0 Prod.fst Prod.snd ht hc univ).current.accepted f

theorem switchedSample_value_average {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) :
    Integrable (fun flags => ∫ seed, f (switchedSampleRun k ζ f flags seed).1.accepted ∂pricingLaw n)
      (uniformClocks n) ∧
    (∫ flags, ∫ seed, f (switchedSampleRun k ζ f flags seed).1.accepted ∂pricingLaw n ∂uniformClocks n) =
      switchedExpectedUncappedValue n k ζ f :=
  switchedSample_average k ζ hk f (fun q => f q.1.accepted) (switchedUncappedValue_integrable n k ζ f)

theorem switchedSample_resets_average {n : ℕ} (k : ℕ) (ζ : ℝ) (hk : 2 ≤ k) (f : Objective n) :
    Integrable (fun flags => ∫ seed, ((switchedSampleRun k ζ f flags seed).2.2 : ℝ) ∂pricingLaw n)
      (uniformClocks n) ∧
    (∫ flags, ∫ seed, ((switchedSampleRun k ζ f flags seed).2.2 : ℝ) ∂pricingLaw n ∂uniformClocks n) =
      switchedExpectedResets n k ζ f := by
  exact switchedSample_average k ζ hk f (fun q => (q.2.2 : ℝ))
    (switchedResetIntegrable n k ζ f).1

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedCap -/
section
namespace SubmodularSecretary.BeyondMain
open Finset

noncomputable def switchedCappedCoreStep {n : ℕ} (k cap : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (q : PricingCore n) (i : Fin n) : PricingCore n :=
  if q.1.accepted.card < cap then switchedCoreStep k ζ f times coins q i else q

noncomputable def switchedCappedCoreRunList {n : ℕ} (k cap : ℕ) (ζ : ℝ)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n)) : PricingCore n :=
  l.foldl (switchedCappedCoreStep k cap ζ f times coins) (coreInitial f M)

theorem switchedCoreStep_card_le {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (i : Fin n) : (switchedCoreStep k ζ f times coins q i).1.accepted.card ≤ q.1.accepted.card+1 := by
  have h := switchedStepAt_accepted k ζ (times i) (coins i) q.1 q.2.1 q.2.2
    (objectiveObservation f univ i)
  change (switchedStepAt n k ζ (times i) (coins i) q.1 q.2.1 q.2.2 _).1.1.accepted.card ≤ _
  rw [h]
  split
  · exact card_insert_le _ _
  · omega

theorem switchedCappedCoreFold_frozen {n : ℕ} (k cap : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (hcap : cap ≤ q.1.accepted.card) (l : List (Fin n)) :
    l.foldl (switchedCappedCoreStep k cap ζ f times coins) q = q := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [List.foldl_cons, switchedCappedCoreStep, if_neg (not_lt.mpr hcap)] using ih

/-- Capping freezes exactly at the cap: its set is contained in the uncapped
set, and its size is the smaller of the cap and the uncapped size. -/
theorem switchedCappedCoreFold_coupling {n : ℕ} (k cap : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Fin n → ℝ)
    (q : PricingCore n) (hq : q.1.accepted.card ≤ cap) (l : List (Fin n)) :
    (l.foldl (switchedCappedCoreStep k cap ζ f times coins) q).1.accepted ⊆
      (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted ∧
    (l.foldl (switchedCappedCoreStep k cap ζ f times coins) q).1.accepted.card =
      min cap (l.foldl (switchedCoreStep k ζ f times coins) q).1.accepted.card := by
  induction l generalizing q with
  | nil => exact ⟨Subset.rfl, (min_eq_right hq).symm⟩
  | cons i l ih =>
    by_cases hlt : q.1.accepted.card < cap
    · have hq' : (switchedCoreStep k ζ f times coins q i).1.accepted.card ≤ cap :=
        (switchedCoreStep_card_le k ζ f times coins q i).trans (by omega)
      simpa only [List.foldl_cons, switchedCappedCoreStep, if_pos hlt] using ih _ hq'
    · have heq : q.1.accepted.card = cap := by omega
      rw [switchedCappedCoreFold_frozen k cap ζ f times coins q (by omega)]
      have hsub := switchedCoreFold_irrevocable k ζ f times coins q (i::l)
      refine ⟨hsub, ?_⟩
      rw [heq, min_eq_left]
      exact heq ▸ card_le_card hsub


/-- Pathwise loss of the capped switched core, before transport to the
uniform-permutation Policy runner. -/
theorem switchedCore_cap_loss {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ζ : ℝ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    f (switchedCoreRunList k ζ f 0 times coins l).1.accepted -
      f (switchedCappedCoreRunList k k ζ f 0 times coins l).1.accepted ≤
      (((switchedCoreRunList k ζ f 0 times coins l).1.accepted.card-k : ℕ) : ℝ)*optimum k f := by
  have h := switchedCappedCoreFold_coupling k k ζ f times coins (coreInitial f 0)
    (by simp [coreInitial]) l
  have hg := subset_value_gain_bound k hk f hf hn _ _ h.1
  rw [h.2] at hg
  have heq (m : ℕ) : m-min k m = m-k := by omega
  simpa only [heq, switchedCoreRunList, switchedCappedCoreRunList] using hg

theorem switchedCore_cap_loss_by_resets {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ switchedHorizon k ζ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) :
    let q := switchedCoreActiveRun k ζ f 0 times coins S
    f q.1.accepted -
      f (switchedCappedCoreRunList k k ζ f 0 times coins (timedArrivals S times)).1.accepted ≤
      (epochWidth k+2)*max ((q.2.2 : ℝ)-resetAllowance k) 0*optimum k f := by
  have h := switchedCore_count_excess k hk ζ hζ0 hζ f hf hn times coins S
  have hc := switchedCore_cap_loss k (by omega) ζ f hf hn times coins (timedArrivals S times)
  have hW : 0 ≤ optimum k f := (hn ∅).trans (le_optimum k f ∅ (by simp))
  apply hc.trans
  apply mul_le_mul_of_nonneg_right _ hW
  change (((switchedCoreActiveRun k ζ f 0 times coins S).1.accepted.card-k : ℕ) : ℝ) ≤
    (epochWidth k+2)*max ((switchedCoreActiveRun k ζ f 0 times coins S).2.2-resetAllowance k : ℝ) 0
  have hm := le_max_left ((switchedCoreActiveRun k ζ f 0 times coins S).2.2-resetAllowance k : ℝ) 0
  by_cases hcard : k ≤ (switchedCoreActiveRun k ζ f 0 times coins S).1.accepted.card
  · rw [Nat.cast_sub hcard]
    nlinarith [mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ epochWidth k+2)]
  · rw [Nat.sub_eq_zero_of_le (by omega :
        (switchedCoreActiveRun k ζ f 0 times coins S).1.accepted.card ≤ k), Nat.cast_zero]
    positivity

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedAdmissibility -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

def memoryCore {n : ℕ} (q : PricingMemory n) : PricingCore n :=
  (q.current, q.history, q.resets)

/-- Measurability of the actual policy fold, with deterministic observed prefix
and a measurable list of private clocks assigned to the remaining arrivals. -/
theorem measurable_switched_fold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k : ℕ) (ζ : ℝ) (f : Objective n) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i))
    (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) (seen : Finset (Fin n))
    (s : Ω → ExecutionState (twoComparatorPolicy n k ζ))
    (hcore : MeasurableCore (fun ω => memoryCore (s ω).memory))
    (hacc : Measurable (fun ω => (s ω).accepted))
    (hseen : ∀ ω, (s ω).seen = seen)
    (hclocks : ∀ ω, (s ω).memory.clocks = l.map (times ω))
    (hcoins : ∀ ω, (s ω).memory.coins = coins ω) :
    Measurable (fun ω => (l.foldl (advance (twoComparatorPolicy n k ζ) k f) (s ω)).accepted) := by
  classical
  induction l generalizing seen s with
  | nil => exact hacc
  | cons i l ih =>
    let o := objectiveObservation f (insert i seen) i
    let q := fun ω => memoryCore (s ω).memory
    let target := fun ω => switchedStepAt n k ζ (times ω i) (coins ω i)
      (s ω).memory.current (s ω).memory.history (s ω).memory.resets o
    have htarget := measurable_switchedStepAt k ζ o q hcore
      (fun ω => times ω i) (fun ω => coins ω i) (ht i) (hc i)
    let actualObs := fun ω => (⟨insert i (s ω).seen, (s ω).accepted, i,
      fun S => f S.val⟩ : Observation n)
    have hout (ω : Ω) :
        switchedStepAt n k ζ ((s ω).memory.clocks.headD 0) ((s ω).memory.coins i)
          (s ω).memory.current (s ω).memory.history (s ω).memory.resets (actualObs ω) =
        target ω := by
      rw [hclocks ω, hcoins ω]
      simp only [List.map_cons, List.headD_cons]
      apply switchedStepAt_finite_congr
      · rfl
      · simp [actualObs, o, objectiveObservation, Observation.value, hseen ω]
      · intro r hr
        simp [actualObs, o, objectiveObservation, Observation.value, hseen ω]
    let next := fun ω => advance (twoComparatorPolicy n k ζ) k f (s ω) i
    have hnextcore : MeasurableCore (fun ω => memoryCore (next ω).memory) := by
      have heq : (fun ω => memoryCore (next ω).memory) = (fun ω => (target ω).1) := by
        funext ω
        exact congrArg Prod.fst (hout ω)
      rw [heq]
      exact htarget.1
    have hdecision : Measurable (fun ω =>
        ((twoComparatorPolicy n k ζ).step (s ω).memory (actualObs ω)).2) := by
      have heq : (fun ω => ((twoComparatorPolicy n k ζ).step (s ω).memory (actualObs ω)).2) =
          (fun ω => (target ω).2) := by
        funext ω
        exact congrArg Prod.snd (hout ω)
      rw [heq]
      exact htarget.2
    have hnextacc : Measurable (fun ω => (next ω).accepted) := by
      have hcard : Measurable (fun ω => (s ω).accepted.card) :=
        (show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp hacc
      have hp := (hdecision (measurableSet_singleton true)).inter
        (measurableSet_lt hcard (measurable_const (a := k)))
      exact Measurable.ite hp
        ((show Measurable (fun A : Finset (Fin n) => insert i A) from Measurable.of_discrete).comp hacc)
        hacc
    apply ih (insert i seen) next hnextcore hnextacc
    · intro ω
      simp only [next, advance, hseen ω]
    · intro ω
      simp only [next, advance, twoComparatorPolicy, switchedStep, hclocks ω,
        List.map_cons, List.tail_cons]
    · intro ω
      exact hcoins ω

/-- Every objective's AP_zeta output is measurable in the private seed, even
with tied clocks and without assumptions on objective values. -/
theorem measurable_twoComparatorPolicy_output (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun seed => output (twoComparatorPolicy n k ζ) k f seed π) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => assignedTimes seed.1 π i) :=
    (measurable_assignedTimes π).eval.comp measurable_fst
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  apply measurable_switched_fold k ζ f
    (fun seed : PricingSeed n => assignedTimes seed.1 π) Prod.snd ht hc
    ((List.finRange n).map π) ∅
    (fun seed => ⟨pricingInitial seed (f ∅), ∅, ∅⟩)
  · exact measurableCore_initial f 0
  · exact measurable_const
  · intro seed; rfl
  · intro seed; exact assignedTimes_clock_match seed.1 π
  · intro seed; rfl

/-- Unconditional admissibility for the actual switched AP policy. Integrability
holds for every finite objective, not only nonnegative submodular ones. -/
theorem twoComparatorPolicy_admissible (n k : ℕ) (ζ : ℝ) :
    Admissible (pricingLaw n) (twoComparatorPolicy n k ζ) k := by
  haveI := pricingLaw_probability n
  intro f π
  let out := fun seed => output (twoComparatorPolicy n k ζ) k f seed π
  have hm : Measurable out := measurable_twoComparatorPolicy_output n k ζ f π
  have hg : Integrable f ((pricingLaw n).map out) := by
    have h : IntegrableOn f Set.univ ((pricingLaw n).map out) :=
      IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

/-- The finite-query implementation inherits the proved admissibility by exact
pathwise output equality. -/
theorem polynomialSwitchedPolicy_admissible (n k : ℕ) (ζ : ℝ) :
    Admissible (pricingLaw n) (polynomialSwitchedPolicy n k ζ).toPolicy k :=
  (polynomialSwitchedPolicy_admissible_iff ζ (pricingLaw n)).mpr
    (twoComparatorPolicy_admissible n k ζ)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedImplementation -/
section
/-! Exact refinement from the masked-oracle Policy runner to the capped
switched core. The comparison stops when the cap is reached, since the policy
may continue updating private memory while its output is frozen. -/
namespace SubmodularSecretary.BeyondMain
open Finset

theorem switchedStep_observed {n : ℕ} (k : ℕ) (ζ : ℝ) (q : PricingMemory n)
    (o : Observation n) (seen : Finset (Fin n)) (hq : HistoryObserved q seen) :
    HistoryObserved (switchedStep n k ζ q o).1 (insert o.current seen) := by
  classical
  have hcur : q.current.accepted ⊆ insert o.current seen := hq.1.trans (subset_insert _ _)
  have hins : insert o.current q.current.accepted ⊆ insert o.current seen :=
    insert_subset_insert _ hq.1
  have hhist : ∀ event ∈ q.history, event.2.accepted ⊆ insert o.current seen :=
    fun event he => (hq.2 event he).trans (subset_insert _ _)
  unfold switchedStep switchedStepAt HistoryObserved
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals aesop

theorem switchedAdvance_observed {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) (i : Fin n)
    (h : HistoryObserved s.memory s.seen) :
    HistoryObserved (advance (twoComparatorPolicy n k ζ) k f s i).memory
      (advance (twoComparatorPolicy n k ζ) k f s i).seen :=
  switchedStep_observed k ζ s.memory _ s.seen h

theorem switchedAdvance_consistent {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (s : ExecutionState (twoComparatorPolicy n k ζ)) (i : Fin n)
    (ha : s.memory.current.accepted = s.accepted) (hcap : s.accepted.card < k) :
    (advance (twoComparatorPolicy n k ζ) k f s i).memory.current.accepted =
      (advance (twoComparatorPolicy n k ζ) k f s i).accepted := by
  have h := switchedStepAt_accepted k ζ (s.memory.clocks.headD 0) (s.memory.coins i)
    s.memory.current s.memory.history s.memory.resets
    (⟨insert i s.seen, s.accepted, i, fun S => f S.val⟩ : Observation n)
  simpa only [advance, twoComparatorPolicy, switchedStep, hcap, and_true, ha] using h

theorem switchedAdvance_core {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : ExecutionState (twoComparatorPolicy n k ζ))
    (i : Fin n) (ho : HistoryObserved s.memory s.seen)
    (ht : s.memory.clocks.headD 0 = times i) (hc : s.memory.coins = coins) :
    memoryCore (advance (twoComparatorPolicy n k ζ) k f s i).memory =
      switchedCoreStep k ζ f times coins (memoryCore s.memory) i := by
  let o : Observation n := ⟨insert i s.seen, s.accepted, i, fun S => f S.val⟩
  have hlocal : switchedStepAt n k ζ (times i) (coins i)
      s.memory.current s.memory.history s.memory.resets o =
      switchedStepAt n k ζ (times i) (coins i)
        s.memory.current s.memory.history s.memory.resets (objectiveObservation f univ i) := by
    apply switchedStepAt_finite_congr
    · rfl
    · simp only [o, Observation.value, objectiveObservation,
        inter_eq_left.mpr (singleton_subset_iff.mpr (mem_insert_self i s.seen)), inter_univ]
    · intro r hr
      have hrseen : r.accepted ⊆ s.seen := by
        rcases hr with rfl | ⟨event,he,rfl⟩
        · exact ho.1
        · exact ho.2 event he
      have hi : insert i r.accepted ⊆ insert i s.seen := insert_subset_insert _ hrseen
      simp [o, Observation.value, objectiveObservation, inter_eq_left.mpr hi]
  change (switchedStepAt n k ζ (s.memory.clocks.headD 0) (s.memory.coins i)
    s.memory.current s.memory.history s.memory.resets o).1 = _
  rw [ht,hc]
  exact congrArg Prod.fst hlocal

theorem switched_clock_fold {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (s : ExecutionState (twoComparatorPolicy n k ζ))
    (ho : HistoryObserved s.memory s.seen)
    (ha : s.memory.current.accepted = s.accepted)
    (ht : s.memory.clocks = l.map times) (hc : s.memory.coins = coins) :
    (l.foldl (advance (twoComparatorPolicy n k ζ) k f) s).accepted =
      (l.foldl (switchedCappedCoreStep k k ζ f times coins) (memoryCore s.memory)).1.accepted := by
  induction l generalizing s with
  | nil => exact ha.symm
  | cons i l ih =>
    by_cases hcap : s.accepted.card < k
    · have hclock : s.memory.clocks.headD 0 = times i := by simp [ht]
      have hnext := switchedAdvance_core k ζ f times coins s i ho hclock hc
      have hmemcap : (memoryCore s.memory).1.accepted.card < k := by
        change s.memory.current.accepted.card < k
        simpa only [ha] using hcap
      simp only [List.foldl_cons]
      rw [ih _ (switchedAdvance_observed k ζ f s i ho)
        (switchedAdvance_consistent k ζ f s i ha hcap)]
      · rw [hnext, switchedCappedCoreStep, if_pos hmemcap]
      · simp only [advance, twoComparatorPolicy, switchedStep, ht, List.map_cons, List.tail_cons]
      · exact hc
    · rw [policy_fold_full _ _ _ _ _ (by omega),
        switchedCappedCoreFold_frozen k k ζ f times coins (memoryCore s.memory)
          (by change k ≤ s.memory.current.accepted.card; rw [ha]; omega)]
      exact ha.symm

/-- Equality for every clock-matched execution, including clock ties. -/
theorem switched_runList_clock_match {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (times : Fin n → ℝ) (l : List (Fin n))
    (ht : ((List.finRange n).map seed.1).mergeSort (· ≤ ·) = l.map times) :
    (runList (twoComparatorPolicy n k ζ) k f seed l).accepted =
      (switchedCappedCoreRunList k k ζ f 0 times seed.2 l).1.accepted := by
  apply switched_clock_fold k ζ f times seed.2 l _ _ rfl ht rfl
  simp [HistoryObserved, twoComparatorPolicy, pricingInitial]

/-- The exact online output is the capped analysis core at the assigned
sorted-private-clock timestamps; no unrestricted oracle is used by the policy. -/
theorem twoComparatorPolicy_output_eq_core (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (π : Equiv.Perm (Fin n)) :
    output (twoComparatorPolicy n k ζ) k f seed π =
      (switchedCappedCoreRunList k k ζ f 0 (assignedTimes seed.1 π) seed.2
        ((List.finRange n).map π)).1.accepted :=
  switched_runList_clock_match k ζ f seed (assignedTimes seed.1 π) _
    (assignedTimes_clock_match seed.1 π)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedBridge -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

noncomputable def switchedTimestampOutput (n k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) : Finset (Fin n) :=
  (switchedCappedCoreRunList k k ζ f 0 seed.1 seed.2 (timedArrivals univ seed.1)).1.accepted

noncomputable def switchedTimestampExpectedValue (n k : ℕ) (ζ : ℝ) (f : Objective n) : ℝ :=
  ∫ seed, f (switchedTimestampOutput n k ζ f seed) ∂pricingLaw n

theorem measurable_switchedCappedCoreRunList {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (k cap : ℕ) (ζ : ℝ) (f : Objective n) (M : ℝ) (times coins : Ω → Fin n → ℝ)
    (ht : ∀ i, Measurable (fun ω => times ω i)) (hc : ∀ i, Measurable (fun ω => coins ω i))
    (l : List (Fin n)) :
    MeasurableCore (fun ω => switchedCappedCoreRunList k cap ζ f M (times ω) (coins ω) l) := by
  have aux : ∀ (l : List (Fin n)) (q : Ω → PricingCore n), MeasurableCore q →
      MeasurableCore (fun ω => l.foldl (switchedCappedCoreStep k cap ζ f (times ω) (coins ω)) (q ω)) := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons i l ih =>
      intro q hq
      apply ih
      apply MeasurableCore.ite _
        (measurable_switchedStepAt k ζ (objectiveObservation f univ i) q hq
          (fun ω => times ω i) (fun ω => coins ω i) (ht i) (hc i)).1 hq
      exact measurableSet_lt
        ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp
          hq.current.accepted) measurable_const
  exact aux l _ (measurableCore_initial f M)

theorem measurable_switchedTimestampOutput (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Measurable (switchedTimestampOutput n k ζ f) := by
  have ht (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.1 i) := by fun_prop
  have hc (i : Fin n) : Measurable (fun seed : PricingSeed n => seed.2 i) := by fun_prop
  exact (MeasurableCore.select
    (fun (cmp : (Fin n × Fin n) → Bool) (seed : PricingSeed n) =>
      switchedCappedCoreRunList k k ζ f 0 seed.1 seed.2
        (univ.toList.mergeSort (fun a b => cmp (a,b))))
    (fun _ => measurable_switchedCappedCoreRunList k k ζ f 0 Prod.fst Prod.snd ht hc _)
    (fun (seed : PricingSeed n) ij => decide (seed.1 ij.1 ≤ seed.1 ij.2))
    (measurable_time_comparisons Prod.fst ht)).current.accepted

theorem switchedTimestamp_integrable (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Integrable (fun seed => f (switchedTimestampOutput n k ζ f seed)) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_switchedTimestampOutput n k ζ f) f

theorem switched_policy_output_eq_assigned {n : ℕ} (k : ℕ) (ζ : ℝ) (f : Objective n)
    (seed : PricingSeed n) (ht : Function.Injective seed.1) (π : Equiv.Perm (Fin n)) :
    output (twoComparatorPolicy n k ζ) k f seed π =
      switchedTimestampOutput n k ζ f (assignedTimes seed.1 π, seed.2) := by
  unfold switchedTimestampOutput
  rw [assignedTimes_arrivals _ ht]
  exact twoComparatorPolicy_output_eq_core n k ζ f seed π

/-- Equality, rather than an inequality: ties have probability zero and
post-cap memory differences do not affect the accepted set. -/
theorem twoComparatorPolicy_expectedValue (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f =
      switchedTimestampExpectedValue n k ζ f := by
  classical
  haveI := pricingLaw_probability n
  have had := twoComparatorPolicy_admissible n k ζ f
  have hdist : ∀ᵐ seed ∂pricingLaw n, Function.Injective seed.1 :=
    (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae
      (uniform_timestamps_distinct n)
  have hs : (∫ seed, ∑ π : Equiv.Perm (Fin n),
      f (output (twoComparatorPolicy n k ζ) k f seed π) ∂pricingLaw n) =
      ∫ seed, ∑ ρ : Equiv.Perm (Fin n), f (switchedTimestampOutput n k ζ f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [hdist] with seed ht
    simp_rw [switched_policy_output_eq_assigned k ζ f seed ht]
    exact assignedTimes_sum seed.1 (fun times => f (switchedTimestampOutput n k ζ f (times, seed.2)))
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ seed, f (switchedTimestampOutput n k ζ f (seed.1 ∘ ρ, seed.2)) ∂pricingLaw n) =
        switchedTimestampExpectedValue n k ζ f :=
    preserving_integral (pricing_reindex_preserving ρ) _ (switchedTimestamp_integrable n k ζ f).aestronglyMeasurable
  have hri (ρ : Equiv.Perm (Fin n)) :
      Integrable (fun seed => f (switchedTimestampOutput n k ζ f (seed.1 ∘ ρ, seed.2))) (pricingLaw n) :=
    (pricing_reindex_preserving ρ).integrable_comp_of_integrable (switchedTimestamp_integrable n k ζ f)
  rw [integral_finset_sum _ (fun π _ => had π), integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [hre] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedCapExpectation -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

theorem switchedCoreValue_integrable (n k : ℕ) (ζ : ℝ) (f : Objective n) :
    Integrable (fun seed : PricingSeed n =>
      f (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).1.accepted) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _
    (measurable_switchedCoreActiveRun k ζ f 0 Prod.fst Prod.snd
      (fun i => (measurable_pi_apply i).comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd) univ).current.accepted f

/-- Expected hard-cap loss for the actual uniform-permutation Policy output.
The uncapped reference is the exact switched core under independent timestamps. -/
theorem switched_expected_cap_loss (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ switchedHorizon k ζ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) :
    (∫ seed : PricingSeed n,
      f (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).1.accepted ∂pricingLaw n) -
      expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f ≤
      (epochWidth k+2)*switchedExpectedResetExcess n k ζ f*optimum k f := by
  have hB := switchedCoreValue_integrable n k ζ f
  have hA := switchedTimestamp_integrable n k ζ f
  have hR := (switchedResetIntegrable n k ζ f).2
  rw [twoComparatorPolicy_expectedValue]
  have h := integral_mono (hB.sub hA)
    ((hR.const_mul (epochWidth k+2)).mul_const (optimum k f))
    (fun seed => switchedCore_cap_loss_by_resets k hk ζ hζ0 hζ f hf hn seed.1 seed.2 univ)
  erw [integral_sub hB hA] at h
  simpa only [Pi.sub_apply, integral_mul_const, integral_const_mul,
    switchedTimestampExpectedValue, switchedExpectedResetExcess, switchedResetCount,
    switchedTimestampOutput] using h

/-- Uniform quantitative cap loss after discharging the actual switched-reset
tail. The bound is independent of n and of all objective values except OPT. -/
theorem switched_expected_cap_loss_bound (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζ : ζ ≤ switchedHorizon k ζ)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) :
    (∫ seed : PricingSeed n,
      f (switchedCoreActiveRun k ζ f 0 seed.1 seed.2 univ).1.accepted ∂pricingLaw n) -
      expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f ≤
      (epochWidth k+2)*(32/((k : ℝ)+1)^9)*optimum k f := by
  apply (switched_expected_cap_loss n k hk ζ hζ0 hζ f hf hn).trans
  apply mul_le_mul_of_nonneg_right _ ((hn ∅).trans (le_optimum k f ∅ (by simp)))
  exact mul_le_mul_of_nonneg_left (switched_reset_excess_bound n k hk ζ hζ0 f) (by positivity)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedTheorem -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Finset

/-- Sample averaging of the fully proved switched, fixed-sample value theorem.
The comparator sets are fixed before the sample. -/
theorem switchedUncapped_comparator_bound (n k : ℕ) (hk : 2 ≤ k) (ζ : ℝ)
    (hζ0 : 0 ≤ ζ) (hζT : ζ ≤ switchedHorizon k ζ) (hT1 : switchedHorizon k ζ ≤ 1)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f)
    (X Y O : Finset (Fin n)) (hXY : Disjoint X Y)
    (hX : X.card ≤ k) (hY : Y.card ≤ k) (hO : O.card ≤ k) :
    (1-sampleCutoff k)*Real.exp (-switchedHorizon k ζ)*
      ((1-Real.exp (-ζ))*(f X+f Y)+(switchedHorizon k ζ-ζ)*f O) -
    (switchedExpectedResets n k ζ f+1)*resetInjection k (optimum k f) ≤
      switchedExpectedUncappedValue n k ζ f := by
  haveI := pricingLaw_probability n
  have hp0 : 0 ≤ sampleCutoff k := le_of_lt (one_div_pos.mpr (by exact_mod_cast (show 0 < k by omega)))
  have hp1 := (sampleCutoff_lt_one k hk).le
  let a := Real.exp (-switchedHorizon k ζ)*(1-Real.exp (-ζ))
  let b := Real.exp (-switchedHorizon k ζ)*(switchedHorizon k ζ-ζ)
  let I := resetInjection k (optimum k f)
  let R := fun (Q : Finset (Fin n)) (flags : Fin n → ℝ) => f (Q \ sampleSet (sampleCutoff k) flags)
  let D := fun flags : Fin n → ℝ => ∫ seed, ((switchedSampleRun k ζ f flags seed).2.2 : ℝ) ∂pricingLaw n
  let V := fun flags : Fin n → ℝ => ∫ seed, f (switchedSampleRun k ζ f flags seed).1.accepted ∂pricingLaw n
  have hR (Q : Finset (Fin n)) : Integrable (R Q) (uniformClocks n) :=
    finite_value_integrable (uniformClocks n) _ (sampleSet_measurable n (sampleCutoff k)) (fun B => f (Q \ B))
  have hDa := switchedSample_resets_average k ζ hk f
  have hVa := switchedSample_value_average k ζ hk f
  have hD : Integrable D (uniformClocks n) := hDa.1
  have hV : Integrable V (uniformClocks n) := hVa.1
  have hpoint (flags : Fin n → ℝ) : a*R X flags+a*R Y flags+b*R O flags-(D flags+1)*I ≤ V flags := by
    let S₀ := sampleSet (sampleCutoff k) flags
    have hsub (Q : Finset (Fin n)) : Q \ S₀ ⊆ univ \ S₀ := sdiff_subset_sdiff (subset_univ _) Subset.rfl
    have hd : Disjoint (X \ S₀) (Y \ S₀) := hXY.mono sdiff_subset sdiff_subset
    have h := switchedPost_value_bound k hk ζ hζ0 hζT hT1 f hf hn (sampleScale f S₀)
      (sampleScale_nonnegative f S₀) (sampleScale_le_optimum k (by omega) f hn S₀)
      (univ \ S₀) (X \ S₀) (Y \ S₀) (O \ S₀) (hsub X) (hsub Y) (hsub O) hd
      ((card_le_card sdiff_subset).trans hX) ((card_le_card sdiff_subset).trans hY)
      ((card_le_card sdiff_subset).trans hO)
    change Real.exp (-switchedHorizon k ζ)*
      ((1-Real.exp (-ζ))*(R X flags+R Y flags)+(switchedHorizon k ζ-ζ)*R O flags) -
      (D flags+1)*I ≤ V flags at h
    dsimp only [a,b]
    nlinarith only [h]
  have hleft := (((hR X).const_mul a).add ((hR Y).const_mul a)).add ((hR O).const_mul b)
  have hcharge := (hD.add (integrable_const 1)).mul_const I
  have havg := integral_mono (hleft.sub hcharge) hV hpoint
  erw [integral_sub hleft hcharge,
    integral_add (((hR X).const_mul a).add ((hR Y).const_mul a)) ((hR O).const_mul b),
    integral_add ((hR X).const_mul a) ((hR Y).const_mul a),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_mul_const,
    integral_add hD (integrable_const 1)] at havg
  have hDeq : (∫ flags, D flags ∂uniformClocks n) = switchedExpectedResets n k ζ f := hDa.2
  have hVeq : (∫ flags, V flags ∂uniformClocks n) = switchedExpectedUncappedValue n k ζ f := hVa.2
  rw [hDeq,hVeq] at havg
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at havg
  have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hζ0)))
  have hb : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hζT)
  have hx := mul_le_mul_of_nonneg_left (sample_remaining_value f hf hn X (sampleCutoff k) hp0 hp1) ha
  have hy := mul_le_mul_of_nonneg_left (sample_remaining_value f hf hn Y (sampleCutoff k) hp0 hp1) ha
  have ho := mul_le_mul_of_nonneg_left (sample_remaining_value f hf hn O (sampleCutoff k) hp0 hp1) hb
  change a*((1-sampleCutoff k)*f X) ≤ a*(∫ flags, R X flags ∂uniformClocks n) at hx
  change a*((1-sampleCutoff k)*f Y) ≤ a*(∫ flags, R Y flags ∂uniformClocks n) at hy
  change b*((1-sampleCutoff k)*f O) ≤ b*(∫ flags, R O flags ∂uniformClocks n) at ho
  dsimp only [a,b,I] at *
  nlinarith only [havg,hx,hy,ho]

/-- `lem:two-comparators`: the actual finite policy guarantee, including exact
attenuation, sample loss, reset error, and hard-cap truncation. No unproved
algorithm-analysis premise remains. -/
theorem twoComparatorGuarantee : TwoComparatorGuarantee := by
  intro n k hk _ ζ hζ0 _ hζT
  have hstop : 0 < pricingStop k := by
    unfold switchedHorizon at hζT
    linarith
  have hk2 := pricingStop_positive_budget_two k hk hstop
  have hT1 : switchedHorizon k ζ ≤ 1 := by
    have h := pricingStop_lt_one k hk
    unfold switchedHorizon
    linarith
  refine ⟨twoComparatorPolicy_admissible n k ζ, ?_⟩
  intro f hn hf hW
  obtain ⟨X,Y,hX,hY,hXY,hval⟩ := exists_excess_pair f hW
  obtain ⟨O,hO,hOW⟩ := exists_optimum k f
  have hu := switchedUncapped_comparator_bound n k hk2 ζ hζ0 hζT.le hT1 f hn hf X Y O hXY hX hY hO.1
  rw [hval,hOW] at hu
  have hc := switched_expected_cap_loss n k hk2 ζ hζ0 hζT.le f hf hn
  change switchedExpectedUncappedValue n k ζ f - expectedValue (pricingLaw n) (twoComparatorPolicy n k ζ) k f ≤ _ at hc
  have he := finite_error_le_200 k hk (switchedExpectedResets n k ζ f) (switchedExpectedResetExcess n k ζ f)
    (switched_expected_resets_bound n k hk2 ζ hζ0 f) (switched_reset_excess_bound n k hk2 ζ hζ0 f)
  have heW := mul_le_mul_of_nonneg_right he hW.le
  unfold resetInjection at hu
  simp only [div_eq_mul_inv] at hu heW ⊢
  nlinarith only [hu,hc,heW]

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedBranch -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- Concrete objective-independent family, including its all-budget query and
admissibility obligations. Performance is a separate theorem below. -/
noncomputable def switchedQueryFamily (ζ : ℝ) : QueryFamily where
  Seed n _ := PricingSeed n
  ms _ _ := inferInstance
  law n _ := pricingLaw n
  policy n k := polynomialSwitchedPolicy n k ζ
  probability n _ := pricingLaw_probability n
  admissible n k := polynomialSwitchedPolicy_admissible n k ζ
  initial_le n k := (polynomialSwitchedPolicy_bounds n k ζ).1
  step_le n k := (polynomialSwitchedPolicy_bounds n k ζ).2

/-- The finitely many budgets outside the usable horizon receive an explicit
instance-independent error, without altering the algorithm or asymptotic rate. -/
noncomputable def switchedBranchError (k : ℕ) (ζ : ℝ) : ℝ :=
  if ζ < switchedHorizon k ζ then comparatorError k ζ
  else |limitIntercept ζ|+|limitSlope ζ|

theorem switchedBranchError_nonnegative (k : ℕ) (ζ : ℝ) :
    0 ≤ switchedBranchError k ζ := by
  unfold switchedBranchError
  split_ifs
  · exact comparatorError_nonnegative k ζ
  · positivity

theorem switchedBranchError_tendsto (ζ : ℝ) (hζ : ζ < 1/2) :
    Tendsto (fun k => switchedBranchError k ζ) atTop (𝓝 0) := by
  apply (comparatorError_tendsto ζ).congr'
  filter_upwards [eventually_switchedHorizon_gt hζ] with k hk
  simp [switchedBranchError, hk]

/-- Full all-budget uniform branch packaging, conditional on the exact finite
two-comparator performance theorem. This implication alone does not assert the
finite theorem. -/
theorem switched_uniform_branch_of_finite (hfinite : TwoComparatorGuarantee)
    (ζ : ℝ) (hζ0 : 0 ≤ ζ) (hζ : ζ < 1/2) :
    UniformBranchBound (switchedQueryFamily ζ) (limitIntercept ζ) (limitSlope ζ) := by
  refine ⟨fun k => switchedBranchError k ζ, fun k => switchedBranchError_nonnegative k ζ,
    switchedBranchError_tendsto ζ hζ, ?_⟩
  intro k n hk hkn f hn hf hW
  change (_ - switchedBranchError k ζ)*optimum k f ≤
    expectedValue (pricingLaw n) (polynomialSwitchedPolicy n k ζ).toPolicy k f
  rw [polynomialSwitchedPolicy_expectedValue]
  obtain ⟨hd0,hd1⟩ := excess_bounds f hn hW
  by_cases hT : ζ < switchedHorizon k ζ
  · rw [switchedBranchError, if_pos hT]
    have h := (hfinite n k hk hkn ζ hζ0 hζ hT).2 f hn hf hW
    have hc := affine_uniform_error (comparatorIntercept k ζ) (comparatorSlope k ζ)
      (limitIntercept ζ) (limitSlope ζ) (excess k f) hd0 hd1
    rw [comparator_coefficient_split] at h
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ hW.le
    unfold comparatorError
    linarith
  · rw [switchedBranchError, if_neg hT]
    have hbd : limitSlope ζ * excess k f ≤ |limitSlope ζ| := by
      calc
        _ ≤ |limitSlope ζ| * excess k f := mul_le_mul_of_nonneg_right (le_abs_self _) hd0
        _ ≤ |limitSlope ζ| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
        _ = _ := mul_one _
    have hcoef : limitIntercept ζ + limitSlope ζ * excess k f -
        (|limitIntercept ζ|+|limitSlope ζ|) ≤ 0 := by linarith [le_abs_self (limitIntercept ζ)]
    exact (mul_nonpos_of_nonpos_of_nonneg hcoef hW.le).trans
      (expectedValue_nonnegative _ _ f hn)

theorem certified_switched_branch_of_finite (hfinite : TwoComparatorGuarantee) :
    UniformBranchBound (switchedQueryFamily Constants.zeta) Constants.h Constants.u := by
  exact switched_uniform_branch_of_finite hfinite Constants.zeta
    (by norm_num [Constants.zeta]) (by norm_num [Constants.zeta])

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.SwitchedBranchTheorem -/
section
namespace SubmodularSecretary.BeyondMain

/-- The actual polynomial-query switched AP family satisfies the paper's
excess-dependent bound, uniformly in the universe and objective. -/
theorem switched_uniform_branch (ζ : ℝ) (hζ0 : 0 ≤ ζ) (hζ : ζ < 1/2) :
    UniformBranchBound (switchedQueryFamily ζ) (limitIntercept ζ) (limitSlope ζ) :=
  switched_uniform_branch_of_finite twoComparatorGuarantee ζ hζ0 hζ

/-- Fully proved switched AP branch at the exact certified mixture parameters.
The pruned branch is proved separately in `PrunedBranchTheorem.lean`. -/
theorem certified_switched_branch :
    UniformBranchBound (switchedQueryFamily Constants.zeta) Constants.h Constants.u :=
  certified_switched_branch_of_finite twoComparatorGuarantee

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Mixture -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory

namespace QueryProgram

def mapResult {n b : ℕ} {seen : Finset (Fin n)} {α β : Type} (f : α → β) :
    QueryProgram seen α b → QueryProgram seen β b
  | .done x => .done (f x)
  | .ask S next => .ask S (fun v => mapResult f (next v))

theorem eval_mapResult {n b : ℕ} {seen : Finset (Fin n)} {α β : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ) (f : α → β)
    (p : QueryProgram seen α b) : (p.mapResult f).eval oracle = f (p.eval oracle) := by
  induction p with
  | done => rfl
  | ask S next ih => exact ih (oracle S)

def weaken {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (p : QueryProgram seen α b) (B : ℕ) (h : b ≤ B) : QueryProgram seen α B :=
  match p, B with
  | .done x, _ => .done x
  | .ask S next, 0 => False.elim (by omega)
  | .ask S next, B+1 => .ask S (fun v => (next v).weaken B (by omega))

theorem eval_weaken {n b : ℕ} {seen : Finset (Fin n)} {α : Type}
    (oracle : {S : Finset (Fin n) // S ⊆ seen} → ℝ)
    (p : QueryProgram seen α b) (B : ℕ) (h : b ≤ B) :
    (p.weaken B h).eval oracle = p.eval oracle := by
  induction p generalizing B with
  | done => rfl
  | @ask b S next ih =>
    cases B with
    | zero => omega
    | succ B => exact ih (oracle S) B (by omega)

end QueryProgram

/-- Choose the branch once, using a private sum seed. Every transition keeps
that choice, so the accepted set is exactly that of the selected branch. -/
def mixQueryPolicy {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) : QueryPolicy (Ω₁ ⊕ Ω₂) n where
  State := Q₁.State ⊕ Q₂.State
  initialBound := max Q₁.initialBound Q₂.initialBound
  stepBound := max Q₁.stepBound Q₂.stepBound
  initial seed := match seed with
    | .inl s => ((Q₁.initial s).mapResult Sum.inl).weaken _ (le_max_left _ _)
    | .inr s => ((Q₂.initial s).mapResult Sum.inr).weaken _ (le_max_right _ _)
  step state seen accepted current := match state with
    | .inl s => ((Q₁.step s seen accepted current).mapResult
        (fun out => (Sum.inl out.1, out.2))).weaken _ (le_max_left _ _)
    | .inr s => ((Q₂.step s seen accepted current).mapResult
        (fun out => (Sum.inr out.1, out.2))).weaken _ (le_max_right _ _)

def liftLeft {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n)
    (s : ExecutionState Q₁.toPolicy) : ExecutionState (mixQueryPolicy Q₁ Q₂).toPolicy :=
  ⟨Sum.inl s.memory, s.seen, s.accepted⟩

def liftRight {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n)
    (s : ExecutionState Q₂.toPolicy) : ExecutionState (mixQueryPolicy Q₁ Q₂).toPolicy :=
  ⟨Sum.inr s.memory, s.seen, s.accepted⟩

theorem advance_liftLeft {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ) (f : Objective n)
    (s : ExecutionState Q₁.toPolicy) (e : Fin n) :
    advance (mixQueryPolicy Q₁ Q₂).toPolicy k f (liftLeft Q₁ Q₂ s) e =
      liftLeft Q₁ Q₂ (advance Q₁.toPolicy k f s e) := by
  simp [advance, liftLeft, mixQueryPolicy, QueryPolicy.toPolicy,
    QueryProgram.eval_weaken, QueryProgram.eval_mapResult] <;> rfl

theorem advance_liftRight {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ) (f : Objective n)
    (s : ExecutionState Q₂.toPolicy) (e : Fin n) :
    advance (mixQueryPolicy Q₁ Q₂).toPolicy k f (liftRight Q₁ Q₂ s) e =
      liftRight Q₁ Q₂ (advance Q₂.toPolicy k f s e) := by
  simp [advance, liftRight, mixQueryPolicy, QueryPolicy.toPolicy,
    QueryProgram.eval_weaken, QueryProgram.eval_mapResult] <;> rfl

theorem mix_output_left {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ) (f : Objective n)
    (seed : Ω₁) (π : Equiv.Perm (Fin n)) :
    output (mixQueryPolicy Q₁ Q₂).toPolicy k f (.inl seed) π =
      output Q₁.toPolicy k f seed π := by
  have aux (l : List (Fin n)) (s : ExecutionState Q₁.toPolicy) :
      l.foldl (advance (mixQueryPolicy Q₁ Q₂).toPolicy k f) (liftLeft Q₁ Q₂ s) =
        liftLeft Q₁ Q₂ (l.foldl (advance Q₁.toPolicy k f) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons e l ih => simpa only [List.foldl_cons, advance_liftLeft] using ih (advance Q₁.toPolicy k f s e)
  unfold output runList
  have h := congrArg (fun s : ExecutionState (mixQueryPolicy Q₁ Q₂).toPolicy => s.accepted)
    (aux ((List.finRange n).map π) ⟨Q₁.toPolicy.initial seed (f ∅), ∅, ∅⟩)
  simpa [liftLeft, mixQueryPolicy, QueryPolicy.toPolicy,
    QueryProgram.eval_weaken, QueryProgram.eval_mapResult] using h

theorem mix_output_right {Ω₁ Ω₂ : Type} {n : ℕ}
    (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ) (f : Objective n)
    (seed : Ω₂) (π : Equiv.Perm (Fin n)) :
    output (mixQueryPolicy Q₁ Q₂).toPolicy k f (.inr seed) π =
      output Q₂.toPolicy k f seed π := by
  have aux (l : List (Fin n)) (s : ExecutionState Q₂.toPolicy) :
      l.foldl (advance (mixQueryPolicy Q₁ Q₂).toPolicy k f) (liftRight Q₁ Q₂ s) =
        liftRight Q₁ Q₂ (l.foldl (advance Q₂.toPolicy k f) s) := by
    induction l generalizing s with
    | nil => rfl
    | cons e l ih => simpa only [List.foldl_cons, advance_liftRight] using ih (advance Q₂.toPolicy k f s e)
  unfold output runList
  have h := congrArg (fun s : ExecutionState (mixQueryPolicy Q₁ Q₂).toPolicy => s.accepted)
    (aux ((List.finRange n).map π) ⟨Q₂.toPolicy.initial seed (f ∅), ∅, ∅⟩)
  simpa [liftRight, mixQueryPolicy, QueryPolicy.toPolicy,
    QueryProgram.eval_weaken, QueryProgram.eval_mapResult] using h

noncomputable def mixLaw {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (p : ℝ) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) : Measure (Ω₁ ⊕ Ω₂) :=
  ENNReal.ofReal (1-p) • μ₁.map Sum.inl + ENNReal.ofReal p • μ₂.map Sum.inr

private theorem inl_embedding {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] :
    MeasurableEmbedding (@Sum.inl Ω₁ Ω₂) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩

private theorem inr_embedding {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] :
    MeasurableEmbedding (@Sum.inr Ω₁ Ω₂) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

theorem mixLaw_probability {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure (mixLaw p μ₁ μ₂) := by
  constructor
  simp only [mixLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hp]
  norm_num

theorem mix_admissible {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {n : ℕ} (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ)
    (p : ℝ) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (ha₁ : Admissible μ₁ Q₁.toPolicy k) (ha₂ : Admissible μ₂ Q₂.toPolicy k) :
    Admissible (mixLaw p μ₁ μ₂) (mixQueryPolicy Q₁ Q₂).toPolicy k := by
  intro f π
  have hl : Integrable (fun s => f (output (mixQueryPolicy Q₁ Q₂).toPolicy k f s π))
      (μ₁.map Sum.inl) := inl_embedding.integrable_map_iff.mpr (by
        simpa only [Function.comp_def, mix_output_left] using ha₁ f π)
  have hr : Integrable (fun s => f (output (mixQueryPolicy Q₁ Q₂).toPolicy k f s π))
      (μ₂.map Sum.inr) := inr_embedding.integrable_map_iff.mpr (by
        simpa only [Function.comp_def, mix_output_right] using ha₂ f π)
  exact (hl.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hr.smul_measure ENNReal.ofReal_ne_top)

theorem mix_expectedValue {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {n : ℕ} (Q₁ : QueryPolicy Ω₁ n) (Q₂ : QueryPolicy Ω₂ n) (k : ℕ)
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (ha₁ : Admissible μ₁ Q₁.toPolicy k) (ha₂ : Admissible μ₂ Q₂.toPolicy k)
    (f : Objective n) :
    expectedValue (mixLaw p μ₁ μ₂) (mixQueryPolicy Q₁ Q₂).toPolicy k f =
      (1-p) * expectedValue μ₁ Q₁.toPolicy k f + p * expectedValue μ₂ Q₂.toPolicy k f := by
  have hi (π : Equiv.Perm (Fin n)) :
      (∫ s, f (output (mixQueryPolicy Q₁ Q₂).toPolicy k f s π) ∂mixLaw p μ₁ μ₂) =
        (1-p) * (∫ s, f (output Q₁.toPolicy k f s π) ∂μ₁) +
        p * (∫ s, f (output Q₂.toPolicy k f s π) ∂μ₂) := by
    have hl : Integrable (fun s => f (output (mixQueryPolicy Q₁ Q₂).toPolicy k f s π))
        (μ₁.map Sum.inl) := inl_embedding.integrable_map_iff.mpr (by
          simpa only [Function.comp_def, mix_output_left] using ha₁ f π)
    have hr : Integrable (fun s => f (output (mixQueryPolicy Q₁ Q₂).toPolicy k f s π))
        (μ₂.map Sum.inr) := inr_embedding.integrable_map_iff.mpr (by
          simpa only [Function.comp_def, mix_output_right] using ha₂ f π)
    rw [mixLaw, integral_add_measure (hl.smul_measure ENNReal.ofReal_ne_top)
      (hr.smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, ENNReal.toReal_ofReal hp,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
      inl_embedding.integral_map, inr_embedding.integral_map,
      mix_output_left, mix_output_right, smul_eq_mul]
  unfold expectedValue
  simp only [hi, sum_add_distrib, ← mul_sum]
  ring

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Corollary -/
section
namespace SubmodularSecretary.BeyondMain
open Finset MeasureTheory Filter
open scoped Topology

/-- A constant objective has the same expected value under every probability
law and every policy. -/
theorem expectedValue_const {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (k : ℕ) (v : ℝ) : expectedValue law P k (fun _ => v) = v := by
  have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [expectedValue, hN]

theorem optimum_const (n k : ℕ) (v : ℝ) :
    optimum k (fun _ : Finset (Fin n) => v) = v := by
  simp [optimum]

/-- The supremum defining the optimal ratio is bounded by one, even at k=0. -/
theorem achievableRatio_le_one {k : ℕ} {r : ℝ} (hr : AchievableRatio k r) : r ≤ 1 := by
  obtain ⟨Ω, ms, law, P, hprob, ha, h⟩ := hr
  letI := ms k
  letI := hprob k
  have hh := h k le_rfl (fun _ => 1) (by intro S; norm_num)
    (by intro A B; norm_num [Submodular])
  simpa [optimum_const, expectedValue_const] using hh

theorem achievableRatio_bddAbove (k : ℕ) : BddAbove {r : ℝ | AchievableRatio k r} :=
  ⟨1, fun _ hr => achievableRatio_le_one hr⟩

def rejectAll (n : ℕ) : Policy Unit n where
  State := Unit
  initial _ _ := ()
  step _ _ := ((), false)

theorem rejectAll_output (n k : ℕ) (f : Objective n) (seed : Unit)
    (π : Equiv.Perm (Fin n)) : output (rejectAll n) k f seed π = ∅ := by
  have aux (l : List (Fin n)) (s : ExecutionState (rejectAll n)) :
      (l.foldl (advance (rejectAll n) k f) s).accepted = s.accepted := by
    induction l generalizing s with
    | nil => rfl
    | cons e l ih =>
      change (l.foldl (advance (rejectAll n) k f) (advance (rejectAll n) k f s e)).accepted = s.accepted
      rw [ih]
      simp [advance, rejectAll]
  exact aux _ _

theorem rejectAll_admissible (n k : ℕ) :
    Admissible (Measure.dirac ()) (rejectAll n) k := by
  intro f π
  simp only [rejectAll_output]
  exact integrable_const _

theorem zero_achievable (k : ℕ) : AchievableRatio k 0 := by
  refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => Measure.dirac (),
    rejectAll, fun _ => inferInstance, fun n => rejectAll_admissible n k, ?_⟩
  intro n hkn f hn hf
  simpa only [zero_mul] using expectedValue_nonnegative (Measure.dirac ()) (rejectAll n) f hn

theorem optimalRatio_nonnegative (k : ℕ) : 0 ≤ optimalRatio k :=
  le_csSup (achievableRatio_bddAbove k) (zero_achievable k)

theorem optimalRatio_le_one (k : ℕ) : optimalRatio k ≤ 1 :=
  csSup_le ⟨0, zero_achievable k⟩ (fun _ hr => achievableRatio_le_one hr)

/-- Conditional implication between the two requested targets. This does NOT
assert `thm:beyond`: its complete query-certified guarantee remains a premise. -/
theorem generalLowerBound_of_beyond (hb : BeyondGuarantee) : GeneralLowerBound := by
  obtain ⟨Ω, ms, law, Q, err, hprob, ha, hq, he, ht, hv⟩ := hb
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max k₀ 1, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have hke : err k < ε := hk₀ k ((le_max_left _ _).trans hk)
  have hr : AchievableRatio k (Real.exp (-1) + 0.0000035 - err k) := by
    refine ⟨fun n => Ω n k, fun n => ms n k, fun n => law n k,
      fun n => (Q n k).toPolicy, fun n => hprob n k, fun n => ha n k, ?_⟩
    intro n hkn f hn hf
    exact hv k n hk1 hkn f hn hf
  exact (by linarith : Real.exp (-1) + 0.0000035 - ε ≤
    Real.exp (-1) + 0.0000035 - err k).trans
      (le_csSup (achievableRatio_bddAbove k) hr)

/-- The eventual-epsilon statement is exactly the literal liminf assertion. -/
theorem generalLowerBound_iff_liminf : GeneralLowerBound ↔
    Real.exp (-1) + (0.0000035 : ℝ) ≤ liminf optimalRatio atTop := by
  have hc : atTop.IsCoboundedUnder (· ≥ ·) optimalRatio :=
    isCoboundedUnder_ge_of_le atTop optimalRatio_le_one
  have hb : atTop.IsBoundedUnder (· ≥ ·) optimalRatio :=
    isBoundedUnder_of ⟨0, optimalRatio_nonnegative⟩
  rw [le_liminf_iff' hc hb]
  constructor
  · intro h y hy
    obtain ⟨k₀, hk₀⟩ := h (Real.exp (-1) + 0.0000035 - y) (sub_pos.mpr hy)
    exact eventually_atTop.mpr ⟨k₀, fun k hk => by simpa using hk₀ k hk⟩
  · intro h ε hε
    exact eventually_atTop.mp (h (Real.exp (-1) + 0.0000035 - ε) (by linarith))

/-- Literal lower half of `cor:general-between`, still explicitly conditional
on the unproved complete algorithm theorem `BeyondGuarantee`. -/
theorem liminf_optimalRatio_of_beyond (hb : BeyondGuarantee) :
    Real.exp (-1) + (0.0000035 : ℝ) ≤ liminf optimalRatio atTop :=
  generalLowerBound_iff_liminf.mp (generalLowerBound_of_beyond hb)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.Assembly -/
section
namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- Full model-level assembly of `thm:beyond`, conditional on the two explicitly
named, currently unproved branch guarantees. The theorem constructs the private
mixture, proves its admissibility and polynomial query bound, and carries one
uniform vanishing error through all n and all objectives, including OPT=0.
This is NOT an unconditional proof of `thm:beyond`. -/
theorem beyond_of_branchGuarantees (hbranches : BranchGuarantees) : BeyondGuarantee := by
  obtain ⟨Q₁, Q₂, h₁, h₂⟩ := hbranches
  obtain ⟨e₁, he₁, ht₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, ht₂, hv₂⟩ := h₂
  let ms := fun n k => @Sum.instMeasurableSpace (Q₁.Seed n k) (Q₂.Seed n k) (Q₁.ms n k) (Q₂.ms n k)
  let law := fun n k => @mixLaw (Q₁.Seed n k) (Q₂.Seed n k) (Q₁.ms n k) (Q₂.ms n k)
    Constants.xi (Q₁.law n k) (Q₂.law n k)
  let Q := fun n k => mixQueryPolicy (Q₁.policy n k) (Q₂.policy n k)
  let err := fun k => (1-Constants.xi) * e₁ k + Constants.xi * e₂ k
  have hp : 0 ≤ Constants.xi := by norm_num [Constants.xi]
  have hp1 : Constants.xi ≤ 1 := by norm_num [Constants.xi]
  refine ⟨fun n k => Q₁.Seed n k ⊕ Q₂.Seed n k, ms, law, Q, err,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n k
    letI := Q₁.ms n k
    letI := Q₂.ms n k
    letI := Q₁.probability n k
    letI := Q₂.probability n k
    exact mixLaw_probability _ hp hp1 _ _
  · intro n k
    letI := Q₁.ms n k
    letI := Q₂.ms n k
    exact mix_admissible _ _ _ _ _ _ (Q₁.admissible n k) (Q₂.admissible n k)
  · intro n k
    have hi := max_le (Q₁.initial_le n k) (Q₂.initial_le n k)
    have hs := max_le (Q₁.step_le n k) (Q₂.step_le n k)
    exact Nat.add_le_add hi (Nat.mul_le_mul_left n hs)
  · intro k
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (he₁ k)) (mul_nonneg hp (he₂ k))
  · simpa only [mul_zero, add_zero] using
      (ht₁.const_mul (1-Constants.xi)).add (ht₂.const_mul Constants.xi)
  · intro k n hk hkn f hn hf
    letI := Q₁.ms n k
    letI := Q₂.ms n k
    have heq := mix_expectedValue (Q₁.policy n k) (Q₂.policy n k) k Constants.xi hp hp1
      (Q₁.law n k) (Q₂.law n k) (Q₁.admissible n k) (Q₂.admissible n k) f
    change (Real.exp (-1) + 0.0000035 - err k) * optimum k f ≤
      expectedValue _ (mixQueryPolicy (Q₁.policy n k) (Q₂.policy n k)).toPolicy k f
    rw [heq]
    by_cases hW : 0 < optimum k f
    · have ha := hv₁ k n hk hkn f hn hf hW
      have hb := hv₂ k n hk hkn f hn hf hW
      have hd := (excess_bounds f hn hW).1
      apply Constants.mixture_value_bound (optimum k f) (excess k f) (e₁ k) (e₂ k)
        _ _ hW.le hd ha
      convert hb using 1 <;> ring
    · have hW0 : optimum k f = 0 := le_antisymm (le_of_not_gt hW) (optimum_nonnegative k f hn)
      rw [hW0, mul_zero]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hp1) (expectedValue_nonnegative _ _ f hn))
        (mul_nonneg hp (expectedValue_nonnegative _ _ f hn))

/-- Lower-half corollary conditional on exactly the same branch guarantees. -/
theorem generalLowerBound_of_branches (h : BranchGuarantees) : GeneralLowerBound :=
  generalLowerBound_of_beyond (beyond_of_branchGuarantees h)

end SubmodularSecretary.BeyondMain
end

/-! ## BeyondMain.HeadlineTheorems -/
section
namespace SubmodularSecretary.BeyondMain

/-- Both actual polynomial-query branches, with their uniform vanishing errors. -/
theorem branchGuarantees : BranchGuarantees :=
  ⟨switchedQueryFamily Constants.zeta,prunedQueryFamily,
    certified_switched_branch,certified_pruned_branch⟩

/-- `thm:beyond`: an objective-independent online algorithm, hard cap k,
queries only on arrived subsets and at most 1+n(nk+k+10) queries, with a
uniform (1/e+3.5e-6-o(1)) guarantee for nonnegative submodular objectives. -/
theorem beyondGuarantee : BeyondGuarantee :=
  beyond_of_branchGuarantees branchGuarantees

/-- Lower half of `cor:general-between`, in the equivalent eventual-epsilon
form of the liminf bound for the optimal nonnegative-submodular ratio. -/
theorem generalLowerBound : GeneralLowerBound :=
  generalLowerBound_of_beyond beyondGuarantee

/-- The literal liminf form of the lower half of `cor:general-between`. -/
theorem generalLiminfLowerBound :
    Real.exp (-1) + (0.0000035 : ℝ) ≤ Filter.liminf optimalRatio Filter.atTop :=
  liminf_optimalRatio_of_beyond beyondGuarantee

end SubmodularSecretary.BeyondMain
end

namespace SubmodularSecretary.BeyondMain
open MeasureTheory Filter
open scoped Topology

/-- The strict numeric intercept leaves room to absorb the vanishing errors.
Thus the introduction's eventual exact constant follows, not merely a liminf. -/
theorem certifiedMixture :
    ∃ Q : QueryFamily, ∃ K : ℕ, 1 ≤ K ∧
    ∀ k n, K ≤ k → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
      (Real.exp (-1) + (0.0000035 : ℝ)) * optimum k f ≤
        @expectedValue (Q.Seed n k) (Q.ms n k) n (Q.law n k) (Q.policy n k).toPolicy k f := by
  obtain ⟨Q₁, Q₂, h₁, h₂⟩ := BeyondMain.branchGuarantees
  obtain ⟨e₁, he₁, ht₁, hv₁⟩ := h₁
  obtain ⟨e₂, he₂, ht₂, hv₂⟩ := h₂
  have hp : 0 ≤ Constants.xi := by norm_num [Constants.xi]
  have hp1 : Constants.xi ≤ 1 := by norm_num [Constants.xi]
  let Q : QueryFamily := {
    Seed := fun n k => Q₁.Seed n k ⊕ Q₂.Seed n k
    ms := fun n k => @Sum.instMeasurableSpace (Q₁.Seed n k) (Q₂.Seed n k) (Q₁.ms n k) (Q₂.ms n k)
    law := fun n k => @mixLaw (Q₁.Seed n k) (Q₂.Seed n k) (Q₁.ms n k) (Q₂.ms n k)
      Constants.xi (Q₁.law n k) (Q₂.law n k)
    policy := fun n k => mixQueryPolicy (Q₁.policy n k) (Q₂.policy n k)
    probability := fun n k => by
      letI := Q₁.ms n k
      letI := Q₂.ms n k
      letI := Q₁.probability n k
      letI := Q₂.probability n k
      exact mixLaw_probability _ hp hp1 _ _
    admissible := fun n k => by
      letI := Q₁.ms n k
      letI := Q₂.ms n k
      exact mix_admissible _ _ _ _ _ _ (Q₁.admissible n k) (Q₂.admissible n k)
    initial_le := fun n k => max_le (Q₁.initial_le n k) (Q₂.initial_le n k)
    step_le := fun n k => max_le (Q₁.step_le n k) (Q₂.step_le n k) }
  let err := fun k => (1-Constants.xi)*e₁ k + Constants.xi*e₂ k
  have ht : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ht₁.const_mul (1-Constants.xi)).add (ht₂.const_mul Constants.xi)
  let a := (1-Constants.xi)*Constants.h + Constants.xi*Constants.g*(1-2*Constants.eta)
  let r := Real.exp (-1) + (0.0000035 : ℝ)
  have har : 0 < a-r := sub_pos.mpr Constants.mixture_intercept_gt
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds har))
  refine ⟨Q, max K 1, le_max_right _ _, ?_⟩
  intro k n hk hn f hf hs
  have hk1 : 1 ≤ k := (le_max_right _ _).trans hk
  have he : err k < a-r := hK k ((le_max_left _ _).trans hk)
  letI := Q₁.ms n k
  letI := Q₂.ms n k
  change r * optimum k f ≤ expectedValue _
    (mixQueryPolicy (Q₁.policy n k) (Q₂.policy n k)).toPolicy k f
  rw [mix_expectedValue _ _ k Constants.xi hp hp1 _ _ (Q₁.admissible n k) (Q₂.admissible n k)]
  by_cases hW : 0 < optimum k f
  · have ha := hv₁ k n hk1 hn f hf hs hW
    have hb := hv₂ k n hk1 hn f hf hs hW
    have hd := (excess_bounds f hf hW).1
    have hslope := mul_nonneg Constants.mixture_slope_pos.le hd
    have hva := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp1)
    have hvb := mul_le_mul_of_nonneg_left hb hp
    have hcoef : r ≤ (1-Constants.xi)*(Constants.h+Constants.u*excess k f-e₁ k) +
        Constants.xi*(Constants.g*(1-2*Constants.eta)+(-Constants.C)*excess k f-e₂ k) := by
      dsimp [err, a, r] at he ⊢
      nlinarith
    have hv := mul_le_mul_of_nonneg_right hcoef hW.le
    nlinarith
  · have hz : optimum k f = 0 := le_antisymm (le_of_not_gt hW) (optimum_nonnegative k f hf)
    rw [hz, mul_zero]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hp1) (expectedValue_nonnegative _ _ f hf))
      (mul_nonneg hp (expectedValue_nonnegative _ _ f hf))

end SubmodularSecretary.BeyondMain
