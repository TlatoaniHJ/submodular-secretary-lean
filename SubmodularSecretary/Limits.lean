import Model
import SubmodularSecretary.Beyond
import SubmodularSecretary.FanConstruction
import SubmodularSecretary.Model
import SubmodularSecretary.Pricing
import SubmodularSecretary.Pruned
import SubmodularSecretary.Shared

/-! ## Paper.ClockBridge -/
section
/-! A sorted-private-clock simulation of any clock-only timed policy.
The independent private clock vector never depends on the arriving permutation.
Only its next order statistic is supplied to the simulated step. -/
namespace SubmodularSecretary.Paper
open MeasureTheory Finset

noncomputable def clockPolicy {n : ℕ} (P : TimedPolicy Unit n) :
    Policy (Fin n → ℝ) n where
  State := List ℝ × P.State
  initial := fun t f0 => (((List.finRange n).map t).mergeSort (· ≤ ·), P.initial () f0)
  step := fun s o =>
    let out := P.step s.2 (s.1.headD 0) o
    ((s.1.tail, out.1), out.2)

theorem clock_fold {n : ℕ} (P : TimedPolicy Unit n) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n))
    (s : ExecutionState (clockPolicy P)) (t : TimedState P)
    (hs : s.seen = t.seen) (ha : s.accepted = t.accepted)
    (hc : s.memory.1 = l.map times) (hm : s.memory.2 = t.memory) :
    (l.foldl (advance (clockPolicy P) k f) s).accepted =
      (l.foldl (timedAdvance P k f times) t).accepted := by
  induction l generalizing s t with
  | nil => exact ha
  | cons i l ih =>
    by_cases hcap : s.accepted.card < k
    · have htcap : t.accepted.card < k := ha ▸ hcap
      simp only [List.foldl_cons]
      apply ih
      · simp only [advance, timedAdvance, if_pos htcap, hs]
      · simp only [advance, timedAdvance, if_pos htcap, clockPolicy,
          hc, List.map_cons, List.headD_cons, hs, ha, hm]
        simp only [← ha, hcap, and_true]
        cases s; cases t; dsimp only at hs; cases hs; rfl
      · simp only [advance, clockPolicy, hc, List.map_cons, List.tail_cons]
      · simp only [advance, timedAdvance, if_pos htcap, clockPolicy,
          hc, List.map_cons, List.headD_cons, hs, ha, hm]
        cases s; cases t; dsimp only at hs; cases hs; rfl
    · rw [policy_fold_full _ _ _ _ _ (by omega),
        timed_fold_full _ _ _ _ _ _ (by rw [← ha]; omega)]
      exact ha

theorem clock_output_assigned {n : ℕ} (P : TimedPolicy Unit n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (ht : Function.Injective times)
    (π : Equiv.Perm (Fin n)) :
    output (clockPolicy P) k f times π =
      timedOutput P k f () (assignedTimes times π) := by
  unfold timedOutput timedRun
  rw [assignedTimes_arrivals _ ht]
  exact clock_fold P k f _ _ _ _ rfl rfl (assignedTimes_clock_match _ _) rfl

theorem finite_payoff_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {n : ℕ} (out : α → Finset (Fin n)) (hm : Measurable out)
    (f : Objective n) : Integrable (fun x => f (out x)) μ := by
  have hg : Integrable f (μ.map out) := by
    have h : IntegrableOn f Set.univ (μ.map out) := IntegrableOn.of_finite (Set.toFinite _)
    simpa using h
  exact (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mp hg

/-- Measurability of the finite output suffices; no state-space topology or
measurability of the policy's internal functions is assumed. -/
theorem clockPolicy_admissible {n : ℕ} (P : TimedPolicy Unit n) (k : ℕ)
    (hm : ∀ f : Objective n, Measurable (timedOutput P k f ())) :
    Admissible (uniformClocks n) (clockPolicy P) k := by
  intro f π
  have hi := finite_payoff_integrable (uniformClocks n) _
    ((hm f).comp (measurable_assignedTimes π)) f
  apply hi.congr
  filter_upwards [uniform_timestamps_distinct n] with t ht
  rw [clock_output_assigned P k f t ht π]
  rfl

/-- Exact expectation transport for all objectives, including nonmeasurable
oracle descriptions (the finite output, rather than the oracle, is measurable). -/
theorem clockPolicy_expectedValue {n : ℕ} (P : TimedPolicy Unit n) (k : ℕ)
    (hm : ∀ f : Objective n, Measurable (timedOutput P k f ())) (f : Objective n) :
    expectedValue (uniformClocks n) (clockPolicy P) k f =
      ∫ times, f (timedOutput P k f () times) ∂uniformClocks n := by
  classical
  have had := clockPolicy_admissible P k hm f
  have hi := finite_payoff_integrable (uniformClocks n) _ (hm f) f
  have hs : (∫ t, ∑ π : Equiv.Perm (Fin n),
      f (output (clockPolicy P) k f t π) ∂uniformClocks n) =
      ∫ t, ∑ ρ : Equiv.Perm (Fin n), f (timedOutput P k f () (t ∘ ρ))
        ∂uniformClocks n := by
    apply integral_congr_ae
    filter_upwards [uniform_timestamps_distinct n] with t ht
    simp_rw [clock_output_assigned P k f t ht]
    exact assignedTimes_sum t (fun times => f (timedOutput P k f () times))
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ t, f (timedOutput P k f () (t ∘ ρ)) ∂uniformClocks n) =
        ∫ t, f (timedOutput P k f () t) ∂uniformClocks n :=
    preserving_integral (uniform_reindex_preserving ρ) _ hi.aestronglyMeasurable
  have hri (ρ : Equiv.Perm (Fin n)) :
      Integrable (fun t => f (timedOutput P k f () (t ∘ ρ))) (uniformClocks n) :=
    (uniform_reindex_preserving ρ).integrable_comp_of_integrable hi
  rw [integral_finset_sum _ (fun π _ => had π),
    integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [hre] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary.Paper
end

/-! ## Paper.UntimedBridge -/
section
namespace SubmodularSecretary.Paper
open MeasureTheory Finset

/-- Embed a Policy by ignoring the current timestamp. -/
def untimedPolicy {Ω : Type} {n : ℕ} (P : Policy Ω n) : TimedPolicy Ω n where
  State := P.State
  initial := P.initial
  step := fun s _ o => P.step s o

theorem untimed_fold {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ) (f : Objective n)
    (times : Fin n → ℝ) (l : List (Fin n)) (s : ExecutionState P)
    (t : TimedState (untimedPolicy P)) (hs : s.seen = t.seen)
    (ha : s.accepted = t.accepted) (hm : s.memory = t.memory) :
    (l.foldl (advance P k f) s).accepted =
      (l.foldl (timedAdvance (untimedPolicy P) k f times) t).accepted := by
  induction l generalizing s t with
  | nil => exact ha
  | cons i l ih =>
    by_cases hc : s.accepted.card < k
    · have ht : t.accepted.card < k := ha ▸ hc
      simp only [List.foldl_cons]
      apply ih
      · simp only [advance, timedAdvance, if_pos ht, hs]
      · simp only [advance, timedAdvance, if_pos ht, untimedPolicy, hs, ha, hm]
        simp only [← ha, hc, and_true]
        cases s; cases t; dsimp only at hs; cases hs; rfl
      · simp only [advance, timedAdvance, if_pos ht, untimedPolicy, hs, ha, hm]
        cases s; cases t; dsimp only at hs; cases hs; rfl
    · rw [policy_fold_full _ _ _ _ _ (by omega),
        timed_fold_full _ _ _ _ _ _ (by rw [← ha]; omega)]
      exact ha

theorem untimed_output {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (times : Fin n → ℝ) :
    timedOutput (untimedPolicy P) k f seed times = output P k f seed (arrivalEquiv times) := by
  unfold output timedOutput timedRun
  rw [← arrivalEquiv_ofFn, List.ofFn_eq_map]
  exact (untimed_fold P k f times _ _ _ rfl rfl rfl).symm

theorem measurableSet_arrivalEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    MeasurableSet {t : Fin n → ℝ | arrivalEquiv t = π} := by
  have heq : {t : Fin n → ℝ | arrivalEquiv t = π} =
      {t | ∀ i, arrivalEquiv t i = π i} := by
    ext t
    exact ⟨fun h i => congrArg (fun e : Equiv.Perm (Fin n) => e i) h,
      fun h => Equiv.ext h⟩
  rw [heq]
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_arrivalEquiv_apply i) measurable_const)

theorem rank_sum {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) (t : Fin n → ℝ) :
    (∑ π : Equiv.Perm (Fin n), {u | arrivalEquiv u = π}.indicator
      (fun _ => g π) t) = g (arrivalEquiv t) := by
  classical
  simp [Set.indicator, Finset.sum_ite_eq']

/-- Arbitrary original-model admissibility is sufficient: no extra
measurability assumption on the private random tape or policy is imposed. -/
theorem untimed_admissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (k : ℕ) (hP : Admissible law P k) :
    Transfer.TimedAdmissible law (untimedPolicy P) k := by
  classical
  intro f
  have hi (π : Equiv.Perm (Fin n)) : Integrable
      (fun z : Ω × (Fin n → ℝ) => {t | arrivalEquiv t = π}.indicator
        (fun _ => f (output P k f z.1 π)) z.2) (law.prod (uniformClocks n)) := by
    have h := ((hP f π).comp_fst (uniformClocks n)).indicator
      ((measurableSet_arrivalEquiv π).preimage measurable_snd)
    exact h
  have h := integrable_finset_sum (univ : Finset (Equiv.Perm (Fin n))) (fun π _ => hi π)
  convert h using 1
  funext z
  rw [untimed_output, rank_sum]

/-- Each permutation has the same average under the i.i.d. clock law. -/
theorem integral_rank {n : ℕ} (g : Equiv.Perm (Fin n) → ℝ) :
    (∫ t, g (arrivalEquiv t) ∂uniformClocks n) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, g π := by
  classical
  have hi : Integrable (fun t : Fin n → ℝ => g (arrivalEquiv t)) (uniformClocks n) := by
    have hs := integrable_finset_sum (univ : Finset (Equiv.Perm (Fin n)))
      (fun π _ => (integrable_const (μ := uniformClocks n) (g π)).indicator (measurableSet_arrivalEquiv π))
    simpa only [rank_sum] using hs
  have har (t : Fin n → ℝ) (ht : Function.Injective t) (π : Equiv.Perm (Fin n)) :
      arrivalEquiv (assignedTimes t π) = π := by
    apply Equiv.ext
    have heq := assignedTimes_arrivals t ht π
    rw [← arrivalEquiv_ofFn, ← List.ofFn_eq_map] at heq
    exact congrFun (List.ofFn_inj.mp heq)
  have hs : (∫ t, ∑ ρ : Equiv.Perm (Fin n), g (arrivalEquiv (t ∘ ρ)) ∂uniformClocks n) =
      ∑ π : Equiv.Perm (Fin n), g π := by
    calc
      _ = ∫ t, ∑ π : Equiv.Perm (Fin n), g (arrivalEquiv (assignedTimes t π))
          ∂uniformClocks n := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => (assignedTimes_sum t (fun u => g (arrivalEquiv u))).symm)
      _ = ∫ _t : Fin n → ℝ, ∑ π : Equiv.Perm (Fin n), g π ∂uniformClocks n := by
        apply integral_congr_ae
        filter_upwards [uniform_timestamps_distinct n] with t ht
        simp_rw [har t ht]
      _ = _ := by simp
  have hri (ρ : Equiv.Perm (Fin n)) : Integrable
      (fun t => g (arrivalEquiv (t ∘ ρ))) (uniformClocks n) :=
    (uniform_reindex_preserving ρ).integrable_comp_of_integrable hi
  rw [integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ t, g (arrivalEquiv (t ∘ ρ)) ∂uniformClocks n) =
        ∫ t, g (arrivalEquiv t) ∂uniformClocks n :=
    uniform_integral_reindex ρ (fun t => g (arrivalEquiv t))
  simp_rw [hre] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← hs]
  field_simp

/-- Every round-1 policy embeds in Transfer with exactly the same expectation. -/
theorem untimed_expectedValue {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (k : ℕ)
    (hP : Admissible law P k) (f : Objective n) :
    Transfer.timedExpectedValue law (untimedPolicy P) k f = expectedValue law P k f := by
  unfold Transfer.timedExpectedValue
  rw [integral_prod _ (untimed_admissible law P k hP f)]
  have hr (seed : Ω) : (∫ t, f (timedOutput (untimedPolicy P) k f seed t) ∂uniformClocks n) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, f (output P k f seed π) := by
    simp_rw [untimed_output]
    exact integral_rank (fun π => f (output P k f seed π))
  simp_rw [hr]
  rw [integral_const_mul, integral_finset_sum _ (fun π _ => hP f π)]
  rfl

end SubmodularSecretary.Paper
end

/-! ## FanGlue.Permutation -/
section
namespace SubmodularSecretary.FanGlue

/-- Exact W6 simulation, uniform in the objective and preserving admissibility. -/
theorem permutationSimulation : PermutationSimulation := by
  intro Ω ms law hlaw n k P hP
  letI := ms
  letI := hlaw
  exact ⟨Paper.untimedPolicy P, Paper.untimed_admissible law P k hP,
    Paper.untimed_expectedValue law P k hP⟩

end SubmodularSecretary.FanGlue
end

/-! ## MonotoneSettled.Statements -/
section
/-! Statement layer for W9. All algorithms below are actual `Policy` objects:
only the revealed-subset oracle is available, and execution enforces the cap.
The private probability space, law and policy may depend on the known size n,
but are chosen before the objective. No comparison-only restriction is imposed. -/
namespace SubmodularSecretary.MonotoneSettled
open MeasureTheory

/-- Target 1, the classical upper bound used in `cor:monotone-settled`:
“the case k=1 is the classical secretary problem.” For every algorithm family
and every ε>0 a normalized monotone submodular positive-optimum instance has
ratio at most 1/e+ε. The policy precedes the hard instance; this corrects the
literal, false reversed quantifiers in TARGETS.md. -/
def ClassicalSecretaryUpper : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : (n : ℕ) → Strategy 1 n,
    ∃ (n : ℕ) (f : Objective n), 1 ≤ n ∧ Normalized f ∧ Nonnegative f ∧
      Submodular f ∧ MonotoneObjective f ∧ 0 < optimum 1 f ∧
      (A n).value f ≤ (Real.exp (-1) + ε) * optimum 1 f

/-- The explicit strict thresholds in the table of `mon:thm`, including its
three large-budget thresholds. For k=0,1 this auxiliary function is zero. -/
noncomputable def tableBound (k : ℕ) : ℝ :=
  if 10^12 ≤ k then 63207/100000 else
  if 10^9 ≤ k then 6310/10000 else
  if 10^6 ≤ k then 6092/10000 else
  if 1000 ≤ k then 5872/10000 else
  if 500 ≤ k then 5702/10000 else
  if 200 ≤ k then 5373/10000 else
  if 98 ≤ k then 5000/10000 else
  if 80 ≤ k then 4869/10000 else
  if 60 ≤ k then 4661/10000 else
  if 50 ≤ k then 4515/10000 else
  if 40 ≤ k then 4321/10000 else
  if 30 ≤ k then 4043/10000 else
  if 26 ≤ k then 3890/10000 else
  if 24 ≤ k then 3803/10000 else
  if 22 ≤ k then 3706/10000 else
  match k with
  | 2 => 4264/10000 | 3 => 4001/10000 | 4 => 3874/10000 | 5 => 3816/10000
  | 6 => 3782/10000 | 7 => 3764/10000 | 8 => 3750/10000 | 9 => 3741/10000
  | 10 => 3734/10000 | 11 => 3728/10000 | 12 => 3723/10000 | 13 => 3719/10000
  | 14 => 3716/10000 | 15 => 3712/10000 | 16 => 3709/10000 | 17 => 3706/10000
  | 18 => 3703/10000 | 19 => 3701/10000 | 20 => 3698/10000 | 21 => 3696/10000
  | _ => 0

/-- Merge interface for ExactPrefix, `mon:lem:master` and `mon:prop:lp`:
coefficient 1/e at k=1 and uniform coefficients strictly above each table entry
for 2≤k≤21. This assumes the final guarantee, not its LP or execution proof. -/
def ExactPrefixGuarantee : Prop :=
  Achievable 1 (Real.exp (-1)) ∧
  ∀ k, 2 ≤ k → k ≤ 21 → ∃ r : ℝ, tableBound k < r ∧ Achievable k r

/-- Merge interface for InsuredPrice, `mon:cor:rows`: a uniform coefficient
strictly above the applicable `mon:thm` table entry for 22≤k<10^6. -/
def InsuredPriceGuarantee : Prop :=
  ∀ k, 22 ≤ k → k < 10^6 → ∃ r : ℝ, tableBound k < r ∧ Achievable k r

/-- Merge interface for MonotoneEveryK, `cor:table`: a uniform coefficient
strictly above the applicable `mon:thm` large-budget entry for k≥10^6.
The paper describes these three entries as “larger values”; this interface
uses the strict reading of the theorem's “ρ_k is strictly greater” clause. -/
def LargeBudgetGuarantee : Prop :=
  ∀ k, 10^6 ≤ k → ∃ r : ℝ, tableBound k < r ∧ Achievable k r

/-- `mon:thm`: “For every k≥1 there is an algorithm ... E[f(A)]≥ρ_k OPT”,
with ρ_1=1/e and strict coefficients above every displayed threshold.
The oracle and cap guarantees are inherited from the audited Policy runner.
No query-count claim is included in this theorem (the source theorem has none). -/
def MonotoneEveryBudget : Prop :=
  Achievable 1 (Real.exp (-1)) ∧
  ∀ k, 2 ≤ k → ∃ r : ℝ, tableBound k < r ∧ Achievable k r

/-- Second half of `cor:monotone-settled`:
“inf_{k≥1} ρ^mon_k = ρ^mon_1 = 1/e”. The infimum is over positive budgets. -/
def MonotoneSettled : Prop :=
  sInf (rhoMon '' {k : ℕ | 1 ≤ k}) = Real.exp (-1) ∧
    rhoMon 1 = Real.exp (-1)


/-- The classical success formula for rejecting m items and then selecting the
next record. This definition alone does not assert the formula for a Policy. -/
noncomputable def cutoffSuccess (n m : ℕ) : ℝ :=
  if m = 0 then 1 / (n : ℝ)
  else (m : ℝ) / n * ∑ j ∈ Finset.Ico m n, (1 : ℝ) / j

/-- The finite envelope of all classical cutoff success formulae. -/
noncomputable def secretaryEnvelope (n : ℕ) : ℝ :=
  (Finset.range (n+1)).sup' (by exact ⟨0, by simp⟩) (cutoffSuccess n)

/-- The finite value-to-rank reduction for target 1.
For arbitrary revealed-value policies and arbitrarily large n, some genuine
normalized monotone submodular instance is bounded by the classical finite
cutoff envelope plus any positive tolerance. Proving this requires both the
rank-based optimal-stopping bound and a reduction that hides absolute values;
it is proved as `rankEnvelopeReduction` in SecretaryUpper.lean. -/
def RankEnvelopeReduction : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∀ A : (n : ℕ) → Strategy 1 n,
    ∃ (n : ℕ) (f : Objective n), 1 ≤ n ∧ N ≤ n ∧ Normalized f ∧ Nonnegative f ∧
      Submodular f ∧ MonotoneObjective f ∧ 0 < optimum 1 f ∧
      (A n).value f ≤ (secretaryEnvelope n + δ) * optimum 1 f

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.Assembly -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- Exact, kernel-checked comparison used by the every-budget conclusion. -/
theorem exp_neg_one_lt_3696 : Real.exp (-1) < (3696 : ℝ)/10000 := by
  rw [Real.exp_neg]
  have h := Real.exp_one_gt_d9
  rw [inv_eq_one_div]
  apply (div_lt_iff₀ (Real.exp_pos 1)).mpr
  nlinarith

theorem tableBound_ge_3696 {k : ℕ} (hk : 2 ≤ k) :
    (3696 : ℝ)/10000 ≤ tableBound k := by
  by_cases hsmall : k ≤ 21
  · interval_cases k <;> norm_num [tableBound]
  have hk22 : 22 ≤ k := by omega
  unfold tableBound
  by_cases h0 : 10^12 ≤ k
  · rw [ite_eq_left h0]
    norm_num
  rw [ite_eq_right h0]
  by_cases h1 : 10^9 ≤ k
  · rw [ite_eq_left h1]
    norm_num
  rw [ite_eq_right h1]
  by_cases h2 : 10^6 ≤ k
  · rw [ite_eq_left h2]
    norm_num
  rw [ite_eq_right h2]
  by_cases h3 : 1000 ≤ k
  · rw [ite_eq_left h3]
    norm_num
  rw [ite_eq_right h3]
  by_cases h4 : 500 ≤ k
  · rw [ite_eq_left h4]
    norm_num
  rw [ite_eq_right h4]
  by_cases h5 : 200 ≤ k
  · rw [ite_eq_left h5]
    norm_num
  rw [ite_eq_right h5]
  by_cases h6 : 98 ≤ k
  · rw [ite_eq_left h6]
    norm_num
  rw [ite_eq_right h6]
  by_cases h7 : 80 ≤ k
  · rw [ite_eq_left h7]
    norm_num
  rw [ite_eq_right h7]
  by_cases h8 : 60 ≤ k
  · rw [ite_eq_left h8]
    norm_num
  rw [ite_eq_right h8]
  by_cases h9 : 50 ≤ k
  · rw [ite_eq_left h9]
    norm_num
  rw [ite_eq_right h9]
  by_cases h10 : 40 ≤ k
  · rw [ite_eq_left h10]
    norm_num
  rw [ite_eq_right h10]
  by_cases h11 : 30 ≤ k
  · rw [ite_eq_left h11]
    norm_num
  rw [ite_eq_right h11]
  by_cases h12 : 26 ≤ k
  · rw [ite_eq_left h12]
    norm_num
  rw [ite_eq_right h12]
  by_cases h13 : 24 ≤ k
  · rw [ite_eq_left h13]
    norm_num
  rw [ite_eq_right h13]
  by_cases h14 : 22 ≤ k
  · rw [ite_eq_left h14]
    norm_num
  rw [ite_eq_right h14]
  omega

theorem tableBound_ge_half {k : ℕ} (hk : 98 ≤ k) :
    (1 : ℝ)/2 ≤ tableBound k := by
  unfold tableBound
  norm_num only [Nat.reducePow]
  (repeat' split) <;> norm_num at *

/-- `mon:thm`, with exactly the three external lower-bound obligations. -/
theorem monotoneEveryBudget (hprefix : ExactPrefixGuarantee)
    (hprice : InsuredPriceGuarantee) (hlarge : LargeBudgetGuarantee) :
    MonotoneEveryBudget := by
  refine ⟨hprefix.1, ?_⟩
  intro k hk
  by_cases h21 : k ≤ 21
  · exact hprefix.2 k hk h21
  by_cases hlargek : 10^6 ≤ k
  · exact hlarge k hlargek
  · exact hprice k (by omega) (by omega)

/-- Achieved coefficients can be reduced because OPT is nonnegative. -/
theorem achievable_mono {k : ℕ} {r s : ℝ} (hr : Achievable k r) (hs : s ≤ r) :
    Achievable k s := by
  obtain ⟨A, hA⟩ := hr
  refine ⟨A, ?_⟩
  intro n hn f hf hsub hm
  exact (mul_le_mul_of_nonneg_right hs (optimum_nonnegative k f hf)).trans
    (hA n hn f hf hsub hm)

/-- The 1/e lower bound is uniform over every positive budget. -/
theorem achievable_exp_neg_one (h : MonotoneEveryBudget) {k : ℕ} (hk : 1 ≤ k) :
    Achievable k (Real.exp (-1)) := by
  by_cases h1 : k = 1
  · simpa [h1] using h.1
  obtain ⟨r, hr, hA⟩ := h.2 k (by omega)
  apply achievable_mono hA
  exact (exp_neg_one_lt_3696.trans_le (tableBound_ge_3696 (by omega))).le.trans hr.le

/-- The strict 0.3696 consequence in `mon:thm`. -/
theorem achievable_gt_3696 (h : MonotoneEveryBudget) {k : ℕ} (hk : 2 ≤ k) :
    ∃ r : ℝ, (3696 : ℝ)/10000 < r ∧ Achievable k r := by
  obtain ⟨r, hr, hA⟩ := h.2 k hk
  exact ⟨r, (tableBound_ge_3696 hk).trans_lt hr, hA⟩

/-- The strict 1/2 consequence in `mon:thm`. -/
theorem achievable_gt_half (h : MonotoneEveryBudget) {k : ℕ} (hk : 98 ≤ k) :
    ∃ r : ℝ, (1 : ℝ)/2 < r ∧ Achievable k r := by
  obtain ⟨r, hr, hA⟩ := h.2 k (by omega)
  exact ⟨r, (tableBound_ge_half hk).trans_lt hr, hA⟩

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.OptimalRatio -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- A constant objective has the same expected value under every probability law. -/
theorem strategy_value_const {k n : ℕ} (A : Strategy k n) (c : ℝ) :
    A.value (fun _ => c) = c := by
  letI := A.measurableSpace
  let := A.probability
  simp [Strategy.value, expectedValue, integral_const]

theorem optimum_const (k n : ℕ) (c : ℝ) :
    optimum k (fun _ : Finset (Fin n) => c) = c := by
  simp [optimum]

/-- No uniform competitive coefficient exceeds one. The constant objective is
allowed because the paper's guarantees include nonnormalized objectives. -/
theorem achievable_le_one {k : ℕ} {r : ℝ} (h : Achievable k r) : r ≤ 1 := by
  obtain ⟨A, hA⟩ := h
  have htest := hA k le_rfl (fun _ => 1) (by intro S; norm_num)
    (by intro S T; norm_num) (by intro S T hST; rfl)
  simpa only [optimum_const, strategy_value_const, mul_one] using htest

theorem achievable_bddAbove (k : ℕ) : BddAbove {r : ℝ | Achievable k r} :=
  ⟨1, fun _ h => achievable_le_one h⟩

theorem le_rhoMon {k : ℕ} {r : ℝ} (h : Achievable k r) : r ≤ rhoMon k :=
  le_csSup (achievable_bddAbove k) h

/-- Target 1 implies the optimal ratio upper bound, without assuming that the
supremum is attained. The hypothesis is proved in SecretaryUpper.lean. -/
theorem achievable_one_le_exp (hupper : ClassicalSecretaryUpper)
    {r : ℝ} (h : Achievable 1 r) : r ≤ Real.exp (-1) := by
  by_contra hnot
  have hr : Real.exp (-1) < r := lt_of_not_ge hnot
  obtain ⟨A, hA⟩ := h
  obtain ⟨n, f, hn, _, hf, hsub, hm, hopt, hub⟩ :=
    hupper ((r - Real.exp (-1))/2) (by linarith) A
  have hlb := hA n hn f hf hsub hm
  nlinarith

theorem rhoMon_one_eq (hupper : ClassicalSecretaryUpper)
    (hlower : Achievable 1 (Real.exp (-1))) : rhoMon 1 = Real.exp (-1) := by
  apply le_antisymm
  · exact csSup_le ⟨Real.exp (-1), hlower⟩ (fun r hr => achievable_one_le_exp hupper hr)
  · exact le_rhoMon hlower

/-- The second half of `cor:monotone-settled`, conditional on the three external
lower bounds and an explicit classical upper-bound argument. The final
`monotoneSettled_of_lowerBounds` theorem supplies the proved W9 upper bound.
This theorem must not be reported as a proof of the classical upper bound. -/
theorem monotoneSettled (hprefix : ExactPrefixGuarantee)
    (hprice : InsuredPriceGuarantee) (hlarge : LargeBudgetGuarantee)
    (hupper : ClassicalSecretaryUpper) : MonotoneSettled := by
  have hmon := monotoneEveryBudget hprefix hprice hlarge
  have hlower (k : ℕ) (hk : 1 ≤ k) : Real.exp (-1) ≤ rhoMon k :=
    le_rhoMon (achievable_exp_neg_one hmon hk)
  have h1 := rhoMon_one_eq hupper hprefix.1
  have hmem : rhoMon 1 ∈ rhoMon '' {k : ℕ | 1 ≤ k} := ⟨1, by simp, rfl⟩
  have hbdd : BddBelow (rhoMon '' {k : ℕ | 1 ≤ k}) := by
    refine ⟨Real.exp (-1), ?_⟩
    rintro r ⟨k, hk, rfl⟩
    exact hlower k hk
  refine ⟨le_antisymm ?_ ?_, h1⟩
  · exact (csInf_le hbdd hmem).trans h1.le
  · apply le_csInf ⟨rhoMon 1, hmem⟩
    rintro r ⟨k, hk, rfl⟩
    exact hlower k hk

end SubmodularSecretary.MonotoneSettled
end

/-! ## Paper.Reseed -/
section
namespace SubmodularSecretary.Paper
open MeasureTheory

def reseed {Ω Ξ : Type} {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω) : Policy Ξ n where
  State := P.State
  initial := fun seed b => P.initial (s seed) b
  step := P.step

def reseedState {Ω Ξ : Type} {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω)
    (st : ExecutionState (reseed P s)) : ExecutionState P := ⟨st.memory, st.seen, st.accepted⟩

theorem reseed_fold {Ω Ξ : Type} {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω)
    (k : ℕ) (f : Objective n) (l : List (Fin n)) (st : ExecutionState (reseed P s)) :
    reseedState P s (l.foldl (advance (reseed P s) k f) st) =
      l.foldl (advance P k f) (reseedState P s st) := by
  induction l generalizing st with
  | nil => rfl
  | cons e l ih => rw [List.foldl_cons, List.foldl_cons, ih]; rfl

@[simp] theorem reseed_output {Ω Ξ : Type} {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω)
    (k : ℕ) (f : Objective n) (seed : Ξ) (π : Equiv.Perm (Fin n)) :
    output (reseed P s) k f seed π = output P k f (s seed) π :=
  congrArg ExecutionState.accepted (reseed_fold P s k f _ ⟨_, ∅, ∅⟩)

theorem reseed_admissible {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω) (k : ℕ) (μ : Measure Ω) (ν : Measure Ξ)
    (hs : MeasurePreserving s ν μ) (hP : Admissible μ P k) : Admissible ν (reseed P s) k := by
  intro f π
  simpa only [reseed_output, Function.comp_def] using hs.integrable_comp_of_integrable (hP f π)

theorem reseed_expectedValue {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n : ℕ} (P : Policy Ω n) (s : Ξ → Ω) (k : ℕ) (μ : Measure Ω) (ν : Measure Ξ)
    (hs : MeasurePreserving s ν μ) (hP : Admissible μ P k) (f : Objective n) :
    expectedValue ν (reseed P s) k f = expectedValue μ P k f := by
  unfold expectedValue
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp only [reseed_output]
  have hi := (hP f π).aestronglyMeasurable
  rw [← hs.map_eq] at hi
  exact (integral_map hs.measurable.aemeasurable hi).symm.trans (by rw [hs.map_eq])

end SubmodularSecretary.Paper
end

/-! ## Paper.MonotoneLimit -/
section
namespace SubmodularSecretary.Paper
open MeasureTheory Filter MonotoneSettled
open scoped Topology

/-- Common independent tape for a family whose private spaces depend on n.
This discharges the quantifier mismatch in the round-1 hardness theorem. -/
theorem strategy_hardness {k : ℕ} {c : ℝ}
    (hu : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : (n : ℕ) → Policy Ω n, (∀ n, Admissible law (P n) k) →
        ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧
          0 < optimum k f ∧ competitiveRatio law (P n) k f ≤ c)
    (A : (n : ℕ) → Strategy k n) :
    ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ Coverage f ∧ 0 < optimum k f ∧
      (A n).value f ≤ c * optimum k f := by
  letI (n : ℕ) : MeasurableSpace (A n).Seed := (A n).measurableSpace
  letI (n : ℕ) : IsProbabilityMeasure (A n).law := (A n).probability
  let law := Measure.infinitePi (fun n => (A n).law)
  have hp (n : ℕ) : MeasurePreserving (fun z : (n : ℕ) → (A n).Seed => z n) law (A n).law :=
    measurePreserving_eval_infinitePi (fun n => (A n).law) n
  let P := fun n => reseed (A n).policy (fun z : (n : ℕ) → (A n).Seed => z n)
  have ha (n : ℕ) : Admissible law (P n) k :=
    reseed_admissible _ _ k _ _ (hp n) (A n).admissible
  obtain ⟨n, f, hn, _, hf, hpos, hv⟩ := hu _ inferInstance law inferInstance P ha
  refine ⟨n, f, hn, hf, hpos, ?_⟩
  unfold competitiveRatio at hv
  rw [reseed_expectedValue _ _ k _ _ (hp n) (A n).admissible f] at hv
  exact (div_le_iff₀ hpos).mp hv

noncomputable def pricingStrategy (k n : ℕ) : Strategy k n where
  Seed := PricingSeed n
  measurableSpace := inferInstance
  law := pricingLaw n
  probability := pricingLaw_probability n
  policy := attenuatedPricing n k
  admissible := attenuatedPricing_admissible n k

/-- First half of `cor:monotone-settled`, for exactly W9's optimal ratio. -/
theorem monotoneLimit : Tendsto rhoMon atTop (𝓝 (1-Real.exp (-1))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨K, _, hK⟩ := monotoneTightness (ε/2) (by linarith)
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hl, hu⟩ := hK k hk
  have hlo : Achievable k (1-Real.exp (-1)-ε/2) := by
    refine ⟨fun n => pricingStrategy k n, ?_⟩
    intro n hn f hf hs hm
    by_cases hpos : 0 < optimum k f
    · exact (le_div_iff₀ hpos).mp (hl n hn f hf hs hm hpos)
    · have hz : optimum k f = 0 := le_antisymm (le_of_not_gt hpos) (optimum_nonnegative k f hf)
      rw [hz, mul_zero]
      change 0 ≤ expectedValue (pricingLaw n) (attenuatedPricing n k) k f
      exact expectedValue_nonnegative _ _ f hf
  have hlow := le_rhoMon hlo
  have hupp : rhoMon k ≤ 1-Real.exp (-1)+ε/2 := by
    unfold rhoMon
    apply csSup_le ⟨1-Real.exp (-1)-ε/2, hlo⟩
    rintro r ⟨A, hA⟩
    obtain ⟨n, f, hn, hc, hpos, hv⟩ := strategy_hardness hu A
    obtain ⟨_, hf, hm, hs⟩ := Hardness.coverage_properties hc
    exact (mul_le_mul_iff_left₀ hpos).mp ((hA n hn f hf hs hm).trans hv)
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end SubmodularSecretary.Paper
end
