import SubmodularSecretary.Insured
import SubmodularSecretary.Limits

/-! ## PaperFinal.ClockSimulation -/
section
/-! A sorted-private-clock simulation of any clock-only timed policy.
The independent private clock vector never depends on the arriving permutation.
Only its next order statistic is supplied to the simulated step. -/
namespace SubmodularSecretary.PaperFinal
open MeasureTheory Finset

noncomputable def clockPolicy {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) :
    Policy ((Fin n → ℝ) × Ω) n where
  State := List ℝ × P.State
  initial := fun t f0 => (((List.finRange n).map t.1).mergeSort (· ≤ ·), P.initial t.2 f0)
  step := fun s o =>
    let out := P.step s.2 (s.1.headD 0) o
    ((s.1.tail, out.1), out.2)

theorem clock_fold {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ) (f : Objective n)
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

theorem clock_output_assigned {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (ht : Function.Injective times)
    (π : Equiv.Perm (Fin n)) :
    output (clockPolicy P) k f (times, seed) π =
      timedOutput P k f seed (assignedTimes times π) := by
  unfold timedOutput timedRun
  rw [assignedTimes_arrivals _ ht]
  exact clock_fold P k f _ _ _ _ rfl rfl (assignedTimes_clock_match _ _) rfl


open scoped BigOperators

theorem assigned_integrable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law]
    (G : ((Fin n → ℝ) × Ω) → ℝ)
    (hG : Integrable G ((uniformClocks n).prod law)) (π : Equiv.Perm (Fin n)) :
    Integrable (fun z => G (assignedTimes z.1 π, z.2)) ((uniformClocks n).prod law) := by
  classical
  have hi (ρ : Equiv.Perm (Fin n)) : Integrable
      (fun z : (Fin n → ℝ) × Ω =>
        {z : (Fin n → ℝ) × Ω | arrivalEquiv z.1 = ρ}.indicator
          (fun z => G (z.1 ∘ ρ ∘ π.symm, z.2)) z) ((uniformClocks n).prod law) := by
    have hp := (uniform_reindex_preserving (π.symm.trans ρ)).prod
      (MeasurePreserving.id law)
    exact (hp.integrable_comp_of_integrable hG).indicator
      ((Paper.measurableSet_arrivalEquiv ρ).preimage measurable_fst)
  have h := integrable_finset_sum (univ : Finset (Equiv.Perm (Fin n))) (fun ρ _ => hi ρ)
  convert h using 1
  funext z
  simp [Set.indicator, assignedTimes]

theorem clockPolicy_admissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : TimedPolicy Ω n) (k : ℕ)
    (hP : ∀ f : Objective n, Integrable (fun z : (Fin n → ℝ) × Ω =>
      f (timedOutput P k f z.2 z.1)) ((uniformClocks n).prod law)) :
    Admissible ((uniformClocks n).prod law) (clockPolicy P) k := by
  intro f π
  apply (assigned_integrable law _ (hP f) π).congr
  filter_upwards [((measurePreserving_fst (μ := uniformClocks n) (ν := law)).quasiMeasurePreserving.ae (uniform_timestamps_distinct n))] with z hz
  rw [clock_output_assigned P k f z.2 z.1 hz π]

 theorem clockPolicy_expectedValue {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : TimedPolicy Ω n) (k : ℕ)
    (hP : ∀ f : Objective n, Integrable (fun z : (Fin n → ℝ) × Ω =>
      f (timedOutput P k f z.2 z.1)) ((uniformClocks n).prod law)) (f : Objective n) :
    expectedValue ((uniformClocks n).prod law) (clockPolicy P) k f =
      ∫ z, f (timedOutput P k f z.2 z.1) ∂((uniformClocks n).prod law) := by
  classical
  have had := clockPolicy_admissible law P k hP f
  have hs : (∫ z, ∑ π : Equiv.Perm (Fin n),
      f (output (clockPolicy P) k f z π) ∂((uniformClocks n).prod law)) =
      ∫ z, ∑ ρ : Equiv.Perm (Fin n), f (timedOutput P k f z.2 (z.1 ∘ ρ))
        ∂((uniformClocks n).prod law) := by
    apply integral_congr_ae
    filter_upwards [((measurePreserving_fst (μ := uniformClocks n) (ν := law)).quasiMeasurePreserving.ae (uniform_timestamps_distinct n))] with z hz
    simp_rw [clock_output_assigned P k f z.2 z.1 hz]
    exact assignedTimes_sum z.1 (fun times => f (timedOutput P k f z.2 times))
  have hp (ρ : Equiv.Perm (Fin n)) :=
    (uniform_reindex_preserving ρ).prod (MeasurePreserving.id law)
  have hre (ρ : Equiv.Perm (Fin n)) :
      (∫ z, f (timedOutput P k f z.2 (z.1 ∘ ρ)) ∂((uniformClocks n).prod law)) =
        ∫ z, f (timedOutput P k f z.2 z.1) ∂((uniformClocks n).prod law) :=
    preserving_integral (hp ρ) _ (hP f).aestronglyMeasurable
  have hri (ρ : Equiv.Perm (Fin n)) : Integrable
      (fun z : (Fin n → ℝ) × Ω => f (timedOutput P k f z.2 (z.1 ∘ ρ)))
      ((uniformClocks n).prod law) := (hp ρ).integrable_comp_of_integrable (hP f)
  rw [integral_finset_sum _ (fun π _ => had π),
    integral_finset_sum _ (fun ρ _ => hri ρ)] at hs
  simp_rw [hre] at hs
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold expectedValue
  rw [hs]
  simp [hcard]

end SubmodularSecretary.PaperFinal
end

/-! ## PaperFinal.Monotone -/
section
namespace SubmodularSecretary.PaperFinal
open MeasureTheory
open InsuredPrice

noncomputable def insuredStrategy (k n : ℕ) (r : Row) (hr : r ∈ rows) :
    MonotoneSettled.Strategy k n where
  Seed := (Fin n → ℝ) × Bool
  measurableSpace := inferInstance
  law := (uniformClocks n).prod (coinLaw (r.parameters k (rowInsurance r)))
  probability := by
    letI := coinLaw_probability (r.parameters k (rowInsurance r))
      (by change (r.p : ℝ) < 1; exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1)
      (by change (0 : ℝ) ≤ (rowInsurance r : ℝ); exact_mod_cast rowInsurance_nonneg r hr)
    infer_instance
  policy := clockPolicy (coinPolicy n (r.parameters k (rowInsurance r))).toTimed
  admissible := by
    letI := coinLaw_probability (r.parameters k (rowInsurance r))
      (by change (r.p : ℝ) < 1; exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1)
      (by change (0 : ℝ) ≤ (rowInsurance r : ℝ); exact_mod_cast rowInsurance_nonneg r hr)
    exact clockPolicy_admissible _ _ k (coin_admissible n _
      (by change (r.p : ℝ) < 1; exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1)
      (by change (0 : ℝ) ≤ (rowInsurance r : ℝ); exact_mod_cast rowInsurance_nonneg r hr))

theorem insuredStrategy_value (k n : ℕ) (r : Row) (hr : r ∈ rows) (f : Objective n) :
    (insuredStrategy k n r hr).value f = coinExpectation n (r.parameters k (rowInsurance r)) f := by
  letI := coinLaw_probability (r.parameters k (rowInsurance r))
    (by change (r.p : ℝ) < 1; exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1)
    (by change (0 : ℝ) ≤ (rowInsurance r : ℝ); exact_mod_cast rowInsurance_nonneg r hr)
  exact clockPolicy_expectedValue (coinLaw (r.parameters k (rowInsurance r)))
    (coinPolicy n (r.parameters k (rowInsurance r))).toTimed k
    (coin_admissible n (r.parameters k (rowInsurance r))
      (by change (r.p : ℝ) < 1; exact_mod_cast (rows_parameters r hr).2.2.2.2.2.1)
      (by change (0 : ℝ) ≤ (rowInsurance r : ℝ); exact_mod_cast rowInsurance_nonneg r hr)) f

/-- The uniform strict margin retained by the certificates underlying
`largestRowGuarantee`; its final non-strict wrapper alone would not suffice. -/
theorem insuredRow_strict (r : Row) (hr : r ∈ rows) (k : ℕ) (hk : r.K ≤ k) :
    ∃ c : ℝ, (r.g : ℝ) < c ∧ MonotoneSettled.Achievable k c := by
  let h := row_analytic_bounds r hr
  let c := min 1 (coefficient (r.parameters r.K (rowInsurance r)) (rowRelease r))
  have hc : (r.g : ℝ) < c := lt_min
    (by exact_mod_cast (rows_parameters r hr).2.2.2.2.2.2.2.2) h.score
  refine ⟨c, hc, fun n => insuredStrategy k n r hr, ?_⟩
  intro n hn f hf hs hm
  rw [insuredStrategy_value]
  have ha := row_parameters_valid r hr k hk (rowInsurance r)
  have hE := (coinInsuredGuarantee _ ha (h.cost k hk) n hn).2 f hf hs hm
    (canonicalRelease (r.parameters k (rowInsurance r))) (fun _ _ => le_rfl)
  have hcoef := coefficient_mono_budget r hr (rowInsurance r)
    (rowInsurance_nonneg r hr) k hk (rowRelease r) h.release
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ coefficient (r.parameters k (rowInsurance r))
      (canonicalRelease (r.parameters k (rowInsurance r))) := (min_le_right _ _).trans hcoef
  have hW := le_optimum k f ∅ (by simp)
  have hmul := mul_nonneg (sub_nonneg.mpr hc2) (sub_nonneg.mpr hW)
  have hbase := mul_nonneg (sub_nonneg.mpr hc1) (hf ∅)
  change f ∅ + _ * (optimum k f - f ∅) ≤ _ at hE
  nlinarith

end SubmodularSecretary.PaperFinal
end
