import Model
import SubmodularSecretary.Single
import SubmodularSecretary.Grouped
import SubmodularSecretary.Beyond
import SubmodularSecretary.Pricing
import SubmodularSecretary.Coverage
import Secretary.Kernel
import Secretary.ArrivalLimit
import Secretary.Clocks
import Secretary.Horizon
import Secretary.BeforeDeletion
import Secretary.LateBirth
import Secretary.Allocated
import Secretary.Allocation
import Secretary.JointPosterior
import Secretary.MasterHorizon
import Secretary.MasterLimit
import Secretary.ProgramValue
import Secretary.Refresh
import Secretary.Reseed
import Secretary.Uniform
import Secretary.Weight
import Secretary.GeneralComparison
import Secretary.AffineExp
import Secretary.AffineIntegral
import Secretary.AffineGrid
import Secretary.AffineRegular
import Secretary.AffineSupport
import Secretary.ProcessReduction
import Secretary.ForecastRows
import Secretary.RingSample
import Secretary.RingProfile
import Secretary.RingAdaptive
import Secretary.RingActual
import Secretary.RingDebit
import Secretary.RingPosterior
import Secretary.RingLate
import Secretary.RingRetained
import Secretary.RingIntegrated
import Secretary.RingHeights
import Secretary.RingCheckpoint
import Secretary.RingWeights
import Secretary.RingSpan
import Secretary.RingDrift
import Secretary.RingClosure
import Secretary.RingPack
import Secretary.RingOrigin
import Secretary.RingOrderedLoss
import Secretary.RingOutlook
import Secretary.RingConditional
import Secretary.RingOrderedMean
import Secretary.RingFees
import Secretary.RingEvents
import Secretary.RingMarkedLoss
import Secretary.RingPacking
import Secretary.RingContraction
import Secretary.RingOrderedStep
import Secretary.RingContractMean
import Secretary.RingOrderedEdges
import Secretary.RingRemaining
import Secretary.RingOrderedPath
import Secretary.RingOrderedBase
import Secretary.RingAugStep
import Secretary.RingAugPath
import Secretary.RingOrderedForecast
import Secretary.RingSwitchIntervals
import Secretary.RingThinStart
import Secretary.RingThinChanges
import Secretary.RingSlopeRate
import Secretary.RingGapRate
import Secretary.RingAfterSwitch
import Secretary.RingEarlyJump
import Secretary.RingEarlyMean
import Secretary.RingBeforeResidual
import Secretary.RingWeightedResidual
import Secretary.RingThinnedForecast
import Secretary.RingSampleFee
import Secretary.RingPreloadBalance
import Secretary.RingReplayRatio
import Secretary.RingTrialIntegral
import Secretary.RingProgramClock
import Secretary.RingPrefixInsertion
import Secretary.RingRaceLoop
import Secretary.RingRaceEquation
import Secretary.RingCountedRefresh
import Secretary.RingPrefixAverage
import Secretary.RingDecisionMean
import Secretary.RingFixedTransition
import Secretary.RingEntryOperator
import Secretary.RingScheduled
import Secretary.RingCalendarValue
import Secretary.RingCalendarBound
import Secretary.RingLawUniqueness
import Secretary.RingCalendarPath
import Secretary.RingCalendarEquation
import Secretary.RingPinnedForward
import Secretary.RingLogAgreement
import Secretary.RingPinnedProposal
import Secretary.RingPinnedPath
import Secretary.RingOfferAverage
import Secretary.RingReplayEquation
import Secretary.RingRemoval
import Secretary.PartitionFamily
import Secretary.Separation
import Secretary.BudgetLarge
import Secretary.Mixing
import Secretary.Generic
import Secretary.OpeningIntegral
import Secretary.OpeningBonus
import Secretary.OpeningProfile
import Secretary.StopCountMean
import Secretary.StopGuarantee
import Secretary.StopBackward
import Secretary.StopCompute
import Secretary.StopGrid
import Secretary.StopBound
import Secretary.StopShift
import Secretary.StopEvolution
import Secretary.MarkIntegral
import Secretary.MarkFees
import Secretary.StopValueMeas
import Secretary.StopPathBalance
import Secretary.StopLawBound
import Secretary.StopUnpad
import Secretary.StopWeightMeas
import Secretary.StopSymmetric
import Secretary.StopLabelBill
import Secretary.StopPurchaseMean
import Secretary.StopTransfer
import Secretary.StopMachineRun
import Secretary.BudgetMiddle
import Secretary.TunedMiddle
import Secretary.RefinedWitness
import Secretary.DetailCompare
import Secretary.ShortMiddle
import Secretary.PoolTotal
import Secretary.SampleWeight
import Secretary.SampleProfile
import Secretary.SamplePlay
import Secretary.SampleWitness
import Secretary.MixMiddle

namespace Secretary

open SubmodularSecretary MeasureTheory

/-- thm:matroid. One rule for each ground-set size gives the online,
value and query guarantees simultaneously. -/
theorem matroid : MonotoneMatroidGuarantee := by
  apply Master.guarantee_of_final
  intro n hn M f _ _ _
  exact (Master.History.Online.program_value M f hn).symm.le

/-- Pathwise resources and payoff integrability of the rule in `matroid`. -/
theorem matroidResources (n : ℕ) :
    (Arrival.algorithm n).OnlineFeasible ∧
      (letI := (Arrival.algorithm n).ms
       ∀ M f π, Integrable ((Arrival.algorithm n).payoff M f π) (Arrival.algorithm n).law) ∧
      (Arrival.algorithm n).QueryBounds (1 + n * (n+1) / 2) (6 * n^3) :=
  ⟨(Arrival.resources n).1, fun M f π =>
    Arrival.payoff_integrable M f π, (Arrival.resources n).2⟩

/-- thm:matroid-general-intro (a). The same online program attains
0.28121 on all nonnegative submodular inputs and meets both query bounds. -/
theorem generalMatroid : GeneralMatroidGuarantee :=
  General.Forecast.Rings.guarantee_of_transfer
    (fun _ M _ hn hf => (General.Forecast.Rings.replay_transfer M hn hf).le)

/-- Pathwise output safeguard and both query bounds for the
frozen-calendar program used in `generalMatroid`. -/
theorem generalMatroidResources (n : ℕ) :
    (General.algorithm n).OnlineFeasible ∧
      (letI := (General.algorithm n).ms
       ∀ M f π, Integrable ((General.algorithm n).payoff M f π) (General.algorithm n).law) ∧
      (∀ M f, Nonnegative f → Submodular f →
        ∀ π u, f ∅ ≤ (General.algorithm n).payoff M f π u) ∧
      (General.algorithm n).QueryBounds ((n+1)*(n+2)/2) (7*n^3) :=
  ⟨(General.resources n).1, General.payoff_integrable, General.payoff_lower, (General.resources n).2⟩

/-- thm:matroid-general-intro (b). The hard family is fixed before
the timed policy and its private probability law are chosen. -/
theorem partitionUpper : Partition.UpperBound :=
  Partition.upper_of_construction Partition.construction

/-- thm:matroid-general-intro, both parts. -/
theorem matroidGeneralIntro : GeneralMatroidGuarantee ∧ Partition.UpperBound :=
  ⟨generalMatroid, partitionUpper⟩

/-- thm:hardness-intro. The adversary sees an entire family of arbitrary
prefix policies with possibly different private laws for each n. The
second part uses the absolute constant 36. -/
theorem hardnessIntro :
    (∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ A : ∀ n, MonotoneSettled.Strategy k n,
      ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ Coverage f ∧ MonotoneObjective f ∧
        Nonnegative f ∧ Submodular f ∧ optimum k f = 1 ∧
        (A n).value f / optimum k f ≤ 1 - (1 - 1 / (k : ℝ))^k + ε) ∧
    (∀ k : ℕ, 64 ≤ k →
      ∀ A : ∀ n, MonotoneSettled.Strategy k n,
      ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧ MonotoneObjective f ∧
        Nonnegative f ∧ Submodular f ∧ 0 < optimum k f ∧
        (A n).value f / optimum k f ≤
          1 - Real.exp (-1) + 36 * Real.log (Real.log k) / Real.log k) := by
  constructor
  · intro k hk ε hε A
    obtain ⟨Ω, ms, law, hl, P, ha, hv⟩ := commonTape A
    obtain ⟨n, f, hn, hc, ho, hr⟩ := fixedBudgetHardness k hk ε hε Ω ms law hl P ha
    rw [hv] at hr
    obtain ⟨_, hnn, hm, hs⟩ := Hardness.coverage_properties hc
    exact ⟨n, f, hn, hc, hm, hnn, hs, ho, hr⟩
  · intro k hk A
    obtain ⟨Ω, ms, law, hl, P, ha, hv⟩ := commonTape A
    obtain ⟨r, hp⟩ := exists_largestSparseParameter k hk
    obtain ⟨n, f, hn, hn', hc, ho, hr⟩ := polynomialSizeHardness k r hk hp Ω ms law hl P ha
    rw [hv] at hr
    obtain ⟨_, hnn, hm, hs⟩ := Hardness.coverage_properties hc
    exact ⟨n, f, hn, hn', hc, hm, hnn, hs, ho,
      hr.trans (HardnessRate.finite_error_bound k r hk hp)⟩

/-- thm:half-intro (a), including the case k = n. -/
theorem halfIntroA :
    ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ P : Policy Ω n, Admissible law P k →
      ∃ f : Objective n, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
        MonotonicityRatio μ f ∧ 0 < optimum k f ∧
        competitiveRatio law P k f ≤ (1+μ)/2 + ε := by
  intro n k hn hk _ μ hμ hμ' ε hε Ω ms law hl P ha
  obtain ⟨f, _, hnn, hs, hz, hm, ho, hr⟩ :=
    muDigonBarrier n k hn hk μ hμ hμ' ε hε Ω ms law hl P ha
  exact ⟨f, hz, hnn, hs, hm, ho, hr⟩

/-- thm:main. A is a family of explicit oracle programs driven by the
independent Poisson probe law. Neither the law nor A receives μ. -/
theorem main :
    ∃ A : ∀ n, ℕ → Beyond.QueryPolicy (Beyond.ProbeSeed n) n,
      (∀ n k, IsProbabilityMeasure (Beyond.poissonProbeLaw n) ∧
        Admissible (Beyond.poissonProbeLaw n) (A n k).toPolicy k ∧
        ∀ f seed π, (output (A n k).toPolicy k f seed π).card ≤ k) ∧
      (∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ 1 ≤ K ∧
        ∀ k n, K ≤ k → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
          let v := expectedValue (Beyond.poissonProbeLaw n) (A n k).toPolicy k f
          optimum k f * (Real.exp (-1) - C * (logBudget k)^2 / k) ≤ v ∧
          (MonotoneObjective f →
            optimum k f * (1 - Real.exp (-1) - C * logBudget k / Real.sqrt k) ≤ v) ∧
          ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → MonotonicityRatio μ f →
            optimum k f * (Real.exp (-1) + μ * (1 - 2 * Real.exp (-1)) -
              C * logBudget k / Real.sqrt k) ≤ v) ∧
      (∀ n k f seed π, Beyond.queryCount (A n k) k f seed π ≤ 4*n+1) := by
  refine ⟨Beyond.poissonProbePolicy, ?_, ?_, Beyond.poissonProbe_query_bound⟩
  · exact fun n k => ⟨Beyond.poissonProbeLaw_probability n,
      Beyond.poissonProbe_admissible n k, output_cap _ k⟩
  obtain ⟨C, K, hC, hK, h⟩ := Beyond.mainWithQueries
  refine ⟨C, K, hC, hK, ?_⟩
  intro k n hk hn f hf hs
  obtain ⟨hg, hμ⟩ := (h k n hk hn).2.2.2 f hf hs
  refine ⟨hg, ?_, hμ⟩
  intro hm
  have h1 : MonotonicityRatio 1 f := fun S T hST => by simpa using hm S T hST
  have hmono := hμ 1 (by norm_num) le_rfl h1
  rwa [show Real.exp (-1) + 1 * (1 - 2 * Real.exp (-1)) = 1 - Real.exp (-1) by ring] at hmono

/-- thm:every-k. A single family of counted policies achieves 0.32337
for every 1 ≤ k ≤ n, with the two query regimes in EveryKGuarantee. -/
theorem everyK : EveryKGuarantee := RankStop.all_budgets

/-- Separate endpoint check with the smaller set of finite certificates.
The ratio holds for 1 ≤ k ≤ 5 and for all k ≥ 16. -/
theorem everyKEndpoints :
    ∃ (Ω : ℕ → ℕ → Type) (ms : ∀ n k, MeasurableSpace (Ω n k))
      (law : ∀ n k, @Measure (Ω n k) (ms n k))
      (A : ∀ n k, Beyond.QueryPolicy (Ω n k) n),
      (∀ n k, @IsProbabilityMeasure (Ω n k) (ms n k) (law n k) ∧
        @Admissible (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k ∧
        ∀ f seed π, (output (A n k).toPolicy k f seed π).card ≤ k) ∧
      (∀ k n, ((1 ≤ k ∧ k ≤ 5) ∨ 16 ≤ k) → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
        0.32337 * optimum k f ≤
          @expectedValue (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k f) ∧
      ∀ n k f seed π, Beyond.queryCount (A n k) k f seed π ≤
        if k < 100 then (k+1)*n+1 else 5*n+1 := by
  apply Budget.assemble (fun k => (1 ≤ k ∧ k ≤ 5) ∨ 16 ≤ k)
  intro n k
  by_cases h : 92 ≤ k ∧ k ≤ n
  · exact Budget.witness_large h.1 h.2
  by_cases hm : 25 ≤ k ∧ k ≤ n
  · exact RankStop.ordinary_witness hm.1 (by omega)
  by_cases ht : 18 ≤ k ∧ k ≤ n
  · exact RankStop.tuned_witness ht.1 (by omega)
  by_cases hs : (3 ≤ k ∧ k ≤ 5) ∨ (16 ≤ k ∧ k ≤ 17)
  · exact RankStop.short_witness hs
  by_cases h₂ : k = 2 ∧ k ≤ n
  · rw [h₂.1]
    exact Budget.witness_pair (by omega)
  exact Budget.witness_record (by omega)

/-- thm:beyond-intro. The same mixture is used in the expectation,
the pathwise cardinality bound and the actual value-query count. -/
theorem beyondIntro :
    ∃ A : BeyondMain.QueryFamily,
      (∀ n k, @Admissible (A.Seed n k) (A.ms n k) n (A.law n k) (A.policy n k).toPolicy k ∧
        ∀ f seed π, (output (A.policy n k).toPolicy k f seed π).card ≤ k) ∧
      (∃ K : ℕ, 1 ≤ K ∧ ∀ k n, K ≤ k → k ≤ n →
        ∀ f : Objective n, Nonnegative f → Submodular f →
        (Real.exp (-1) + 0.0000035) * optimum k f ≤
          @expectedValue (A.Seed n k) (A.ms n k) n (A.law n k) (A.policy n k).toPolicy k f) ∧
      (∀ n k, k ≤ n → ∀ f seed π, (A.policy n k).queryCount k f seed π ≤ 1 + n * (n^2+n+10)) := by
  obtain ⟨A, h⟩ := BeyondMain.certifiedMixture
  refine ⟨A, fun n k => ⟨A.admissible n k, (A.policy n k).output_cap k⟩, h, ?_⟩
  intro n k hk f seed π
  apply ((A.policy n k).queryCount_le k f seed π).trans
  refine Nat.add_le_add (A.initial_le n k) (Nat.mul_le_mul_left n ((A.step_le n k).trans ?_))
  rw [sq]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left n hk) hk) _

/-- thm:half-intro. The second part has exactly k items and allows
the policy to observe the independent uniform arrival timestamps. -/
theorem halfIntro :
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : Policy Ω n, Admissible law P k →
        ∃ f : Objective n, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
          MonotonicityRatio μ f ∧ 0 < optimum k f ∧
          competitiveRatio law P k f ≤ (1+μ)/2 + ε) ∧
    (∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : TimedPolicy Ω k, FanBound.TimedAdmissible law P k →
        ∃ f : Objective k, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
          0 < optimum k f ∧ (∀ a, f {a} ≤ (1/10^6)*optimum k f) ∧
          FanBound.timedValue law P k f ≤ (497053/10^6)*optimum k f) := by
  refine ⟨halfIntroA, ?_⟩
  have hc : FanBound.Cblk < 497053/10^6 :=
    lt_trans FanBound.block_constant_bound (by norm_num)
  let ε := min (((497053/10^6 : ℝ)-FanBound.Cblk)/2) (1/10^6 : ℝ)
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hgap : ε ≤ (497053/10^6-FanBound.Cblk)/2 := min_le_left _ _
  have hsmall : ε ≤ 1/10^6 := min_le_right _ _
  have hcoeff : FanBound.Cblk + ε ≤ 497053/10^6 := by linarith
  obtain ⟨n,F,hn,_,hvalid,hbad⟩ := FanBound.block_hardness FanGlue.internalPoolSampling
    FanGlue.stepControl FanGlue.groupedConstruction ε hε
  refine ⟨n,hn,?_⟩
  intro k hnk Ω ms law hl P hP
  let := hl
  obtain ⟨Q,hQ,he⟩ := FanGlue.paddingSimulation n k hnk Ω ms law hl P hP
  obtain ⟨f,hf,hbound⟩ := hbad k hnk (Ω × (Fin k → ℝ)) inferInstance
    (law.prod (uniformClocks k)) inferInstance Q hQ
  obtain ⟨hf0,hfN,hfS,hopt,hs⟩ := hvalid f hf
  have hop : optimum k f = optimum n f := by
    apply le_antisymm _ (FanBound.optimum_le_of_budget_le hnk f)
    unfold optimum
    apply Finset.sup'_le
    intro S _
    exact le_optimum n f S (by simpa using Finset.card_le_univ S)
  have hp := FanBound.padded_objective_properties hnk f hf0 hfN hfS
  refine ⟨FanBound.paddedObjective hnk f,hp.1,hp.2.1,hp.2.2,?_,?_,?_⟩
  · rwa [FanBound.padded_optimum]
  · rw [FanBound.padded_optimum]
    apply FanBound.padded_singleton_bound hnk f hf0 _ (by positivity)
    intro a
    exact (hs a).trans (mul_le_mul_of_nonneg_right hsmall hopt.le)
  · rw [he,FanBound.padded_optimum]
    rw [hop] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoeff hopt.le)

/-- thm:half-intro (b) for the ordinary random permutation model. -/
theorem halfIntroUntimed :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k, K ≤ k →
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
      ∀ P : Policy Ω k, Admissible law P k →
        ∃ f : Objective k, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
          0 < optimum k f ∧ (∀ a, f {a} ≤ (1/10^6)*optimum k f) ∧
          expectedValue law P k f ≤ (497053/10^6)*optimum k f := by
  obtain ⟨K,hK,upper⟩ := halfIntro.2
  refine ⟨K,hK,?_⟩
  intro k hk Ω ms law hprob P hP
  obtain ⟨Q,hQ,he⟩ := FanGlue.permutationSimulation Ω ms law hprob k k P hP
  obtain ⟨f,h₀,hn,hs,ho,hsmall,hu⟩ := upper k hk Ω ms law hprob Q hQ
  rw [he] at hu
  exact ⟨f,h₀,hn,hs,ho,hsmall,hu⟩

open Filter
open scoped Topology

/-- cor:summary (a). The infimum ranges over all positive integer budgets. -/
theorem summaryMonotone :
    Tendsto MonotoneSettled.rhoMon atTop (𝓝 (1-Real.exp (-1))) ∧
    sInf (MonotoneSettled.rhoMon '' {k : ℕ | 1 ≤ k}) = Real.exp (-1) ∧
    MonotoneSettled.rhoMon 1 = Real.exp (-1) :=
  ⟨Paper.monotoneLimit, monotone_inf, MonotoneSettled.rhoMon_one_eq
    MonotoneSettled.classicalSecretaryUpper Paper.singleChoiceAchievable⟩

/-- The partition side of cor:summary (b), including the strict gap. -/
theorem summaryPartition :
    Partition.optimalRatio ≤ Partition.bound ∧ Partition.bound < 0.32337 :=
  ⟨Partition.ratio_le partitionUpper, Partition.bound_range.2⟩

/-- Pass a simultaneous cardinality guarantee to the infimum over budgets. -/
theorem summaryB_of_everyK (hcard : EveryKGuarantee) :
    0.32337 ≤ sInf (BeyondMain.optimalRatio '' {k : ℕ | 1 ≤ k}) ∧
    Partition.optimalRatio ≤ Partition.bound ∧ Partition.bound < 0.32337 :=
  ⟨everyK_infimum hcard, summaryPartition⟩

/-- cor:summary (b). The cardinality algorithm beats the partition upper bound. -/
theorem summaryB :
    0.32337 ≤ sInf (BeyondMain.optimalRatio '' {k : ℕ | 1 ≤ k}) ∧
    Partition.optimalRatio ≤ Partition.bound ∧ Partition.bound < 0.32337 :=
  summaryB_of_everyK everyK

open BeyondMain in
/-- cor:summary (c). Untimed policies are embedded into the more
informative timestamp model at n = k before applying the upper bound. -/
theorem summaryC :
    Real.exp (-1) < Real.exp (-1) + 0.0000035 ∧
    Real.exp (-1) + 0.0000035 ≤ liminf optimalRatio atTop ∧
    liminf optimalRatio atTop ≤ limsup optimalRatio atTop ∧
    limsup optimalRatio atTop ≤ 497053 / 10^6 ∧
    (497053 / 10^6 : ℝ) < 1/2 := by
  refine ⟨by norm_num, generalLiminfLowerBound, liminf_le_limsup
    (isBoundedUnder_of ⟨1, optimalRatio_le_one⟩)
    (isBoundedUnder_of ⟨0, optimalRatio_nonnegative⟩), ?_, by norm_num⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop optimalRatio_nonnegative)
  obtain ⟨K, _, upper⟩ := halfIntroUntimed
  refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
  unfold optimalRatio
  apply csSup_le ⟨0, zero_achievable k⟩
  rintro r ⟨Ω, ms, law, P, prob, adm, value⟩
  obtain ⟨f, _, hf, hs, ho, _, hu⟩ :=
    upper k hk (Ω k) (ms k) (law k) (prob k) (P k) (adm k)
  exact (mul_le_mul_iff_left₀ ho).mp ((value k le_rfl f hf hs).trans hu)

open BeyondMain in
/-- cor:summary. The monotone limit and infimum, the strict separation,
and the general-objective asymptotic bounds. -/
theorem summary :
    (Tendsto MonotoneSettled.rhoMon atTop (𝓝 (1-Real.exp (-1))) ∧
      sInf (MonotoneSettled.rhoMon '' {k : ℕ | 1 ≤ k}) = Real.exp (-1) ∧
      MonotoneSettled.rhoMon 1 = Real.exp (-1)) ∧
    (0.32337 ≤ sInf (optimalRatio '' {k : ℕ | 1 ≤ k}) ∧
      Partition.optimalRatio ≤ Partition.bound ∧ Partition.bound < 0.32337) ∧
    (Real.exp (-1) < Real.exp (-1) + 0.0000035 ∧
      Real.exp (-1) + 0.0000035 ≤ liminf optimalRatio atTop ∧
      liminf optimalRatio atTop ≤ limsup optimalRatio atTop ∧
      limsup optimalRatio atTop ≤ 497053 / 10^6 ∧
      (497053 / 10^6 : ℝ) < 1/2) :=
  ⟨summaryMonotone, summaryB, summaryC⟩

end Secretary
