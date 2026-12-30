import Secretary.OperatorMean

/-! Uniqueness on the observable histories. Iterate on tests directly without requiring a measurable supremum over tests. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open Forward Filter
abbrev Law (n : ℕ) := ℝ → StateTest n → ℝ

structure Solves (μ : Law n) : Prop where
  initial : ∀ {B X}, Observes B X →
    μ cutoff X = ∫ c, X (stored cutoff c) [] ∂birthLaw n
  bound : ∀ {t B X}, t ∈ Set.Ico cutoff 1 → Observes B X → ‖μ t X‖ ≤ B
  weak : ∀ {t B X}, t ∈ Set.Ico cutoff 1 → Observes B X →
    IntervalIntegrable (fun s => μ s (generator M f s X)) volume cutoff t ∧
    μ t X - μ cutoff X = ∫ s in cutoff..t, μ s (generator M f s X)

theorem master_solves (hn : 0 < n) : Solves M f (expectation M f) := by
  refine ⟨fun h => start M f hn h, ?_, ?_⟩
  · intro t B X _ h
    exact mean_norm fun c => mean_bound M f c ((stay_obs t h).test c) t
  · intro t B X ht h
    obtain ⟨hi,he⟩ := master_forward M f hn h ht
    have hh : onlineRate M f X =ᵐ[volume.restrict (Set.uIoc cutoff t)]
        fun s => expectation M f s (generator M f s X) := by
      rw [Set.uIoc_of_le ht.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact onlineRate_eq M f ⟨hs.1.le,hs.2.trans_lt ht.2⟩ h
    exact ⟨hi.congr_ae hh,he.trans (intervalIntegral.integral_congr_ae_restrict hh)⟩

variable {μ ν : Law n} {T t B : ℝ} {X : StateTest n}

theorem iterated_bound (hm : Solves M f μ) (hn : Solves M f ν)
    (hT : T < 1) (j : ℕ) (ht : t ∈ Set.Icc cutoff T) (h : Observes B X) :
    ‖μ t X - ν t X‖ ≤ majorant (rateBound n T) cutoff B j t := by
  induction j generalizing t B X with
  | zero =>
    have hs : t ∈ Set.Ico cutoff 1 := ⟨ht.1,ht.2.trans_lt hT⟩
    apply (norm_sub_le _ _).trans
    simpa [majorant,two_mul] using add_le_add (hm.bound hs h) (hn.bound hs h)
  | succ j ih =>
    have hs : t ∈ Set.Ico cutoff 1 := ⟨ht.1,ht.2.trans_lt hT⟩
    obtain ⟨im,em⟩ := hm.weak hs h
    obtain ⟨inu,en⟩ := hn.weak hs h
    rw [hm.initial h,← hn.initial h] at em
    rw [← sub_sub_sub_cancel_right _ _ (ν cutoff X),em,en,
      ← intervalIntegral.integral_sub im inu,← step_integral]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_) ?_
    · intro s hst
      have ha : s ∈ Set.Icc cutoff T := ⟨hst.1.le,hst.2.trans ht.2⟩
      exact ih ha (generator_obs M f s h ha hT)
    · exact (show Continuous (majorant (rateBound n T) cutoff (rateBound n T*B) j) by
        unfold majorant; fun_prop).intervalIntegrable _ _

theorem unique_law (hm : Solves M f μ) (hn : Solves M f ν)
    (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) : μ t X = ν t X := by
  have hlim : Tendsto (fun j => majorant (rateBound n t) cutoff B j t) atTop (nhds 0) := by
    have h' := (FloorSemiring.tendsto_pow_div_factorial_atTop
      (rateBound n t * (t-cutoff))).const_mul (2*B)
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun j => ?_)
    rw [mul_pow]
    unfold majorant
    ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall fun j =>
    iterated_bound M f hm hn ht.2 j ⟨ht.1,le_rfl⟩ h)))

theorem solved_value (hn : 0 < n) (h : Solves M f μ)
    (ht : t ∈ Set.Ico cutoff 1) (g : Objective n) :
    μ t (payoff g) = observed M f g t := by
  obtain ⟨C,hC⟩ := Probe.bounded_probe (fun A _ _ => g A : Probe n)
  exact (unique_law M f h (master_solves M f hn) ht
    (payoff_obs g (B := C) (fun A => hC A ∅ ∅))).trans (value M f t g)

/-- The remaining implementation obligation concerns only the online
operator, initialization and the prefix observations of the counted rule. -/
def Implements : Prop :=
  ∃ μ : Law n, Solves M f μ ∧
    ∀ t ∈ Set.Ico cutoff 1, μ t (payoff f) = prefixMean M f t

theorem guarantee_of_implementation
    (h : ∀ m : ℕ, 0 < m → ∀ (N : Constraint m) (g : Objective m), Implements N g) :
    MonotoneMatroidGuarantee := by
  apply guarantee_of_prefix
  intro m hn N g _ _ _ s hs
  obtain ⟨ρ,hρ,hg⟩ := h m hn N g
  exact ((solved_value N g hn hρ hs g).symm.trans (hg s hs)).le

end
end Secretary.Master.History
