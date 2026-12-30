import Secretary.BudgetPair
import SubmodularSecretary.BudgetClock
import SubmodularSecretary.BudgetCheck92

/-! The two price rows are chosen by the public budget alone. The singleton branch uses the discrete record
cutoff. Both branches are charged for every actual value query. -/
open SubmodularSecretary Finset MeasureTheory
namespace Secretary.Budget
noncomputable section
open GeneralEveryK
variable {n : ℕ} {Ω α : Type}

open PoissonPrices PaperFinal

theorem record_implementation : SingletonImplementation := by
  intro n hn
  let P := singletonPolicy n (singletonCutoff n)
  obtain ⟨hq,ha,_,hv⟩ := singletonRule n hn
  refine ⟨Unit,inferInstance,singletonLaw,inferInstance,queryUntimed P,
    queryUntimed_admissible _ _ _ ha,queryUntimed_bound _ _ _ hq,?_⟩
  intro f hf _
  rw [queryUntimed_value _ _ _ ha]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (hv f hf)
  apply Finset.sup'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact optimum_nonnegative 1 f hf
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact le_optimum 1 f {i} (by simp)

theorem uniform_row {k K : ℕ} {g C J : ℝ} {q : Parameters}
    (hk : K ≤ k) (hkn : k ≤ n) (hq : q.Valid K) (hv : q.variant = .uniform)
    (hc : cost q K ≤ C) (hj : crossingIntegral q K ≤ J)
    (hcost : CostCondition q K) (hr : g ≤ mixedRatio q K (367/1000) C J) :
    PoissonPrices.Achievable n k (5*n+1) g := by
  obtain ⟨hs,he⟩ := certificate_singleton_coefficient
  obtain ⟨E,m,μ,hμ,P,ha,hb,hf⟩ := poissonPriceGuarantee.2
    PoissonProbes.poissonProbeImplementation record_implementation q K _ _ _
    hq hs he hc hj hcost n k hk hkn
  refine ⟨E,m,μ,hμ,P,ha,?_,?_⟩
  · simpa [queryLimit,hv] using hb
  · intro f hn hsub
    exact (mul_le_mul_of_nonneg_left hr (optimum_nonnegative k f hn)).trans (hf f hn hsub)

theorem uniform_price {k : ℕ} (hk : 100 ≤ k) (hkn : k ≤ n) :
    PoissonPrices.Achievable n k (5*n+1) 0.3246 := by
  apply uniform_row hk hkn certificateRow100_valid rfl certificateRow100_cost
    certificateRow100_crossingIntegral
  · apply costCondition_of_half_power _ _ 2 certificateRow100_valid.2.2.1 <;>
      norm_num [certificateRow100,CertificateRow.parameters]
  · exact le_trans (by norm_num) certificateRow100_ratio

theorem uniform_price92 {k : ℕ} (hk : 92 ≤ k) (hkn : k ≤ n) :
    PoissonPrices.Achievable n k (5*n+1) 0.32337 := by
  apply uniform_row hk hkn certificateRow92_valid rfl certificateRow92_cost
    certificateRow92_crossingIntegral
  · apply costCondition_of_half_power _ _ 2 certificateRow92_valid.2.2.1 <;>
      norm_num [certificateRow92,CertificateRow.parameters]
  · exact le_trans (by norm_num) certificateRow92_ratio

theorem witness_price {k : ℕ} {D : Prop} {g : ℝ} (hk : 4 ≤ k) (hg : 0.32337 ≤ g)
    (h : PoissonPrices.Achievable n k (5*n+1) g) : Nonempty (Witness n k D) := by
  obtain ⟨E,m,μ,hμ,P,ha,hq,hv⟩ := h
  let := m
  let := hμ
  apply fromTree ((uniformClocks n).prod μ) (queryClock P k) (queryClock_admissible μ P k ha)
  · intro f seed π
    refine (queryClock_bound P k (5*n+1) (by omega) hq f seed π).trans ?_
    unfold limit
    split
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _
    · exact le_rfl
  · intro _ f hn hf
    rw [queryClock_value μ P k ha,mul_comm]
    exact (mul_le_mul_of_nonneg_left hg (optimum_nonnegative k f hn)).trans (hv f hn hf)

theorem witness_large {k : ℕ} {D : Prop} (hk : 92 ≤ k) (hkn : k ≤ n) :
    Nonempty (Witness n k D) := by
  by_cases h : 100 ≤ k
  · exact witness_price (by omega) (by norm_num) (uniform_price h hkn)
  · exact witness_price (by omega) le_rfl (uniform_price92 hk hkn)

/-- Completing the 89 remaining budgets suffices for the full family. -/
theorem everyK_of_moderate
    (h : ∀ n k, 3 ≤ k → k < 92 → k ≤ n → Nonempty (Witness n k True)) :
    EveryKGuarantee := by
  apply assemble (fun k => 1 ≤ k)
  intro n k
  by_cases hk : 2 ≤ k ∧ k ≤ n
  · by_cases hl : 92 ≤ k
    · exact witness_large hl hk.2
    by_cases h₂ : k = 2
    · subst k
      exact witness_pair hk.2
    obtain ⟨W⟩ := h n k (by omega) (by omega) hk.2
    exact ⟨⟨W.Seed,W.ms,W.law,W.probability,W.policy,W.admissible,W.calls,
      fun _ => W.value trivial⟩⟩
  · exact witness_record (by omega)

end
end Secretary.Budget
