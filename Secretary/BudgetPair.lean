import Secretary.BudgetWitness
import SubmodularSecretary.TwoPickDual
import SubmodularSecretary.TwoPickKernel

/-! The two-pick bound at k = 2, including the simulation of the
24 additional labels and the pathwise query count on real arrivals. -/
open SubmodularSecretary Finset MeasureTheory
namespace Secretary.Budget
noncomputable section
open GeneralEveryK
variable {n : ℕ} {Ω α : Type}

theorem pair_ratio : TwoPickRatio [2825/10000,7224/10000] 2 (3734/10000) := by
  apply twoPickLPTransport 2 (by omega) _ (by norm_num [ValidSchedule,List.pairwise_cons])
    (fun r => (twoPickP2.getD r 0 : ℝ))
    (fun h j => ((twoPickQ2.getD h #[]).getD j 0 : ℝ))
    (fun r m H => (classAlpha twoPickClasses2 r m H : ℝ))
    (fun r m H => (classBeta twoPickClasses2 r m H : ℝ)) (3734/10000)
  · exact fun r => ⟨by exact_mod_cast (kernel_nonneg r).1, pKernel2_lower r⟩
  · exact fun h j => ⟨by exact_mod_cast (kernel_nonneg h).2 j, qKernel2_lower h j⟩
  · exact twoPick_class_hypotheses
  · exact twoPickLP2

theorem witness_pair {D : Prop} (hn : 2 ≤ n) : Nonempty (Witness n 2 D) := by
  let θ : List ℝ := [2825/10000,7224/10000]
  apply fromTree (realTwoPickLaw n) (realTwoPickPolicy n θ) (realTwoPick_admissible n 2 θ _)
  · intro f z π
    apply (realTwoPick_queryBound n 2 θ f z π).trans
    simp only [limit,show 2 < (100 : ℕ) by decide,ite_true]
    omega
  · intro _ f hf hs
    rw [realTwoPick_expectedValue]
    apply le_trans _ (pair_ratio n hn f hf hs)
    exact mul_le_mul_of_nonneg_right (by norm_num) (optimum_nonnegative _ f hf)

end
end Secretary.Budget
