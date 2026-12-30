import Secretary.RingPinTest

/-! Charge the expected residual at a fixed interpolation parameter to
the weighted sum of the coordinate derivatives. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (O : Items n) (d : Fin n → ℝ) (u s t r : ℝ)

def weightedResidual (z : Seeds n) : ℝ :=
  ∑ c ∈ choices M f (shown z s) (replay M f s z),
    ∑ i ∈ O, survival s u (z i).1 *
      gapCost f O d (options O s t z) (replay M f s z).2 c (thinProb s u r ∘ z) i

theorem weightedResidual_eq (z : Seeds n) :
    weightedResidual M f O d u s t r z =
      ∑ c, ∑ i ∈ O.erase c, survival s u (z i).1 * pinRead M f O d u s t r c i z := by
  unfold weightedResidual
  conv_lhs =>
    rw [← Finset.univ_inter (choices _ _ _ _),← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ choices M f (shown z s) (replay M f s z)
  · simp only [pinRead,pinTest,ite_eq_left hc]
    exact (Finset.sum_erase O (by rw [gapCost_self,mul_zero])).symm
  simp [pinRead,pinTest,hc]

theorem residualProcess_eq_sum (z : Seeds n) (hs : s ≤ 1) :
    residualProcess M f O d u t ((s,r),z) =
      ∑ c, ∑ i ∈ O.erase c, included i (pinRead M f O d u s t r c i) t z := by
  simp only [residualProcess,earlyResidual,stateAt_eq M f z hs]
  conv_lhs =>
    rw [← Finset.univ_inter (choices _ _ _ _),← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ choices M f (shown z s) (replay M f s z)
  · simp only [included,pinRead,pinTest,ite_eq_left hc,Finset.sum_ite_mem,Finset.erase_inter]
  simp [included,pinRead,pinTest,hc]

theorem integrate_pairs {F : Fin n → Fin n → Seeds n → ℝ}
    (h : ∀ c, ∀ i ∈ O.erase c, Integrable (F c i) (joint n)) :
    (∫ z, ∑ c, ∑ i ∈ O.erase c, F c i z ∂joint n) =
      ∑ c, ∑ i ∈ O.erase c, ∫ z, F c i z ∂joint n := by
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (h c))]
  exact Finset.sum_congr rfl fun c _ => integral_finsetSum _ (h c)

variable {f O d u s r}

theorem residualRate_le (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Ioc start 1)
    (ht : u ≤ t) (hs : s ∈ Icc start u) (hr : r ∈ Icc (0:ℝ) 1) :
    lambdaBar u s * residualRate M f O d u t (s,r) ≤
      speed s * ∫ z, weightedResidual M f O d u s t r z ∂joint n := by
  have hg : ∀ c, ∀ i ∈ O.erase c, HiddenBound i s (pinRead M f O d u s t r c i) :=
    fun c i hi => pinRead_hidden M t c hf hd hu.1.le hs.1 hr
      (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1.symm
  simp only [residualRate,residualProcess_eq_sum M f O d u s t r _ (hs.2.trans hu.2),
    weightedResidual_eq]
  rw [integrate_pairs O (fun c i hi => included_int i (hg c i hi).int t),
    integrate_pairs O (fun c i hi => survival_mul_int hs.1 hs.2 hu.2 (hg c i hi).int i),
    mul_left_comm (speed t),mul_left_comm (lambdaBar u s)]
  apply mul_le_mul_of_nonneg_left _ (speed_bound hs.1).1
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i hi => ?_
  exact (hg c i hi).weighted hs.1 hs.2 hu ht

end
end Secretary.General.Forecast.Rings
