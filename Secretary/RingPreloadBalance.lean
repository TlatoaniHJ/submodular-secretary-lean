import Secretary.RingSampleNet

/-! Take expectations in the nonnominee bound. The visible score
uses the birth identity, while the two nominee totals give the
derivatives of the reward and the exterior payments. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s u : ℝ} (t : ℝ)

theorem sample_net_mean (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) :
    decayMean M f O d u t s - (riseRate M f O d u t s - pinRate M f O d u t s) ≤
      factor s / factor u * (speed s * (∫ z, ∑ i, contribution M f d s (horizon s) i z ∂joint n) -
        (nomineeRate M f 0 s - nomineeRate M f d s)) := by
  have hi := decayField_int M t hf hd hs
  have hj (c : Fin n) (_ : c ∈ Finset.univ) := (sampleFee_bounded M t hf hd u).mark_int c s
  have hk := pinPool_int M t hf hd hs hu
  have hl := integrable_finsetSum Finset.univ (fun i _ => contribution_int M f d s (horizon s) i)
  have hm := nomineesValue_int M f 0 s
  have hn := nomineesValue_int M f d s
  have h₁ := ((integrable_finsetSum _ hj).sub hk).const_mul (speed s)
  have h₂ := (hl.sub (hm.sub hn)).const_mul (factor s / factor u)
  have h := integral_mono (hi.sub h₁) (h₂.const_mul (speed s))
    (fun z => sample_net_loss M t hf hd hs hu z)
  simp only [Pi.sub_apply] at h
  erw [integral_sub hi h₁] at h
  simp only [Pi.sub_apply,integral_const_mul] at h
  have h₃ := hm.sub hn
  erw [integral_sub (integrable_finsetSum _ hj) hk,
    integral_finsetSum _ hj,integral_sub hl h₃] at h
  simp only [Pi.sub_apply,integral_sub hm hn] at h
  unfold decayMean riseRate feeRate
  rw [← Finset.mul_sum,pinRate,ite_eq_left hs,← mul_sub]
  refine h.trans_eq ?_
  unfold nomineeRate
  ring

def preloadBudget (M : Constraint n) (f : Objective n) (d : Fin n → ℝ) (u s : ℝ) :=
  factor s / factor u * (V M f d s + (speed s - 1) * offset M f d s + deriv (N M f d) s)

def preloadCredit (M : Constraint n) (f : Objective n) (u s : ℝ) :=
  factor s / factor u * (speed s * G M f s + deriv (G M f) s)

theorem preload_balance (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hu : u ≤ 1) :
    ∀ᵐ s ∂volume.restrict (Icc start u), decayMean M f O d u t s -
      (riseRate M f O d u t s - pinRate M f O d u t s) + preloadCredit M f u s ≤
        preloadBudget M f d u s := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc le_rfl hu)
      (gains M f d hn hf hd.nonneg)] with s hs h
  refine (add_le_add (sample_net_mean M t hf hd hs hu) le_rfl).trans_eq ?_
  have he := born_identity M f d (hor_mem hs.1) (s:=s) le_rfl
  rw [preloadCredit,preloadBudget,← h.1,← h.2,← mul_add,eq_sub_of_add_eq' he]
  congr 1
  linear_combination (V M f d s - offset M f d s) * (speed_horizon hs.1)

end
end Secretary.General.Forecast.Rings
