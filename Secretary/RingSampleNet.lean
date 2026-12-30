import Secretary.RingSampleComparison

/-! Only visible nonnominees contribute to the net sample loss.
For these labels the survival probability is the factor ratio. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t : ℝ) {s : ℝ}

theorem nominee_score (s : ℝ) (z : Seeds n) :
    (∑ i ∈ choices M f (shown z s) (replay M f s z), score M f d s i z) =
      nomineesValue M f 0 (replay M f s z) (shown z s) -
      nomineesValue M f d (replay M f s z) (shown z s) := by
  rw [nomineesValue,nomineesValue,prize,prize,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [score,Pi.zero_apply,sub_zero,max_eq_right (show 0 ≤ gain f _ i from le_max_left _ _)]
  rcases le_total (d i) (gain f (replay M f s z).2 i) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h),sub_sub_cancel]
  rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h),sub_zero]

theorem visible_score (s : ℝ) (z : Seeds n) :
    (∑ i ∈ shown z s, score M f d s i z) = ∑ i, contribution M f d s (horizon s) i z := by
  simp only [contribution,← shown_mem,Finset.sum_ite_mem,Finset.univ_inter]

theorem sampleFee_sum (hs : s ∈ Icc start u) (hu : u ≤ 1) (z : Seeds n) :
    (∑ c, sampleFee M f O d u t c z s) - pinPool M f O d u t s z =
      ∑ c ∈ choices M f (shown z s) (replay M f s z),
        unsampled f O d (options O s t z) (replay M f s z).2 (thinProb s u 0 ∘ z) c := by
  simp only [sampleFee,ite_eq_left hs,pinPool,stateAt_eq M f z (hs.2.trans hu),
    Finset.sum_ite_mem,Finset.univ_inter,sampleRise,unsampled,Finset.sum_add_distrib,add_sub_cancel_left]

variable {f O d u}

theorem unsampled_le_score (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) (z : Seeds n) {i : Fin n} (hi : i ∈ shown z s) :
    unsampled f O d (options O s t z) (replay M f s z).2 (thinProb s u 0 ∘ z) i ≤
      factor s / factor u * score M f d s i z := by
  rw [unsampled,show 1 - (thinProb s u 0 ∘ z) i = factor s / factor u by
    simp only [Function.comp_apply,thinProb,min_eq_left hs.2,sub_zero,one_mul,sub_sub_cancel,
      survival_visible hs.1 hs.2 hu (shown_mem.mp hi)]]
  exact mul_le_mul_of_nonneg_left (thin_range hf hd _ _ (p:=thinProb s u 0 ∘ z)
    (fun j => thinProb_range hs.1 (hs.1.trans hs.2) ⟨le_rfl,zero_le_one⟩ (z j)) i).2
    (div_nonneg (factor_gt hs.1).le (factor_gt (hs.1.trans hs.2)).le)

theorem sample_net_loss (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start u)
    (hu : u ≤ 1) (z : Seeds n) :
    decayField M f O d u t z s - speed s *
      ((∑ c, sampleFee M f O d u t c z s) - pinPool M f O d u t s z) ≤
      speed s * (factor s / factor u *
        ((∑ i, contribution M f d s (horizon s) i z) -
          (nomineesValue M f 0 (replay M f s z) (shown z s) -
           nomineesValue M f d (replay M f s z) (shown z s)))) := by
  have hv := replay_valid M f s z
  have h : choices M f (shown z s) (replay M f s z) ⊆ shown z s :=
    fun _ hi => (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 hi)).1
  rw [decayField,stateAt_eq _ _ _ (hs.2.trans hu),sampleDecay,
    sampleFee_sum M f O d u t hs hu,← visible_score,← nominee_score,← mul_sub,
    ← Finset.sum_sdiff_eq_sub h,← Finset.sum_sdiff_eq_sub h]
  apply mul_le_mul_of_nonneg_left _ (speed_bound hs.1).1
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => unsampled_le_score M t hf hd hs hu z (Finset.mem_sdiff.mp hi).1

end
end Secretary.General.Forecast.Rings
