import Secretary.RingEvents

/-! The expected ordered loss estimate, mg:lem:losses (b).
The charge is evaluated at each visible ring on the realized schedule. -/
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

variable (O : Items n) (d : Fin n → ℝ)

def orderedFee : Assessment n := fun c q S T U =>
  ∑ i ∈ O.erase c, if i ∈ T then orderedLoss M f O d q S U c i else 0

def orderedSpend (χ : ℝ → ℝ) (t : ℝ) :=
  fees (weightedFees (assess M f O (orderedFee M f O d) t) χ t)

theorem orderedFee_nonneg (c : Fin n) (q : State n) (S T U : Items n) :
    0 ≤ orderedFee M f O d c q S T U := by
  unfold orderedFee
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact le_max_left _ _
  exact le_rfl

theorem orderedFee_bounded (t : ℝ) :
    BoundedFee (assess M f O (orderedFee M f O d) t) :=
  assess_bounded M f O _ (orderedFee_nonneg M f O d) t

variable {χ : ℝ → ℝ} {s t : ℝ}

theorem orderedSpend_int (hχ : TestWeight χ t) :
    Integrable (orderedSpend M f O d χ t) (joint n) :=
  ((orderedFee_bounded M f O d t).weighted hχ).fees_int

theorem orderedFee_rate (hs : s ≤ 1) (t : ℝ) :
    ∑ c, feeRate (assess M f O (orderedFee M f O d) t) c s = orderedLossRate M f O d s t := by
  simp only [feeRate,assess,stateAt_eq M f _ hs,← Finset.mul_sum]
  rfl

theorem orderedLossRate_int (t : ℝ) : FiniteInt (fun s => orderedLossRate M f O d s t) := by
  have hi := IntervalIntegrable.sum Finset.univ (fun i _ =>
    (orderedFee_bounded M f O d t).rate_int i)
  refine hi.congr ?_
  intro y hy
  rw [uIoc_of_le span] at hy
  rw [Finset.sum_apply,orderedFee_rate M f O d hy.2]

theorem orderedSpend_mean (ht : t ∈ Icc start 1) (hχ : TestWeight χ t) :
    (∫ z, orderedSpend M f O d χ t z ∂joint n) =
      ∫ s in start..t, χ s * orderedLossRate M f O d s t := by
  rw [orderedSpend,(orderedFee_bounded M f O d t).weighted_mean hχ ht]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  simp only [orderedFee_rate M f O d (hs.2.trans ht.2)]

variable {O f d}

theorem orderedFee_zero (hf : Submodular f) (hd : Caps f O d)
    (c : Fin n) (q : State n) (S T U : Items n) (hc : c ∉ choices M f S q) :
    orderedFee M f O d c q S T U = 0 := by
  have he : (purchase M f S c q).2 = q.2 := by simp [purchase,hc]
  simp [orderedFee,fun i => orderedLoss_zero M hf hd q S U c i he]

theorem orderedSpend_schedule (hf : Submodular f) (hd : Caps f O d) (ht : t ≤ 1)
    (χ : ℝ → ℝ) (z : Seeds n) :
    orderedSpend M f O d χ t z = ∑ a ∈ (schedule t z).toFinset,
      posted (weightedFees (assess M f O (orderedFee M f O d) t) χ t) z a := by
  refine fees_schedule M f O _ χ ht z ?_
  intro c q S T U hq hs hc
  exact orderedFee_zero M hf hd c q S T U fun h =>
    hc (Finset.mem_sdiff.mp (choice_mem M f hq hs h)).1

theorem ordered_losses (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ht : t ∈ Icc start 1) (hχ : TestWeight χ t) :
    speed t * (∫ z, orderedSpend M f O d χ t z ∂joint n) ≤
      ∫ s in start..t, χ s * (deriv (N M f d) s + V M f d s - (1 - prob t) * f O) := by
  rw [orderedSpend_mean M f O d ht hχ,← intervalIntegral.integral_const_mul]
  trans ∫ s in start..t, χ s * (nomineeRate M f d s + V M f d s - (1 - prob t) * f O)
  · have hi := hχ.integrable ht (orderedLossRate_int M f O d t)
    have hu : FiniteInt (fun s => nomineeRate M f d s + V M f d s - (1 - prob t) * f O) :=
      ((rate_int M f d).add (V_int M d hf)).sub intervalIntegrable_const
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hi.const_mul _) (hχ.integrable ht hu) ?_
    intro s hs
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (orderedLossRate_bound M hn hp hf hd hs.1.le hs.2.le ht.2)
      (hχ.nonneg s ⟨hs.1,hs.2.le⟩)
  apply le_of_eq
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  have he : Ioc start t ⊆ Icc start 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset he (N_rate M f d hn hf hd.nonneg)] with s hs
  simp only [hs]


end
end Secretary.General.Forecast.Rings
