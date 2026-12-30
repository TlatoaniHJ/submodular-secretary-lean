import Secretary.RingAugIntegrated

/-! Integration of the contraction costs for the augmented ordered forecast. -/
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

def augValue (s t : ℝ) (z : Seeds n) :=
  augWorth M f O d (replay M f s z) (shown z t) (options O s t z)

def augMean (t s : ℝ) := ∫ z, augValue M f O d s t z ∂joint n

def heightSpend (χ : ℝ → ℝ) (t : ℝ) :=
  fees (weightedFees (assess M f O (heightFee M f O d) t) χ t)

theorem augValue_int (s t : ℝ) : Integrable (augValue M f O d s t) (joint n) :=
  finite_int (a:=fun z => (replay M f s z,shown z t,options O s t z))
    (fun p : State n × Items n × Items n => augWorth M f O d p.1 p.2.1 p.2.2)
    ((replay_meas M f s).prodMk
      ((shown_meas (t:=fun _ => t) measurable_const).prodMk (options_meas O s t)))

theorem augMean_int (t : ℝ) : FiniteInt (augMean M f O d t) := by
  let W (p : State n × Items n × Items n) := augWorth M f O d p.1 p.2.1 p.2.2
  let g := fun (z : Seeds n) (y : ℝ) => W (stateAt M f z y,shown z t,options O y t z)
  have hm : Measurable (Function.uncurry g) :=
    (measurable_of_countable W).comp ((stateAt_meas M f).prodMk
      (((shown_meas (t:=fun _ => t) measurable_const).comp measurable_fst).prodMk
        (options_joint O t)))
  have hi : FiniteInt (fun y => ∫ z, g z y ∂joint n) := by
    obtain ⟨B,hB⟩ := (Set.finite_range fun p => ‖W p‖).bddAbove
    rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span]
    apply Integrable.of_bound hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable B
    filter_upwards with y
    refine le_trans (b:=B * (joint n).real Set.univ) ?_ (by simp)
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    exact hB ⟨(stateAt M f z y,shown z t,options O y t z),rfl⟩
  refine hi.congr ?_
  intro y hy
  rw [uIoc_of_le span] at hy
  simp only [g,W,stateAt_eq M f _ hy.2,augMean,augValue]

variable {χ : ℝ → ℝ} {s t : ℝ}

theorem heightFee_bounded (t : ℝ) : BoundedFee (assess M f O (heightFee M f O d) t) :=
  assess_bounded M f O _ (fun c q S T _ => integral_nonneg (fun _ => toll_pos M f _ _ q S T c)) t

theorem heightSpend_int (hχ : TestWeight χ t) :
    Integrable (heightSpend M f O d χ t) (joint n) :=
  ((heightFee_bounded M f O d t).weighted hχ).fees_int

variable {O d f}

theorem heightFee_rate (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start 1)
    (t : ℝ) :
    ∑ c, feeRate (assess M f O (heightFee M f O d) t) c s ≤
      speed s * augMean M f O d t s := by
  have hi (c) := (heightFee_bounded M f O d t).mark_int c s
  unfold feeRate augMean
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun c _ => hi c)]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ (fun c _ => hi c))
    (augValue_int M f O d s t) ?_) (speed_positive hs.1).le
  intro z
  simp only [assess,stateAt_eq M f _ hs.2,augValue]
  exact heightFee_sum M hf hd (replay_valid M f s z).1 (replay_valid M f s z).2 _ _

theorem height_losses (hf : Submodular f) (hd : Caps f O d)
    (ht : t ∈ Icc start 1) (hχ : TestWeight χ t) :
    (∫ z, heightSpend M f O d χ t z ∂joint n) ≤
      ∫ s in start..t, χ s * (speed s * augMean M f O d t s) := by
  have hF := heightFee_bounded M f O d t
  rw [heightSpend,hF.weighted_mean hχ ht]
  have hi : FiniteInt (fun y => ∑ c, feeRate (assess M f O (heightFee M f O d) t) c y) := by
    exact (IntervalIntegrable.sum Finset.univ (fun c _ => hF.rate_int c)).congr
      fun _ _ => Finset.sum_apply _ _ _
  have hj := (augMean_int M f O d t).continuousOn_mul speed_cont
  refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hχ.integrable ht hi)
    (hχ.integrable ht hj) ?_
  intro y hy
  exact mul_le_mul_of_nonneg_left (heightFee_rate M hf hd ⟨hy.1.le,hy.2.le.trans ht.2⟩ t)
    (hχ.nonneg y ⟨hy.1,hy.2.le⟩)


end
end Secretary.General.Forecast.Rings
