import Secretary.RingSampleRise

/-! Between successive rings the expected sample loses the unsampled
marginal at the clock rate of each visible label. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u : ℝ) (z : Seeds n)

def samplePath : PathValue n :=
  fun q U y => sampleWorth f O d U q.2 (thinProb y u 0 ∘ z)

def unsampled (U A : Items n) (p : Fin n → ℝ) (i : Fin n) :=
  (1 - p i) * thinWeight f O d U A p i

def sampleDecay : PathValue n := fun q U y =>
  speed y * ∑ i ∈ shown z y, unsampled f O d U q.2 (thinProb y u 0 ∘ z) i

theorem unsampled_zero (U A : Items n) (p : Fin n → ℝ) {i : Fin n} (hi : i ∉ O) :
    unsampled f O d U A p i = 0 := by
  simp [unsampled,thinWeight,hi]

variable {u}

theorem samplePath_deriv (q : State n) (U : Items n) (hu : u ∈ Icc start 1) :
    ∀ᵐ y ∂volume.restrict (Ioo start u),
      deriv (samplePath f O d u z q U) y = -sampleDecay f O d u z q U y := by
  have hv : ∀ᵐ y ∂volume.restrict (Ioo start u), ∀ i,
      HasDerivAt (fun s => (thinProb s u 0 ∘ z) i) (-cooling u 0 y (z i)) y :=
    ae_all_iff.mpr fun i => thinProb_deriv hu 0 (z i)
  filter_upwards [hv,ae_restrict_mem measurableSet_Ioo] with y hy hym
  have h := coinMean_deriv (p:=fun s => thinProb s u 0 ∘ z) (v:=fun i => -cooling u 0 y (z i))
    hy O.nodup_toList (Forecast.capped f d (O ∪ U) q.2) (A:=∅) (by simp)
  refine h.deriv.trans ?_
  rw [Finset.toList_toFinset,sampleDecay,← Finset.sum_subset
    (show O ∩ shown z y ⊆ shown z y from Finset.inter_subset_right)
    (fun i hi hn => unsampled_zero f O d _ _ _ (fun hh => hn (Finset.mem_inter.mpr ⟨hh,hi⟩))),
    ← Finset.sum_ite_mem,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [unsampled,thinWeight_fixed f O d _ _ _ hi]
  simp only [cooling,intensity,shown_mem,Function.comp_apply,thinProb,min_eq_left hym.2.le]
  split <;> ring

theorem sample_segments (hu : u ∈ Icc start 1) :
    SegmentLaw M (samplePath f O d u z) (fun q U s => -sampleDecay f O d u z q U s) u := by
  intro q _ U a b ha h hb
  have hsub : Set.uIcc a b ⊆ Set.uIcc start u := by
    rw [Set.uIcc_of_le h,Set.uIcc_of_le hu.1]
    exact Set.Icc_subset_Icc ha hb
  have hi : AbsolutelyContinuousOnInterval (samplePath f O d u z q U) a b :=
    (coinMean_ac O.toList (Forecast.capped f d (O ∪ U) q.2) ∅ (P:=fun s => thinProb s u 0 ∘ z)
      (fun i => thinProb_ac hu 0 (z i))).mono hsub
  have he : deriv (samplePath f O d u z q U) =ᵐ[volume.restrict (uIoc a b)]
      fun s => -sampleDecay f O d u z q U s := by
    rw [uIoc_of_le h,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha hb)
      (samplePath_deriv f O d z q U hu)
  exact ⟨hi.intervalIntegrable_deriv.congr_ae he,
    (intervalIntegral.integral_congr_ae_restrict he.symm).trans hi.integral_deriv_eq_sub⟩

end
end Secretary.General.Forecast.Rings
