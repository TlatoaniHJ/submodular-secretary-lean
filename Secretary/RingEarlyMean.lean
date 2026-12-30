import Secretary.RingDriftField

/-! Average the pathwise comparison over the clocks. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t r : ℝ)

def jumpRate (y : ℝ) := ∑ c, feeRate (earlyFee M f O d u t r) c y

def driftMean (y : ℝ) := ∫ z, driftField M f O d u t r z y ∂joint n

variable {f O d u r} {s : ℝ}

theorem jumpRate_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hr : r ∈ Icc (0:ℝ) 1) : FiniteInt (jumpRate M f O d u t r) := by
  exact (IntervalIntegrable.sum Finset.univ
    (fun c _ => (earlyFee_bounded M t hf hd hu hr).rate_int c)).congr fun _ _ => Finset.sum_apply ..

theorem driftField_prod (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start u) :
    Integrable (Function.uncurry (driftField M f O d u t r))
      ((joint n).prod (volume.restrict (Ioc s u))) := by
  apply Integrable.of_bound (driftField_meas M f O d u t r).aestronglyMeasurable
    (start⁻¹ * ∑ _ : Fin n, ∑ i, d i)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with x hx
  exact driftField_bound M t hf hd hu hr ⟨hs.1.trans hx.1.le,hx.2⟩ x.1

theorem driftMean_int (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start u) :
    IntervalIntegrable (driftMean M f O d u t r) volume s u := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
  exact (driftField_prod M t hf hd hu hr hs).integral_prod_right

theorem early_path_mean (hf : Submodular f) (hd : Caps f O d) (hu : u ∈ Icc start 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start u) (ht : u ≤ t) :
    (∫ z, thinValue M f O d u s t r z ∂joint n) + (∫ y in s..u, driftMean M f O d u t r y) ≤
      (∫ z, thinValue M f O d u u t r z ∂joint n) + ∫ y in s..u, jumpRate M f O d u t r y := by
  have hd' := driftField_prod M t hf hd hu hr hs
  have he : (∫ y in s..u, driftMean M f O d u t r y) =
      ∫ z, (∫ y in s..u, driftField M f O d u t r z y) ∂joint n := by
    simp_rw [intervalIntegral.integral_of_le hs.2]
    exact (integral_integral_swap hd').symm
  have hi : Integrable (fun z => ∫ y in s..u, driftField M f O d u t r z y) (joint n) := by
    simp_rw [intervalIntegral.integral_of_le hs.2]
    exact hd'.integral_prod_left
  have hj := thinValue_int M hf hd hu.1 ⟨hs.1,hs.2.trans hu.2⟩ hr t
  have hk := thinValue_int M hf hd hu.1 hu hr t
  have hb := earlyFee_bounded M t hf hd hu.1 hr
  have h₁ := (hb.weighted (afterDate_weight s u)).fees_int
  have h₂ := hb.weighted_mean (afterDate_weight s u) hu
  rw [afterDate_integral hs.1 hs.2] at h₂
  unfold jumpRate
  rw [he,← h₂,← integral_add hj hi,← integral_add hk h₁]
  apply integral_mono_ae (hj.fun_add hi) (hk.fun_add h₁)
  filter_upwards [fresh] with z hz
  have hh : (∫ y in s..u, driftField M f O d u t r z y) =
      ∫ y in s..u, alongPath M f O t z (driftPath M f O d u t r z) y := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hs.2]
    exact fun y hy => driftField_eq M t f O d r hy.2 hu.2 z
  rw [hh]
  exact early_path M hf hd hz hs.1 hs.2 hu.2 ht hr

end
end Secretary.General.Forecast.Rings
