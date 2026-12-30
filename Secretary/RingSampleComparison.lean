import Secretary.RingDecayField

/-! Average the sample comparison over the clocks, replacing the
posted fees by their continuous-time rates. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {u t : ℝ}

theorem riseRate_int (hf : Submodular f) (hd : Caps f O d) (u t : ℝ) :
    FiniteInt (riseRate M f O d u t) :=
  (IntervalIntegrable.sum Finset.univ (fun c _ => (sampleFee_bounded M t hf hd u).rate_int c)).congr
    fun _ _ => Finset.sum_apply ..

theorem decayMean_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u) (t : ℝ) :
    IntervalIntegrable (decayMean M f O d u t) volume start u :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
    (decayField_prod M t hf hd u).integral_prod_right

theorem sample_comparison (hf : Submodular f) (hd : Caps f O d)
    (hu : u ∈ Icc start 1) (ht : u ≤ t) :
    sampleMean M f O d u t start + (∫ y in start..u, riseRate M f O d u t y) ≤
      G M f u + ∫ y in start..u, decayMean M f O d u t y := by
  have hd' := decayField_prod M t hf hd u
  have he : (∫ y in start..u, decayMean M f O d u t y) =
      ∫ z, (∫ y in start..u, decayField M f O d u t z y) ∂joint n := by
    simp_rw [intervalIntegral.integral_of_le hu.1]
    exact (integral_integral_swap hd').symm
  have hi : Integrable (fun z => ∫ y in start..u, decayField M f O d u t z y) (joint n) := by
    simp_rw [intervalIntegral.integral_of_le hu.1]
    exact hd'.integral_prod_left
  have hj := sampleAt_start_int M f O d t hu
  have hk := reward_int M f u
  have hw : TestWeight (fun _ => 1) u :=
    ⟨measurable_const,fun _ _ => zero_le_one,1,fun _ _ => le_rfl⟩
  have hb := sampleFee_bounded M t hf hd u
  have h₁ := (hb.weighted hw).fees_int
  have h₂ := hb.weighted_mean hw hu
  simp only [one_mul] at h₂
  unfold riseRate
  rw [sampleMean,G,he,← h₂,← integral_add hj h₁,← integral_add hk hi]
  apply integral_mono_ae (hj.fun_add h₁) (hk.fun_add hi)
  filter_upwards [fresh] with z hz
  have hh : (∫ y in start..u, decayField M f O d u t z y) =
      ∫ y in start..u, alongPath M f O t z (sampleDecay f O d u z) y := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu.1]
    intro y hy
    rw [decayField,stateAt_eq M f _ (hy.2.trans hu.2)]
    rfl
  rw [hh]
  exact (sampleFee_path M t hf hd hz hu ht).trans
    (add_le_add (sampleAt_terminal M f O d u t z) le_rfl)

end
end Secretary.General.Forecast.Rings
