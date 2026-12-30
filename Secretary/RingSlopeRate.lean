import Secretary.RingSlopePosterior

/-! The after-switch part of the pairwise loss estimate. Averaging
the conditional estimate and integrating in the thinning parameter
leaves the value at probability zero minus the mean extension. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s t u : ℝ}

theorem thinMean_swap (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : s ∈ Icc start 1) (t : ℝ) :
    thinMean M f O d u t s = speed t * ∫ z,
      (∫ r in (0:ℝ)..1, thinValue M f O d u s t r z) ∂joint n := by
  have hm := (thinProcess_meas M f O d u t).comp
    (show Measurable (fun x : ℝ × Seeds n => ((s,x.1),x.2)) from
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h : Measurable (Function.uncurry (thinValue M f O d u s t)) := by
    change Measurable (fun x : ℝ × Seeds n => thinValue M f O d u s t x.1 x.2)
    simpa only [Function.comp_def,thinProcess_eq M f O d u t hs.2] using hm
  have hi : Integrable (Function.uncurry (thinValue M f O d u s t))
      ((volume.restrict (Ioc 0 1)).prod (joint n)) := by
    apply Integrable.of_bound h.aestronglyMeasurable (∑ i, d i)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with x hx
    exact thinValue_bound M hf hd hu hs.1 (Ioc_subset_Icc_self hx) t x.2
  unfold thinMean thinRate
  rw [intervalIntegral.integral_const_mul]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact congrArg (speed t * ·) (integral_integral_swap hi)

theorem shown_frozen (z : Seeds n) (hs : freeze ≤ s) (ht : freeze ≤ t) :
    shown z s = shown z t := by simp [shown,horizon,min_eq_right hs,min_eq_right ht]

theorem uniformValue_eq (f : Objective n) (O : Items n) (d : Fin n → ℝ)
    (hu : freeze ≤ u) (hs : u ≤ s) (ht : s ≤ t) (r : ℝ) (z : Seeds n) :
    thinValue M f O d u s t r z = uniformWorth M f O d (options O s t z)
      (replay M f s z).2 (replay M f s z).1 (O ∩ shown z s) r := by
  simp only [thinValue,thinAt,Function.comp_def,thinProb_after hs,uniformWorth,
    shown_frozen z ((hu.trans hs).trans ht) (hu.trans hs)]

theorem uniformMean_eq (hf : Submodular f) (hd : Caps f O d)
    (hu : freeze ≤ u) (hs : u ≤ s) (ht : s ≤ t) (ht' : t ≤ 1) :
    thinMean M f O d u t s = speed t *
      ∫ z, readTest M f O s t (uniformTest M f O d) z ∂joint n := by
  have hu' : start ≤ u := le_trans (by norm_num [start,freeze]) hu
  rw [thinMean_swap M hf hd hu' ⟨hu'.trans hs,ht.trans ht'⟩]
  simp_rw [uniformValue_eq M f O d hu hs ht]
  rfl

theorem slope_rate (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hu : freeze ≤ u) (ht : t ≤ 1) :
    ∀ᵐ s ∂window, u ≤ s → s ≤ t →
      speed t * (speed s * ∫ z, readTest M f O s t (slopeTotal M f O d) z ∂joint n) ≤
        deriv (G M f) s - thinMean M f O d u t s := by
  filter_upwards [interior,thin_ceiling M hn hf hd] with s hs h
  intro hus hst
  have hu' : start ≤ u := le_trans (by norm_num [start,freeze]) hu
  have hp := speed_positive (hs.1.le.trans hst)
  have he : speed s = speed t := by
    simp only [speed,horizon,min_eq_right (hu.trans hus),min_eq_right ((hu.trans hus).trans hst)]
  have h₀ := h t u 0 hst hu' ⟨le_rfl,zero_le_one⟩
  rw [he,sub_self,zero_mul,add_zero,thinRate] at h₀
  simp_rw [uniformValue_eq M f O d hu hus hst] at h₀
  refine (mul_le_mul_of_nonneg_left (slopeTotal_mean M hf hd hs.1.le t) hp.le).trans ?_
  rw [mul_sub,uniformMean_eq M hf hd hu hus hst ht]
  exact sub_le_sub h₀ le_rfl

end
end Secretary.General.Forecast.Rings
