import Secretary.RingThinMeas

/-! Uniform bounds and integrability in all three variables of the
thinned forecast, and the comparison at its final time. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s t u r : ℝ}

theorem thinAt_range (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) (z : Seeds n) (i : Fin n) :
    thinAt M f O d u s t r z i ∈ Icc 0 (score M f d s i z) :=
  thin_range hf hd _ _ (fun j => thinProb_range hs hu hr (z j)) i

theorem thinValue_bound (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) (z : Seeds n) :
    ‖thinValue M f O d u s t r z‖ ≤ ∑ i, d i := by
  have he := thinAt_range M hf hd hu hs hr t z
  rw [thinValue,Real.norm_of_nonneg (worth_nonneg M _ _ _ (fun i => (he i).1))]
  refine (Finset.sum_le_sum fun i _ => (he i).2.trans (min_le_left _ _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hd.nonneg i)

theorem thinValue_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : s ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Integrable (thinValue M f O d u s t r) (joint n) := by
  have hm := (thinProcess_meas M f O d u t).comp
    (show Measurable (fun z : Seeds n => ((s,r),z)) from measurable_const.prodMk measurable_id)
  have h : Measurable (thinValue M f O d u s t r) := by
    simpa only [Function.comp_def,thinProcess_eq M f O d u t hs.2] using hm
  exact Integrable.of_bound h.aestronglyMeasurable _ (Filter.Eventually.of_forall
    (thinValue_bound M hf hd hu hs.1 hr t))

theorem thinRate_bound (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ‖thinRate M f O d u s t r‖ ≤ ‖speed t‖ * ∑ i, d i := by
  rw [thinRate,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using norm_integral_le_of_norm_le_const (μ:=joint n)
    (Filter.Eventually.of_forall (thinValue_bound M hf hd hu hs hr t))

variable (f O d) in
def rateProcess (u t : ℝ) (x : ℝ × ℝ) :=
  speed t * ∫ z, thinProcess M f O d u t (x,z) ∂joint n

variable (f O d) in
theorem rateProcess_meas (u t : ℝ) : Measurable (rateProcess M f O d u t) :=
  measurable_const.mul (thinProcess_meas M f O d u t).stronglyMeasurable.integral_prod_right'.measurable

variable (f O d) in
theorem rateProcess_eq (u t : ℝ) (hs : s ≤ 1) (r : ℝ) :
    rateProcess M f O d u t (s,r) = thinRate M f O d u s t r := by
  simp only [rateProcess,thinProcess_eq M f O d u t hs,thinRate]

theorem thinRate_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : s ∈ Icc start 1) (t : ℝ) :
    IntervalIntegrable (thinRate M f O d u s t) volume 0 1 := by
  have hm := (rateProcess_meas M f O d u t).comp
    (show Measurable (fun r : ℝ => (s,r)) from measurable_const.prodMk measurable_id)
  have h : Measurable (thinRate M f O d u s t) := by
    simpa only [Function.comp_def,rateProcess_eq M f O d u t hs.2] using hm
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply Integrable.of_bound h.aestronglyMeasurable (‖speed t‖ * ∑ i, d i)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact thinRate_bound M hf hd hu hs.1 (Ioc_subset_Icc_self hr) t

theorem thinMean_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (t : ℝ) : FiniteInt (thinMean M f O d u t) := by
  let g := fun s => ∫ r in Ioc (0:ℝ) 1, rateProcess M f O d u t (s,r)
  have hm : Measurable g :=
    (rateProcess_meas M f O d u t).stronglyMeasurable.integral_prod_right'.measurable
  have he (s : ℝ) (h : s ≤ 1) : g s = thinMean M f O d u t s := by
    simp only [g,rateProcess_eq M f O d u t h,thinMean,intervalIntegral.integral_of_le zero_le_one]
  have hi : FiniteInt g := by
    rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span]
    apply Integrable.of_bound hm.aestronglyMeasurable (‖speed t‖ * ∑ i, d i)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [he s hs.2,thinMean]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=(0:ℝ)) (b:=1) (f:=thinRate M f O d u s t)
      (C:=‖speed t‖ * ∑ i, d i) (fun r hr => thinRate_bound M hf hd hu hs.1.le
        (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hr)) t)
    simpa using hb
  apply hi.congr
  rw [uIoc_of_le span]
  exact fun s hs => he s hs.2

theorem thin_ceiling {f : Objective n} {O : Items n} {d : Fin n → ℝ}
    (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    ∀ᵐ s ∂window, ∀ t u r, s ≤ t → start ≤ u → r ∈ Icc (0:ℝ) 1 →
      thinRate M f O d u s t r ≤ deriv (G M f) s +
        (speed s - speed t) * (G M f s - N M f d s) := by
  filter_upwards [interior,forecast_selection M d hn hf hd.nonneg] with s hs h
  intro t u r hst hu hr
  let w := thinAt M f O d u s t r
  let K := fun z => packing M (replay M f s z).1 (O ∩ shown z t) (w z)
  have hk (z) := packing_valid M (replay M f s z).1 (O ∩ shown z t) (w z)
    (replay_valid M f s z).1.2
  exact h t hst K w (thinValue_int M hf hd hu (Ioo_subset_Icc_self hs) hr t)
    (Filter.Eventually.of_forall fun z => ⟨(hk z).1.trans
      (Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl),
      (hk z).2,fun i _ => (thinAt_range M hf hd hu hs.1.le hr t z i).2⟩)

theorem thin_diagonal (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hu : start ≤ u) :
    ∀ᵐ t ∂window, thinMean M f O d u t t ≤ deriv (G M f) t := by
  filter_upwards [interior,thin_ceiling M hn hf hd] with t ht h
  have ht' := Ioo_subset_Icc_self ht
  have he : (∫ _ in (0:ℝ)..1, deriv (G M f) t) = deriv (G M f) t := by simp
  refine le_trans ?_ he.le
  refine intervalIntegral.integral_mono_on zero_le_one (thinRate_int M hf hd hu ht' t)
    intervalIntegrable_const ?_
  intro r hr
  have hx := h t u r le_rfl hu hr
  rw [sub_self,zero_mul,add_zero] at hx
  exact hx

end
end Secretary.General.Forecast.Rings
