import Secretary.RingCoinAverage

/-! Sampling probabilities and mean thinned weights at the initial state. -/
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

def thinProb (s u r : ℝ) (z : Seed) := 1 - (1 - r) * survival (min s u) u z.1

variable {s u r t : ℝ}

theorem survival_range (hs : start ≤ s) (hu : s ≤ u) (x : ℝ) :
    survival s u x ∈ Icc (0:ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  apply intervalIntegral.integral_nonneg hu
  intro y hy
  unfold intensity
  split
  · exact (speed_positive (hs.trans hy.1)).le
  exact le_rfl

theorem thinProb_meas (hs : start ≤ s) (hu : u ∈ Icc start 1) (r : ℝ) :
    Measurable (thinProb s u r) :=
  measurable_const.sub (measurable_const.mul
    ((survival_mono (le_min hs hu.1) (min_le_right s u) hu.2).measurable.comp measurable_fst))

theorem thinProb_range (hs : start ≤ s) (hu : start ≤ u) (hr : r ∈ Icc (0:ℝ) 1)
    (z : Seed) : thinProb s u r z ∈ Icc (0:ℝ) 1 := by
  have hv := survival_range (le_min hs hu) (min_le_right s u) z.1
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hv.1 (sub_le_self _ hr.1)).trans hv.2),
    sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr.2) hv.1)⟩

theorem thinProb_after (h : u ≤ s) (r : ℝ) (z : Seed) : thinProb s u r z = r := by
  simp [thinProb,min_eq_right h,survival]

theorem thinProb_initial (hu : u ∈ Icc start 1) (r : ℝ) :
    (∫ z, thinProb start u r z ∂law) = prob u + (1 - prob u) * r := by
  have hi : Integrable (fun z : Seed => survival start u z.1) law := by
    apply Integrable.of_bound ((survival_mono le_rfl hu.1 hu.2).measurable.comp
      measurable_fst).aestronglyMeasurable 1
    filter_upwards with z
    exact Real.norm_of_nonneg (survival_range le_rfl hu.1 z.1).1 ▸ (survival_range le_rfl hu.1 z.1).2
  simp only [thinProb,min_eq_left hu.1]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,law,integral_fun_fst (survival start u),probReal_univ,one_smul,
    Residual.unitBirth,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    survival_integral le_rfl hu.1 hu.2,lambdaBar,prob_start]
  ring

variable (O : Items n) (d : Fin n → ℝ)

def thinWeight (U A : Items n) (p : Fin n → ℝ) (i : Fin n) :=
  if i ∈ O \ A then coinMean (O \ A).toList p
    (coinDiff (Forecast.capped f d (O ∪ U) A) i) ∅ else 0

def firstEnvelope (t : ℝ) (z : Seeds n) := Forecast.capped f d (O ∪ options O start t z) ∅

def firstThin (u t r : ℝ) (z : Seeds n) :=
  thinWeight f O d (options O start t z) ∅ (thinProb start u r ∘ z)

def firstMean (t : ℝ) (B : Items n) := ∫ z, firstEnvelope f O d t z B ∂joint n

theorem firstThin_eq (u t r : ℝ) (z : Seeds n) (i : Fin n) :
    firstThin f O d u t r z i = if i ∈ O then
      coinMean O.toList (thinProb start u r ∘ z) (coinDiff (firstEnvelope f O d t z) i) ∅ else 0 := by
  simp [firstThin,thinWeight,firstEnvelope]

theorem firstEnvelope_int (t : ℝ) (B : Items n) :
    Integrable (fun z => firstEnvelope f O d t z B) (joint n) :=
  finite_int (fun U => Forecast.capped f d (O ∪ U) ∅ B) (options_meas O start t)

theorem firstThin_int (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) (i : Fin n) :
    Integrable (fun z => firstThin f O d u t r z i) (joint n) := by
  by_cases hi : i ∈ O
  · simp only [firstThin_eq,hi,↓reduceIte]
    exact coinMean_int (F:=fun z => coinDiff (firstEnvelope f O d t z) i)
      (thinProb_meas le_rfl hu r) (thinProb_range le_rfl hu.1 hr)
      (fun B => (firstEnvelope_int f O d t _).sub (firstEnvelope_int f O d t _)) _ _
  simp [firstThin_eq,hi]

theorem firstThin_update (u t r : ℝ) (i : Fin n) (z : Seeds n) (x : Seed) :
    firstThin f O d u t r (Function.update z i x) i = firstThin f O d u t r z i := by
  by_cases hi : i ∈ O
  · simp only [firstThin_eq,hi,↓reduceIte,firstEnvelope,options_update O hi]
    apply coinMean_update (coinDiff_free _ _)
    intro j hj
    simp [Function.update_of_ne hj]
  simp [firstThin_eq,hi]

theorem firstThin_mean (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ)
    {i : Fin n} (hi : i ∈ O) :
    (∫ z, firstThin f O d u t r z i ∂joint n) =
      select O.toList (prob u + (1 - prob u) * r) (coinDiff (firstMean f O d t) i) ∅ := by
  have he (j : Fin n) (hj : j ∈ O.toList) (z : Seeds n) (x : Seed) :
      coinDiff (firstEnvelope f O d t (Function.update z j x)) i =
        coinDiff (firstEnvelope f O d t z) i := by
    rw [firstEnvelope,options_update O (Finset.mem_toList.mp hj)]
    rfl
  have hm : (fun B => ∫ z, coinDiff (firstEnvelope f O d t z) i B ∂joint n) =
      coinDiff (firstMean f O d t) i := by
    funext B
    exact integral_sub (firstEnvelope_int f O d t _) (firstEnvelope_int f O d t _)
  simp only [firstThin_eq,hi,↓reduceIte]
  rw [coinMean_average (F:=fun z => coinDiff (firstEnvelope f O d t z) i)
    (thinProb_meas le_rfl hu r) (thinProb_range le_rfl hu.1 hr)
    (fun B => (firstEnvelope_int f O d t _).sub (firstEnvelope_int f O d t _))
    (Finset.nodup_toList _) he,hm,thinProb_initial hu]

end
end Secretary.General.Forecast.Rings
