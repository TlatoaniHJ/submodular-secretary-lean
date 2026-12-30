import Secretary.RingSwitch

/-! The fixed-horizon inequality at one height. Interpolation of the
two potential bounds cancels all cumulative rank terms. -/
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

variable (H G : Items n → Items n)
variable {s t u : ℝ}

theorem owner_time (t : ℝ) : FiniteInt (fun s => ownerMean M f G s t) := by
  have hm : Measurable (fun s => ownerMean M f G (min s 1) t) := by
    have m := (mean_joint (n:=n) (fun l T =>
      ((live M f G l T).card : ℝ) + (peaks M f G l).card)).comp
      (show Measurable (fun s : ℝ => (s,t)) from measurable_id.prodMk measurable_const)
    exact m
  have hi : FiniteInt (fun s => ownerMean M f G (min s 1) t) := by
    rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span]
    apply Integrable.of_bound hm.aestronglyMeasurable ((n:ℝ) + n)
    filter_upwards with s
    refine le_trans (b:=((n:ℝ) + n) * (joint n).real Set.univ) ?_ (by simp)
    unfold ownerMean
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    have hb (S : Items n) : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add (hb _) (hb _)
  apply hi.congr
  intro s hs
  rw [uIoc_of_le span] at hs
  simp [min_eq_left hs.2]

theorem mixture_time (u t : ℝ) :
    FiniteInt (fun s => mixture M f H G s (switchMix u s) t) := by
  have hm : Measurable (switchMix u) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have he := (mixture_meas M f H G hm).comp
    (show Measurable (fun s : ℝ => (s,t)) from measurable_id.prodMk measurable_const)
  have hi : FiniteInt (fun s => mixture M f H G (min s 1) (switchMix u s) t) := by
    rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span]
    apply Integrable.of_bound he.aestronglyMeasurable ((n:ℝ) + n)
    filter_upwards with s
    apply mixture_norm
    unfold switchMix
    split <;> simp
  apply hi.congr
  intro s hs
  rw [uIoc_of_le span] at hs
  simp [min_eq_left hs.2]

theorem drift_blend (s t p : ℝ) :
    blend p (drift M f H G true t s) (drift M f H G false t s) =
      poolMean M f H G s t + cum start (rankRate M f H G t) s -
        (mixture M f H G s p t + ownerMean M f G s t) := by
  simp only [blend,drift,(potential_integral M f H G true s t).2,
    (potential_integral M f H G false s t).2,Bool.false_eq_true,↓reduceIte,mixture]
  ring

theorem drift_bound (hb : BandConditions M f H G) (h : start ≤ t) (ht : t ≤ 1)
    (hu : start ≤ u) :
    factor t * (mixture M f H G t (switchWeight u t) t + ownerMean M f G t t -
      poolMean M f H G t t) ≤ ∫ s in start..t, slopeFactor s *
        (mixture M f H G s (switchMix u s) t + ownerMean M f G s t) := by
  have hi := ((mixture_time M f H G u t).add (owner_time M f G t)).mono_set
    (on_tail le_rfl h ht)
  have hm := drift_mono M f H G hb ht
  have hx : 0 ≤ drift M f H G true t t :=
    (drift_start M f H G hb t).symm.le.trans (hm true ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h)
  have he := blend_bound (P:=fun s => poolMean M f H G s t)
    (Y:=drift M f H G false t t) hu h ht (rankRate_int M f H G t) hi hx (by
      intro s hs
      have h₁ := hm true hs ⟨h,le_rfl⟩ hs.2
      have h₂ := hm false hs ⟨h,le_rfl⟩ hs.2
      have h₃ := drift_blend M f H G s t (switchMix u s)
      unfold rankRate blend at h₃
      unfold blend
      unfold switchMix at *
      split_ifs at * <;> linarith only [h₁,h₂,h₃])
  rw [drift_blend] at he
  unfold rankRate at he
  linarith only [he]

def ownerPrice (t s : ℝ) := slopeFactor s * ownerMean M f G s t

theorem ownerPrice_int (t : ℝ) : FiniteInt (ownerPrice M f G t) :=
  weighted_int (owner_time M f G t)

theorem outer_kernel (u t : ℝ) :
    (∫ s in start..t, kernel M f H G u t s) =
      speed t * invFactor t * ∫ s in start..t,
        slopeFactor s * mixture M f H G s (switchMix u s) t := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [kernel,debit,slopeFactor]
  ring

theorem band_horizon (hb : BandConditions M f H G) (hu : start ≤ u)
    (h : start ≤ t) (ht : t ≤ 1) :
    outer M f H G u t ≤ speed t * poolMean M f H G t t - speed t * ownerMean M f G t t +
      speed t * invFactor t * ∫ s in start..t, ownerPrice M f G t s := by
  have he := drift_bound M f H G hb h ht hu
  have hs := on_tail le_rfl h ht
  have hi : IntervalIntegrable (fun s =>
      slopeFactor s * mixture M f H G s (switchMix u s) t) volume start t :=
    (weighted_int (mixture_time M f H G u t)).mono_set hs
  have hj := (ownerPrice_int M f G t).mono_set hs
  simp_rw [mul_add (slopeFactor _)] at he
  unfold ownerPrice at hj ⊢
  rw [intervalIntegral.integral_add hi hj] at he
  have hp := factor_gt h
  have hx := mul_le_mul_of_nonneg_left he
    (mul_nonneg (speed_positive h).le (show 0 ≤ invFactor t from inv_nonneg.mpr hp.le))
  rw [← mul_assoc, mul_assoc (speed t) _ (factor t),invFactor,inv_mul_cancel₀ hp.ne',mul_one] at hx
  rw [outer,initialTerm,outer_kernel]
  unfold invFactor
  linarith only [hx]

end
end Secretary.General.Forecast.Rings
