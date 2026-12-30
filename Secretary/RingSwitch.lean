import Secretary.RingDrift

/-! Weight of the two scans at the switch. The unit mass at the
initial time is assigned to the retained scan. -/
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

variable {s t u : ℝ}

def slopeFactor (s : ℝ) := speed s * factor s

theorem slope_int : FiniteInt slopeFactor :=
  (speed_cont.mul factor_cont.continuousOn).intervalIntegrable

theorem slope_tail (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    tail t slopeFactor s = factor t - factor s := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
    (slope_int.mono_set (on_tail hs h ht))
  intro y hy
  rw [uIcc_of_le h] at hy
  exact factor_derivative (hs.trans hy.1)

theorem slope_cum (h : start ≤ t) (ht : t ≤ 1) :
    (∫ s in start..t, slopeFactor s) = factor t - 1 := by
  have he : factor start = 1 := by
    rw [factor,ite_eq_left start_lt.2.1.le,div_self start_lt.1.ne']
  exact (slope_tail le_rfl h ht).trans (by rw [he])

theorem switch_mass (hu : start ≤ u) (h : start ≤ t) (ht : t ≤ 1) :
    IntervalIntegrable (fun s => slopeFactor s * switchMix u s) volume start t ∧
      (∫ s in start..t, slopeFactor s * switchMix u s) =
        factor t * switchWeight u t - 1 := by
  have hi := slope_int.mono_set (on_tail le_rfl h ht)
  have hm : Measurable (switchMix u) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h] at hi ⊢
    refine Integrable.mul_bdd hi hm.aestronglyMeasurable (c:=1) ?_
    filter_upwards with s
    unfold switchMix
    split <;> simp
  have he : (∫ s in start..t, slopeFactor s * switchMix u s) =
      ∫ s in start..t, (Iic u).indicator slopeFactor s := by
    have hn : ∀ᵐ s ∂volume, s ≠ u := by simp [ae_iff]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hn] with s hs _
    rcases lt_or_gt_of_ne hs with hy|hy
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hy.le),switchMix,ite_eq_left hy,mul_one]
    rw [Set.indicator_of_notMem (show s ∉ Iic u from hy.not_ge),switchMix,
      ite_eq_right hy.not_gt,mul_zero]
  rw [he,intervalIntegral.integral_of_le h,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,Set.inter_comm,Set.Ioc_inter_Iic,
    ← intervalIntegral.integral_of_le (le_min h hu),slope_cum (le_min h hu) ((min_le_left _ _).trans ht)]
  unfold switchWeight
  split
  next hy => rw [min_eq_left hy.le,mul_one]
  next hy =>
    rw [min_eq_right (le_of_not_gt hy),invFactor,mul_left_comm,
      mul_inv_cancel₀ (factor_gt h).ne',mul_one]

def blend (p X Y : ℝ) := p * X + (1 - p) * Y

theorem blend_mass (hu : start ≤ u) (h : start ≤ t) (ht : t ≤ 1) (X Y : ℝ) :
    IntervalIntegrable (fun s => slopeFactor s * blend (switchMix u s) X Y) volume start t ∧
      (∫ s in start..t, slopeFactor s * blend (switchMix u s) X Y) =
        factor t * blend (switchWeight u t) X Y - X := by
  obtain ⟨hi,he⟩ := switch_mass hu h ht
  have hj := slope_int.mono_set (on_tail le_rfl h ht)
  have hb : (fun s => slopeFactor s * blend (switchMix u s) X Y) =
      fun s => slopeFactor s * switchMix u s * (X - Y) + slopeFactor s * Y := by
    ext s
    unfold blend
    ring
  rw [hb]
  refine ⟨(hi.mul_const _).add (hj.mul_const _),?_⟩
  rw [intervalIntegral.integral_add (hi.mul_const _) (hj.mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const,he,slope_cum h ht,blend]
  ring

theorem slope_budget {P : ℝ → ℝ} (h : start ≤ t) (ht : t ≤ 1)
    (hi : FiniteInt (fun s => speed s * P s)) :
    let R := cum start (fun s => speed s * P s)
    IntervalIntegrable (fun s => slopeFactor s * (P s + R s)) volume start t ∧
      (∫ s in start..t, slopeFactor s * (P s + R s)) = factor t * R t := by
  have hs := on_tail le_rfl h ht
  have hj := hi.mono_set hs
  obtain ⟨ha,hb,he⟩ := reverse_price h (slope_int.mono_set hs) hj
  have hk := (hj.mul_const (factor t)).sub hb
  have he' : (fun s => slopeFactor s * P s) =ᵐ[volume.restrict (uIoc start t)]
      fun s => speed s * P s * factor t - speed s * P s * tail t slopeFactor s := by
    rw [uIoc_of_le h]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [slope_tail hs.1.le hs.2 ht,slopeFactor]
    ring
  have hl := hk.congr_ae he'.symm
  dsimp only
  simp_rw [mul_add (slopeFactor _)]
  refine ⟨hl.add ha,?_⟩
  rw [intervalIntegral.integral_add hl ha,intervalIntegral.integral_congr_ae_restrict he',
    intervalIntegral.integral_sub (hj.mul_const _) hb,intervalIntegral.integral_mul_const,he,
    sub_add_cancel,mul_comm]
  rfl

/-- Integrate the two monotonicity comparisons, with the retained
potential nonnegative at the final time. -/
theorem blend_bound {P J : ℝ → ℝ} {X Y : ℝ} (hu : start ≤ u) (h : start ≤ t) (ht : t ≤ 1)
    (hi : FiniteInt (fun s => speed s * P s))
    (hj : IntervalIntegrable J volume start t) (hx : 0 ≤ X)
    (hb : ∀ s ∈ Icc start t, P s + cum start (fun y => speed y * P y) s ≤
      J s + blend (switchMix u s) X Y) :
    factor t * cum start (fun y => speed y * P y) t ≤
      (∫ s in start..t, slopeFactor s * J s) + factor t * blend (switchWeight u t) X Y := by
  obtain ⟨ha,he⟩ := slope_budget h ht hi
  obtain ⟨hk,hw⟩ := blend_mass hu h ht X Y
  have hc := hj.continuousOn_mul
    ((speed_cont.mul factor_cont.continuousOn).mono (on_tail le_rfl h ht))
  have hle := intervalIntegral.integral_mono_on h ha (hc.add hk) (by
    intro s hs
    have hp : 0 ≤ slopeFactor s := mul_nonneg (speed_positive hs.1).le (factor_gt hs.1).le
    exact (mul_le_mul_of_nonneg_left (hb s hs) hp).trans_eq (mul_add _ _ _))
  rw [he,intervalIntegral.integral_add hc hk,hw] at hle
  exact hle.trans (add_le_add_right (sub_le_self _ hx) _)

end
end Secretary.General.Forecast.Rings
