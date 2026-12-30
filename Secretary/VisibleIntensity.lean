import Secretary.ForecastIntegrals

/-! Visible clock intensity and the law averaged over a uniform birth. -/
open Set MeasureTheory
namespace Secretary.General.Forecast
open Combination Enclosure.Program
noncomputable section

variable {s t u b : ℝ}

theorem freeze_pos : 0 < freeze := start_lt.1.trans start_lt.2.1
theorem freeze_lt : freeze < 1 := start_lt.2.2.1.trans start_lt.2.2.2

theorem horizon_mono : Monotone horizon := fun _ _ h => min_le_min_right _ h

theorem subregion (hs : start ≤ s) (hu : u ≤ 1) (hsu : s ≤ u) : uIcc s u ⊆ region := by
  rw [region,uIcc_of_le span,uIcc_of_le hsu]
  exact Icc_subset_Icc hs hu

theorem early_speed (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ freeze) :
    (∫ y in s..u, speed y) = Real.log (factor u) - Real.log (factor s) := by
  have hs' := start_lt.1.trans_le hs
  have hu' := hs'.trans_le hsu
  have h : EqOn speed (fun y => y⁻¹) (uIoo s u) := by
    rw [uIoo_of_le hsu]
    intro y hy
    rw [speed,horizon,min_eq_left (hy.2.le.trans hu)]
  rw [intervalIntegral.integral_congr_uIoo h,integral_inv_of_pos hs' hu',factor,factor,
    ite_eq_left hu,ite_eq_left (hsu.trans hu),Real.log_div hu'.ne' hs'.ne',
    Real.log_div hu'.ne' start_lt.1.ne',Real.log_div hs'.ne' start_lt.1.ne']
  ring

theorem late_log (ht : freeze ≤ t) :
    Real.log (factor t) = Real.log (freeze/start) + (t - freeze)/freeze := by
  rcases ht.eq_or_lt with rfl|hlt
  · simp [factor]
  rw [factor,ite_eq_right hlt.not_ge,Real.log_mul (div_pos freeze_pos start_lt.1).ne'
    (Real.exp_pos _).ne',Real.log_exp]

theorem late_speed (hs : freeze ≤ s) (hsu : s ≤ u) :
    (∫ y in s..u, speed y) = Real.log (factor u) - Real.log (factor s) := by
  have h : EqOn speed (fun _ => freeze⁻¹) (uIoo s u) := by
    rw [uIoo_of_le hsu]
    intro y hy
    rw [speed,horizon,min_eq_right (hs.trans hy.1.le)]
  rw [intervalIntegral.integral_congr_uIoo h,intervalIntegral.integral_const,smul_eq_mul,
    late_log hs,late_log (hs.trans hsu)]
  ring

theorem speed_integral (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    (∫ y in s..u, speed y) = Real.log (factor u) - Real.log (factor s) := by
  rcases le_total u freeze with h|h
  · exact early_speed hs hsu h
  rcases le_total freeze s with h'|h'
  · exact late_speed h' hsu
  have hi : FiniteInt speed := speed_cont.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (subregion hs freeze_lt.le h'))
      (hi.mono_set (subregion start_lt.2.1.le hu h)),early_speed hs h' le_rfl,late_speed le_rfl h]
  ring

theorem no_point (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    Real.exp (-(∫ y in s..u, speed y)) = factor s / factor u := by
  rw [speed_integral hs hsu hu,neg_sub,Real.exp_sub,Real.exp_log (factor_gt hs),
    Real.exp_log (factor_gt (hs.trans hsu))]

def intensity (b y : ℝ) := if b ≤ horizon y then speed y else 0

/-- Conditional probability of no visible point of a Poisson clock,
expressed in terms of its integrated intensity. -/
def survival (s u b : ℝ) := Real.exp (-(∫ y in s..u, intensity b y))

theorem intensity_int (b : ℝ) : FiniteInt (intensity b) :=
  int_choose (P:=fun y => b ≤ horizon y) (measurableSet_le measurable_const horizon_meas)
    speed_cont.intervalIntegrable intervalIntegrable_const

theorem survival_mono (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    Monotone (survival s u) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  refine intervalIntegral.integral_mono_on hsu
    ((intensity_int b).mono_set (subregion hs hu hsu))
    ((intensity_int a).mono_set (subregion hs hu hsu)) ?_
  intro y hy
  have hh : 0 ≤ speed y := inv_nonneg.mpr (start_lt.1.le.trans (hor_range (hs.trans hy.1)).1)
  unfold intensity
  split_ifs <;> first | assumption | exact le_refl _ | linarith

theorem survival_visible (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1)
    (hb : b ≤ horizon s) : survival s u b = factor s / factor u := by
  rw [survival,← no_point hs hsu hu]
  have h : EqOn (intensity b) speed (uIoo s u) := by
    rw [uIoo_of_le hsu]
    exact fun _ hy => ite_eq_left (hb.trans (horizon_mono hy.1.le))
  rw [intervalIntegral.integral_congr_uIoo h]

theorem survival_invisible (hsu : s ≤ u) (hb : horizon u < b) : survival s u b = 1 := by
  have h : EqOn (intensity b) (fun _ => 0) (uIoo s u) := by
    rw [uIoo_of_le hsu]
    exact fun _ hy => ite_eq_right ((horizon_mono hy.2.le).trans_lt hb).not_ge
  simp [survival,intervalIntegral.integral_congr_uIoo h]

theorem survival_new (hs : start ≤ s) (hu : u ≤ 1)
    (hb : horizon s < b) (hb' : b ≤ horizon u) :
    survival s u b = b / start / factor u := by
  obtain ⟨hbu,hbf⟩ := le_min_iff.mp hb'
  have hsb : s ≤ b := by
    rcases min_lt_iff.mp hb with ht|ht
    · exact ht.le
    · exact (ht.not_ge hbf).elim
  have h : EqOn (intensity b) (fun _ => 0) (uIoo s b) := by
    rw [uIoo_of_le hsb]
    exact fun _ hy => ite_eq_right ((min_le_left _ _).trans_lt hy.2).not_ge
  have hi := intensity_int b
  rw [survival,← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (subregion hs (hbu.trans hu) hsb))
    (hi.mono_set (subregion (hs.trans hsb) hu hbu)),
    intervalIntegral.integral_congr_uIoo h,intervalIntegral.integral_const,smul_zero,zero_add]
  change survival b u b = _
  rw [survival_visible (hs.trans hsb) hbu hu (le_min le_rfl hbf),factor,ite_eq_left hbf]

theorem visible_mass (hs : start ≤ s) :
    (horizon s - prob s) * factor s = ((horizon s)^2 + start^2) / 2 / start := by
  have ht := start_lt.1.trans_le hs
  have ha := start_lt.1
  have hv := freeze_pos
  unfold prob factor horizon
  split_ifs with h
  · rw [min_eq_left h,earlyProb]
    field_simp
    ring
  · rw [min_eq_right (le_of_not_ge h),lateProb,neg_div,Real.exp_neg]
    field_simp
    ring

theorem survival_integral (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    (∫ b in (0:ℝ)..1, survival s u b) = lambdaBar u s := by
  have ha := start_lt.1.le.trans (hor_range hs).1
  have hb := horizon_mono hsu
  have hc := (hor_range (hs.trans hsu)).2.le
  have hi := survival_mono hs hsu hu
  have h₁ : EqOn (survival s u) (fun _ => factor s / factor u) (uIoo 0 (horizon s)) := by
    rw [uIoo_of_le ha]
    exact fun _ h => survival_visible hs hsu hu h.2.le
  have h₂ : EqOn (survival s u) (fun b => b / start / factor u)
      (uIoo (horizon s) (horizon u)) := by
    rw [uIoo_of_le hb]
    exact fun _ h => survival_new hs hu h.1 h.2.le
  have h₃ : EqOn (survival s u) (fun _ => 1) (uIoo (horizon u) 1) := by
    rw [uIoo_of_le hc]
    exact fun _ h => survival_invisible hsu h.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=horizon u)) hi.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=horizon s)) hi.intervalIntegrable,
    intervalIntegral.integral_congr_uIoo h₁,intervalIntegral.integral_congr_uIoo h₂,
    intervalIntegral.integral_congr_uIoo h₃,intervalIntegral.integral_const,
    intervalIntegral.integral_const,intervalIntegral.integral_div,
    intervalIntegral.integral_div,integral_id,smul_eq_mul,smul_eq_mul,lambdaBar]
  have hp := (factor_gt (hs.trans hsu)).ne'
  apply mul_right_cancel₀ hp
  simp only [mul_assoc,div_mul_cancel₀ _ hp,add_mul]
  linear_combination visible_mass hs - visible_mass (hs.trans hsu)

theorem ring_integral (hu : start ≤ u) (hu' : u ≤ 1) :
    (∫ b in (0:ℝ)..1, 1 - survival start u b) = prob u := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (survival_mono le_rfl hu hu').intervalIntegrable, survival_integral le_rfl hu hu',
    intervalIntegral.integral_const,smul_eq_mul,lambdaBar,prob_start]
  ring

end
end Secretary.General.Forecast
