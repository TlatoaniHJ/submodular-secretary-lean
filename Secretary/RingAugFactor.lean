import Secretary.RingAugBounds

/-! Weight of the constant term in the ordered forecast. -/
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

variable {t : ℝ}

theorem factor_early_integral (ht : start ≤ t) (hu : t ≤ freeze) :
    (∫ y in start..t, factor y) = (t^2 - start^2) / 2 / start := by
  have e : EqOn factor (fun y => y / start) (uIcc start t) := by
    rw [uIcc_of_le ht]
    exact fun y hy => ite_eq_left (hy.2.trans hu)
  rw [intervalIntegral.integral_congr e,intervalIntegral.integral_div,integral_id]

theorem factor_integral (ht : t ∈ Icc start 1) :
    (∫ y in start..t, factor y) = prob t * factor t := by
  have h := visible_mass ht.1
  rcases le_total t freeze with hu|hu
  · rw [factor_early_integral ht.1 hu]
    rw [horizon,min_eq_left hu,factor,ite_eq_left hu] at h
    rw [factor,ite_eq_left hu]
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have he : (∫ y in freeze..t, factor y) = freeze * (factor t - factor freeze) := by
    rw [← slope_tail start_lt.2.1.le hu ht.2,tail,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro y hy
    dsimp only
    rw [slopeFactor,speed,horizon,min_eq_right hy.1,← mul_assoc,
      mul_inv_cancel₀ freeze_pos.ne',one_mul]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (factor_cont.intervalIntegrable start freeze) (factor_cont.intervalIntegrable freeze t),
    he,factor_early_integral start_lt.2.1.le le_rfl,
    show factor freeze = freeze / start by simp [factor]]
  rw [horizon,min_eq_right hu] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- A different correction is available for the entire interval than
for its suffixes. Only the latter corrections enter the integral. -/
theorem factor_corrected {P B b : ℝ → ℝ} {X C : ℝ} (ht : t ∈ Icc start 1)
    (hp : FiniteInt P) (hB : FiniteInt B) (hb : FiniteInt b)
    (h : ∀ s ∈ Icc start t, P s - B s ≤ P t - B t +
      (∫ y in s..t, speed y * P y) + ∫ y in s..t, b y)
    (hx : X ≤ P t - C + (∫ y in start..t, speed y * P y) + ∫ y in start..t, b y) :
    X ≤ factor t * (P t - B t) + (B t - C) +
      (∫ y in start..t, factor y * (speed y * B y)) + ∫ y in start..t, factor y * b y := by
  have h₁ := hp.continuousOn_mul speed_cont
  have h₂ := hB.continuousOn_mul speed_cont
  have he (s : ℝ) (hs : s ∈ Icc start t) :
      (∫ y in s..t, speed y * (P y - B y)) + (∫ y in s..t, speed y * B y + b y) =
        (∫ y in s..t, speed y * P y) + ∫ y in s..t, b y := by
    have hst := on_tail hs.1 hs.2 ht.2
    simp only [mul_sub]
    rw [intervalIntegral.integral_sub (h₁.mono_set hst) (h₂.mono_set hst),
      intervalIntegral.integral_add (h₂.mono_set hst) (hb.mono_set hst)]
    ring
  have h₃ := factor_loss_from (P:=fun y => P y - B y) (b:=fun y => speed y * B y + b y)
    (X:=X - (B t - C)) ht ((hp.sub hB).continuousOn_mul speed_cont) (h₂.add hb)
    (fun s hs => by linarith only [he s hs,h s hs])
    (by linarith only [he start ⟨le_rfl,ht.1⟩,hx])
  have hj := on_tail le_rfl ht.1 ht.2
  simp only [mul_add] at h₃
  rw [intervalIntegral.integral_add ((h₂.mono_set hj).continuousOn_mul factor_cont.continuousOn)
    ((hb.mono_set hj).continuousOn_mul factor_cont.continuousOn)] at h₃
  linarith only [h₃]

end
end Secretary.General.Forecast.Rings
