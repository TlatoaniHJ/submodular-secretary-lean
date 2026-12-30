import Secretary.RingSwitchPrice

/-! The last step of the thinned and sample forecasts, given the
switch inequality and the respective initial-value inequalities. -/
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

variable {X : Profile} {opt t xi L : ℝ} {b : ℝ → ℝ} {i : Kind}

def switchDelta (X : Profile) (t s : ℝ) :=
  X.n s + X.g s + (speed s - speed t) * (cum start X.g s - cum start X.n s)

def lateBill (X : Profile) (i : Kind) (t : ℝ) :=
  ∫ s in day i.switch..t, growth i s * switchDelta X t s

def SwitchRow (X : Profile) (i : Kind) (t L : ℝ) (b : ℝ → ℝ) :=
  L ≤ growth i t * X.g t + switchBill (day i.switch) b + lateBill X i t

theorem lossCharge_eq (X : Profile) (i : Kind) (t : ℝ) :
    lossCharge X i t = lateBill X i t / growth i t := by
  rw [lateBill,← intervalIntegral.integral_div,lossCharge]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [switchDelta,div_mul_eq_mul_div]

theorem thin_of_switch (ht : day Kind.thinned.switch ≤ t) (hi : Inputs X)
    (hb : FiniteInt b) (h : b ≤ᵐ[volume.restrict (Icc start (day Kind.thinned.switch))] X.n)
    (hr : SwitchRow X .thinned t L b)
    (hl : (1 - prob t) * opt - prob t * X.z ≤ L) :
    thinnedForecast X opt t := by
  have hu : day Kind.thinned.switch ∈ Ioc start 1 := switch_range _
  have he := switchBill_mono hu hb hi.n h
  have hg := growth_gt Kind.thinned (hu.1.le.trans ht)
  rw [thinnedForecast,lossCharge_eq]
  change _ ≤ X.g t + switchBill _ _ / growth .thinned t + _
  field_simp
  unfold SwitchRow at hr
  linarith only [hl,hr,he]

theorem sample_of_switch (ht : day i.switch ≤ t) (hi : Inputs X)
    (hb : FiniteInt b) (h : b ≤ᵐ[volume.restrict (Icc start (day i.switch))] X.n)
    (hr : SwitchRow X i t L b) (hp : preload X opt (day i.switch) xi b)
    (hl : (1 - prob t) * opt ≤ (1 - prob (day i.switch)) * L + xi) :
    sampleForecast X opt i t := by
  have hu : day i.switch ∈ Ioc start 1 := switch_range _
  have he := switchBill_preload hu hi hb h hp
  have hg := growth_gt i (hu.1.le.trans ht)
  have ha := sub_pos.mpr (prob_range hu.1).2
  have hx := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr ha.le)
  rw [mul_add,← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hx
  rw [sampleForecast,lossCharge_eq,sampleCharge,div_mul_eq_mul_div,div_le_iff₀ hg]
  change _ ≤ (X.g t + switchBill (day i.switch) X.n / growth i t + _ + _) * growth i t
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ hg.ne',div_mul_cancel₀ _ hg.ne',
    div_mul_cancel₀ _ hg.ne']
  unfold SwitchRow at hr
  linarith only [hx,hr,he]

end
end Secretary.General.Forecast.Rings
