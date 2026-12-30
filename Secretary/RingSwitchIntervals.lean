import Secretary.RingSwitchRow

/-! The integrating factor after a forecast switch. The final-interval
form avoids differentiability assumptions on the mean extension value. -/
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

variable {s t u : ℝ} {i : Kind}

def lateSlope (i : Kind) (s : ℝ) := (speed s - 1) * growth i s

theorem lateSlope_int (i : Kind) : FiniteInt (lateSlope i) :=
  ((speed_cont.sub continuousOn_const).mul (growth_cont i).continuousOn).intervalIntegrable

theorem growth_tail (hu : day i.switch ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    tail t (lateSlope i) s = growth i t - growth i s := by
  have hs := (switch_range i).1.le.trans hu
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    (growth_cont i).continuousOn ?_ ((lateSlope_int i).mono_set (on_tail hs h ht))
  intro x hx
  have hy := hu.trans_lt hx.1
  have hd := (factor_derivative (hs.trans hx.1.le)).mul
    (((hasDerivAt_id' x).const_sub (day i.switch)).exp)
  have he : growth i =ᶠ[nhds x] (fun y => factor y * Real.exp (day i.switch - y)) := by
    filter_upwards [Ioi_mem_nhds hy] with y h
    exact ite_eq_left (le_of_lt h)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have ha : lateSlope i x = speed x * factor x * Real.exp (day i.switch - x) +
      factor x * (Real.exp (day i.switch - x) * (-1)) := by
    rw [lateSlope,growth,ite_eq_left hy.le]
    ring
  rw [ha]
  exact hd

theorem late_factor_bound {P b : ℝ → ℝ} (hu : day i.switch ≤ u) (h : u ≤ t) (ht : t ≤ 1)
    (hp : FiniteInt P) (hb : FiniteInt b)
    (hx : ∀ s ∈ Icc u t, P s ≤ P t + ∫ y in s..t, ((speed y - 1) * P y + b y)) :
    growth i u * P u ≤ growth i t * P t + ∫ y in u..t, growth i y * b y := by
  let q := fun y => (speed y - 1) * P y + b y
  let C := cum u q
  have hs := (switch_range i).1.le.trans hu
  have sub := on_tail hs h ht
  have hq : FiniteInt q := (hp.continuousOn_mul (speed_cont.sub continuousOn_const)).add hb
  have hw := (lateSlope_int i).mono_set sub
  obtain ⟨ha,_,he⟩ := reverse_price h hw (hq.mono_set sub)
  have hp' : IntervalIntegrable (fun y => lateSlope i y * P y) volume u t := (hp.mono_set sub).continuousOn_mul
    (((speed_cont.sub (continuousOn_const (c:=(1:ℝ)))).mul (growth_cont i).continuousOn).mono sub)
  have hl : (∫ y in u..t, lateSlope i y * P y + lateSlope i y * C y) ≤
      ∫ y in u..t, lateSlope i y * (P t + C t) := by
    refine intervalIntegral.integral_mono_on h (hp'.add ha) (hw.mul_const _) fun y hy => ?_
    rw [← mul_add]
    have hu' : 0 < horizon y := start_lt.1.trans_le (hor_range (hs.trans hy.1)).1
    have hy' : 1 ≤ speed y := (one_le_inv₀ hu').mpr (hor_range (hs.trans hy.1)).2.le
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hy')
      (growth_gt i (hs.trans hy.1)).le)
    have had := intervalIntegral.integral_add_adjacent_intervals
      (hq.mono_set (on_tail hs hy.1 (hy.2.trans ht)))
      (hq.mono_set (on_tail (hs.trans hy.1) hy.2 ht))
    change P y + (∫ x in u..y, q x) ≤ P t + ∫ x in u..t, q x
    rw [← had,add_comm (∫ x in u..y, q x),← add_assoc]
    exact add_le_add (hx y hy) le_rfl
  have hm : (∫ y in u..t, q y * tail t (lateSlope i) y) =
      C t * growth i t - ((∫ y in u..t, lateSlope i y * P y) +
        (∫ y in u..t, growth i y * b y)) := by
    have hj := (hb.mono_set sub).continuousOn_mul (growth_cont i).continuousOn
    change (∫ y in u..t, q y * tail t (lateSlope i) y) =
      (∫ y in u..t, q y) * growth i t - _
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add hp' hj,
      ← intervalIntegral.integral_sub ((hq.mono_set sub).mul_const _) (hp'.add hj)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro y hy
    simp only [growth_tail (hu.trans hy.1) hy.2 ht,q,lateSlope]
    ring
  have ht' : (∫ y in u..t, lateSlope i y) = growth i t - growth i u := growth_tail hu h ht
  change IntervalIntegrable (fun y => lateSlope i y * C y) volume u t at ha
  change (∫ y in u..t, lateSlope i y * C y) = _ at he
  rw [intervalIntegral.integral_add hp' ha,intervalIntegral.integral_mul_const,ht',he,hm] at hl
  have hl' : P u ≤ P t + C t := hx u ⟨le_rfl,h⟩
  linarith only [hl,mul_le_mul_of_nonneg_left hl' (growth_gt i hs).le]

theorem switchDelta_int {X : Profile} (hi : Inputs X) (t : ℝ) :
    FiniteInt (switchDelta X t) :=
  (hi.n.add hi.g).add (((speed_cont.sub continuousOn_const).mul
    ((cum_cont hi.g).sub (cum_cont hi.n))).intervalIntegrable)

/-- The common switch row follows from bounds on the pre-switch and
post-switch changes of the same extension and the diagonal comparison. -/
theorem switchRow_of_intervals {X : Profile} {P b : ℝ → ℝ}
    (hu : day i.switch ≤ t) (ht : t ≤ 1) (hi : Inputs X) (hp : FiniteInt P)
    (hb : FiniteInt b) (hd : P t ≤ X.g t)
    (h₁ : ∀ s ∈ Icc start (day i.switch), P s ≤ P (day i.switch) +
      (∫ y in s..day i.switch, speed y * P y) +
      ∫ y in s..day i.switch, b y / lambdaBar (day i.switch) y)
    (h₂ : ∀ s ∈ Icc (day i.switch) t,
      P s ≤ P t + ∫ y in s..t, ((speed y - 1) * P y + switchDelta X t y)) :
    SwitchRow X i t (P start) b := by
  obtain ⟨ha,hc⟩ := switch_range i
  have he : FiniteInt (fun y => b y / lambdaBar (day i.switch) y) := by
    simp only [div_eq_mul_inv]
    exact hb.mul_continuousOn ((lambda_cont _).inv₀ fun _ hy => (lambda_gt ha (member hy).1).ne')
  have h₃ := factor_loss (P:=P) ⟨ha.le,hc⟩ (hp.continuousOn_mul speed_cont) he h₁
  simp only [← mul_div_assoc] at h₃
  have h₄ := late_factor_bound le_rfl hu ht hp (switchDelta_int hi t) h₂
  rw [show growth i (day i.switch) = factor (day i.switch) by simp [growth]] at h₄
  unfold SwitchRow switchBill lateBill
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hd (growth_gt i (ha.le.trans hu)).le]

end
end Secretary.General.Forecast.Rings
