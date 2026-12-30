import Secretary.RingOrderedForecast

/-! Lower bound for the price of a unit of loss before the switch.
The derivative of the integrating factor dominates the factor itself. -/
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

theorem factor_surplus (ht : t ∈ Icc start 1) :
    prob t * factor t ≤ factor t - 1 := by
  rw [← factor_integral ht,← slope_cum ht.1 ht.2]
  refine intervalIntegral.integral_mono_on ht.1 (factor_cont.intervalIntegrable _ _)
    (slope_int.mono_set (on_tail le_rfl ht.1 ht.2)) fun s hs => ?_
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs.1).1
  have hh : 1 ≤ speed s := (one_le_inv₀ hp).mpr (hor_range hs.1).2.le
  exact le_mul_of_one_le_left (factor_gt hs.1).le hh

theorem switch_price (hu : u ∈ Ioc start 1) (hs : s ∈ Icc start u) :
    (1 - prob u)⁻¹ ≤ factor s / lambdaBar u s := by
  have hu' := factor_surplus (Ioc_subset_Icc_self hu)
  have hs' := factor_surplus (show s ∈ Icc start 1 from ⟨hs.1,hs.2.trans hu.2⟩)
  have ha : 1 ≤ (1 - prob u) * factor u := by linarith only [hu']
  have hb := mul_le_mul_of_nonneg_left ha
    ((mul_nonneg (prob_mem hs.1).1 (factor_gt hs.1).le).trans hs')
  rw [← one_div,div_le_div_iff₀ (sub_pos.mpr (prob_range hu.1).2) (lambda_gt hu.1 hs.1),
    one_mul,lambdaBar,add_comm,← le_sub_iff_add_le,div_le_iff₀ (factor_gt hu.1.le)]
  linarith only [hs',hb]

def switchBill (u : ℝ) (b : ℝ → ℝ) :=
  ∫ s in start..u, factor s * b s / lambdaBar u s

theorem switchBill_int {b : ℝ → ℝ} (hu : start < u) (hb : FiniteInt b) :
    FiniteInt (fun s => factor s * b s / lambdaBar u s) := by
  simp only [div_eq_mul_inv]
  exact (hb.continuousOn_mul factor_cont.continuousOn).mul_continuousOn
    ((lambda_cont _).inv₀ fun _ hs => (lambda_gt hu (member hs).1).ne')

theorem switchBill_mono {b c : ℝ → ℝ} (hu : u ∈ Ioc start 1)
    (hb : FiniteInt b) (hc : FiniteInt c)
    (h : b ≤ᵐ[volume.restrict (Icc start u)] c) :
    switchBill u b ≤ switchBill u c := by
  have hi := on_tail le_rfl hu.1.le hu.2
  refine intervalIntegral.integral_mono_ae_restrict hu.1.le
    ((switchBill_int hu.1 hb).mono_set hi) ((switchBill_int hu.1 hc).mono_set hi) ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s he hs
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (factor_gt hs.1).le)
    (lambda_gt hu.1 hs.1).le

theorem switchBill_discount {b c : ℝ → ℝ} (hu : u ∈ Ioc start 1)
    (hb : FiniteInt b) (hc : FiniteInt c)
    (h : b ≤ᵐ[volume.restrict (Icc start u)] c) :
    switchBill u b ≤ switchBill u c +
      (1 - prob u)⁻¹ * ((∫ s in start..u, b s) - ∫ s in start..u, c s) := by
  have hi := on_tail le_rfl hu.1.le hu.2
  have hj := (switchBill_int hu.1 hc).mono_set hi
  have hk := (hb.mono_set hi).sub (hc.mono_set hi)
  rw [switchBill,switchBill,← intervalIntegral.integral_sub (hb.mono_set hi) (hc.mono_set hi),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hj (hk.const_mul _)]
  refine intervalIntegral.integral_mono_ae_restrict hu.1.le
    ((switchBill_int hu.1 hb).mono_set hi) (hj.add (hk.const_mul _)) ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Icc] with s he hs
  have hr := mul_le_mul_of_nonpos_right (switch_price hu hs) (sub_nonpos.mpr he)
  simp only [div_eq_mul_inv] at hr ⊢
  linarith only [hr]

variable {X : Profile} {opt xi : ℝ} {b : ℝ → ℝ}

/-- The expected sample value at the initial time plus the accumulated
losses is bounded by the preload integral of the paper. -/
def preload (X : Profile) (opt u xi : ℝ) (b : ℝ → ℝ) :=
  xi + (∫ s in start..u, b s) ≤ ∫ s in start..u, factor s / factor u *
    (Enclosure.Program.potential X opt s + (speed s - 1) * (cum start X.n s + X.j s) + X.n s)

theorem switchBill_preload (hu : u ∈ Ioc start 1) (hi : Inputs X) (hb : FiniteInt b)
    (h : b ≤ᵐ[volume.restrict (Icc start u)] X.n) (hp : preload X opt u xi b) :
    switchBill u b + (1 - prob u)⁻¹ * xi ≤
      switchBill u X.n + (1 - prob u)⁻¹ * ∫ s in start..u, theta X opt u s := by
  have hs := on_tail le_rfl hu.1.le hu.2
  have he : (∫ s in start..u, theta X opt u s) + (∫ s in start..u, X.n s) =
      ∫ s in start..u, factor s / factor u *
        (Enclosure.Program.potential X opt s + (speed s - 1) *
          (cum start X.n s + X.j s) + X.n s) := by
    rw [← intervalIntegral.integral_add ((hi.theta_int opt u).mono_set hs) (hi.n.mono_set hs)]
    simp only [theta,sub_add_cancel]
  have hx := mul_le_mul_of_nonneg_left (hp.trans_eq he.symm)
    (inv_nonneg.mpr (sub_nonneg.mpr (prob_range hu.1).2.le))
  linarith only [hx,switchBill_discount hu hb hi.n h]

end
end Secretary.General.Forecast.Rings
