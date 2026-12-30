import Secretary.Scalar
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Pointwise bounds for the explicit coefficients of the truncated horizon.
A cubic lower bound on exp m treats both branches without a derivative test. -/
namespace Secretary.Payments.Weight
open Arrival
noncomputable section

def b : ℝ := 4/5
def ε : ℝ := 1/25
def L (s : ℝ) := Real.log (1/s)
def m (s : ℝ) := Real.log (b/s)
def x₀ : ℝ := Real.sqrt 3 - 1
def c₀ := 1 - (2+x₀) * Real.exp (-x₀)
def ζ (s : ℝ) := L s - (L s)^2/2
def κ (s : ℝ) := if s ≤ b then
  1 - m s + s * min 0 (m s + (m s)^2/2 - 1) else 0
def φ (s : ℝ) := if s ≤ b then
  1 - (m s)^2/2 - gamma s + min (b - s*(2+m s)) (b*c₀) else -gamma s

theorem p_upper : cutoff < 46/125 :=
  (div_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])

theorem pb : cutoff < b := by unfold b; linarith [p_upper]
theorem b1 : b < 1 := by norm_num [b]
theorem b_pos : 0 < b := by norm_num [b]

theorem log_bounds : 2231/10000 < L b ∧ L b < 2232/10000 := by
  have h0 : (0 : ℝ) ≤ 1/9 := by norm_num
  have h1 : (1 : ℝ)/9 < 1 := by norm_num
  have hl := Real.sum_range_le_log_div h0 h1 3
  have hu := Real.log_div_le_sum_range_add h0 h1 3
  rw [show L b = Real.log ((1+1/9)/(1-1/9)) by norm_num [L,b]]
  norm_num [Finset.sum_range_succ] at hl hu
  constructor <;> linarith

theorem cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x^2/2 + x^3/6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem branch : -(1:ℝ)/3 ≤ c₀ := by
  have h : 18/25 ≤ x₀ := by
    unfold x₀
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg (3:ℝ)]
  have h' : 0 ≤ x₀ := by linarith
  have h2 := mul_le_mul_of_nonneg_right h h'
  have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg x₀)
  unfold c₀
  rw [Real.exp_neg,← div_eq_mul_inv]
  have hh : (2+x₀) / Real.exp x₀ ≤ 4/3 := by
    apply (div_le_iff₀ (Real.exp_pos x₀)).mpr
    linarith [cubic h']
  linarith

theorem L_bounds {s : ℝ} (hs : cutoff ≤ s) (hu : s ≤ 1) : 0 ≤ L s ∧ L s ≤ 1 := by
  have hpos := cutoff_bounds.1.trans_le hs
  refine ⟨Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa)), ?_⟩
  apply (Real.log_le_iff_le_exp (one_div_pos.mpr hpos)).mpr
  exact (div_le_iff₀ hpos).mpr (by
    rw [mul_comm]
    exact (div_le_iff₀ (Real.exp_pos _)).mp hs)

theorem gamma_upper {s : ℝ} (hs : 0 < s) : gamma s ≤ cutoff := by
  have h := Real.log_le_sub_one_of_pos (div_pos cutoff_bounds.1 hs)
  rw [Real.log_div cutoff_bounds.1.ne' hs.ne',
    show Real.log cutoff = -1 by simp [cutoff,one_div]] at h
  unfold gamma
  rw [one_div, Real.log_inv, mul_comm]
  apply (le_div_iff₀ hs).mp
  linarith

private theorem polynomial {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 78/100) :
    b * (2 + 2*x + 2232/10000) ≤
      (1 + b - x^2/2 - ε*(1+x) + b*(2231/10000)^2/2) *
        (1 + x + x^2/2 + x^3/6) := by
  have h2 := mul_le_mul_of_nonneg_right hx' hx
  have h3 := mul_le_mul_of_nonneg_right hx' (sq_nonneg x)
  have h4 := mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 3)
  have h5 := mul_le_mul_of_nonneg_right hx' (pow_nonneg hx 4)
  unfold b ε
  linarith only [hx,h2,h3,h4,h5]

theorem early {s : ℝ} (hs : cutoff ≤ s) (hu : s ≤ b) :
    ε ≤ κ s ∧ ε * (1 + m s) - b * (L b)^2 / 2 ≤ φ s := by
  have hpos := cutoff_bounds.1.trans_le hs
  have hl : L s = m s + L b := by
    unfold m L
    rw [← Real.log_mul (div_pos b_pos hpos).ne' (one_div_pos.mpr b_pos).ne']
    congr 1
    field_simp [b_pos.ne']
  have h0 : 0 ≤ m s := Real.log_nonneg ((le_div_iff₀ hpos).mpr (by simpa))
  obtain ⟨lo,hi⟩ := log_bounds
  have hlim : m s ≤ 78/100 := by linarith [(L_bounds hs (hu.trans b1.le)).2]
  have hsq : (m s)^2 ≤ (78/100)^2 := by gcongr
  have hsL : (2231/10000)^2 ≤ (L b)^2 := by gcongr
  simp only [κ,φ,hu,ite_true]
  constructor
  · have hmin : m s - 1 ≤ min 0 (m s + (m s)^2/2 - 1) :=
      le_min (by linarith) (by linarith [sq_nonneg (m s)])
    have hh := mul_le_mul_of_nonneg_left hmin hpos.le
    have hb := mul_le_mul_of_nonpos_right hu (show m s - 1 ≤ 0 by linarith)
    unfold b at hb
    unfold ε
    linarith
  · rw [← sub_le_iff_le_add']
    apply le_min
    · have hexp : s * (1 + m s + (m s)^2/2 + (m s)^3/6) ≤ b := by
        apply (mul_le_mul_of_nonneg_left (cubic h0) hpos.le).trans
        rw [m,Real.exp_log (div_pos b_pos hpos),mul_div_cancel₀ _ hpos.ne']
      have hm := polynomial h0 hlim
      have hfac : 0 ≤ 1 + b - (m s)^2/2 - ε*(1+m s) + b*(2231/10000)^2/2 := by
        unfold ε b
        linarith
      have H := mul_le_mul_of_nonneg_left hm hpos.le
      have H2 := mul_le_mul_of_nonneg_left hexp hfac
      have H' : s * (2 + 2*m s + 2232/10000) ≤
          1 + b - (m s)^2/2 - ε*(1+m s) + b*(2231/10000)^2/2 := by
        apply (mul_le_mul_iff_right₀ b_pos).mp
        linarith only [H,H2]
      rw [show gamma s = s * (m s + L b) from congrArg (s * ·) hl]
      linarith only [H',mul_le_mul_of_nonneg_left hi.le hpos.le,
        mul_le_mul_of_nonneg_left hsL b_pos.le]
    · have hgam := (gamma_upper hpos).trans p_upper.le
      unfold b at hsL
      unfold b ε
      linarith only [hlim,hsq,hsL,hgam,branch]

end
end Secretary.Payments.Weight
