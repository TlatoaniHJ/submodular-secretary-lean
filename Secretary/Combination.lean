import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Final analytic estimate in mg:lem:combine. The second mean value
theorem handles the two monotone factors even when they have jumps. -/
open MeasureTheory Set
namespace Secretary.General.Combination
noncomputable section

variable {a b e : ℝ} {w f : ℝ → ℝ}

theorem prefix_weight (hab : a ≤ b) (hm : AntitoneOn f (Icc a b)) (hf : 0 ≤ f b)
    (hi : IntervalIntegrable f volume a b) (hw : IntervalIntegrable w volume a b)
    (hp : IntervalIntegrable (fun x => f x * w x) volume a b)
    (hb : ∀ x ∈ Icc a b, (∫ s in a..x, w s) ≤ e * (x-a)) :
    (∫ s in a..b, f s * w s) ≤ e * (∫ s in a..b, f s) := by
  obtain ⟨x,hx,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hab hf hm (hw.sub (intervalIntegrable_const (c := e)))
  have ht : IntervalIntegrable w volume a x :=
    hw.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
  simp only [mul_sub,intervalIntegral.integral_sub hp (hi.mul_const e),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_sub ht intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul] at he
  have hn : 0 ≤ f a := hf.trans (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  have hs := mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hb x hx))
  linarith only [hs,he]

theorem suffix_weight (hab : a ≤ b) (hm : MonotoneOn f (Icc a b)) (hf : 0 ≤ f a)
    (hw : IntervalIntegrable w volume a b)
    (hb : ∀ x ∈ Icc a b, (∫ s in x..b, w s) ≤ e) :
    (∫ s in a..b, f s * w s) ≤ e * f b := by
  obtain ⟨x,hx,he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab hf hm hw
  rw [he,mul_comm e]
  exact mul_le_mul_of_nonneg_left (hb x hx) (hf.trans (hm
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab))

/-- Coefficients after reversing the integrals in the weighted inequalities. -/
structure Weights where
  g : ℝ → ℝ
  n : ℝ → ℝ
  v : ℝ → ℝ
  phi : ℝ → ℝ
  j : ℝ → ℝ
  z : ℝ
  rhs : ℝ

/-- Sufficient bounds for the dual coefficients, allowing slack in each
integral estimate. Only the G and N coefficients need a pointwise upper bound. -/
structure Control (a b : ℝ) (W : Weights) where
  eG : ℝ
  eP : ℝ
  eJ : ℝ
  eV : ℝ
  ep : 0 ≤ eP
  ej : 0 ≤ eJ
  phi : IntervalIntegrable W.phi volume a b
  j : IntervalIntegrable W.j volume a b
  v : IntervalIntegrable (fun t => max 0 (W.v t)) volume a b
  rate : ∀ᵐ t ∂volume.restrict (Icc a b), W.g t ≤ eG ∧ W.g t + W.n t ≤ eG
  left : ∀ x ∈ Icc a b, (∫ s in a..x, W.phi s) ≤ eP * (x-a)
  right : ∀ x ∈ Icc a b, (∫ s in x..b, W.j s) ≤ eJ
  excess : (∫ s in a..b, max 0 (W.v s)) ≤ eV

structure Profile where
  g : ℝ → ℝ
  n : ℝ → ℝ
  v : ℝ → ℝ
  phi : ℝ → ℝ
  j : ℝ → ℝ
  z : ℝ

variable {W : Weights} {X : Profile} {opt G : ℝ}

structure Bounds (a b opt G : ℝ) (X : Profile) : Prop where
  positive : 0 ≤ opt
  total : (∫ t in a..b, X.g t) = G
  gain : IntervalIntegrable X.g volume a b
  rates : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ X.n t ∧ X.n t ≤ X.g t
  residual : AntitoneOn X.phi (Icc a b)
  nonneg : 0 ≤ X.phi b
  phi : IntervalIntegrable X.phi volume a b
  budget : (∫ t in a..b, X.phi t) ≤ 3*G
  increasing : MonotoneOn X.j (Icc a b)
  lower : 0 ≤ X.j a
  upper : X.j b ≤ G
  slack : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ X.v t ∧ X.v t ≤ 2*opt
  star : 0 ≤ X.z ∧ X.z ≤ opt

def rates (W : Weights) (X : Profile) (t : ℝ) := X.g t * W.g t + X.n t * W.n t

structure Weighted (a b opt : ℝ) (W : Weights) (X : Profile) : Prop where
  gain : IntervalIntegrable (rates W X) volume a b
  excess : IntervalIntegrable (fun t => X.v t * W.v t) volume a b
  residual : IntervalIntegrable (fun t => X.phi t * W.phi t) volume a b
  price : IntervalIntegrable (fun t => X.j t * W.j t) volume a b
  combined : W.rhs * opt ≤
    (∫ t in a..b, rates W X t + X.v t * W.v t + X.phi t * W.phi t + X.j t * W.j t) +
      X.z * W.z

theorem gain_bound (hab : a ≤ b) (C : Control a b W) (u : Bounds a b opt G X)
    (h : Weighted a b opt W X) : (∫ t in a..b, rates W X t) ≤ C.eG * G := by
  rw [← u.total,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict hab h.gain (u.gain.const_mul _)
  filter_upwards [C.rate,u.rates] with t ht hx
  change rates W X t ≤ C.eG * X.g t
  unfold rates
  linarith only [mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hx.2),
    mul_le_mul_of_nonneg_left ht.2 hx.1]

theorem excess_bound (hab : a ≤ b) (C : Control a b W) (u : Bounds a b opt G X)
    (h : Weighted a b opt W X) :
    (∫ t in a..b, X.v t * W.v t) ≤ (2*opt) * C.eV := by
  apply le_trans _ (mul_le_mul_of_nonneg_left C.excess (mul_nonneg (by norm_num) u.positive))
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_ae_restrict hab h.excess (C.v.const_mul _)
  filter_upwards [u.slack] with t ht
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1).trans
    (mul_le_mul_of_nonneg_right ht.2 (le_max_left _ _))

theorem combination (hab : a ≤ b) (C : Control a b W) (u : Bounds a b opt G X)
    (h : Weighted a b opt W X) :
    (W.rhs - 2*C.eV - max 0 W.z) * opt ≤ (C.eG + 3*C.eP + C.eJ) * G := by
  have hp := (prefix_weight hab u.residual u.nonneg u.phi C.phi h.residual C.left).trans
    (mul_le_mul_of_nonneg_left u.budget C.ep)
  have hj := (suffix_weight hab u.increasing u.lower C.j C.right).trans
    (mul_le_mul_of_nonneg_left u.upper C.ej)
  have hz : X.z * W.z ≤ opt * max 0 W.z :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) u.star.1).trans
      (mul_le_mul_of_nonneg_right u.star.2 (le_max_left _ _))
  have he := h.combined
  rw [intervalIntegral.integral_add ((h.gain.add h.excess).add h.residual) h.price,
    intervalIntegral.integral_add (h.gain.add h.excess) h.residual,
    intervalIntegral.integral_add h.gain h.excess] at he
  linarith only [he,hp,hj,hz,gain_bound hab C u h,excess_bound hab C u h]

theorem ratio (hab : a ≤ b) (C : Control a b W) (u : Bounds a b opt G X)
    (h : Weighted a b opt W X) (hp : 0 < C.eG + 3*C.eP + C.eJ)
    (hc : 0.28121 * (C.eG + 3*C.eP + C.eJ) ≤ W.rhs - 2*C.eV - max 0 W.z) :
    0.28121 * opt ≤ G := by
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,mul_comm _ (0.28121:ℝ)]
  exact (mul_le_mul_of_nonneg_right hc u.positive).trans (combination hab C u h)

end
end Secretary.General.Combination
