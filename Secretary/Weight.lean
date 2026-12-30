import Secretary.Coefficients
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Proof of the weight function lemma for b = 4/5. -/
namespace Secretary.Payments.Weight
open Set MeasureTheory Arrival
noncomputable section

def d (s : ℝ) : ℝ := if s ≤ b then ε else -s * ζ s
def ψ (s : ℝ) : ℝ := ∫ t in cutoff..s, d t

theorem derivL {x : ℝ} (hx : 0 < x) : HasDerivAt L (-(1/x)) x := by
  simp only [one_div,show L = fun t => -Real.log t by ext; simp [L,one_div]]
  exact (Real.hasDerivAt_log hx.ne').neg

theorem contζ {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ContinuousOn ζ (uIcc u v) := by
  have hl : ContinuousOn L (uIcc u v) := by
    intro x hx
    exact (derivL ((lt_min hu hv).trans_le hx.1)).continuousAt.continuousWithinAt
  exact hl.sub ((hl.pow 2).div_const _)

theorem ζ_nonneg {s : ℝ} (hs : cutoff ≤ s) (ht : s ≤ 1) : 0 ≤ ζ s := by
  obtain ⟨h0,h1⟩ := L_bounds hs ht
  unfold ζ
  nlinarith

theorem first_int {u v : ℝ} (h : u ≤ v) (hv : v ≤ b) :
    IntervalIntegrable d volume u v := by
  apply (intervalIntegrable_const (c := ε)).congr_uIoo
  rw [uIoo_of_le h]
  exact fun x hx => (ite_eq_left (hx.2.le.trans hv) : d x = ε).symm

theorem last_int {u v : ℝ} (hu : b ≤ u) (h : u ≤ v) :
    IntervalIntegrable d volume u v := by
  have hp := b_pos.trans_le hu
  have hc : ContinuousOn (fun s : ℝ => -s * ζ s) (uIcc u v) :=
    continuousOn_id.neg.mul (contζ hp (hp.trans_le h))
  apply hc.intervalIntegrable.congr_uIoo
  rw [uIoo_of_le h]
  intro x hx
  exact (ite_eq_right (hu.trans_lt hx.1).not_ge : d x = -x * ζ x).symm

theorem d_int : IntervalIntegrable d volume cutoff 1 :=
  (first_int pb.le le_rfl).trans (last_int le_rfl b1.le)

theorem first_value {s : ℝ} (hs : cutoff ≤ s) (hu : s ≤ b) :
    ψ s = ε * (s - cutoff) := by
  unfold ψ
  have he : ∫ t in cutoff..s, d t = ∫ _ in cutoff..s, ε := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun _ hx => ite_eq_left (hx.2.trans hu)
  rw [he,intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem tail {s : ℝ} (hs : b ≤ s) (hu : s ≤ 1) :
    (∫ t in s..1, d t / t) = -(s * (L s)^2 / 2) := by
  have hp := b_pos.trans_le hs
  have he : (∫ t in s..1, d t / t) = ∫ t in s..1, -ζ t := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hu]
    intro x hx
    change d x / x = -ζ x
    rw [d,ite_eq_right (hs.trans_lt hx.1).not_ge]
    have hx0 := (hp.trans hx.1).ne'
    field_simp
  let F := fun x => x * (L x)^2 / 2
  have hd : ∀ x ∈ uIcc s 1, HasDerivAt F (-ζ x) x := by
    rw [uIcc_of_le hu]
    intro x hx
    have h := hp.trans_le hx.1
    convert! (((hasDerivAt_id' x).mul ((derivL h).pow 2)).div_const 2) using 1
    simp only [ζ, Pi.pow_apply]
    field_simp
    ring
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (contζ hp zero_lt_one).neg.intervalIntegrable]
  simp [F,L]

theorem finish_value : 5 / 1000000 < ψ 1 := by
  let F := fun x => x^2 * (1 + 2*L x - 2*(L x)^2) / 8
  have hd : ∀ x ∈ uIcc b 1, HasDerivAt F (x * ζ x) x := by
    rw [uIcc_of_le b1.le]
    intro x hx
    have h := b_pos.trans_le hx.1
    have hL := derivL h
    have hl := ((hL.const_mul 2).const_add 1).sub ((hL.pow 2).const_mul 2)
    convert! ((((hasDerivAt_id' x).pow 2).mul hl).div_const 8) using 1
    simp only [ζ, Pi.pow_apply,Pi.sub_apply]
    field_simp
    ring
  have hlast : (∫ x in b..1, d x) = -(F 1 - F b) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuousOn_id.mul (contζ b_pos zero_lt_one)).intervalIntegrable
    rw [← h,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le b1.le]
    intro x hx
    simp [d,hx.1.not_ge]
  unfold ψ
  rw [← intervalIntegral.integral_add_adjacent_intervals (first_int pb.le le_rfl)
    (last_int le_rfl b1.le),hlast,← show ψ b = ∫ x in cutoff..b, d x from rfl,first_value pb.le le_rfl]
  have lo := log_bounds.1
  have hi : (L b)^2 ≤ (2232/10000)^2 := by gcongr; exact log_bounds.2.le
  have hL : L 1 = 0 := by simp [L]
  dsimp only [F]
  rw [hL]
  unfold ε b
  unfold b at lo hi
  linarith only [lo,hi,p_upper]

theorem nonneg (s : ℝ) (hs : s ∈ Icc cutoff 1) : 0 ≤ ψ s := by
  by_cases h : s ≤ b
  · rw [first_value hs.1 h]
    exact mul_nonneg (by norm_num [ε]) (sub_nonneg.mpr hs.1)
  have hb := le_of_not_ge h
  have htail : 0 ≤ ∫ t in s..1, -d t := by
    apply intervalIntegral.integral_nonneg hs.2
    intro t ht
    rw [d,ite_eq_right ((lt_of_not_ge h).trans_le ht.1).not_ge]
    have hp := cutoff_bounds.1.trans_le (hs.1.trans ht.1)
    simpa using mul_nonneg hp.le (ζ_nonneg (hs.1.trans ht.1) ht.2)
  rw [intervalIntegral.integral_neg] at htail
  have h1 := finish_value
  unfold ψ at h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((first_int pb.le le_rfl).trans (last_int le_rfl hb)) (last_int hb hs.2)] at h1
  linarith

theorem early_tail {s : ℝ} (hs : cutoff ≤ s) (hu : s ≤ b) :
    (∫ x in s..1, d x / x) = ε * m s - b * (L b)^2 / 2 := by
  have hdiv {u v : ℝ} (h : 0 < u) (hv : u ≤ v) (hi : IntervalIntegrable d volume u v) :
      IntervalIntegrable (fun t => d t / t) volume u v := by
    simp only [div_eq_mul_inv]
    apply hi.mul_continuousOn
    rw [uIcc_of_le hv]
    exact continuousOn_id.inv₀ fun x hx => (h.trans_le hx.1).ne'
  have hp := cutoff_bounds.1.trans_le hs
  have he : (∫ x in s..b, d x / x) = ∫ x in s..b, ε * (1 / x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro x hx
    simp [d,hx.2,div_eq_mul_inv]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hdiv hp hu (first_int hu le_rfl))
    (hdiv b_pos b1.le (last_int le_rfl b1.le)),he,intervalIntegral.integral_const_mul,
    integral_one_div_of_pos hp b_pos,tail le_rfl b1.le]
  unfold m
  ring

theorem test : TestWeight cutoff φ κ ψ := by
  have hae : ∀ᵐ x, x ∈ Icc cutoff 1 → deriv ψ x = d x := by
    filter_upwards [d_int.ae_hasDerivAt_integral] with x hx h
    exact (hx (by rwa [uIcc_of_le cutoff_bounds.2]) cutoff (by simp)).deriv
  refine ⟨d_int.absolutelyContinuousOnInterval_intervalIntegral (by simp),
    by simp [ψ],nonneg,lt_trans (by norm_num) finish_value,?_⟩
  filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem measurableSet_Icc] with s hd hs
  have he : (∫ t in s..1, deriv ψ t / t) = ∫ t in s..1, d t / t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x hx ht
    rw [uIoc_of_le hs.2] at ht
    rw [hx ⟨hs.1.trans ht.1.le,ht.2⟩]
  rw [he,hd hs]
  by_cases h : s ≤ b
  · obtain ⟨hk,hφ⟩ := early hs.1 h
    rw [early_tail hs.1 h,d,ite_eq_left h]
    exact ⟨hk,by linarith⟩
  · have hpos := cutoff_bounds.1.trans_le hs.1
    rw [tail (le_of_not_ge h) hs.2,d,ite_eq_right h,κ,ite_eq_right h,φ,ite_eq_right h]
    refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (ζ_nonneg hs.1 hs.2), ?_⟩
    apply le_of_eq
    unfold ζ L gamma
    ring

end
end Secretary.Payments.Weight

namespace Secretary.Payments
open Arrival Weight Set MeasureTheory SubmodularSecretary
noncomputable section

/-- Residual-rank and truncated-horizon hypotheses at b = 4/5. N is the
expected count of high exterior purchases, R their residual rank, K their
nomination count. The transfer to the online program is required for the
last inequality, whose left side uses its actual expected payments. -/
structure Truncation {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n))
    (z : ℝ) (N R K : ℝ → ℝ) : Prop where
  start : N cutoff = 0
  terminal : 0 ≤ N 1 + R 1
  ac : AbsolutelyContinuousOnInterval N cutoff 1
  rate : ∀ᵐ s ∂volume.restrict (Icc cutoff 1), 0 ≤ K s ∧ K s ≤ R s ∧ deriv N s = K s / s
  regular : AbsolutelyContinuousOnInterval (fun s => (N s + R s) / s) cutoff 1
  residual : AntitoneOn (fun s => (N s + R s) / s) (Icc cutoff 1)
  integrable : IntervalIntegrable (fun s => φ s * deriv N s + κ s * ((R s - K s)/s))
    volume cutoff 1
  horizon : (∫ s in cutoff..1, φ s * deriv N s + κ s * ((R s - K s)/s)) ≤
    paymentMean M f O z - cutoff * owners f (f O.toFinset) O ∅ z

theorem Truncation.height {n : ℕ} {M : Constraint n} {f : Objective n} {O : List (Fin n)}
    {z : ℝ} {N R K : ℝ → ℝ} (h : Truncation M f O z N R K) :
    cutoff * owners f (f O.toFinset) O ∅ z ≤ paymentMean M f O z := by
  apply sub_nonneg.mp
  apply le_trans _ h.horizon
  have hdata : ∀ᵐ s ∂volume.restrict (Icc cutoff 1), 0 ≤ deriv N s ∧
      0 ≤ (R s - K s) / s ∧ (N s + R s) / s = N s / s + deriv N s + (R s - K s) / s := by
    filter_upwards [h.rate, ae_restrict_mem measurableSet_Icc] with s hs hx
    have hp := cutoff_bounds.1.le.trans hx.1
    rw [hs.2.2]
    exact ⟨div_nonneg hs.1 hp,div_nonneg (sub_nonneg.mpr hs.2.1) hp,by ring⟩
  exact (mul_nonneg (div_nonneg h.terminal zero_le_one) test.finish.le).trans
    (scalar_balance (Φ := fun s => (N s + R s) / s) (D := fun s => (R s - K s) / s)
      cutoff_bounds.1 cutoff_bounds.2 h.ac h.start h.regular h.residual
      hdata test h.integrable)

/-- Conditional reduction to the two process estimates. -/
theorem guarantee_of_truncation
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n),
      Nonnegative f → Submodular f → MonotoneObjective f →
      ∀ O : List (Fin n), O.Nodup → Basis M Finset.univ O.toFinset → Optimal M f O →
      ∀ z : ℝ, 0 < z → ∃ N R K, Truncation M f O z N R K) : MonotoneMatroidGuarantee := by
  apply guarantee_of_heights
  intro n M f hn hs hm O hd hb ho z hz
  obtain ⟨N,R,K,H⟩ := h n M f hn hs hm O hd hb ho z hz
  exact H.height

end
end Secretary.Payments
