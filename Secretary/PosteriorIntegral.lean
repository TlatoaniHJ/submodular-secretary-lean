import Secretary.PosteriorWeight

/-! The price of the expected rank lost to late owners. The minimum
in alpha arises by using both endpoints of the allowed loss interval. -/
open MeasureTheory Set
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

theorem endpoint {s Q e : ℝ} (he : 0 ≤ e) (hQ : e ≤ s * Q) :
    alpha s * Q ≤ (-1 + (2 + m s) * s / b) * Q + (m s + (m s)^2/2 - 1) * e := by
  let c := m s + (m s)^2/2 - 1
  have h := (mul_le_mul_of_nonpos_left hQ (min_le_left 0 c)).trans
    (mul_le_mul_of_nonneg_right (min_le_right 0 c) he)
  unfold alpha
  unfold c at h
  linarith only [h]

theorem weighted_bound {s Q e : ℝ} (hp : 0 < s) (hu : s ≤ b) {J : ℝ → ℝ}
    (he : 0 ≤ e) (hQ : e ≤ s * Q) (h0 : J s + e = Q)
    (hi : IntervalIntegrable (fun t => weight t s * J t / t^2) volume s b)
    (h : ∀ t ∈ Icc s b, t * e ≤ s * (Q - J t)) :
    alpha s * Q / s ≤ J s / s - ∫ t in s..b, weight t s * J t / t^2 := by
  obtain ⟨hi1,h1⟩ := square_weight s hp hu
  obtain ⟨hi2,h2⟩ := linear_weight s hp hu
  have hh : (∫ t in s..b, weight t s * J t / t^2) ≤
      Q * (∫ t in s..b, weight t s / t^2) - e/s * (∫ t in s..b, weight t s / t) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    apply intervalIntegral.integral_mono_on hu hi ((hi1.const_mul _).sub (hi2.const_mul _))
    intro t ht
    have ht' := hp.trans_le ht.1
    have hx := mul_le_mul_of_nonneg_left (h t ht) (weight_nonneg s hp ht.1)
    field_simp
    linarith only [hx]
  rw [h1,h2] at hh
  refine le_trans ?_ (sub_le_sub le_rfl hh)
  rw [show J s = Q - e by linarith only [h0]]
  convert! div_le_div_of_nonneg_right (endpoint he hQ) hp.le using 1
  ring

end
end Secretary.Master.Allocation
