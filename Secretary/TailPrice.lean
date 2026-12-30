import Secretary.CoefficientJoin

/-! Evaluate the backward primitive of alpha/s and compare the explicit
coefficients on both sides of the join. -/
open Set MeasureTheory
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

theorem basic_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt basic (1/s - (2 + m s)/b) s := by
  have h := m_deriv hs
  have hd := (h.const_sub 3).sub (((h.const_add 3).mul (hasDerivAt_id' s)).div_const b)
  convert! hd using 1
  have := b_pos
  field_simp
  ring

theorem bend_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt bend (-kink s) s := by
  have h := m_deriv hs
  have hd := ((hasDerivAt_id' s).mul (((h.const_mul 2).const_add 1).add
    ((h.pow 2).div_const 2))).const_sub b
  convert! hd using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  unfold kink
  field_simp
  ring

theorem tail_right {s : ℝ} (hj : joinTime ≤ s) (hu : s ≤ b) :
    tailPrice s = basic s + bend s := by
  have hs := join_pos.trans_le hj
  have hd : ∀ t ∈ uIcc s b, HasDerivAt (fun v => -(basic v + bend v)) (alpha t / t) t := by
    rw [uIcc_of_le hu]
    intro t ht
    have hp := hs.trans_le ht.1
    convert! ((basic_deriv hp).add (bend_deriv hp)).neg using 1
    change (-1 + (2 + m t) * t / b + t * min 0 (kink t)) / t = _
    rw [min_eq_right (right_kink (hj.trans ht.1) ht.2)]
    have := b_pos
    field_simp
    ring
  unfold tailPrice
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (alpha_cont hs hu).intervalIntegrable]
  have h : m b = 0 := by simp [m,div_self b_pos.ne']
  unfold basic bend
  rw [h]
  have := b_pos
  field_simp
  ring

theorem tail_left {s : ℝ} (hs : 0 < s) (hj : s ≤ joinTime) :
    tailPrice s = basic s + b * c₀ := by
  have hu := hj.trans join_le
  have hd : ∀ t ∈ uIcc s joinTime, HasDerivAt (fun v => -basic v) (alpha t / t) t := by
    rw [uIcc_of_le hj]
    intro t ht
    have hp := hs.trans_le ht.1
    convert! (basic_deriv hp).neg using 1
    change (-1 + (2 + m t) * t / b + t * min 0 (kink t)) / t = _
    rw [min_eq_left (left_kink hp ht.2)]
    have := b_pos
    field_simp
    ring
  have hi : IntervalIntegrable (fun t => alpha t / t) volume s joinTime := (alpha_cont hs hu).intervalIntegrable.mono_set
    (show uIcc s joinTime ⊆ uIcc s b by
      rw [uIcc_of_le hj,uIcc_of_le hu]
      exact Icc_subset_Icc_right join_le)
  have he : tailPrice s = (∫ t in s..joinTime, alpha t / t) + tailPrice joinTime :=
    (intervalIntegral.integral_add_adjacent_intervals hi
      (alpha_cont join_pos join_le).intervalIntegrable).symm
  rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    tail_right le_rfl join_le,join_bend]
  ring

theorem coefficient {s : ℝ} (hs : s ∈ Icc cutoff b) :
    φ s + gamma s + delta s ≤ alpha s + tailPrice s := by
  have hp := cutoff_bounds.1.trans_le hs.1
  rw [φ,ite_eq_left hs.2,delta,alpha]
  rcases le_total s joinTime with h|h
  · rw [tail_left hp h,min_eq_left (show 0 ≤ m s + (m s)^2/2 - 1 from left_kink hp h)]
    unfold basic
    simp only [div_eq_mul_inv]
    linarith only [min_le_right (b - s*(2+m s)) (b*c₀)]
  · rw [tail_right h hs.2,min_eq_right (show m s + (m s)^2/2 - 1 ≤ 0 from right_kink h hs.2)]
    unfold basic bend
    simp only [div_eq_mul_inv]
    linarith only [min_le_left (b - s*(2+m s)) (b*c₀)]

end
end Secretary.Master.Allocation
