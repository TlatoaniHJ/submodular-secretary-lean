import Secretary.AllocationPrices

/-! The cost of late births can be written as a deterministic price
on each earlier purchase, by integration by parts against its count. -/
open MeasureTheory Set
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

theorem m_smooth : ContDiffOn ℝ 1 m (uIcc cutoff b) := by
  rw [uIcc_of_le pb.le]
  have hp (x : ℝ) (hx : x ∈ Icc cutoff b) := cutoff_bounds.1.trans_le hx.1
  exact (contDiffOn_const.div contDiffOn_id (fun x hx => (hp x hx).ne')).log
    fun x hx => (div_pos b_pos (hp x hx)).ne'

theorem m_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt m (-(1/s)) s := by
  have h := ((hasDerivAt_const s b).div (hasDerivAt_id' s) hs.ne').log (div_pos b_pos hs).ne'
  convert! h using 1
  simp only [Pi.div_apply]
  have hb := b_pos
  field_simp
  ring

theorem delta_ac : AbsolutelyContinuousOnInterval delta cutoff b := by
  have hc : ContDiffOn ℝ 1 delta (uIcc cutoff b) :=
    ((((m_smooth.pow 2).div_const 2).sub m_smooth).add contDiffOn_const).sub
      (contDiffOn_id.div_const b)
  exact hc.absolutelyContinuousOnInterval

theorem delta_deriv {s : ℝ} (hs : 0 < s) : deriv delta s = -price s := by
  have hm := m_deriv hs
  have hd := ((((hm.pow 2).div_const 2).sub hm).add_const 1).sub ((hasDerivAt_id' s).div_const b)
  refine hd.deriv.trans ?_
  unfold price
  ring

theorem earlier {N : ℝ → ℝ} (hN : AbsolutelyContinuousOnInterval N cutoff b) (hz : N cutoff = 0) :
    (∫ s in cutoff..b, price s * N s) = ∫ s in cutoff..b, delta s * deriv N s := by
  rw [delta_ac.integral_mul_deriv_eq_deriv_mul hN,show delta b = 0 by
    simp [delta,m,div_self b_pos.ne'],hz,zero_mul,mul_zero,sub_zero,zero_sub,
    ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pb.le]
  intro x hx
  dsimp only
  rw [delta_deriv (cutoff_bounds.1.trans_le hx.1),neg_mul,neg_neg]

end
end Secretary.Master.Allocation
