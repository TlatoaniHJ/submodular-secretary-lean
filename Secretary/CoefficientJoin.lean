import Secretary.JointPosterior

/-! The two smooth pieces of the tail price. The join occurs where
m + m²/2 = 1. Only a lower bound on each piece is needed to use the
minimum in the explicit purchase coefficient. -/
open Set MeasureTheory
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

def joinTime := b * Real.exp (-x₀)
def kink (s : ℝ) := m s + (m s)^2 / 2 - 1
def basic (s : ℝ) := 3 - m s - (3 + m s) * s / b
def bend (s : ℝ) := b - s * (1 + 2 * m s + (m s)^2 / 2)
def tailPrice (s : ℝ) := ∫ t in s..b, alpha t / t

theorem join_pos : 0 < joinTime := mul_pos b_pos (Real.exp_pos _)

theorem root : 0 ≤ x₀ ∧ x₀ + x₀^2 / 2 = 1 := by
  unfold x₀
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · nlinarith [Real.sqrt_nonneg (3:ℝ)]
  · linarith only [h]

theorem join_le : joinTime ≤ b := by
  unfold joinTime
  exact mul_le_of_le_one_right b_pos.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr root.1))

theorem join_m : m joinTime = x₀ := by
  unfold m joinTime
  rw [Real.exp_neg,show b / (b * (Real.exp x₀)⁻¹) = Real.exp x₀ by
    have := b_pos
    field_simp, Real.log_exp]

theorem join_bend : bend joinTime = b * c₀ := by
  rw [bend,join_m]
  unfold joinTime c₀
  rw [show 1 + 2*x₀ + x₀^2/2 = 2 + x₀ by linarith only [root.2]]
  ring

theorem kink_order {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ b) :
    kink v ≤ kink u := by
  have h : 0 ≤ m v := Real.log_nonneg ((one_le_div (hu.trans_le huv)).mpr hv)
  have hh : m v ≤ m u := Real.log_le_log (div_pos b_pos (hu.trans_le huv))
    (div_le_div_of_nonneg_left b_pos.le hu huv)
  unfold kink
  linarith only [hh,pow_le_pow_left₀ h hh 2]

theorem left_kink {s : ℝ} (hs : 0 < s) (hj : s ≤ joinTime) : 0 ≤ kink s := by
  have h := kink_order hs hj join_le
  simpa only [kink,join_m,root.2,sub_self] using h

theorem right_kink {s : ℝ} (hj : joinTime ≤ s) (hu : s ≤ b) : kink s ≤ 0 := by
  have h := kink_order join_pos hj hu
  simpa only [kink,join_m,root.2,sub_self] using h

theorem alpha_cont {s : ℝ} (hs : 0 < s) (hu : s ≤ b) :
    ContinuousOn (fun t => alpha t / t) (uIcc s b) := by
  rw [uIcc_of_le hu]
  have h (x : ℝ) (hx : x ∈ Icc s b) := hs.trans_le hx.1
  have hm : ContinuousOn m (Icc s b) :=
    (continuousOn_const.div continuousOn_id (fun x hx => (h x hx).ne')).log
      fun x hx => (div_pos b_pos (h x hx)).ne'
  exact ((continuousOn_const.add (((continuousOn_const.add hm).mul continuousOn_id).div_const _)).add
    (continuousOn_id.mul (continuousOn_const.inf
      ((hm.add ((hm.pow 2).div_const _)).sub continuousOn_const)))).div continuousOn_id
        (fun x hx => (h x hx).ne')

end
end Secretary.Master.Allocation
