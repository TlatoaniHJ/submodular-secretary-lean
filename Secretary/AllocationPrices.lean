import Secretary.AllocationFactor

/-! Integrating the allocation terms which are constant in the
sampling horizon, including the lost nominations and earlier buyers. -/
open MeasureTheory Set
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

def bar (s : ℝ) := m s - 2 + (2 + m s) * s / b
def price (s : ℝ) := (m s - 1)/s + 1/b
def delta (s : ℝ) := (m s)^2 / 2 - m s + 1 - s/b

variable (s g N D : ℝ)

def costs (t : ℝ) := ((t/s) * g + (t/s - 1) * N + spent t s * D) / t^2

def primitiveCost (t : ℝ) :=
  (g+N+D)/s * Real.log (t/s) + N/t + (2 + Real.log (t/s)) * D/t

theorem costs_cont (hs : 0 < s) (hu : s ≤ b) :
    ContinuousOn (costs s g N D) (uIcc s b) := by
  rw [uIcc_of_le hu]
  have hp (t : ℝ) (ht : t ∈ Icc s b) := hs.trans_le ht.1
  have hq : ContinuousOn (fun t => t/s) (Icc s b) := continuousOn_id.div_const _
  have hc : ContinuousOn (fun t => spent t s) (Icc s b) :=
    hq.sub (continuousOn_const.add (hq.log fun t ht => (div_pos (hp t ht) hs).ne'))
  exact (((hq.mul continuousOn_const).add
    ((hq.sub continuousOn_const).mul continuousOn_const)).add
    (hc.mul continuousOn_const)).div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (hp t ht).ne')

theorem cost_deriv (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitiveCost s g N D) (costs s g N D t) t := by
  have h := hasDerivAt_id' t
  have hl := (h.div_const s).log (div_pos ht hs).ne'
  have hd := ((hl.const_mul ((g+N+D)/s)).add ((hasDerivAt_const t N).div h ht.ne')).add
    (((hl.const_add 2).mul_const D).div h ht.ne')
  convert! hd using 1
  unfold costs spent weight
  field_simp
  ring

theorem cost_integral (hs : 0 < s) (hu : s ≤ b) :
    (∫ t in s..b, costs s g N D t) = m s * g/s + price s * N + bar s * D/s := by
  have hd : ∀ t ∈ uIcc s b, HasDerivAt (primitiveCost s g N D) (costs s g N D t) t := by
    rw [uIcc_of_le hu]
    exact fun _ ht => cost_deriv s g N D hs (hs.trans_le ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (costs_cont s g N D hs hu).intervalIntegrable]
  unfold primitiveCost bar price m
  rw [div_self hs.ne',Real.log_one]
  have hb := b_pos
  field_simp
  ring

theorem m_le_one (hs : cutoff ≤ s) (hu : s ≤ b) : m s ≤ 1 := by
  have hp := cutoff_bounds.1.trans_le hs
  exact (Real.log_le_log (div_pos b_pos hp)
    (div_le_div_of_nonneg_right b1.le hp.le)).trans (L_bounds hs (hu.trans b1.le)).2

end
end Secretary.Master.Allocation
