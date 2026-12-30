import Secretary.AllocationPrices

/-! The two integrals of the logarithmic weight. The constant
coefficient uses the allocation primitive with cancelling terms. -/
open MeasureTheory Set
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section
variable (s : ℝ)

def alpha (s : ℝ) := -1 + (2 + m s) * s / b + s * min 0 (m s + (m s)^2/2 - 1)

theorem weight_nonneg {t : ℝ} (hp : 0 < s) (hst : s ≤ t) : 0 ≤ weight t s :=
  add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hp).mpr hst))

theorem weight_cont (hp : 0 < s) (hu : s ≤ b) :
    ContinuousOn (fun t => weight t s) (uIcc s b) := by
  rw [uIcc_of_le hu]
  exact continuousOn_const.add ((continuousOn_id.div_const s).log fun t h =>
    (div_pos (hp.trans_le h.1) hp).ne')

theorem square_weight (hp : 0 < s) (hu : s ≤ b) :
    IntervalIntegrable (fun t => weight t s / t^2) volume s b ∧
    (∫ t in s..b, weight t s / t^2) = (2 - (2 + m s) * s / b) / s := by
  have he : (fun t => weight t s / t^2) = costs s 1 0 (-1) := by
    ext t
    unfold costs spent
    ring
  rw [he,cost_integral s _ _ _ hp hu]
  refine ⟨(costs_cont s _ _ _ hp hu).intervalIntegrable,?_⟩
  unfold bar
  ring

theorem linear_weight (hp : 0 < s) (hu : s ≤ b) :
    IntervalIntegrable (fun t => weight t s / t) volume s b ∧
    (∫ t in s..b, weight t s / t) = m s + (m s)^2/2 := by
  have hi : IntervalIntegrable (fun t => weight t s / t) volume s b := by
    apply ContinuousOn.intervalIntegrable
    refine (weight_cont s hp hu).div continuousOn_id ?_
    rw [uIcc_of_le hu]
    exact fun t ht => (hp.trans_le ht.1).ne'
  let F := fun t => Real.log (t/s) + (Real.log (t/s))^2/2
  have hd : ∀ t ∈ uIcc s b, HasDerivAt F (weight t s / t) t := by
    rw [uIcc_of_le hu]
    intro t ht
    have h := hp.trans_le ht.1
    have hl := ((hasDerivAt_id' t).div_const s).log (div_pos h hp).ne'
    convert! hl.add ((hl.pow 2).div_const 2) using 1
    unfold weight
    field_simp
    ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [F,div_self hp.ne',m]

end
end Secretary.Master.Allocation
