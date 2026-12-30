import Secretary.Allocated
import Secretary.AllocationPrices

/-! The logarithmically weighted rank functional on buyers and W,
with all other allocation terms evaluated explicitly. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight Set

def functional (s : ℝ) := joint M f O z s s / s -
  ∫ t in s..b, weight t s * joint M f O z t s / t^2

def net (s : ℝ) := functional M f O z s - bar s * deficit M f O z s / s

theorem rank_integrable (s : ℝ) (hp : 0 < s) (hu : s ≤ b) :
    IntervalIntegrable (fun t => weight t s * joint M f O z t s / t^2) volume s b := by
  have ht (t : ℝ) (h : t ∈ uIcc s b) : 0 < t := by
    rw [uIcc_of_le hu] at h
    exact hp.trans_le h.1
  have hw : ContinuousOn (fun t => weight t s) (uIcc s b) :=
    continuousOn_const.add ((continuousOn_id.div_const s).log fun t h =>
      (div_pos (ht t h) hp).ne')
  have hs : Measurable (fun _ : ℝ => s) := measurable_const
  have hj : IntervalIntegrable (fun t => joint M f O z t s) volume s b :=
    (interval M f (basisPart M f O z) measurable_id hs).add
      (interval M f (lift (Virtual.get M f O z (j M))) measurable_id hs)
  simp only [div_eq_mul_inv]
  exact (hj.continuousOn_mul hw).mul_continuousOn
    ((continuousOn_id.pow 2).inv₀ (fun t h => pow_ne_zero _ (ht t h).ne'))

theorem reduce (s : ℝ) (hs : s ∈ Icc cutoff b) :
    allocated M f O z s = net M f O z s - price s * historyCost M f O z s +
      (1 - m s) * gap M f O z s / s := by
  have hp := cutoff_bounds.1.trans_le hs.1
  have he (t : ℝ) : charge M f O z t s / t^2 = weight t s * joint M f O z t s / t^2 +
      costs s (gap M f O z s) (historyCost M f O z s) (deficit M f O z s) t := by
    unfold charge costs
    ring
  unfold allocated net functional
  simp_rw [he]
  rw [intervalIntegral.integral_add (rank_integrable M f O z s hp hs.2)
    (costs_cont s _ _ _ hp hs.2).intervalIntegrable,cost_integral s _ _ _ hp hs.2]
  ring

end
end Secretary.Master.Allocation
