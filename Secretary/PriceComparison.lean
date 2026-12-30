import Secretary.TailBalance
import Secretary.Horizon

/-! Restrict the price comparison to the truncated horizon. On
(b,1] the owner debit cancels the entire correction. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight Set

def full (s : ℝ) :=
  φ s * Allocation.intensity M f O z s + κ s * (deficit M f O z s / s) +
    gamma s * Allocation.intensity M f O z s

theorem correction_integrable (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    IntervalIntegrable (fun s => φ s * Allocation.intensity M f O z s +
      κ s * (deficit M f O z s / s)) volume cutoff 1 := by
  apply (weighted M f (outside M f O z) (f O.toFinset) z hn hm hf).congr_ae
  rw [uIoc_of_le cutoff_bounds.2]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self
    (Master.rate M f (outside M f O z) (f O.toFinset) z hn)] with s hs
  rw [hs.2.2]
  rfl

theorem debit_integrable :
    IntervalIntegrable (fun s => gamma s * Allocation.intensity M f O z s) volume cutoff 1 :=
  (rate_integrable _ ((candidates M f (outside M f O z) (f O.toFinset) z).observable_stat M f)).continuousOn_mul (cont_gamma cutoff_bounds.1 zero_lt_one)

theorem truncate (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    IntervalIntegrable (full M f O z) volume cutoff b ∧
    correction M f (outside M f O z) (f O.toFinset) z + debit M f O z =
      ∫ s in cutoff..b, full M f O z s := by
  have hc := correction_integrable M f O z hn hm hf
  have hd := debit_integrable M f O z
  have h : IntervalIntegrable (full M f O z) volume cutoff 1 := hc.add hd
  have hl := h.mono_set (show uIcc cutoff b ⊆ uIcc cutoff 1 by
    rw [uIcc_of_le pb.le,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_right b1.le)
  have hr := h.mono_set (show uIcc b 1 ⊆ uIcc cutoff 1 by
    rw [uIcc_of_le b1.le,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_left pb.le)
  have hz : (∫ s in b..1, full M f O z s) = ∫ _ in b..(1:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le b1.le]
    intro s hs
    simp [full,φ,κ,hs.1.not_ge]
  refine ⟨hl,?_⟩
  change (∫ s in cutoff..1, φ s * Allocation.intensity M f O z s +
      κ s * (deficit M f O z s / s)) +
    (∫ s in cutoff..1, gamma s * Allocation.intensity M f O z s) = _
  rw [← intervalIntegral.integral_add hc hd]
  change (∫ s in cutoff..1, full M f O z s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,hz]
  simp

end
end Secretary.Master.Allocation
