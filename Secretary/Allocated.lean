import Secretary.AllocationBox

/-! Integrate the allocation over the horizon and then over the
current time. The resulting inequality uses one rank process for
the union of earlier buyers and the current exterior basis. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight

def allocated (s : ℝ) := (joint M f O z s s + gap M f O z s) / s -
  ∫ t in s..b, charge M f O z t s / t^2

theorem diagonal_integrable :
    IntervalIntegrable (fun s => (joint M f O z s s + gap M f O z s) / s) volume cutoff b := by
  simp only [div_eq_mul_inv,diagonal]
  apply ((interval M f (lift (Virtual.get M f O z (q M))) measurable_id measurable_id).add
    (interval M f (lift (Virtual.get M f O z (j M))) measurable_id measurable_id)).mul_continuousOn
  rw [Set.uIcc_of_le pb.le]
  exact continuousOn_id.inv₀ fun _ h => (cutoff_bounds.1.trans_le h.1).ne'

theorem allocated_integrable (hn : 0 < n) :
    IntervalIntegrable (allocated M f O z) volume cutoff b := by
  have h := swap pb.le (F := fun t s => charge M f O z t s / t^2) (charge_box M f O z hn)
  exact (diagonal_integrable M f O z).sub h.2.1

theorem allocated_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hi : M.indep O.toFinset = true) (ho : Optimal M f O) (hz : 0 < z) :
    cutoff * (Probe.owners f O z).card + (∫ s in cutoff..b, allocated M f O z s) ≤
      income M f O z + debit M f O z := by
  have hu : Set.uIcc cutoff b ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le pb.le,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right b1.le
  have hS := (surplus_integrable M f O z hn).mono_set hu
  have hD := (difference_integrable M f O z).mono_set hu
  have hA := diagonal_integrable M f O z
  obtain ⟨hl,hr,he⟩ := swap pb.le (F := fun t s => charge M f O z t s / t^2)
    (charge_box M f O z hn)
  apply le_trans _ (calendar M f O z hn hm hf hd hi ho hz)
  unfold allocated
  rw [intervalIntegral.integral_sub hA hr,← he,← intervalIntegral.integral_sub hA hl,
    add_assoc (cutoff * _),← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hS.const_mul _) hD]
  apply add_le_add le_rfl
  apply intervalIntegral.integral_mono_on pb.le (hA.sub hl) ((hS.const_mul _).add hD)
  intro t ht
  have ht' : t ∈ Set.Icc cutoff 1 := ⟨ht.1,ht.2.trans b1.le⟩
  have hp := cutoff_bounds.1.trans_le ht.1
  have h := (fixed_bound M f O z hn hm hf hi t ht').trans (Virtual.fixed M f O z hn hm hf hi t ht')
  rw [intervalIntegral.integral_div]
  convert! div_le_div_of_nonneg_right h (sq_nonneg t) using 1 <;> field_simp

end
end Secretary.Master.Allocation
