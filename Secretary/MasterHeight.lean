import Secretary.MasterHorizon

/-! Applying the weight-function lemma entirely on the auxiliary
clock. No identification with the stored-birth program is used here. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Height
open Payments Arrival Calendar Residual Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight

theorem correction_nonneg (X : Items n) (V z : ℝ)
    (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    0 ≤ correction M f X V z := by
  let B := N M f X V z
  let D := R M f X V z
  let C := K M f X V z
  have hdata : ∀ᵐ s ∂volume.restrict (Set.Icc cutoff 1), 0 ≤ deriv B s ∧
      0 ≤ (D s - C s) / s ∧ (B s + D s) / s = B s / s + deriv B s + (D s - C s) / s := by
    filter_upwards [Master.rate M f X V z hn,ae_restrict_mem measurableSet_Icc] with s hs hx
    have hp := cutoff_bounds.1.le.trans hx.1
    have hd : deriv B s = C s / s := hs.2.2
    rw [hd]
    exact ⟨div_nonneg hs.1 hp,div_nonneg (sub_nonneg.mpr hs.2.1) hp,by ring⟩
  have hterm : 0 ≤ B 1 + D 1 := by
    unfold B D
    rw [total_eq]
    exact ((combined M f X V z).mean_bounds' 1).1
  have hres : AntitoneOn (fun s => (B s + D s)/s) (Set.Icc cutoff 1) := by
    simp only [B,D,total_eq]
    exact residual M f X V z hn hm hf
  rw [← correction_eq M f X V z hn]
  exact (mul_nonneg (div_nonneg hterm zero_le_one) Weight.test.finish.le).trans
    (scalar_balance (Φ := fun s => (B s + D s) / s) (D := fun s => (D s - C s) / s)
      cutoff_bounds.1 cutoff_bounds.2 (ac M f X V z) (by simp [N,primitive])
      (regular_sum M f X V z hn hm hf) hres hdata Weight.test (weighted M f X V z hn hm hf))

theorem income_bound (O : List (Fin n)) (hn : 0 < n) (hm : MonotoneObjective f)
    (hf : Submodular f) (hd : O.Nodup) (hi : M.indep O.toFinset = true)
    (ho : Optimal M f O) {z : ℝ} (hz : 0 < z) :
    cutoff * Payments.owners f (f O.toFinset) O ∅ z ≤ income M f O z := by
  rw [owner_count f _ z O ∅ hd hz]
  exact sub_nonneg.mp ((correction_nonneg M f _ _ z hn hm hf).trans
    (master_horizon M f O z hn hm hf hd hi ho hz))

end
end Secretary.Master.Height
