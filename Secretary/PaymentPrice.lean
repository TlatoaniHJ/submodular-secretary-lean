import Secretary.PriceComparison

/-! The purchase coefficients pay for the full correction. There
are no conditions on rates or rank processes in this comparison. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight Set

def adj (s : ℝ) :=
  tailPrice s * Allocation.intensity M f O z s - alpha s * historyCost M f O z s / s

theorem adj_integrable : IntervalIntegrable (adj M f O z) volume cutoff b := by
  have h : IntervalIntegrable (fun s => alpha s * historyCost M f O z s / s) volume cutoff b := by
    have hc := ((alpha_cont cutoff_bounds.1 pb.le).mul (history_ac M f O z).continuousOn)
    apply (hc.congr ?_).intervalIntegrable
    intro s _
    simp only [Pi.mul_apply]
    ring
  exact ((intensity_integrable M f O z).continuousOn_mul tail_ac.continuousOn).sub h

theorem adj_zero : (∫ s in cutoff..b, adj M f O z s) = 0 :=
  tail_balance (intensity_integrable M f O z) (historyCost M f O z) (fun _ => rfl)

theorem payment_price (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) :
    correction M f (outside M f O z) (f O.toFinset) z + debit M f O z +
      (∫ s in cutoff..b, delta s * Allocation.intensity M f O z s) ≤
      ∫ s in cutoff..b, net M f O z s := by
  obtain ⟨hc,he⟩ := truncate M f O z hn hm hf
  have hd := (intensity_integrable M f O z).continuousOn_mul delta_ac.continuousOn
  have ha := adj_integrable M f O z
  have hn' := net_integrable M f O z hn
  rw [he,← intervalIntegral.integral_add hc hd]
  apply le_trans _ (le_of_eq (show (∫ s in cutoff..b, net M f O z s + adj M f O z s) =
      ∫ s in cutoff..b, net M f O z s by
    rw [intervalIntegral.integral_add hn' ha,adj_zero,add_zero]))
  apply intervalIntegral.integral_mono_on pb.le (hc.add hd) (hn'.add ha)
  intro s hs
  have hne : 0 ≤ Allocation.intensity M f O z s :=
    div_nonneg (((nominate M f (outside M f O z) (f O.toFinset) z).mean_bounds' s).1)
      (cutoff_bounds.1.le.trans hs.1)
  have h1 := mul_le_mul_of_nonneg_right (coefficient hs) hne
  have h2 := Posterior.net_bound M f O z hn hm hf hi s hs
  unfold full adj
  linarith only [h1,h2]

end
end Secretary.Master.Allocation
