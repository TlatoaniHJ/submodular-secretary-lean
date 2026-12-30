import Secretary.LossIntegral
import Secretary.RankAverage

/-! Counting high purchases (ms:lem:rank-identity), with each weighted
purchase sum expressed as the integral against the nomination intensity.
The factor s in the loss cancels the factor 1/s in the intensity. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight
variable (O : List (Fin n)) (z : ℝ)

theorem counting (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (ho : Optimal M f O) :
    cutoff * (owners f O z).card + cutoff * (∫ t in cutoff..b, surplus M f O z t / t^2) ≤
      (buy M f univ (f O.toFinset) z).mean 1 +
      (∫ t in cutoff..b, loss M f O z (population M f O z) t / t^2) +
      ∫ t in b..1, loss M f O z (owners f O z) t / t^2 := by
  rw [purchase_identity M f univ (f O.toFinset) z hn 1 ⟨cutoff_bounds.2,le_rfl⟩]
  have hK := rate_integrable (nominate M f univ (f O.toFinset) z)
    ((candidates M f univ (f O.toFinset) z).observable_stat M f)
  exact rank_average (G := K M f univ (f O.toFinset) z) hK
    (surplus_integrable M f O z hn) (loss_integrable M f O z (population M f O z))
    (loss_integrable M f O z (owners f O z)) (horizon M f O z hn hm hf hi ho)

end
end Secretary.Master.Probe
