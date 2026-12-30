import Secretary.PosteriorIntegral
import Secretary.MissedRank

/-! Late owners, ms:lem:joint-posterior, on the master clock. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Allocation Payments.Weight
variable (O : List (Fin n)) (z : ℝ)

theorem joint_posterior (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (s : ℝ) (hs : s ∈ Set.Icc cutoff b) :
    alpha s * size M f O z s / s ≤ functional M f O z s := by
  have hp := cutoff_bounds.1.trans_le hs.1
  have hs' : s ∈ Set.Icc cutoff 1 := ⟨hs.1,hs.2.trans b1.le⟩
  refine weighted_bound hp hs.2 (J := fun t => joint M f O z t s)
    (eta_nonneg M f O z s s le_rfl) (eta_bound M f O z hn hm hf hi s hs')
    (rank_eq M f O z hn hm hf s s hs' le_rfl) (rank_integrable M f O z s hp hs.2) ?_
  intro t ht
  rw [← rank_eq M f O z hn hm hf t s hs' ht.1,add_sub_cancel_left]
  exact growth M f O z hm hf t s hp.le ht.1 (ht.2.trans b1.le)

theorem net_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (s : ℝ) (hs : s ∈ Set.Icc cutoff b) :
    alpha s * historyCost M f O z s / s + alpha s * Allocation.intensity M f O z s +
      κ s * (deficit M f O z s / s) ≤ net M f O z s := by
  have hk : κ s = alpha s - bar s := by
    rw [κ,ite_eq_left hs.2]
    unfold alpha bar
    ring
  unfold net
  refine le_trans ?_ (sub_le_sub (joint_posterior M f O z hn hm hf hi s hs) le_rfl)
  rw [hk]
  unfold size deficit Allocation.intensity
  exact le_of_eq (by ring)

end
end Secretary.Master.Posterior
