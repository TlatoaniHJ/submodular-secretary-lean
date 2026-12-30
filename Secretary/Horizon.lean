import Secretary.OwnerSet
import Secretary.WeightedRate

/-! The outstanding comparison in the monotone matroid proof. The left
side uses the explicit master clock and the right side uses the actual
private-tape program. All remaining fields of Truncation follow from
the concrete process estimates. -/
open MeasureTheory SubmodularSecretary Finset
namespace Secretary.Master
open Arrival Payments Payments.Weight
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

def correction : ℝ :=
  ∫ s in cutoff..1, φ s * (K M f X V z s / s) +
    κ s * ((R M f X V z s - K M f X V z s) / s)

theorem correction_eq (hn : 0 < n) :
    (∫ s in cutoff..1, φ s * deriv (N M f X V z) s +
      κ s * ((R M f X V z s - K M f X V z s) / s)) = correction M f X V z := by
  unfold correction
  rw [intervalIntegral.integral_of_le cutoff_bounds.2,
    intervalIntegral.integral_of_le cutoff_bounds.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
    (rate M f X V z hn)] with s hs
  rw [hs.2.2]

variable (O : List (Fin n))

def Horizon : Prop :=
  let W := f O.toFinset
  correction M f (exterior f W z M O) W z ≤
    paymentMean M f O z - cutoff * ((ownerSet f W z O ∅).card : ℝ)

theorem truncation_of_horizon (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) (hh : Horizon M f z O) :
    let W := f O.toFinset
    let Y := exterior f W z M O
    Truncation M f O z (N M f Y W z) (R M f Y W z) (K M f Y W z) := by
  let W := f O.toFinset
  let Y := exterior f W z M O
  refine ⟨?_,?_,ac M f Y W z,rate M f Y W z hn,regular_sum M f Y W z hn hm hf,
    ?_,weighted M f Y W z hn hm hf,?_⟩
  · simp [N,primitive]
  · rw [total_eq]
    exact ((combined M f Y W z).mean_bounds' 1).1
  · simp only [total_eq]
    exact residual M f Y W z hn hm hf
  · rw [correction_eq M f Y W z hn,owner_count f W z O ∅ hd hz]
    exact hh

/-- This comparison still needs both the joint-horizon estimate and
the identification of the online and auxiliary payment laws. -/
def AllHorizons : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (B : Constraint m) (g : Objective m),
    Nonnegative g → Submodular g → MonotoneObjective g →
    ∀ L : List (Fin m), L.Nodup → Basis B univ L.toFinset → Optimal B g L →
    ∀ a : ℝ, 0 < a → Horizon B g a L

theorem guarantee_of_horizon (h : AllHorizons) : MonotoneMatroidGuarantee := by
  apply guarantee_of_heights
  intro m B g hg hs hm L hd hb ho a ha
  by_cases hn : 0 < m
  · exact (truncation_of_horizon B g a L hn hm hs hd ha
      (h m hn B g hg hs hm L hd hb ho a ha)).height
  have he : L = [] := by
    cases L with
    | nil => rfl
    | cons i l => exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
  rw [he,owners,mul_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun π _ =>
    integral_nonneg fun u => stamped_nonneg g _ hm hs []
      (buyers π (accepted g B π u)) (times g B π u) ∅ a)

end
end Secretary.Master
