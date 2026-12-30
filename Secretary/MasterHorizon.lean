import Secretary.PaymentPrice

/-! Joint-horizon comparison on the auxiliary marked Poisson clock.
All analytical estimates use this same process. The remaining transfer
compares its income to the payment ledger of the online program. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Arrival Payments Payments.Weight Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

/-- The joint-horizon bound with the master-clock income. -/
theorem master_horizon (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hi : M.indep O.toFinset = true) (ho : Optimal M f O) (hz : 0 < z) :
    correction M f (exterior f (f O.toFinset) z M O) (f O.toFinset) z ≤
      income M f O z - cutoff * ((ownerSet f (f O.toFinset) z O ∅).card : ℝ) := by
  have h1 := Allocation.payment_price M f O z hn hm hf hi
  have h2 := Allocation.allocation M f O z hn hm hf hd hi ho hz
  unfold Allocation.outside at h1
  unfold Probe.owners at h2
  linarith only [h1,h2]

/-- The comparison needed between the clock and the actual stored-birth
program. This concerns the same ledger that bounds the program's payoff. -/
def PaymentTransfer : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (B : Constraint m) (g : Objective m),
    Nonnegative g → Submodular g → MonotoneObjective g →
    ∀ L : List (Fin m), L.Nodup → Basis B univ L.toFinset → Optimal B g L →
    ∀ a : ℝ, 0 < a → income B g L a ≤ paymentMean B g L a

theorem horizons_of_transfer (h : PaymentTransfer) : AllHorizons := by
  intro m hn B g hg hs hm L hd hb ho a ha
  exact (master_horizon B g L a hn hm hs hd hb.2.1 ho ha).trans
    (sub_le_sub (h m hn B g hg hs hm L hd hb ho a ha) le_rfl)

theorem guarantee_of_transfer (h : PaymentTransfer) : MonotoneMatroidGuarantee :=
  guarantee_of_horizon (horizons_of_transfer h)

end
end Secretary.Master
