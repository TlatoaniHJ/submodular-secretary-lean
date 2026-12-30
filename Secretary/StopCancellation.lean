import Secretary.StopFuture

/-! When weighted by the calendar counts, all changes in online
continuation value sum to zero, separately for every observed set
and every purchase list. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem arrivals_seen (hx : x ∈ S) : arrivals p f S r x = 0 := by
  have h (A : Items n) : A.erase x ≠ S :=
    fun he => notMem_erase _ _ (he.symm ▸ hx)
  simp [arrivals,supply,roomAt,h]

theorem arrivals_common :
    ∃ a : ℝ, ∀ i ∈ Sᶜ, arrivals p f S r i = a := by
  by_cases h : Sᶜ.Nonempty
  · obtain ⟨i,hi⟩ := h
    exact ⟨_,fun j hj => arrivals_equal p f S r j (mem_compl.mp hj) (mem_compl.mp hi)⟩
  exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem cancel_weighted :
    ∑ i : Fin n, (arrivals p f S r i * onArrival S r i (future p f) +
      purchases p f S r i * onPurchase S r i (future p f)) = 0 := by
  obtain ⟨a,ha⟩ := arrivals_common p f S r
  simp only [← acceptProb_balance p f S r, mul_assoc, ← mul_add]
  rw [← sum_subset (subset_univ Sᶜ) (by
    intro i _ hi
    simp [arrivals_seen p f S r i (by simpa using hi)])]
  rw [← mul_zero a,← cancel_future p f S r,mul_sum]
  exact sum_congr rfl (fun i hi => by rw [ha i hi])

def changeTotal (V : Potential n) :=
  ∑ i : Fin n, ∑ A : Items n, ∑ u ∈ sequences n k,
    (arrivals p f A u i * onArrival A u i V + purchases p f A u i * onPurchase A u i V)

theorem changeTotal_zero : changeTotal p f (future p f) = 0 := by
  unfold changeTotal
  rw [sum_comm]
  apply sum_eq_zero
  intro A _
  rw [sum_comm]
  exact sum_eq_zero fun u _ => cancel_weighted p f A u

end
end Secretary.RankStop
