import Secretary.IncomeMass
import Secretary.MasterHeight

/-! Auxiliary matroid secretary guarantee. The final comparison with
the stored-birth program needs only the two expected objective values.
It need not identify payments at each individual threshold. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Arrival Payments Calendar Residual Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

/-- Expected value at time one of the set purchased by the auxiliary
clock. The statistic ignores both sampling sets. -/
def outcome := mean M f (fun A _ _ => f A : Probe n) 0 1

theorem master_value (hn : 0 < n) (hf : Nonnegative f) (hs : Submodular f)
    (hm : MonotoneObjective f) (B : Items n) (hb : M.indep B = true) :
    cutoff * f B ≤ outcome M f := by
  obtain ⟨O,hd,hi,ho⟩ := optimal_basis M f hm
  refine (mul_le_mul_of_nonneg_left (ho B hb) cutoff_bounds.1.le).trans ?_
  have hle (z : ℝ) : cutoff * Payments.owners f (f O.toFinset) O ∅ z ≤ income M f O z := by
    by_cases hz : 0 < z
    · exact Height.income_bound M f O hn hm hs hd hi.2.1 ho hz
    rw [owners_zero f O _ _ (not_lt.mp hz),mul_zero,Height.income_zero M f O (not_lt.mp hz)]
  obtain ⟨ha,ea⟩ := owner_mass f (f O.toFinset) hm O ∅
  obtain ⟨hc,ec⟩ := Height.income_mass M f O hn hm
  have h := integral_mono (ha.const_mul cutoff) hc hle
  rw [integral_const_mul,ea,ec] at h
  simp only [cap,empty_union,min_self,min_eq_left (hm ∅ O.toFinset (empty_subset _))] at h
  have hcap : mean M f (lift (Height.payoff f (f O.toFinset))) 0 1 ≤ outcome M f :=
    mean_le M f _ _ 0 1 fun _ _ _ _ _ => min_le_left _ _
  linarith only [h,hcap,mul_le_mul_of_nonneg_right cutoff_bounds.2 (hf ∅)]

/-- A weaker sufficient comparison than PaymentTransfer. All random
permutations and private tapes on the right are those of the actual
online algorithm, with its counted oracle calls. -/
def FinalComparison : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (B : Constraint m) (g : Objective m),
    Nonnegative g → Submodular g → MonotoneObjective g →
      outcome B g ≤ (algorithm m).expected B g

theorem guarantee_of_final (h : FinalComparison) : MonotoneMatroidGuarantee := by
  refine ⟨algorithm, fun m => ⟨(resources m).1, ?_, (resources m).2⟩⟩
  intro B g hg hs hm
  refine ⟨payoff_integrable B g, ?_⟩
  intro A ha
  by_cases hn : 0 < m
  · exact (master_value B g hn hg hs hm A ha).trans (h m hn B g hg hs hm)
  obtain ⟨L,_,_,ho⟩ := optimal_basis B g hm
  have he : L = [] := by
    cases L with
    | nil => rfl
    | cons i l => exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
  apply (mul_le_mul_of_nonneg_left (ho A ha) cutoff_bounds.1.le).trans
  apply value_of_height B g L hg hm hs ho
  intro a _
  rw [he,Payments.owners,mul_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun π _ =>
    integral_nonneg fun u => stamped_nonneg g _ hm hs []
      (buyers π (accepted g B π u)) (times g B π u) ∅ a)

end
end Secretary.Master
