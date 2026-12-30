import Secretary.History
import Secretary.Greedy

/-! Reduction of the matroid guarantee to the outstanding height inequality.
All expectations here refer directly to the stored-birth algorithm. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Payments
open Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n))

def Optimal : Prop := ∀ B, M.indep B = true → f B ≤ f O.toFinset

theorem optimal_basis (hm : MonotoneObjective f) :
    ∃ O : List (Fin n), O.Nodup ∧ Basis M univ O.toFinset ∧ Optimal M f O := by
  let I := (univ : Finset (Items n)).filter (fun A => M.indep A)
  have hI : I.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,M.empty⟩⟩
  obtain ⟨A,ha,hmax⟩ := I.exists_max_image f hI
  obtain ⟨_, hb, _⟩ := nominee_basis M univ A univ (fun _ => 0) (subset_univ _)
    Subset.rfl (mem_filter.mp ha).2
  let B := A ∪ ((nominees A univ (fun _ => 0)).run M univ).1
  refine ⟨B.toList,B.nodup_toList,by rwa [toList_toFinset],?_⟩
  intro T ht
  rw [toList_toFinset]
  exact (hmax T (mem_filter.mpr ⟨mem_univ _,ht⟩)).trans (hm A B subset_union_left)

variable (π : Equiv.Perm (Fin n))

theorem charge_mass (hm : MonotoneObjective f) (ho : Optimal M f O) (u : Tape n) :
    Mass (charge f M π O u) ((algorithm n).payoff M f π u - f ∅) := by
  have hi : M.indep (accepted f M π u) = true :=
    ((algorithm n).invariant M f u ((List.finRange n).map π)).2.1
  have h := payment_identity f hm O (history f M π u) (by rw [history_bought]; exact ho _ hi)
  rw [history_bought] at h
  exact h

theorem charge_integrable (hm : MonotoneObjective f) (hs : Submodular f)
    (ho : Optimal M f O) :
    Integrable (Function.uncurry (charge f M π O)) ((law n).prod volume) := by
  let := law_probability n
  apply (integrable_prod_iff (measurable_charge f M π O).aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun u => (charge_mass M f O π hm ho u).1), ?_⟩
  have he (u : Tape n) : (∫ z, ‖charge f M π O u z‖) = (algorithm n).payoff M f π u - f ∅ := by
    have hpos (z : ℝ) : 0 ≤ charge f M π O u z :=
      stamped_nonneg f _ hm hs O (buyers π (accepted f M π u)) (times f M π u) ∅ z
    simp only [Real.norm_eq_abs,abs_of_nonneg (hpos _)]
    exact (charge_mass M f O π hm ho u).2
  simp only [Function.uncurry_apply_pair, he]
  exact (payoff_integrable M f π).sub (integrable_const _)

def paymentMean (z : ℝ) :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π, ∫ u, charge f M π O u z ∂law n

theorem paymentMean_mass (hm : MonotoneObjective f) (hs : Submodular f)
    (ho : Optimal M f O) :
    Mass (paymentMean M f O) ((algorithm n).expected M f - f ∅) := by
  let := law_probability n
  have hi (π : Equiv.Perm (Fin n)) :
      Integrable (fun z => ∫ u, charge f M π O u z ∂law n) volume :=
    (charge_integrable M f O π hm hs ho).integral_prod_right
  have he (π : Equiv.Perm (Fin n)) :
      (∫ z, ∫ u, charge f M π O u z ∂law n) =
        (∫ u : Tape n, (algorithm n).payoff M f π u ∂law n) - f ∅ := by
    rw [← integral_integral_swap (charge_integrable M f O π hm hs ho)]
    simp only [(charge_mass M f O π hm ho _).2]
    rw [integral_sub (payoff_integrable M f π) (integrable_const _)]
    simp
  refine ⟨(integrable_finsetSum _ (fun π _ => hi π)).const_mul _, ?_⟩
  unfold paymentMean
  rw [integral_const_mul, integral_finsetSum _ (fun π _ => hi π)]
  simp only [he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_sub]
  have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')
  rw [← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  rfl

theorem owners_zero (V : ℝ) (A : Items n) {z : ℝ} (hz : z ≤ 0) :
    owners f V O A z = 0 := by
  induction O generalizing A with
  | nil => rfl
  | cons i l ih => simp [owners,layer,Set.indicator, hz.not_gt,ih]

/-- The remaining analytic claim, stated for the realized payments of the
online algorithm. The auxiliary process must establish this inequality. -/
def HeightBound : Prop :=
  ∀ z : ℝ, 0 < z → cutoff * owners f (f O.toFinset) O ∅ z ≤ paymentMean M f O z

theorem value_of_height (hf : Nonnegative f) (hm : MonotoneObjective f)
    (hs : Submodular f) (ho : Optimal M f O) (h : HeightBound M f O) :
    cutoff * f O.toFinset ≤ (algorithm n).expected M f := by
  obtain ⟨hi, hv⟩ := paymentMean_mass M f O hm hs ho
  obtain ⟨hj, hw⟩ := owner_mass f (f O.toFinset) hm O ∅
  have hle (z : ℝ) : cutoff * owners f (f O.toFinset) O ∅ z ≤ paymentMean M f O z := by
    by_cases hz : 0 < z
    · exact h z hz
    rw [owners_zero f O _ _ (not_lt.mp hz),mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun π _ =>
      integral_nonneg fun u => stamped_nonneg f _ hm hs O
        (buyers π (accepted f M π u)) (times f M π u) ∅ z)
  have hc := integral_mono (hj.const_mul cutoff) hi hle
  rw [integral_const_mul, hw, hv] at hc
  simp only [cap,empty_union,min_self,min_eq_left (hm ∅ O.toFinset (empty_subset _))] at hc
  linarith [mul_le_mul_of_nonneg_right cutoff_bounds.2 (hf ∅)]

/-- Precisely the remaining sufficient hypothesis on the online process. -/
def AllHeights : Prop :=
  ∀ (n : ℕ) (M : Constraint n) (f : Objective n),
    Nonnegative f → Submodular f → MonotoneObjective f →
    ∀ O : List (Fin n), O.Nodup → Basis M univ O.toFinset → Optimal M f O →
      HeightBound M f O

/-- A conditional reduction, not an unconditional competitive guarantee. -/
theorem guarantee_of_heights (h : AllHeights) : MonotoneMatroidGuarantee := by
  refine ⟨algorithm, fun m => ⟨(resources m).1, ?_, (resources m).2⟩⟩
  intro N g hg hs hm
  refine ⟨payoff_integrable N g, ?_⟩
  intro B hb
  obtain ⟨L,hd,hb',ho⟩ := optimal_basis N g hm
  exact (mul_le_mul_of_nonneg_left (ho B hb) cutoff_bounds.1.le).trans
    (value_of_height N g L hg hm hs ho (h m N g hg hs hm L hd hb' ho))

end
end Secretary.Payments
