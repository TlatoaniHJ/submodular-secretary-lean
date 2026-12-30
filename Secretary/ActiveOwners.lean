import Secretary.OwnerSet

/-! Compare owners whose current credit reaches the threshold with
initial owners whose current marginal still reaches it. The difference
is a nonnegative reserve for later charges. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival
noncomputable section
variable {n : ℕ} (f : Objective n) (V z : ℝ) (O : List (Fin n)) (A : Items n)
variable (hm : MonotoneObjective f) (hf : Submodular f)

include hm hf in
theorem ownerSet_anti {A B : Items n} (h : A ⊆ B) :
    ownerSet f V z O B ⊆ ownerSet f V z O A := by
  induction O generalizing A B with
  | nil => exact Subset.rfl
  | cons i O ih =>
    have ht := ih (insert_subset_insert i h)
    simp only [ownerSet]
    by_cases hi : z ≤ gain f V B i
    · rw [ite_eq_left hi,ite_eq_left (hi.trans (diminishing f V hm hf h i))]
      exact insert_subset_insert i ht
    rw [ite_eq_right hi]
    split
    · exact ht.trans (subset_insert _ _)
    · exact ht

include hm hf in
theorem owner_high (i : Fin n) (hi : i ∈ ownerSet f V z O A) :
    z ≤ gain f V A i := by
  induction O generalizing A with
  | nil => simp [ownerSet] at hi
  | cons j O ih =>
    simp only [ownerSet] at hi
    have h : i ∈ ownerSet f V z O (insert j A) → z ≤ gain f V A i :=
      fun hj => (ih _ hj).trans (diminishing f V hm hf (subset_insert j A) i)
    split at hi
    next hj =>
      rcases mem_insert.mp hi with rfl|hi
      · exact hj
      · exact h hi
    · exact h hi

def active := (ownerSet f V z O ∅).filter (fun i => z ≤ gain f V A i)
def reserve : ℝ := ((active f V z O A).card : ℝ) - owners f V O A z

include hm hf in
theorem reserve_nonneg (hd : O.Nodup) (hz : 0 < z) : 0 ≤ reserve f V z O A := by
  rw [reserve,owner_count f V z O A hd hz]
  exact sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card fun i hi =>
    mem_filter.mpr ⟨ownerSet_anti f V z O hm hf (empty_subset A) hi,
      owner_high f V z O A hm hf i hi⟩))

include hm hf in
theorem reserve_empty (hd : O.Nodup) (hz : 0 < z) : reserve f V z O ∅ = 0 := by
  have he : active f V z O ∅ = ownerSet f V z O ∅ :=
    filter_true_of_mem (fun i hi => owner_high f V z O ∅ hm hf i hi)
  rw [reserve,owner_count f V z O ∅ hd hz,he,sub_self]

theorem gamma_anti : AntitoneOn gamma (Set.Icc cutoff 1) := by
  intro s hs t ht hst
  have hp := cutoff_bounds.1.trans_le hs.1
  have hq := hp.trans_le hst
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at hlog
  have h1 := mul_le_mul_of_nonneg_right hlog hq.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hq.ne',one_mul] at h1
  have h2 := Real.log_le_log cutoff_bounds.1 hs.1
  rw [show Real.log cutoff = -1 by simp [cutoff,one_div]] at h2
  simp only [gamma,one_div,Real.log_inv]
  nlinarith only [h1,mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr h2)]

end
end Secretary.Payments
