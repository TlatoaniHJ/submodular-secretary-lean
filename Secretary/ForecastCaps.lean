import Secretary.ForecastSample
import Secretary.GeneralReduction
import Secretary.Shares

/-! Caps and the normalization of the general-matroid comparison.
The entire forecast can use the original units of value. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

structure Caps (f : Objective n) (O : Items n) (d : Fin n → ℝ) : Prop where
  shares : Profiles.Shares f O d
  nonneg : ∀ i, 0 ≤ d i
  outside : ∀ i ∉ O, d i = 0

def Best (M : Constraint n) (f : Objective n) (O : Items n) : Prop :=
  M.indep O = true ∧ ∀ S, M.indep S = true → f S ≤ f O

variable {M : Constraint n} {O : Items n}

theorem best_exists (M : Constraint n) (f : Objective n) : ∃ O, Best M f O := by
  let S := univ.filter fun X => M.indep X = true
  obtain ⟨O,ho,h⟩ := S.exists_max_image f ⟨∅,mem_filter.mpr ⟨mem_univ _,M.empty⟩⟩
  exact ⟨O,(mem_filter.mp ho).2,fun X hx => h X (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

theorem zeroed_nonneg (hf : Nonnegative f) : Nonnegative (zeroed f) := by
  intro S
  unfold zeroed
  split
  · exact le_rfl
  · exact hf S

theorem caps_exist (hf : Nonnegative f) (hs : Submodular f) (h : Best M f O) (ho : O.Nonempty) :
    ∃ d, Caps (zeroed f) O d := by
  obtain ⟨q,hq⟩ := Profiles.shares_exist (zeroed_nonneg hf) (zeroed_submodular _ hf hs) ho
  let d := fun i => if i ∈ O then q i else 0
  have eq (S : Items n) (hS : S ⊆ O) : ∑ i ∈ S, d i = ∑ i ∈ S, q i :=
    sum_congr rfl fun i hi => ite_eq_left (hS hi)
  refine ⟨d,⟨(eq O Subset.rfl).trans hq.total,
    fun S hS => (eq S hS).le.trans (hq.lower _ hS)⟩,?_,fun i hi => ite_eq_right hi⟩
  intro i
  by_cases hi : i ∈ O
  · have he : zeroed f (O.erase i) ≤ f (O.erase i) := by
      unfold zeroed
      split
      · exact hf _
      · exact le_rfl
    have hx := (hq.lower _ (erase_subset i O)).trans
      (he.trans (h.2 _ (M.hereditary (erase_subset i O) h.1)))
    have hh := hq.total
    rw [← sum_erase_add _ _ hi,zeroed,ite_eq_right ho.ne_empty] at hh
    simp only [d,hi,ite_true]
    linarith only [hh,hx]
  · simp [d,hi]

theorem sample_nonneg (hf : Nonnegative f) (hd : Caps f O d) (Q : Items n) :
    0 ≤ sample f d Q := by
  obtain ⟨X,_,_,he⟩ := realize f d (empty_subset Q) Q
  rw [sample,he]
  exact add_nonneg (hf _) (sum_nonneg fun _ _ => hd.nonneg _)

theorem sample_cap (hf : Normalized f) (d : Fin n → ℝ) (Q : Items n) :
    sample f d Q ≤ ∑ i ∈ Q, d i := by
  simpa [sample,loss,show f ∅ = 0 from hf] using test f d Q (Subset.rfl : ∅ ⊆ (∅ : Items n))
    (empty_subset Q)

theorem sample_on (hf : Normalized f) (hd : Caps f O d) (h : J ⊆ O) :
    sample f d J = ∑ i ∈ J, d i := by
  apply le_antisymm (sample_cap hf d J)
  obtain ⟨X,_,hx,he⟩ := realize f d (empty_subset J) J
  rw [sample,he,loss,← sum_sdiff hx,add_comm]
  exact add_le_add_left (hd.shares.lower _ (hx.trans h)) _

theorem sample_off (hf : Normalized f) (hn : Nonnegative f) (hd : Caps f O d)
    (h : Disjoint J O) : sample f d J = 0 := by
  apply le_antisymm _ (sample_nonneg hn hd _)
  exact (sample_cap hf d J).trans_eq
    (sum_eq_zero fun i hi => hd.outside i (disjoint_left.mp h hi))

theorem optimal_reduction
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
      ∀ O, Best M f O → O.Nonempty → f ∅ < 0.28121 * f O →
      ∀ d, Caps (zeroed f) O d → 0.28121 * f O ≤ positiveExpected M f) :
    GeneralMatroidGuarantee := by
  apply guarantee_of_positive
  intro n M f hf hs S hS _ hp
  obtain ⟨O,ho⟩ := best_exists M f
  have hh := mul_le_mul_of_nonneg_left (ho.2 S hS) (by norm_num : (0:ℝ) ≤ 0.28121)
  have ht := hp.trans_le hh
  have hn : O.Nonempty := by
    by_contra! he
    rw [he] at ht
    linarith [hf ∅]
  obtain ⟨d,hd⟩ := caps_exist hf hs ho hn
  exact hh.trans (h n M f hf hs O ho hn ht d hd)

end
end Secretary.General.Forecast
