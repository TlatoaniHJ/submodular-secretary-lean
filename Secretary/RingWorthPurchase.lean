import Secretary.RingGapRate

/-! Compare the greedy extension across a purchase, charging weight
losses only on the original maximizing set. Keep the buyer's old
weight until contraction, at which point it cannot be used again. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable {A : Items n} (T : Items n) {w u W : Fin n → ℝ} {c : Fin n}

theorem worth_mono (ha : M.indep A = true) (hu : ∀ i, 0 ≤ u i) (h : w ≤ u) :
    worth M A T w ≤ worth M A T u := by
  obtain ⟨hk,hi⟩ := packing_valid M A T w ha
  exact (Finset.sum_le_sum fun i _ => h i).trans (worth_upper M A T u hu hk hi)

theorem worth_purchase (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (h : w ≤ W) (hc : c ∉ A) (hi : M.indep (insert c A) = true) :
    worth M A T w ≤ worth M (insert c A) T u + contraction M A T W c +
      ∑ i ∈ (packing M A T w).erase c, max 0 (w i - u i) := by
  let v := fun i => if i = c then w i else min (w i) (u i)
  have hv (i) : 0 ≤ v i := by
    unfold v
    split
    · exact hw i
    exact le_min (hw i) (hu i)
  have he : v ≤ W := by
    intro i
    unfold v
    split
    · exact h i
    exact (min_le_left _ _).trans (h i)
  have hm := contraction_mono M T hv he Finset.Subset.rfl hc hi
  have h₁ : worth M (insert c A) T v ≤ worth M (insert c A) T u := by
    obtain ⟨hk,hk'⟩ := packing_valid M (insert c A) T v hi
    refine le_trans ?_ (worth_upper M _ _ _ hu hk hk')
    apply Finset.sum_le_sum
    intro i hi'
    have hn : i ≠ c := fun e => (Finset.mem_sdiff.mp (hk hi')).2 (Finset.mem_insert.mpr (.inl e))
    simp [v,hn]
  have h₂ : worth M A T w - worth M A T v ≤
      ∑ i ∈ (packing M A T w).erase c, max 0 (w i - u i) := by
    obtain ⟨hk,hk'⟩ := packing_valid M A T w (M.hereditary (Finset.subset_insert _ _) hi)
    refine le_trans (sub_le_sub le_rfl (worth_upper M _ _ _ hv hk hk')) ?_
    rw [worth,← Finset.sum_sub_distrib,← Finset.sum_erase _ (a:=c) (by simp [v])]
    refine Finset.sum_le_sum fun i hi' => ?_
    rw [show v i = min (w i) (u i) by simp [v,(Finset.mem_erase.mp hi').1]]
    rw [min_def]
    split
    · rw [sub_self]; exact le_max_left _ _
    exact le_max_right _ _
  unfold contraction at hm ⊢
  linarith only [hm,h₁,h₂]

variable {f} {O : Items n} {d : Fin n → ℝ} {p : Fin n → ℝ}

theorem thinWeight_release (hf : Submodular f) (hd : Caps f O d)
    (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (U A : Items n) (c : Fin n) :
    thinWeight f O d (insert c U) A p ≤ thinWeight f O d U A p := by
  intro i
  unfold thinWeight
  split
  · refine coinMean_mono (fun j _ => hp j) (fun J => ?_) _
    simp only [coinDiff,Finset.union_insert]
    have h := marginal_release hf hd.nonneg (O ∪ U) A (J.erase i) i c
    rwa [Finset.insert_erase_eq_insert] at h
  exact le_rfl

theorem thinWeight_purchase (hf : Submodular f) (hd : Caps f O d)
    (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (U S : Items n) (q : State n)
    {i : Fin n} (hne : c ≠ i) (hi : i ∈ O) :
    max 0 (thinWeight f O d (insert c U) q.2 p i -
        thinWeight f O d U (purchase M f S c q).2 p i) ≤
      gapCost f O d U q.2 c p i + (1 - p c) * thinSlope f O d U q.2 p i c := by
  have he := add_nonneg (gapCost_nonneg U q.2 c hf hd hp i)
    (mul_nonneg (sub_nonneg.mpr (hp c).2) (thinSlope_nonneg U q.2 hf hd hp i c))
  apply max_le he
  by_cases h : (purchase M f S c q).2 = q.2
  · rw [h]
    exact (sub_nonpos.mpr (thinWeight_release hf hd hp U q.2 c i)).trans he
  have h' : (purchase M f S c q).2 = insert c q.2 := by
    by_cases hc : c ∈ choices M f S q
    · rw [purchase,ite_eq_left hc] at h ⊢
      split
      · rfl
      next ht => exact (h (by rw [ite_eq_right ht])).elim
    exact (h (by rw [purchase,ite_eq_right hc])).elim
  rw [h',thinWeight_drop U q.2 c hd p hne hi]

end
end Secretary.General.Forecast.Rings
