import Secretary.SamplePlay

/-! Deleting labels whose singleton value does not exceed the
empty-set value cannot hurt greedy selection. It frees consideration
slots without removing a positive marginal. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

theorem buy_zero (hf : Submodular f) (A : Items n) (i : Fin n) (hi : f {i} ≤ f ∅) :
    buy f A i = A := by
  by_cases h : i ∈ A
  · simp [buy,insert_eq_of_mem h]
  have hv := hf {i} A
  rw [singleton_union,show ({i} : Items n) ∩ A = ∅ by ext; simp; grind] at hv
  unfold buy
  exact ite_eq_right (by linarith)

theorem pool_filter (hf : Submodular f) (P : Fin n → Bool)
    (hp : ∀ i, P i ≠ true → f {i} ≤ f ∅) (l : List (Fin n)) :
    poolBuy f (l.filter P) = poolBuy f l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l i ih =>
    rw [List.filter_append,poolBuy_step]
    by_cases h : P i = true
    · simp [h,poolBuy_step,ih]
    · simp [h,buy_zero f hf _ i (hp _ h),ih]

theorem pool_prefix_le {l r : List (Fin n)} (h : l <+: r) :
    f (poolBuy f l) ≤ f (poolBuy f r) := by
  obtain ⟨z,rfl⟩ := h
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z i ih =>
    rw [← List.append_assoc]
    exact ih.trans (pool_keep f _ _)

theorem pool_filter_le (hf : Submodular f) (P : Fin n → Bool)
    (hp : ∀ i, P i ≠ true → f {i} ≤ f ∅) (l : List (Fin n)) :
    f (poolBuy f (l.take k)) ≤ f (poolBuy f ((l.filter P).take k)) := by
  rw [← pool_filter f hf P hp (l.take k)]
  apply pool_prefix_le
  have h := ((List.take_prefix k l).filter P).take k
  rwa [List.take_of_length_le (List.length_filter_le _ _ |>.trans (List.length_take_le _ _))] at h

theorem sampleGain_le (s : Fin n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hf : Submodular f) (hs : ∀ i, s i ≤ f ∅ → f {i} ≤ f ∅) :
    sampleGain s p b k f ≤ positiveGain b k f s p := by
  unfold sampleGain positiveGain
  apply sum_le_sum
  intro ω _
  apply mul_le_mul_of_nonneg_left _ (sampleWeight_pos p hp ω)
  let P := fun i => decide (f ∅ < s i)
  have he : poolOrder (positives b (f ∅) s ω.1) ω.2 =
      (poolOrder (qualifies s b ω.1) ω.2).filter P := by
    unfold poolOrder
    rw [List.filter_filter]
    simp [positives,P,Bool.and_comm]
  rw [he]
  exact pool_filter_le k f hf P (fun i h => hs i (by simpa [P] using h)) _


end
end Secretary.RankStop
