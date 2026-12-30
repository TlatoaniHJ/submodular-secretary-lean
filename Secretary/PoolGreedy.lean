import Secretary.StopMean

/-! Greedy selection from a pool. Elements already considered cannot
have positive marginal value. The two lower bounds on the sum of the
next core payoffs allow the comparison to keep the current value. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n)

def poolBuy (l : List (Fin n)) : Items n := l.foldl (buy f) ∅

theorem poolBuy_empty : poolBuy f [] = ∅ := rfl

theorem poolBuy_step (l : List (Fin n)) (i : Fin n) :
    poolBuy f (l ++ [i]) = buy f (poolBuy f l) i := by
  simp [poolBuy]

theorem poolBuy_sub (l : List (Fin n)) : poolBuy f l ⊆ l.toFinset := by
  induction l using List.reverseRecOn with
  | nil => simp [poolBuy_empty]
  | append_singleton l i ih =>
    rw [poolBuy_step]
    simp only [List.toFinset_append,List.toFinset_cons,List.toFinset_nil,union_comm]
    unfold buy
    split
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)

theorem poolBuy_blocked (hf : Submodular f) (l : List (Fin n)) (x : Fin n)
    (hx : x ∈ l) : f (insert x (poolBuy f l)) ≤ f (poolBuy f l) := by
  induction l using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton l i ih =>
    rw [poolBuy_step]
    by_cases he : x = i
    · subst i
      unfold buy
      split
      · simp
      · exact le_of_not_gt ‹_›
    have hp := ih (by simpa [he] using hx)
    unfold buy
    split
    · have h := hf (insert x (poolBuy f l)) (insert i (poolBuy f l))
      rw [show insert x (poolBuy f l) ∪ insert i (poolBuy f l) =
        insert x (insert i (poolBuy f l)) by ext; simp; grind,
        show insert x (poolBuy f l) ∩ insert i (poolBuy f l) =
          poolBuy f l by ext; simp; grind] at h
      linarith
    · exact hp

theorem pool_keep (l : List (Fin n)) (i : Fin n) :
    f (poolBuy f l) ≤ f (poolBuy f (l ++ [i])) := by
  rw [poolBuy_step]
  exact sub_nonneg.mp ((le_max_right _ _).trans_eq (buy_gain f _ i).symm)

theorem pool_core_step (hf : Submodular f) (l : List (Fin n)) (G : Items n) :
    ((G \ l.toFinset).card - (1:ℝ)) * f (poolBuy f l) + f (G ∪ poolBuy f l) ≤
      ∑ i ∈ G \ l.toFinset, f (poolBuy f (l ++ [i])) := by
  have h := profit_sum f (poolBuy f l) G hf
  have he : ∑ i ∈ G, profit f (poolBuy f l) i =
      ∑ i ∈ G \ l.toFinset, profit f (poolBuy f l) i := by
    symm
    apply sum_subset sdiff_subset
    intro i hi hn
    have hm : i ∈ l := List.mem_toFinset.mp (by simpa [hi] using hn)
    exact max_eq_right (sub_nonpos.mpr (poolBuy_blocked f hf l i hm))
  rw [he] at h
  simp only [← buy_gain,← poolBuy_step,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith

theorem pool_singleton (i : Fin n) : f {i} ≤ f (poolBuy f [i]) := by
  change f {i} ≤ f (buy f ∅ i)
  unfold buy
  split
  · exact le_rfl
  · exact le_of_not_gt ‹_›


end
end Secretary.RankStop
