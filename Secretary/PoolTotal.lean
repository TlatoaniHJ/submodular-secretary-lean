import Secretary.PoolRows

/-! The random ordered pool bound, summed over the core counts.
All numerator coefficients are computed by the integer recurrence. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n) (f : Objective n)

theorem poolValue_list (v : List PoolPay) :
    poolValue T G f (v.foldr addPay nullPay) = (v.map (poolValue T G f)).sum := by
  induction v with
  | nil => simp [poolValue,nullPay]
  | cons a v ih =>
    rw [List.foldr_cons,List.map_cons,List.sum_cons,← ih]
    simp only [poolValue,addPay,Nat.cast_add]
    ring

theorem poolValue_row (j : ℕ) :
    poolValue T G f (poolNumerator G.card (T \ G).card j) =
      ∑ x, poolValue T G f ((poolRow G.card (T \ G).card j).get x) := by
  unfold poolNumerator
  rw [poolValue_list]
  have he (m : ℕ) (v : Vector PoolPay m) : v.toList = List.ofFn v.get := by
    have h : Vector.ofFn v.get = v := by ext; simp; rfl
    exact (congrArg Vector.toList h.symm).trans Vector.toList_ofFn
  rw [he,List.map_ofFn,List.sum_ofFn]
  rfl

theorem slice_partition (j : ℕ) (ω : Ω) :
    (∑ x : Fin (G.card+1), slice L G j x.val ω) = L.w ω := by
  let i : Fin (G.card+1) := ⟨owned G (L.path j ω),Nat.lt_succ_of_le
    (card_le_card inter_subset_left)⟩
  have h (x : Fin (G.card+1)) :
      slice L G j x.val ω = if i = x then L.w ω else 0 := by
    simp only [slice,Fin.ext_iff,i]
  simp only [h,Fintype.sum_ite_eq]

theorem pool_bound (hn : Nonnegative f) (hf : Submodular f) (hG : G ⊆ T)
    {j : ℕ} (hj : j ≤ T.card) :
    poolValue T G f (poolNumerator G.card (T \ G).card j) * (∑ ω, L.w ω) ≤
      poolScale (T \ G).card * (T.card.descFactorial j : ℝ) *
        (∑ ω, L.w ω * f (poolBuy f (L.path j ω))) := by
  rw [poolValue_row,sum_mul]
  apply le_trans (sum_le_sum (s := univ)
    (fun x _ => (poolRow_bound L G f hn hf hG hj x).2))
  rw [← mul_sum]
  unfold sliceValue poolMoment
  rw [sum_comm]
  simp only [← sum_mul,slice_partition]
  exact le_rfl


end
end Secretary.RankStop
