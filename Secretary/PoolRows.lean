import Secretary.PoolCore

/-! Induction on the number of draws. The falling factorial absorbs
the normalization for the next choice. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n) (f : Objective n)

theorem covers_transfer (hG : G ⊆ T) {j x : ℕ} (hj : j < T.card) {p : PoolPay}
    (h : covers L G f j p
      ((if x = 0 then 0 else sliceBranch L G j (x-1) G (fun _ => 1)) +
        sliceBranch L G j x (T \ G) (fun _ => 1))
      ((if x = 0 then 0 else poolBranch f (slice L G j (x-1)) (L.path j) G) +
        poolBranch f (slice L G j x) (L.path j) (T \ G))) :
    rowBound L G f (j+1) x p := by
  have hm := slice_draw L G hG hj x (fun _ => 1)
  simp only [mul_one] at hm
  have hv := slice_draw L G hG hj x (fun l => f (poolBuy f l))
  unfold poolBranch at h
  unfold sliceBranch at hm hv
  unfold sliceBranch at h
  rw [← hm,← hv] at h
  unfold rowBound covers sliceMass sliceValue poolMoment
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  constructor
  · rw [h.1]
    ring
  · exact le_trans h.2 (le_of_eq (by ring))

theorem poolRow_start (hn : Nonnegative f) (x : Fin (G.card+1)) :
    rowBound L G f 0 x.val ((poolRow G.card (T \ G).card 0).get x) := by
  have he : sliceMass L G 0 x.val = if x.val = 0 then (∑ ω, L.w ω) else 0 := by
    unfold sliceMass
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro ω _
    by_cases h : L.w ω = 0
    · simp [slice,h]
    simp [slice,L.start ω h,owned,eq_comm]
  have hp : 0 ≤ sliceValue L G f 0 x.val :=
    sum_nonneg fun ω _ => mul_nonneg (slice_pos L G 0 x.val ω) (hn _)
  unfold rowBound covers
  rw [poolRow,Vector.get_ofFn,he]
  split <;> simp [poolValue,nullPay] <;> positivity

theorem poolRow_bound (hn : Nonnegative f) (hf : Submodular f) (hG : G ⊆ T)
    {j : ℕ} (hj : j ≤ T.card) (x : Fin (G.card+1)) :
    rowBound L G f j x.val ((poolRow G.card (T \ G).card j).get x) := by
  induction j generalizing x with
  | zero => exact poolRow_start L G f hn x
  | succ j ih =>
    rw [poolRow,Vector.get_ofFn]
    apply covers_transfer L G f hG hj
    apply covers_add
    · split
      · exact covers_null L G f j
      · exact core_bound L G f hn hf (Nat.le_of_succ_le hj)
          (ih (Nat.le_of_succ_le hj) ⟨x.val-1,by omega⟩)
    · exact outside_bound L G f (Nat.le_of_succ_le hj) (ih (Nat.le_of_succ_le hj) x)


end
end Secretary.RankStop
