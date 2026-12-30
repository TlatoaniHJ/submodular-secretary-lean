import Secretary.PoolArithmetic
import Secretary.PoolSlice

/-! Joint counts and joint rewards for a single row of the pool
recurrence. The same invariant covers the individual branches. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n) (f : Objective n)

def poolValue (T G : Items n) (f : Objective n) (p : PoolPay) := p.core * f G + p.outside * ∑ i ∈ T \ G, f {i}

def covers (j : ℕ) (p : PoolPay) (mass value : ℝ) : Prop :=
  p.ways * (∑ ω, L.w ω) = T.card.descFactorial j * mass ∧
  poolValue T G f p * (∑ ω, L.w ω) ≤
    poolScale (T \ G).card * (T.card.descFactorial j : ℝ) * value

def sliceValue (j x : ℕ) := poolMoment f (slice L G j x) (L.path j)

def rowBound (j x : ℕ) (p : PoolPay) : Prop :=
  covers L G f j p (sliceMass L G j x) (sliceValue L G f j x)

def branchBound (j x : ℕ) (S : Items n) (p : PoolPay) : Prop :=
  covers L G f j p (sliceBranch L G j x S (fun _ => 1))
    (poolBranch f (slice L G j x) (L.path j) S)

theorem covers_null (j : ℕ) : covers L G f j nullPay 0 0 := by
  simp [covers,poolValue,nullPay]

theorem covers_add {j : ℕ} {p q : PoolPay} {a b c d : ℝ}
    (hp : covers L G f j p a b) (hq : covers L G f j q c d) :
    covers L G f j (addPay p q) (a+c) (b+d) := by
  have h : poolValue T G f (addPay p q) = poolValue T G f p + poolValue T G f q := by
    simp only [poolValue,addPay,Nat.cast_add]
    ring
  unfold covers
  rw [h,add_mul _ _ (∑ ω, L.w ω), mul_add,mul_add]
  constructor
  · simp only [addPay,Nat.cast_add,add_mul,hp.1,hq.1]
  · exact add_le_add hp.2 hq.2

theorem preserve_branch {j x c : ℕ} {p : PoolPay} (hp : rowBound L G f j x p)
    (S : Items n) (hc : ∀ ω, slice L G j x ω ≠ 0 →
      (S \ (L.path j ω).toFinset).card = c) :
    branchBound L G f j x S ⟨c*p.ways,c*p.core,c*p.outside⟩ := by
  have hv := pool_identity f _ (slice_pos L G j x) (L.path j) S hc
  have he : poolValue T G f ⟨c*p.ways,c*p.core,c*p.outside⟩ = c * poolValue T G f p := by
    simp only [poolValue,Nat.cast_mul]
    ring
  unfold branchBound covers
  rw [he,branch_mass L G S hc]
  constructor
  · rw [Nat.cast_mul,mul_assoc,hp.1,mul_left_comm]
  · rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg c))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem outside_bound {j x : ℕ} (hj : j ≤ T.card) {p : PoolPay}
    (hp : rowBound L G f j x p) :
    branchBound L G f j x (T \ G) (outsidePay (T \ G).card j (j-x) p) := by
  unfold outsidePay
  split
  · subst j
    have hv := pool_outside f _ (slice_pos L G 0 x) (L.path 0) (T \ G)
      (fun ω h => L.start ω (slice_mem L G h).1)
    unfold branchBound covers
    rw [branch_mass L G _ (fun _ => slice_right L G hj)]
    constructor
    · rw [Nat.cast_mul,mul_assoc,hp.1,mul_left_comm]
    · simp only [poolValue,Nat.cast_mul,Nat.cast_zero,zero_mul,zero_add]
      apply le_trans _ (mul_le_mul_of_nonneg_left hv
        (show 0 ≤ (poolScale (T \ G).card : ℝ) * T.card.descFactorial 0 by positivity))
      rw [mul_right_comm,mul_assoc _ (p.ways:ℝ),hp.1]
      unfold sliceMass
      exact le_of_eq (by ring)
  · exact preserve_branch L G f hp _ (fun _ => slice_right L G hj)


end
end Secretary.RankStop
