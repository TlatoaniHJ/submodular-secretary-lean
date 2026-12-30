import Secretary.PoolOutside

/-! The owner branch uses the survival bound only when its
integer numerator is better than the previous core coefficient. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n) (f : Objective n)

theorem scale_survival {m b : ℕ} (hb : b ≤ m) :
    (↑(poolScale m - b) : ℝ) = poolScale m * (1 - (b:ℝ)/m) := by
  by_cases h : m = 0
  · subst m
    simp [show b = 0 by omega]
  rw [poolScale,max_eq_right (by omega : 1 ≤ m),Nat.cast_sub hb]
  field_simp

theorem slice_scale {j x : ℕ} (hj : j ≤ T.card) :
    (↑(poolScale (T \ G).card - (j-x)) : ℝ) * sliceMass L G j x =
      poolScale (T \ G).card * ((1 - ↑(j-x) / ((T \ G).card:ℝ)) * sliceMass L G j x) := by
  by_cases h : j-x ≤ (T \ G).card
  · rw [scale_survival h,mul_assoc]
  have he : sliceMass L G j x = 0 := sum_eq_zero fun ω _ => by
    by_contra hn
    exact h (slice_support L G hj hn).2.2
  simp [he]

theorem progress_numerator (c m b : ℕ) (p : PoolPay) (hc : 0 < c) :
    poolValue T G f ⟨c*p.ways,(c-1)*p.core + (poolScale m-b)*p.ways,(c-1)*p.outside⟩ =
      ((c:ℝ)-1) * poolValue T G f p + (↑(poolScale m-b):ℝ) * p.ways * f G := by
  simp only [poolValue,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 1 ≤ c from hc),Nat.cast_one]
  ring

theorem core_bound (hn : Nonnegative f) (hf : Submodular f)
    {j x : ℕ} (hj : j ≤ T.card) {p : PoolPay} (hp : rowBound L G f j x p) :
    branchBound L G f j x G (corePay (T \ G).card (G.card-x) (j-x) p) := by
  unfold corePay
  dsimp only
  split
  next h =>
    have hv := pool_progress f _ (slice_pos L G j x) (L.path j) G hn hf
      (fun _ => slice_left L G) (by positivity : 0 ≤ ↑(j-x) / ((T \ G).card:ℝ))
      (poolHit_le L G hj x)
    unfold branchBound covers
    rw [branch_mass L G _ (fun _ => slice_left L G),progress_numerator G f _ _ _ _ h.1]
    constructor
    · rw [Nat.cast_mul,mul_assoc,hp.1,mul_left_comm]
    · let S : ℝ := poolScale (T \ G).card
      let D : ℝ := T.card.descFactorial j
      apply le_trans _ (mul_le_mul_of_nonneg_left hv (show 0 ≤ S * D by unfold S D; positivity))
      rw [add_mul, mul_add]
      apply add_le_add
      · rw [mul_assoc,mul_left_comm (S*D)]
        exact mul_le_mul_of_nonneg_left hp.2
          (sub_nonneg.mpr (by exact_mod_cast h.1 : (1:ℝ) ≤ ↑(G.card-x)))
      · rw [mul_right_comm,mul_assoc _ (p.ways:ℝ),hp.1,
          mul_left_comm _ (T.card.descFactorial j:ℝ),slice_scale L G hj]
        unfold S D sliceMass
        exact le_of_eq (by ring)
  · exact preserve_branch L G f hp _ (fun _ => slice_left L G)


end
end Secretary.RankStop
