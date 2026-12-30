import Secretary.OpeningBonus

/-! Average a trajectory when survival and the reward share depend
on the same permutation. The two required comparisons propagate
because survival is an affine function with nonnegative coefficients. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable {Λ : Type} [Fintype Λ] (p : Λ → ℝ)

theorem average_remaining (e : Stop) (d r : ℝ) (D R : Λ → ℝ)
    (h : d * r ≤ ∑ i, p i * (D i * R i)) (hr : r ≤ ∑ i, p i * R i) :
    remaining e d * r ≤ ∑ i, p i * (remaining e (D i) * R i) := by
  have he : 1 ≤ (e.rank:ℝ) := by exact_mod_cast e.pos
  have hp : (0:ℝ) < e.rank := zero_lt_one.trans_le he
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ((div_le_one hp).mpr he)))
    (mul_le_mul_of_nonneg_left hr (div_nonneg (sub_nonneg.mpr e.hi) hp.le))
  simp only [remaining,surv,add_mul,mul_add,sum_add_distrib,mul_assoc,mul_sum] at hh ⊢
  convert hh using 1
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem average_step (e : Stop) (c : ℕ) (d x r : ℝ) (D X R : Λ → ℝ)
    (hx : x ≤ ∑ i, p i * X i) (h : d * r ≤ ∑ i, p i * (D i * R i)) :
    update e c d x r ≤ ∑ i, p i * update e c (D i) (X i) (R i) := by
  have he : 1 ≤ (↑(max c e.rank) : ℝ) := by exact_mod_cast e.pos.trans_le (le_max_right c e.rank)
  have hp := zero_lt_one.trans_le he
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ((div_le_one hp).mpr he)))
    (div_le_div_of_nonneg_right h hp.le)
  by_cases hc : c = 0
  · simpa only [update,hc,ite_true] using hx
  simp only [update,hc,ite_false,mul_add,sum_add_distrib,sum_div,mul_sum] at hh ⊢
  convert hh using 1
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem average_path (count : ℝ → ℕ) (r : ℝ → ℝ) (R : Λ → ℝ → ℝ)
    (l : List Stop) (d x : ℝ) (D X : Λ → ℝ)
    (hx : x ≤ ∑ i, p i * X i)
    (hr : ∀ a ∈ l, r a.time ≤ ∑ i, p i * R i a.time)
    (hd : ∀ a ∈ l, d * r a.time ≤ ∑ i, p i * (D i * R i a.time)) :
    trajectory count r l d x ≤ ∑ i, p i * trajectory count (R i) l (D i) (X i) := by
  induction l generalizing d x D X with
  | nil => exact hx
  | cons a l ih =>
    simp only [trajectory]
    apply ih _ _ (fun i => remaining a (D i))
      (fun i => update a (count a.time) (D i) (X i) (R i a.time))
    · exact average_step p a _ _ _ _ D X (fun i => R i a.time) hx (hd a (List.mem_cons_self ..))
    · exact fun b h => hr b (List.mem_cons_of_mem _ h)
    · intro b h
      exact average_remaining p a d _ D (fun i => R i b.time)
        (hd b (List.mem_cons_of_mem _ h)) (hr b (List.mem_cons_of_mem _ h))

end
end Secretary.RankStop
