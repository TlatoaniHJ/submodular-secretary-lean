import Secretary.StopMean

/-! Scalar bounds on a fixed chronological list of stops. The reward
input may be the actual value of the born core or a lower bound on
its expectation given the counts. -/
open Finset
namespace Secretary.RankStop
noncomputable section

structure Stop where
  time : ℝ
  rank : ℕ
  pos : 0 < rank
  lo : 0 ≤ time
  hi : time ≤ 1

variable (e : Stop) (c : ℕ)

def update (d x r : ℝ) : ℝ :=
  if c = 0 then x else
    (1 - 1 / (max c e.rank : ℕ)) * x + d * r / (max c e.rank : ℕ)

def remaining (d : ℝ) := surv e.rank d e.time

theorem remain_bounds {d : ℝ} (h : d ∈ Set.Icc (0:ℝ) 1) :
    remaining e d ∈ Set.Icc (0:ℝ) 1 := by
  have hl := e.pos
  have hp : 0 < (e.rank:ℝ) := by positivity
  have h1 : 0 ≤ 1 - 1/(e.rank:ℝ) :=
    sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hl))
  unfold remaining surv
  constructor
  · exact add_nonneg (mul_nonneg h1 h.1) (div_nonneg (sub_nonneg.mpr e.hi) hp.le)
  · calc
      _ ≤ (1 - 1/(e.rank:ℝ)) * 1 + 1 / e.rank :=
        add_le_add (mul_le_mul_of_nonneg_left h.2 h1)
          (div_le_div_of_nonneg_right (sub_le_self _ e.lo) hp.le)
      _ = _ := by ring

theorem update_mono {d x y r s : ℝ} (hd : 0 ≤ d) (hx : x ≤ y) (hr : r ≤ s) :
    update e c d x r ≤ update e c d y s := by
  unfold update
  split
  · exact hx
  have h : 1 ≤ max c e.rank := le_trans e.pos (le_max_right _ _)
  have h' : (1:ℝ) ≤ ↑(max c e.rank) := by exact_mod_cast h
  exact add_le_add (mul_le_mul_of_nonneg_left hx
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le h')).mpr h')))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hd) (Nat.cast_nonneg _))

def trajectory (count : ℝ → ℕ) (reward : ℝ → ℝ) : List Stop → ℝ → ℝ → ℝ
  | [], _, x => x
  | a :: l, d, x => trajectory count reward l (remaining a d)
      (update a (count a.time) d x (reward a.time))

variable {Λ : Type} [Fintype Λ] (p : Λ → ℝ)

theorem update_sum (d : ℝ) (X R : Λ → ℝ) :
    update e c d (∑ i, p i * X i) (∑ i, p i * R i) =
      ∑ i, p i * update e c d (X i) (R i) := by
  by_cases h : c = 0
  · simp [update,h]
  simp only [update,h,ite_false,mul_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Average over possible assignments of labels to core birth times.
The sequence of counts stays fixed throughout this average. -/
theorem trajectory_average (count : ℝ → ℕ) (r : ℝ → ℝ) (R : Λ → ℝ → ℝ)
    (l : List Stop) (d x : ℝ) (X : Λ → ℝ)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (hx : x ≤ ∑ i, p i * X i)
    (hr : ∀ a ∈ l, r a.time ≤ ∑ i, p i * R i a.time) :
    trajectory count r l d x ≤ ∑ i, p i * trajectory count (R i) l d (X i) := by
  induction l generalizing d x X with
  | nil => exact hx
  | cons a l ih =>
    simp only [trajectory]
    apply ih _ _ (fun i => update a (count a.time) d (X i) (R i a.time))
      (remain_bounds a hd) _ (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    exact (update_mono a _ hd.1 hx (hr a (List.mem_cons_self ..))).trans_eq
      (update_sum a _ p d X (fun i => R i a.time))

theorem trajectory_scale (count : ℝ → ℕ) (r : ℝ → ℝ) (l : List Stop) (d x a : ℝ) :
    trajectory count (fun t => r t * a) l d (x * a) =
      trajectory count r l d x * a := by
  induction l generalizing d x with
  | nil => rfl
  | cons b l ih =>
    simp only [trajectory]
    rw [← ih]
    congr 1
    unfold update
    split <;> ring

end
end Secretary.RankStop
