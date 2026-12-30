import Secretary.MixGrid

/-! Hypergeometric reduction of the opening. At positive exterior
counts, a lower bound with all k scores high suffices after scaling
the number of shares by k/a. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}

variable {a c : ℕ}

theorem count_hits (ha : a ≤ k) :
    k * (∑ h ∈ range (c+1), a.choose h * (k-a).choose (c-h) * h) =
      a * c * k.choose c := by
  cases c with
  | zero => simp
  | succ c =>
    cases a with
    | zero => simp [sum_range_succ']
    | succ a =>
      cases k with
      | zero => omega
      | succ k =>
        have he (h : ℕ) :
            (a+1).choose (h+1) * (k+1-(a+1)).choose (c+1-(h+1)) * (h+1) =
              (a+1) * (a.choose h * (k-a).choose (c-h)) := by
          rw [Nat.add_sub_add_right,Nat.add_sub_add_right,← mul_assoc (a+1) (a.choose h),
            Nat.add_one_mul_choose_eq]
          ring
        rw [sum_range_succ']
        simp only [he,mul_zero,add_zero,← mul_sum,hyp_mass (Nat.le_of_succ_le_succ ha)]
        rw [← mul_assoc,mul_comm _ (a+1),mul_assoc,Nat.add_one_mul_choose_eq]
        ring

theorem hyp_const (ha : a ≤ k) (hc : c ≤ k) (x : ℝ) :
    hyp k a c (fun _ => x) = x := by
  have hp : (k.choose c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hc).ne'
  rw [hyp,← sum_mul,← Nat.cast_sum,hyp_mass ha,mul_div_cancel_left₀ _ hp]

theorem hyp_max (hc : c ≤ k) (g : ℕ → ℝ) : hyp k k c g = g c := by
  have hp : (k.choose c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hc).ne'
  rw [hyp,sum_eq_single_of_mem c (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [Nat.sub_self,Nat.sub_self,Nat.choose_zero_right,mul_one,mul_div_cancel_left₀ _ hp]
  intro h hh hn
  have : 0 < c-h := by have := mem_range.mp hh; omega
  simp [Nat.choose_eq_zero_of_lt this]

theorem hyp_scaled (ha : a ≤ k) (hc : c ≤ k) (g : ℕ → ℝ) (hg : 0 ≤ g c)
    (h : ∀ j ≤ c, (j:ℝ) * g c ≤ c * g j) :
    (a:ℝ) * g c ≤ k * hyp k a c g := by
  by_cases hc0 : c = 0
  · subst c
    simp only [hyp,zero_add,range_one,sum_singleton,Nat.choose_zero_right,Nat.sub_zero,
      mul_one,Nat.cast_one,one_mul,div_one]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hg
  let w := fun j => a.choose j * (k-a).choose (c-j)
  have hp : (0:ℝ) < k.choose c := by exact_mod_cast Nat.choose_pos hc
  have hw : (k:ℝ) * (∑ j ∈ range (c+1), (w j:ℝ) * j) = a * (c:ℝ) * k.choose c := by
    exact_mod_cast count_hits (c := c) ha
  rw [hyp,← mul_div_assoc,le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero hc0 : (0:ℝ) < c)
  calc
    _ = (k:ℝ) * ∑ j ∈ range (c+1), (w j:ℝ) * ((j:ℝ) * g c) := by
      simp_rw [← mul_assoc _ (↑_ : ℝ) (g c)]
      rw [← sum_mul,← mul_assoc (k:ℝ),hw]
      ring
    _ ≤ k * ∑ j ∈ range (c+1), (w j:ℝ) * ((c:ℝ) * g j) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
          (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by
      simp_rw [mul_left_comm (↑(w _) : ℝ) (↑c : ℝ)]
      rw [← mul_sum,mul_left_comm]

theorem taken_scaled (e : Stop) {j : ℕ} (hj : j ≤ c) (b : ℕ) :
    (j:ℝ) * taken e c b ≤ c * taken e j b := by
  rw [taken,taken,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : j * min e.rank (c+b) ≤ c * min e.rank (j+b) := by
    rcases le_total e.rank (j+b) with hb|hb
    · rw [min_eq_left hb]
      exact Nat.mul_le_mul hj (min_le_left _ _)
    rw [min_eq_right hb]
    calc
      _ ≤ j * (c+b) := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ ≤ c * (j+b) := by
        rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm j c]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  exact_mod_cast h

theorem taken_nonnegative (e : Stop) (c v : ℕ) :
    0 ≤ binomial e.time v (taken e c) := by
  unfold binomial
  apply sum_nonneg
  intro b _
  have := e.lo
  have := sub_nonneg.mpr e.hi
  unfold taken
  positivity

theorem startX_scaled (e : Stop) (ha : a ≤ k) (hc : c ≤ k) {u d : ℕ} (hu : 1 ≤ u)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (h : k*u ≤ d*a) (v : ℕ) :
    startX e k c d k v ≤ startX e k c u a v := by
  let g := fun j => binomial e.time v (taken e j)
  have hg : 0 ≤ g c := taken_nonnegative e c v
  have hs := hyp_scaled ha hc g hg (by
    intro j hj
    unfold g
    rw [binomial_scale,binomial_scale]
    exact binomial_monotone ⟨e.lo,e.hi⟩ v (taken_scaled e hj))
  rw [startX,startX,hyp_max hc,div_le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)
    (by exact_mod_cast hu : (0:ℝ) < u)]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hk : (0:ℝ) < k)
  calc
    _ = ((k:ℝ)*u)*g c := by unfold g; ring
    _ ≤ ((d:ℝ)*a)*g c := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hg
    _ = d * ((a:ℝ) * g c) := by ring
    _ ≤ d * ((k:ℝ) * hyp k a c g) := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
    _ = _ := by unfold g; ring

end
end Secretary.RankStop
