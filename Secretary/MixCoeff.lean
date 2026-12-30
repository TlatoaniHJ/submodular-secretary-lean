import Secretary.MixPool
import Secretary.DetailFractions
import Secretary.SampleWitness

/-! Lower bounds for the two entries of the integer pool table.
All scalings are positive even at the empty pool. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


theorem mixQ_pos : 0 < mixQ := by decide

theorem falling_eq (n j : ℕ) : falling n j = n.descFactorial j := by
  induction j with
  | zero => simp [falling]
  | succ j ih => rw [falling,Nat.descFactorial_succ,ih]

def percent (t : ℕ) : ℝ := (t:ℝ)/100

theorem percent_range {t : ℕ} (ht : t ≤ 100) : percent t ∈ Set.Icc (0:ℝ) 1 := by
  unfold percent
  exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast ht)⟩

theorem probability_fraction (N b t : ℕ) (ht : t ≤ 100) :
    thresholdProb (percent t) N b =
      ((fastChoose N b * t^(b+1) * (100-t)^(N-b) : ℕ) : ℝ) /
        ((100^(b+1+(N-b)):ℕ):ℝ) := by
  have h : 1 - percent t = ((100-t:ℕ):ℝ) / 100 := by
    rw [Nat.cast_sub ht,percent]
    norm_num
    ring
  rw [thresholdProb,h,percent,fastChoose_eq]
  push_cast
  rw [div_pow,div_pow,pow_add (100:ℝ) (b+1),pow_succ (100:ℝ) b,pow_succ (t:ℝ) b]
  ring

theorem coeff_floor (x A D w : ℕ) (hd : 0 < D) (hw : 0 < w) :
    (w:ℝ) * units mixQ (x*(A*mixQ)/(D*w)) ≤ (x:ℝ) * ((A:ℝ)/D) := by
  have hq := mixQ_pos
  have h := floor_le (x*(A*mixQ)) (D*w) (by positivity)
  unfold units
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans
  push_cast
  apply le_of_eq
  field_simp


theorem poolCoeff_lower (k b t g m N : ℕ) (ht : t ≤ 100) (h : g+m = N) :
    let j := min k (N-b)
    let pay := poolNumerator g m j
    let xy := poolCoeff k b t N g
    let w := (poolScale m:ℝ) * N.descFactorial j
    w * units mixQ xy.1 ≤ pay.core * thresholdProb (percent t) N b ∧
    w * units mixQ xy.2 ≤ pay.outside * thresholdProb (percent t) N b := by
  let j := min k (N-b)
  have hw : 0 < poolScale m * N.descFactorial j :=
    Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
      (Nat.descFactorial_pos.mpr ((min_le_right _ _).trans (Nat.sub_le _ _)))
  have he : N-g = m := by omega
  simp only [poolCoeff,he,falling_eq,probability_fraction N b t ht,← Nat.cast_mul,
    Nat.mul_assoc (100^(b+1+(N-b))) (poolScale m)]
  exact ⟨coeff_floor _ _ _ _ (by positivity) hw,coeff_floor _ _ _ _ (by positivity) hw⟩

theorem fold_lower (xs : List ℕ) {x : ℕ} (hx : x ∈ xs) :
    xs.foldr min mixQ ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with he | h
    · subst x; exact min_le_left _ _
    exact (min_le_right _ _).trans (ih h)

end
end Secretary.RankStop
