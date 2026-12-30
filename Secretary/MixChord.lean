import Secretary.MixHits

/-! A binomially thinned sequence with decreasing differences still
has decreasing differences. Its chord between any two integer nodes
is consequently a lower bound. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


theorem thinning_concave {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (g : ℕ → ℝ)
    (hg : ∀ i, g (i+2) - g (i+1) ≤ g (i+1) - g i) (v : ℕ) :
    binomial t (v+2) g - binomial t (v+1) g ≤ binomial t (v+1) g - binomial t v g := by
  induction v generalizing g with
  | zero =>
    simp only [binomial_succ]
    have hz (f : ℕ → ℝ) : binomial t 0 f = f 0 := by simp [binomial]
    simp only [hz]
    have h := mul_le_mul_of_nonneg_left (hg 0) (sq_nonneg t)
    linarith
  | succ v ih =>
    rw [binomial_succ t v g,binomial_succ t (v+1) g,binomial_succ t (v+2) g]
    have h := mul_le_mul_of_nonneg_left (ih g hg) (sub_nonneg.mpr ht.2)
    have h' := mul_le_mul_of_nonneg_left (ih (fun i => g (i+1)) (fun i => hg (i+1))) ht.1
    linarith

theorem chord_lower (f : ℕ → ℝ) (h : ∀ j, f (j+2)-f (j+1) ≤ f (j+1)-f j)
    {l r v : ℕ} (hl : l ≤ v) (hr : v ≤ r) :
    ((r-v:ℕ):ℝ) * f l + ((v-l:ℕ):ℝ) * f r ≤ ((r-l:ℕ):ℝ) * f v := by
  have hd : Antitone (fun j => f (j+1) - f j) := antitone_nat_of_succ_le h
  have h₁ := sum_le_sum (s := Ico l v) (fun j hj => hd (le_of_lt (mem_Ico.mp hj).2))
  have h₂ := sum_le_sum (s := Ico v r) (fun j hj => hd (mem_Ico.mp hj).1)
  dsimp only at h₁ h₂
  rw [sum_Ico_sub f hl,sum_const,Nat.card_Ico,nsmul_eq_mul] at h₁
  rw [sum_Ico_sub f hr,sum_const,Nat.card_Ico,nsmul_eq_mul] at h₂
  have he : r-l = r-v+(v-l) := by omega
  rw [he,Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (r-v)),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) (v-l))]

theorem taken_concave (e : Stop) (c i : ℕ) :
    taken e c (i+2) - taken e c (i+1) ≤ taken e c (i+1) - taken e c i := by
  have h : min e.rank (c+(i+2)) + min e.rank (c+i) ≤
      min e.rank (c+(i+1)) + min e.rank (c+(i+1)) := by omega
  simp only [taken,← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_add,Nat.cast_add] at h'
  linarith

theorem startX_chord (e : Stop) {c d l r v : ℕ} (hc : c ≤ k) (hl : l ≤ v) (hr : v ≤ r) :
    ((r-v:ℕ):ℝ) * startX e k c d k l + ((v-l:ℕ):ℝ) * startX e k c d k r ≤
      ((r-l:ℕ):ℝ) * startX e k c d k v := by
  simp only [startX,hyp_max hc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact chord_lower (fun j => binomial e.time j (taken e c))
    (thinning_concave ⟨e.lo,e.hi⟩ _ (taken_concave e c)) hl hr

theorem startD_positive (e : Stop) {a c v : ℕ} (ha : a ≤ k) (hc : c ≤ k) (hv : 0 < v) :
    startD e k a c v = remaining e 1 := by
  have hg : guardAt e v = fun _ => remaining e 1 := by
    funext i
    simp [guardAt,hv.ne']
  rw [startD,hg,hyp_const ha hc]

end
end Secretary.RankStop
