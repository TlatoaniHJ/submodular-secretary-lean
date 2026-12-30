import Secretary.DetailEquation

/-! Freeze only time-dependent coefficients. As time advances the
first-stop reward increases and the survival guarantee decreases. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

open Finset (sum_le_sum sum_nonneg)
theorem hyp_monotone (k a c : ℕ) : Monotone (hyp k a c) := by
  intro g f h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

theorem binomial_monotone {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) (v : ℕ) :
    Monotone (binomial t v) := by
  intro f g hfg
  have := h.1
  have := sub_nonneg.mpr h.2
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (by positivity)

theorem binomial_time (v : ℕ) {f : ℕ → ℝ} (hf : Monotone f) :
    MonotoneOn (fun t => binomial t v f) (Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  dsimp only
  induction v generalizing f with
  | zero => simp [binomial]
  | succ v ih =>
    rw [binomial_succ,binomial_succ]
    apply (add_le_add
      (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr ha.2))
      (mul_le_mul_of_nonneg_left (ih (f := fun i => f (i+1))
        (fun _ _ h => hf (Nat.succ_le_succ h))) ha.1)).trans
    have h : binomial b v f ≤ binomial b v (fun i => f (i+1)) :=
      binomial_monotone hb v (fun i => hf (Nat.le_succ _))
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]

variable (d : Detail k) (j : Row k) (L : ℕ) (z : Entry k) {a b t : ℝ}

theorem massPart_nonneg (ha : a ∈ Icc (0:ℝ) 1) (hb : b ≤ 1) :
    0 ≤ massPart d j L a b z := by
  unfold massPart
  split
  · exact le_rfl
  next hL =>
    split
    · cases z with
      | mass => exact Nat.cast_nonneg _
      | safe c =>
        apply div_nonneg _ (Nat.cast_nonneg _)
        apply sum_nonneg
        intro h _
        apply mul_nonneg (Nat.cast_nonneg _)
        dsimp only
        split
        · exact Nat.cast_nonneg _
        exact sub_nonneg.mpr (hb.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hL))
      | gain c =>
        have h0 := ha.1
        have h1 := sub_nonneg.mpr ha.2
        unfold openingRate fill hyp binomial
        positivity
    · cases z
      · exact Nat.cast_nonneg _
      · exact sub_nonneg.mpr hb
      · exact le_rfl

theorem massPart_frozen (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Icc a b) :
    massPart d j L a b z ≤ massPart d j L t t z := by
  unfold massPart
  split
  · exact le_rfl
  split
  · cases z with
    | mass => exact le_rfl
    | safe c =>
      apply hyp_monotone
      intro h
      dsimp only
      split
      · exact le_rfl
      exact sub_le_sub_left ht.2 _
    | gain c =>
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply hyp_monotone
      intro h
      exact binomial_time _ (fun _ _ h => Nat.cast_le.mpr
        (min_le_min_left _ (Nat.add_le_add_left h _)))
        ⟨ha,ht.1.trans (ht.2.trans hb)⟩ ⟨ha.trans ht.1,ht.2.trans hb⟩ ht.1
  cases z
  · exact le_rfl
  · exact sub_le_sub_left ht.2 _
  · exact le_rfl

theorem survivalPart_nonneg : 0 ≤ survivalPart j L z := by
  cases z <;> unfold survivalPart <;> split_ifs <;> positivity

theorem rewardPart_nonneg : 0 ≤ rewardPart j L z := by
  cases z <;> unfold rewardPart <;> split_ifs <;> positivity

theorem feed_monotone (ha : a ∈ Icc (0:ℝ) 1) (hb : b ≤ 1) {x y : Entry k → ℝ}
    (h : x ≤ y) : feed d j L a b x z ≤ feed d j L a b y z :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) (massPart_nonneg d j L z ha hb))
    (mul_le_mul_of_nonneg_left (h _) (survivalPart_nonneg j L z)))
      (mul_le_mul_of_nonneg_left (h _) (rewardPart_nonneg j L z))

theorem feed_frozen (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Icc a b)
    {x : Entry k → ℝ} (hx : 0 ≤ x .mass) :
    feed d j L a b x z ≤ feed d j L t t x z :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_right (massPart_frozen d j L z ha hb ht)
    hx) le_rfl) le_rfl


end
end Secretary.RankStop
