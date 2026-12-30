import Secretary.DetailFreeze

/-! Shift the generator by twice the budget. This produces a
monotone matrix on all coordinates, including zero-rank rows. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

variable (d : Detail k) (r : Row k → ℕ)

def detailShift (a b : ℝ) (x : Address k → ℝ) (i : Address k) :=
  (2*k-r i.1-i.2.count:ℕ) * x i +
    i.2.count * x (i.1,i.2.previous) + detailIn d r a b x i

def detailMatrix (a b : ℝ) : (Address k → ℝ) →ₗ[ℝ] (Address k → ℝ) where
  toFun := detailShift d r a b
  map_add' := by
    intro x y
    ext i
    simp only [detailShift,detailIn,feed,Pi.add_apply]
    ring
  map_smul' := by
    intro z x
    ext i
    simp only [detailShift,detailIn,feed,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem detail_mono {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ≤ 1) :
    Monotone (detailMatrix d r a b) := by
  intro x y h i
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (h _) (Nat.cast_nonneg _)))
      (feed_monotone d _ _ _ ha hb (fun z => h (before i.1,z)))

theorem detailShift_le (hr : ∀ j, r j ≤ k) {a b t : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (ht : t ∈ Icc a b)
    {x : Address k → ℝ} (hx : 0 ≤ x) (i : Address k) :
    detailMatrix d r a b x i ≤ detailRate d r t x i + (2*k:ℕ) * x i := by
  have h : detailIn d r a b x i ≤ detailIn d r t t x i :=
    feed_frozen d _ _ _ ha hb ht (hx _)
  have h₁ := hr i.1
  have h₂ := i.2.count_le
  change detailShift d r a b x i ≤ _
  rw [detailShift,detailRate,detailDrift,Nat.cast_sub (by omega : i.2.count ≤ 2*k-r i.1),
    Nat.cast_sub (by omega : r i.1 ≤ 2*k)]
  linarith only [h]

theorem detail_flow (p : Plan k) (hk : 0 < k) {B : ℕ} (ha : p.first ≤ B) (hb : B < p.den) :
    FlowCell (detailMatrix d (p.row B) (tick p.den B) (tick p.den (B+1))) (2*k)
      (tick p.den B) (tick p.den (B+1)) (detailMean d p) := by
  refine ⟨fun t _ => detailMean_nonneg d p t,detail_continuous d p hk ha hb,?_⟩
  intro t ht i
  refine ⟨_,detail_derivative d p hk ha hb t ht i,?_⟩
  obtain ⟨h₁,_,h₂⟩ := tick_bounds p ha hb
  have h₀ := (cutoffTime_pos p).trans_le h₁
  rw [detailRhs,mul_div_cancel₀ _ (h₀.trans ht.1).ne']
  exact detailShift_le d _ (p.bound B) h₀.le h₂ (Ioo_subset_Icc_self ht)
    (detailMean_nonneg d p t) i


end
end Secretary.RankStop
