import Secretary.StopPhase

/-! A polynomial whose coefficients may be rounded down. Each next
coefficient only needs to satisfy a linear inequality. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

open Set
variable {I : Type} {a b t : ℝ} (T : ℕ → I → ℝ)

def approx (a b : ℝ) (r : ℕ) (t : ℝ) : I → ℝ :=
  ∑ j ∈ range (r+1), phase a b t ^ j • T j

def slope (a b : ℝ) (r : ℕ) (t : ℝ) (i : I) :=
  ∑ j ∈ range (r+1), (j:ℝ) * phase a b t ^ (j-1) * speed a b t * T j i

theorem approx_deriv (ha : 0 < a) (b : ℝ) (r : ℕ) (ht : 0 < t) (i : I) :
    HasDerivAt (fun u => approx T a b r u i) (slope T a b r t i) t := by
  simp only [approx,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slope]
  exact HasDerivAt.fun_sum fun j _ => ((phase_deriv ha b ht).fun_pow j).mul_const (T j i)

theorem approx_left (a b : ℝ) (r : ℕ) : approx T a b r a = T 0 := by
  rw [approx,phase_left,sum_range_succ']
  simp

theorem approx_right (ha : 0 < a) (hb : a < b) (r : ℕ) :
    approx T a b r b = ∑ j ∈ range (r+1), T j := by
  simp [approx,phase_right ha hb]

variable (M : (I → ℝ) →ₗ[ℝ] (I → ℝ))

structure Terms (a b : ℝ) (r : ℕ) : Prop where
  nonneg : ∀ j ≤ r, 0 ≤ T j
  next : ∀ j < r, ∀ i, ((j:ℝ)+1) * T (j+1) i ≤ span a b * M (T j) i

theorem slope_bound (hm : Monotone M) (ha : 0 < a) (hb : a < b)
    (ht : a ≤ t) (r : ℕ) (h : Terms T M a b (r+1)) (i : I) :
    t * slope T a b (r+1) t i ≤ M (approx T a b r t) i := by
  have ht' := ha.trans_le ht
  obtain ⟨hs,hw⟩ := speed_bound ha hb ht'
  rw [slope,sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one,Nat.succ_sub_one,
    mul_sum,approx,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_le_sum
  intro j hj
  have hj' := mem_range.mp hj
  have hM : 0 ≤ M (T j) i := by
    have hh := hm (h.nonneg j hj'.le)
    rw [map_zero] at hh
    exact hh i
  have hz := pow_nonneg (phase_nonneg ha hb ht) j
  calc
    _ = phase a b t ^ j * (t * speed a b t * (((j:ℝ)+1) * T (j+1) i)) := by ring
    _ ≤ phase a b t ^ j * (t * speed a b t * (span a b * M (T j) i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.next j hj' i)
        (mul_nonneg ht'.le hs)) hz
    _ ≤ _ := by
      rw [← mul_assoc (t * speed a b t)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM hw) hz

end
end Secretary.RankStop
