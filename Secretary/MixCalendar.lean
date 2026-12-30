import Secretary.MixBlend
import Secretary.MixSample

/-! The calendar entry used in the finite comparison is a lower
bound at every valid profile, including both endpoint knots. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


theorem knot_bounds {v : ℕ} (hv : 0 < v) (h : v ≤ 24) :
    let l := knot (leftNode v)
    let r := knot (rightNode v)
    0 < l ∧ l ≤ v ∧ v ≤ r ∧ l < r := by
  simp only [knot,leftNode,rightNode]
  omega

theorem gap_bound {u a : ℕ} (hk : 3 ≤ k) (hua : u ≤ a) (ha : a ≤ k) :
    k*u ≤ (k-1-(gap k u a).val+1)*a := by
  unfold gap
  split
  · subst u
    change k*a ≤ (k-1-0+1)*a
    rw [show k-1-0+1=k by omega]
  split
  · change k*u ≤ (k-1-2+1)*a
    rwa [show k-1-2+1=k-2 by omega]
  · change k*u ≤ (k-1-1+1)*a
    rw [show k-1-1+1=k-1 by omega,Nat.sub_mul,one_mul]
    have hm := Nat.mul_le_mul_left k (show u+1 ≤ a by omega)
    rw [Nat.mul_add,mul_one] at hm
    omega

theorem mixTotal_lower (p : Plan k) (hk : 0 < k) (u a v : ℕ) (ha : a ≤ k) :
    units mixQ (mixTotal p u a v) ≤ planRate p (u+1) a v := by
  let d : Detail k := ⟨u+1,min k a,v,Nat.succ_pos _,Nat.min_le_left _ _⟩
  have h : units mixQ (mixTotal p u a v) ≤ planRate p (u+1) (min k a) v :=
    detailTotal_lower d p hk mixQ_pos (orderAt k)
  rwa [min_eq_right ha] at h

theorem interpolate_lower (w : Vector ℕ 5) {v : ℕ} (hv : 0 < v) (h : v ≤ 24)
    {z : ℝ} (hz : let l := leftNode v
                  let r := rightNode v
                  ((knot r-v:ℕ):ℝ) * units mixQ (w.get l) +
                    ((v-knot l:ℕ):ℝ) * units mixQ (w.get r) ≤ ((knot r-knot l:ℕ):ℝ) * z) :
    units mixQ (interpolate v w) ≤ z := by
  let l := leftNode v
  let r := rightNode v
  have hd : 0 < knot r - knot l := Nat.sub_pos_of_lt (knot_bounds hv h).2.2.2
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < ↑(knot r-knot l))
  apply le_trans _ hz
  unfold units interpolate
  simp only [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.mul_div_le _ _

theorem calendarScores_lower (p : Plan k) (hk : 3 ≤ k) (u a v : ℕ)
    (h : valid k 24 u a v) :
    scoreRate (calendarScores p) u a v ≤ planRate p u a v := by
  obtain ⟨hu,hua,ha,hv⟩ := h
  have hk' : 0 < k := by omega
  by_cases he : v = 0
  · subst v
    have hc : a-1 < k := by omega
    simp only [scoreRate,calendarScores,ite_true,dite_eq_left hc,Vector.get_ofFn]
    apply le_trans (mixTotal_lower p hk' _ _ _ (by omega))
    rw [show a-1+1=a by omega]
    apply plan_empty p hu _ ha
    unfold otherCount
    split <;> simp <;> omega
  have hp := Nat.pos_of_ne_zero he
  obtain ⟨h₀,hl,hr,_⟩ := knot_bounds hp hv
  simp only [scoreRate,calendarScores,ite_eq_right he,Vector.get_ofFn]
  apply interpolate_lower _ hp hv
  apply le_trans _ (plan_chord p hu ha (Nat.succ_pos _) hk' (gap_bound hk hua ha) h₀ hl hr)
  rw [Vector.get_ofFn,Vector.get_ofFn]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mixTotal_lower p hk' _ _ _ le_rfl) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (mixTotal_lower p hk' _ _ _ le_rfl) (Nat.cast_nonneg _))

end
end Secretary.RankStop
