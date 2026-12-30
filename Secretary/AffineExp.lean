import Secretary.AffineBounds

/-! The exponential enclosure used by the coefficient checker. The running
integer term and sum are updated together, once per Taylor coefficient. -/

namespace Secretary.General.Enclosure
namespace Aff

open Finset

def series (a : ℤ) : ℕ → ℤ × ℤ
  | 0 => (unit,unit)
  | j+1 =>
    let s := series a j
    let t := s.1*a / (unit*(j+1:ℕ))
    (t,s.2+t)

def expPoint (a : ℤ) : Aff := ⟨(series a 24).2,0,50⟩

theorem center_bound {a : ℤ} (ha : |a| ≤ unit) : |(a:ℝ)/unit| ≤ 1 := by
  rw [abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos,one_mul]
  exact_mod_cast ha

theorem series_term {a : ℤ} (ha : |a| ≤ unit) (j : ℕ) :
    |unit * (((a:ℝ)/unit)^j / j.factorial) - (series a j).1| ≤ 2 := by
  have hU := scale_pos
  induction j with
  | zero => norm_num [series]
  | succ j ih =>
    have hj : (0:ℤ) < unit*(j+1:ℕ) := mul_pos unit_pos (by positivity)
    have hr := round_abs ((series a j).1 * a) hj
    rw [series]
    refine (abs_sub_le _ _ _).trans ((add_le_add (show |(unit:ℝ)*_ - _| ≤ 1 from ?_) hr).trans_eq (by norm_num))
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show (unit:ℝ)*(((a:ℝ)/unit)^j * (a/unit) / ((j+1)*j.factorial)) -
        (series a j).1*a/(unit*(j+1):ℝ) =
      (unit * (((a:ℝ)/unit)^j / j.factorial) - (series a j).1) * ((a:ℝ)/unit) / (j+1) by
        field_simp]
    rw [abs_div,abs_of_pos (show (0:ℝ) < j+1 by positivity),abs_mul,
      div_le_iff₀ (by positivity : (0:ℝ) < j+1)]
    cases j with
    | zero => norm_num [series]
    | succ j =>
      apply (mul_le_mul ih (center_bound ha) (abs_nonneg _) (by norm_num)).trans
      push_cast
      linarith [(show (0:ℝ) ≤ j by positivity)]

theorem series_sum {a : ℤ} (ha : |a| ≤ unit) (j : ℕ) :
    |unit * (∑ i ∈ range (j+1), ((a:ℝ)/unit)^i / i.factorial) - (series a j).2| ≤ 2*j := by
  induction j with
  | zero => simp [series]
  | succ j ih =>
    have ht := series_term ha (j+1)
    rw [series] at ht ⊢
    rw [sum_range_succ, mul_add, Int.cast_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add ih ht).trans_eq (by push_cast; ring))

theorem expPoint_holds {a : ℤ} (ha : |a| ≤ unit) (z : ℝ) :
    (expPoint a).Holds z (Real.exp ((a:ℝ)/unit)) := by
  have hx := center_bound ha
  have ht := Real.exp_bound hx (show 0 < 25 by decide)
  have hU := scale_pos
  have hp : |(a:ℝ)/unit|^25 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  have hb := mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hp
    (by positivity))) hU.le
  nth_rw 1 [← abs_of_pos hU] at hb
  rw [← abs_mul,mul_sub] at hb
  simp only [Holds,expPoint,Int.cast_zero,zero_mul,add_zero]
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hb (series_sum ha 24)).trans
  norm_num [unit,Nat.factorial]

def exp (p : Aff) : Aff :=
  expPoint p.a * ⟨unit,p.b,p.e + up (p.spread*p.spread) unit⟩

theorem Holds.exp {p : Aff} {z x : ℝ} (h : p.Holds z x) (hz : |z| ≤ 1)
    (ha : |p.a| ≤ unit) (hs : p.spread ≤ unit) : p.exp.Holds z (Real.exp x) := by
  have hU := scale_pos
  let y := x - (p.a:ℝ)/unit
  have hy : (unit:ℝ)*y = unit*x - p.a := by unfold y; field_simp
  have hrad : (unit:ℝ)*|y| ≤ p.spread := by
    simpa only [abs_mul,abs_of_pos hU] using
      (show |(unit:ℝ)*y| ≤ p.spread by rw [hy]; exact h.radius hz)
  have hy' : |y| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hU
    rw [mul_one]
    exact hrad.trans (by exact_mod_cast hs)
  have hb := mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hy') hU.le
  have he : |unit * (Real.exp y - 1 - y)| ≤ ↑(up (p.spread*p.spread) unit) := by
    rw [abs_mul,abs_of_pos hU]
    apply hb.trans
    apply le_trans _ (round_up _ unit_pos)
    rw [Int.cast_mul,le_div_iff₀ hU]
    have hh := pow_le_pow_left₀ (by positivity) hrad 2
    rw [mul_pow,sq_abs] at hh
    nlinarith
  rw [show Real.exp x = Real.exp ((p.a:ℝ)/unit) * Real.exp y by
    rw [← Real.exp_add]; unfold y; ring_nf]
  refine (expPoint_holds ha z).mul ?_ hz
  simp only [Holds,Int.cast_add]
  rw [show (unit:ℝ)*Real.exp y - (unit + p.b*z) =
    (unit*x - (p.a + p.b*z)) + unit * (Real.exp y - 1 - y) by linarith]
  exact (abs_add_le _ _).trans (add_le_add h he)

end Aff
end Secretary.General.Enclosure
