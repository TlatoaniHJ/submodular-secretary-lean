import Secretary.AffineBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integral estimates on the certificate grid. On each cell the linear
part is integrated exactly. Only the residual needs a uniform bound.
Open cells suffice for the pointwise hypothesis, even at switch dates. -/

open MeasureTheory Set
namespace Secretary.General.Enclosure

noncomputable def edge (l : ℝ) := l + 1/10000

noncomputable def coord (l x : ℝ) := 20000*(x-l)-1

theorem edge_le (l : ℝ) : l ≤ edge l := by unfold edge; linarith

theorem coord_bound {l x : ℝ} (hx : x ∈ Icc l (edge l)) : |coord l x| ≤ 1 := by
  obtain ⟨hl,hr⟩ := hx
  unfold edge at hr
  rw [abs_le,coord]
  constructor <;> linarith

structure Cell (l : ℝ) (p : Aff) (f : ℝ → ℝ) : Prop where
  int : IntervalIntegrable f volume l (edge l)
  valid : ∀ t ∈ Ioo l (edge l), p.Holds (coord l t) (f t)

variable {l x : ℝ} {p : Aff} {f : ℝ → ℝ}

theorem Cell.error (h : Cell l p f) : (0:ℝ) ≤ p.e :=
  (h.valid (l+1/20000) (by unfold edge; constructor <;> linarith)).error

theorem coord_integral (l x : ℝ) :
    (∫ t in x..edge l, coord l t) = (1 - coord l x ^ 2)/40000 := by
  have hi : IntervalIntegrable (fun t : ℝ => t) volume x (edge l) :=
    continuous_id.intervalIntegrable _ _
  unfold coord
  rw [intervalIntegral.integral_sub ((hi.sub intervalIntegrable_const).const_mul _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hi intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,edge]
  ring

theorem Cell.integral (h : Cell l p f) (hx : x ∈ Icc l (edge l)) :
    |unit * (∫ t in x..edge l, f t) -
      ((edge l-x)*p.a + p.b*((1 - coord l x ^ 2)/40000))| ≤ (p.e:ℝ)/10000 := by
  have hi : IntervalIntegrable f volume x (edge l) :=
    h.int.mono_set (by rw [uIcc_of_le hx.2,uIcc_of_le (edge_le l)]; exact Icc_subset_Icc_left hx.1)
  have hc : IntervalIntegrable (coord l) volume x (edge l) :=
    (show Continuous (coord l) by unfold coord; fun_prop).intervalIntegrable _ _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a:=x) (b:=edge l) (C:=(p.e:ℝ)) (f:=fun t => unit*f t - (p.a + p.b*coord l t)) (by
      filter_upwards [volume.ae_ne (edge l)] with t ht
      rw [uIoc_of_le hx.2]
      intro hv
      rw [Real.norm_eq_abs]
      exact h.valid _ ⟨hx.1.trans_lt hv.1,lt_of_le_of_ne hv.2 ht⟩)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (hi.const_mul _)
      (intervalIntegrable_const.add (hc.const_mul _)),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hc.const_mul _),
    intervalIntegral.integral_const_mul,coord_integral,intervalIntegral.integral_const,
    smul_eq_mul,abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
  apply hb.trans
  have hs : edge l - x ≤ 1/10000 := by unfold edge; linarith [hx.1]
  exact (mul_le_mul_of_nonneg_left hs h.error).trans_eq (by ring)

theorem Cell.whole (h : Cell l p f) :
    |unit * (∫ t in l..edge l, f t) - (p.a:ℝ)/10000| ≤ (p.e:ℝ)/10000 := by
  have hi := h.integral (left_mem_Icc.mpr (edge_le l))
  rw [show (edge l-l) * p.a + p.b*((1 - coord l l ^ 2)/40000) = (p.a:ℝ)/10000 by
    unfold edge coord; ring] at hi
  exact hi

def partialCell (p : Aff) : Aff :=
  ⟨(2*p.a+p.b)/40000, -p.a/20000, 2 + up (4*p.e + |p.b|) 40000⟩

theorem Cell.partialCell (h : Cell l p f) (hx : x ∈ Icc l (edge l)) :
    (partialCell p).Holds (coord l x) (∫ t in x..edge l, f t) := by
  have hz := coord_bound hx
  refine Aff.rounded_pair (a:=2*p.a+p.b) (b:=-p.a) hz
    (by decide : (0:ℤ) < 40000) (by decide : (0:ℤ) < 20000) ?_ (round_up _ (by decide))
  simp only [Int.cast_add,Int.cast_ofNat,Int.cast_neg,Int.cast_mul,Int.cast_abs]
  apply (abs_sub_le _ _ _).trans
  refine (add_le_add (h.integral hx) (show |_ - _| ≤ |(p.b:ℝ)|/40000 from ?_)).trans_eq
    (by ring)
  rw [show (edge l-x)*p.a + p.b*((1 - coord l x ^ 2)/40000) -
      ((2*(p.a:ℝ)+p.b)/40000 + -p.a/20000*coord l x) = -((p.b:ℝ)*coord l x^2/40000) by
      unfold edge coord; ring,
    abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 40000),abs_mul,abs_pow]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hz)
      (abs_nonneg _)).trans_eq (mul_one _)) (by norm_num)

/-- Integer state for a suffix integral through previously processed cells. -/
structure Tail where
  value : ℤ
  error : ℤ
  deriving Repr, DecidableEq

namespace Tail

def zero : Tail := ⟨0,0⟩
def point (r : Tail) : Aff := ⟨r.value,0,r.error⟩
def here (r : Tail) (p : Aff) : Aff := r.point + partialCell p
def next (r : Tail) (p : Aff) : Tail :=
  ⟨r.value + p.a/10000,r.error + (up p.e 10000 + 1)⟩

def Holds (r : Tail) (v : ℝ) := |unit*v - r.value| ≤ (r.error:ℝ)

variable {r : Tail} {v : ℝ}

theorem zero_holds : zero.Holds 0 := by simp [zero,Holds]

theorem Holds.point (hr : r.Holds v) (z : ℝ) : r.point.Holds z v := by
  simpa [Tail.point,Aff.Holds,Holds] using hr

theorem Holds.here (hr : r.Holds v) (h : Cell l p f) (hx : x ∈ Icc l (edge l)) :
    (r.here p).Holds (coord l x) (v + ∫ t in x..edge l, f t) :=
  (hr.point _).add (h.partialCell hx)

theorem Holds.next (hr : r.Holds v) (h : Cell l p f) :
    (r.next p).Holds (v + ∫ t in l..edge l, f t) := by
  have hu := round_up p.e (show (0:ℤ) < 10000 by decide)
  have hb := round_abs p.a (show (0:ℤ) < 10000 by decide)
  rw [Int.cast_ofNat] at hu hb
  simp only [Tail.next,Holds,Int.cast_add,Int.cast_one,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hr
    ((abs_sub_le _ _ _).trans (add_le_add (h.whole.trans hu) hb)))

theorem Holds.integral {b : ℝ} (hr : r.Holds (∫ t in edge l..b, f t))
    (hi : IntervalIntegrable f volume (edge l) b) (h : Cell l p f) :
    (r.next p).Holds (∫ t in l..b, f t) ∧
    ∀ x ∈ Icc l (edge l), (r.here p).Holds (coord l x) (∫ t in x..b, f t) := by
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals h.int hi,add_comm]
    exact hr.next h
  · intro x hx
    have h' : IntervalIntegrable f volume x (edge l) :=
      h.int.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le (edge_le l)]
                         exact Icc_subset_Icc_left hx.1)
    rw [← intervalIntegral.integral_add_adjacent_intervals h' hi,add_comm]
    exact hr.here h hx

end Tail

end Secretary.General.Enclosure
