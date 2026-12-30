import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed fixed-point affine enclosures used by the general-matroid
certificate. The parameter z runs from −1 to 1 across a cell. -/
namespace Secretary.General.Enclosure

def unit : ℤ := 10^18

theorem unit_pos : 0 < unit := by norm_num [unit]

theorem scale_pos : 0 < (unit:ℝ) := by exact_mod_cast unit_pos

def up (a b : ℤ) := -((-a) / b)

theorem rounded (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (↑(a/b) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b) : ℝ) + 1 := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ h,div_le_iff₀ h]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',by exact_mod_cast
    (Int.lt_ediv_add_one_mul_self a hb).le⟩

theorem round_abs (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(a:ℝ)/b - ↑(a/b)| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := rounded a hb
  rw [abs_le]
  constructor <;> linarith

theorem round_up (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ↑(up a b) := by
  have h := (rounded (-a) hb).1
  rw [Int.cast_neg,neg_div] at h
  rw [up,Int.cast_neg]
  linarith

structure Aff where
  a : ℤ
  b : ℤ
  e : ℤ
  deriving Repr, DecidableEq

namespace Aff

def const (a : ℤ) (b : ℤ := 1) : Aff :=
  ⟨a*unit/b,0,if (a*unit)%b = 0 then 0 else 1⟩

instance : Add Aff := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.e+q.e⟩⟩
instance : Neg Aff := ⟨fun p => ⟨-p.a,-p.b,p.e⟩⟩
instance : Sub Aff := ⟨fun p q => p + -q⟩

def spread (p : Aff) := |p.b| + p.e
def hi (p : Aff) := p.a + p.spread
def lo (p : Aff) := p.a - p.spread

def Holds (p : Aff) (z x : ℝ) := |unit*x - (p.a + p.b*z)| ≤ p.e

variable {p q : Aff} {z x y : ℝ}

theorem Holds.error (h : p.Holds z x) : 0 ≤ (p.e:ℝ) := (abs_nonneg _).trans h

theorem Holds.radius (h : p.Holds z x) (hz : |z| ≤ 1) :
    |unit*x - p.a| ≤ (p.spread:ℝ) := by
  have hb := mul_le_mul_of_nonneg_left hz (abs_nonneg (p.b:ℝ))
  rw [mul_one,← abs_mul] at hb
  have h' := abs_sub_le ((unit:ℝ)*x) (p.a+p.b*z) p.a
  rw [add_sub_cancel_left] at h'
  rw [spread,Int.cast_add,Int.cast_abs]
  exact h'.trans ((add_le_add h hb).trans_eq (add_comm _ _))

theorem Holds.bounds (h : p.Holds z x) (hz : |z| ≤ 1) :
    (p.lo:ℝ) ≤ unit*x ∧ unit*x ≤ (p.hi:ℝ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.radius hz)
  rw [lo,hi,Int.cast_add,Int.cast_sub]
  constructor <;> linarith

theorem Holds.add (h : p.Holds z x) (k : q.Holds z y) : (p+q).Holds z (x+y) := by
  change Holds ⟨p.a+q.a,p.b+q.b,p.e+q.e⟩ z _
  simp only [Holds,Int.cast_add] at *
  rw [show (unit:ℝ)*(x+y) - ((p.a+q.a:ℝ) + (p.b+q.b:ℝ)*z) =
    (unit*x-(p.a+p.b*z)) + (unit*y-(q.a+q.b*z)) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem Holds.neg (h : p.Holds z x) : (-p).Holds z (-x) := by
  change Holds ⟨-p.a,-p.b,p.e⟩ z _
  simp only [Holds,Int.cast_neg]
  rw [show (unit:ℝ)* -x - (-p.a + -p.b*z) = -(unit*x - (p.a + p.b*z)) by ring,abs_neg]
  exact h

theorem Holds.sub (h : p.Holds z x) (k : q.Holds z y) : (p-q).Holds z (x-y) :=
  h.add k.neg

theorem const_holds (a : ℤ) {b : ℤ} (hb : 0 < b) (z : ℝ) :
    (const a b).Holds z ((a:ℝ)/b) := by
  have h := round_abs (a*unit) hb
  simp only [Holds,const,Int.cast_zero,zero_mul,add_zero]
  rw [show (unit:ℝ)*(a/b:ℝ) = (↑(a*unit) : ℝ)/b by push_cast; ring]
  split
  · rename_i he
    have h' : (↑(a*unit) : ℝ)/b = ↑(a*unit/b) := by
      rw [div_eq_iff (show (b:ℝ) ≠ 0 by exact_mod_cast hb.ne')]
      exact_mod_cast (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero he)).symm
    rw [h',sub_self,abs_zero,Int.cast_zero]
  · simpa using h

/-- Rounding the center and slope independently costs at most two units. -/
theorem rounded_pair (hz : |z| ≤ 1) {a b c d : ℤ} (hc : 0 < c) (hd : 0 < d)
    {e : ℤ} {v : ℝ} (h : |unit*x - ((a:ℝ)/c + ((b:ℝ)/d)*z)| ≤ v) (he : v ≤ (e:ℝ)) :
    Holds ⟨a/c,b/d,2+e⟩ z x := by
  have h₁ := round_abs a hc
  have h₂ : |((b:ℝ)/d - ↑(b/d))*z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (round_abs b hd) hz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [Holds,Int.cast_add,Int.cast_ofNat]
  apply (abs_sub_le _ ((a:ℝ)/c + ((b:ℝ)/d)*z) _).trans
  rw [show (a:ℝ)/c + ((b:ℝ)/d)*z - (↑(a/c) + ↑(b/d)*z) =
    ((a:ℝ)/c - ↑(a/c)) + ((b:ℝ)/d - ↑(b/d))*z by ring]
  exact (add_le_add (h.trans he) ((abs_add_le _ _).trans (add_le_add h₁ h₂))).trans_eq (by ring)

def remainder (p q : Aff) : ℤ :=
  |p.b*q.b| + p.e * (|q.a|+|q.b|) + (|p.a|+p.spread) * q.e

instance : Mul Aff where
  mul p q := ⟨p.a*q.a/unit, (p.a*q.b+p.b*q.a)/unit, 2 + up (remainder p q) unit⟩

theorem Holds.norm (h : p.Holds z x) (hz : |z| ≤ 1) :
    |unit*x| ≤ |(p.a:ℝ)| + (p.spread:ℝ) := by
  have hh := abs_sub_le ((unit:ℝ)*x) p.a 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans ((add_le_add_left (h.radius hz) _).trans_eq (add_comm _ _))

theorem linear_norm (p : Aff) (hz : |z| ≤ 1) :
    |(p.a:ℝ) + p.b*z| ≤ |(p.a:ℝ)| + |(p.b:ℝ)| := by
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add_right ((mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans_eq (mul_one _)) _

theorem Holds.mul (h : p.Holds z x) (k : q.Holds z y) (hz : |z| ≤ 1) :
    (p*q).Holds z (x*y) := by
  refine rounded_pair (a:=p.a*q.a) (b:=p.a*q.b+p.b*q.a) hz unit_pos unit_pos ?_
    (round_up (remainder p q) unit_pos)
  have hU := scale_pos
  simp only [remainder,Int.cast_add,Int.cast_mul,Int.cast_abs]
  rw [show (unit:ℝ)*(x*y) - (p.a*q.a/unit + (p.a*q.b+p.b*q.a:ℝ)/unit*z) =
    ((p.b*q.b:ℝ)*z*z + (unit*x - (p.a+p.b*z))*(q.a+q.b*z) +
      unit*x*(unit*y - (q.a+q.b*z))) / unit by field_simp; ring,
    abs_div,abs_of_pos hU]
  apply div_le_div_of_nonneg_right _ hU.le
  have hz' (w : ℝ) : |w*z| ≤ |w| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hz (abs_nonneg w)).trans_eq (mul_one _)
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ((hz' _).trans (hz' _)) ?_)) ?_
  · rw [abs_mul]
    exact mul_le_mul h (linear_norm q hz) (abs_nonneg _) h.error
  · rw [abs_mul]
    exact mul_le_mul (h.norm hz) k (abs_nonneg _) ((abs_nonneg _).trans (h.norm hz))

def zero : Aff := ⟨0,0,0⟩

theorem zero_holds (z : ℝ) : zero.Holds z 0 := by simp [Holds,zero]

def minZero (p : Aff) : Aff :=
  if p.hi ≤ 0 then p else if 0 ≤ p.lo then zero else ⟨p.lo/2,0,up (-p.lo) 2 + 1⟩

theorem Holds.minZero (h : p.Holds z x) (hz : |z| ≤ 1) :
    p.minZero.Holds z (min x 0) := by
  obtain ⟨hl,hu⟩ := h.bounds hz
  have hU := scale_pos
  unfold Aff.minZero
  split
  · rename_i hh
    have ht : (p.hi:ℝ) ≤ 0 := by exact_mod_cast hh
    rwa [min_eq_left (nonpos_of_mul_nonpos_right (hu.trans ht) hU)]
  split
  · rename_i hh
    have ht : (0:ℝ) ≤ p.lo := by exact_mod_cast hh
    rw [min_eq_right (nonneg_of_mul_nonneg_right (ht.trans hl) hU)]
    exact zero_holds _
  rename_i hh
  have ht : (p.lo:ℝ) ≤ 0 := by exact_mod_cast (lt_of_not_ge hh).le
  have hr := round_up (-p.lo) (show (0:ℤ) < 2 by decide)
  rw [Int.cast_neg,Int.cast_ofNat] at hr
  have hb : |unit * min x 0 - (p.lo:ℝ)/2| ≤ ↑(up (-p.lo) 2) := by
    rw [mul_min_of_nonneg _ _ hU.le,mul_zero,abs_le]
    constructor
    · linarith [le_min hl ht]
    · linarith [min_le_right ((unit:ℝ)*x) 0]
  simp only [Holds,Int.cast_zero,zero_mul,add_zero,Int.cast_add,Int.cast_one]
  apply (abs_sub_le _ ((p.lo:ℝ)/2) _).trans
  exact add_le_add hb (by simpa using round_abs p.lo (show (0:ℤ) < 2 by decide))

instance : Inv Aff where
  inv p :=
    ⟨unit*unit/p.a, -(unit*unit*p.b)/(p.a*p.a),
      2 + (up (unit*unit*p.e) (p.a*p.a) +
        up (unit*unit*p.spread*p.spread) (p.a*p.a*p.lo))⟩

instance : Div Aff := ⟨fun p q => p * q⁻¹⟩

theorem Holds.inv (h : p.Holds z x) (hz : |z| ≤ 1) (hp : 0 < p.lo) :
    p⁻¹.Holds z x⁻¹ := by
  have hU := scale_pos
  have hr := h.radius hz
  have hs : 0 ≤ p.spread := by exact_mod_cast (abs_nonneg _).trans hr
  have ha : 0 < p.a := by unfold lo at hp; omega
  have haa := mul_pos ha ha
  have ha' : (0:ℝ) < p.a := by exact_mod_cast ha
  have hl : (0:ℝ) < p.lo := by exact_mod_cast hp
  have hx := (h.bounds hz).1
  have hm := hl.trans_le hx
  have hx' := pos_of_mul_pos_right hm hU.le
  have he := add_le_add (round_up (unit*unit*p.e) haa)
    (round_up (unit*unit*p.spread*p.spread) (mul_pos haa hp))
  rw [← Int.cast_add] at he
  refine rounded_pair (a:=unit*unit) (b:=-(unit*unit*p.b)) hz ha haa ?_ he
  simp only [Int.cast_mul,Int.cast_neg]
  rw [show (unit:ℝ)*x⁻¹ - (unit*unit/p.a + -(unit*unit*p.b)/(p.a*p.a:ℝ)*z) =
      -(unit*unit/(p.a*p.a:ℝ))*(unit*x - (p.a+p.b*z)) +
      unit*unit*(unit*x - p.a)^2 / (p.a*p.a*(unit*x):ℝ) by field_simp; ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_neg,abs_of_pos (by positivity : (0:ℝ) < unit*unit/(p.a*p.a:ℝ)),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
  · rw [abs_of_nonneg (by positivity :
      (0:ℝ) ≤ unit*unit*(unit*x - p.a)^2 / (p.a*p.a*(unit*x):ℝ))]
    have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [sq_abs] at hh
    rw [mul_assoc ((unit:ℝ)*unit) (p.spread:ℝ),← pow_two (p.spread:ℝ)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hh (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_left hx (by positivity))

theorem Holds.div (h : p.Holds z x) (k : q.Holds z y) (hz : |z| ≤ 1) (hq : 0 < q.lo) :
    (p/q).Holds z (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.inv hz hq) hz

end Aff
end Secretary.General.Enclosure
