import Secretary.AffineIntegral

/-! The left-to-right prefix test for the residual coefficient. Its running
sum uses the affine center plus the error. Inside the last cell the proof
also uses the maximum possible value of the linear part. -/

open MeasureTheory Set
namespace Secretary.General.Enclosure

variable {l x a : ℝ} {p : Aff} {f : ℝ → ℝ}

theorem Cell.upper (h : Cell l p f) (hx : x ∈ Icc l (edge l)) :
    unit * (∫ t in l..x, f t) ≤ (x-l)*p.hi := by
  have hi : IntervalIntegrable f volume l x :=
    h.int.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le (edge_le l)]; exact Icc_subset_Icc_right hx.2)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hx.1 (hi.const_mul (unit:ℝ))
    (intervalIntegrable_const (c:=(p.hi:ℝ))) (by
      intro t ht
      have ht' : t ∈ Ioo l (edge l) := ⟨ht.1,ht.2.trans_le hx.2⟩
      exact ((h.valid t ht').bounds (coord_bound (Ioo_subset_Icc_self ht'))).2)
  rwa [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hh

theorem Cell.mean (h : Cell l p f) :
    unit * (∫ t in l..edge l, f t) ≤ (↑(p.a+p.e):ℝ)/10000 := by
  rw [Int.cast_add]
  linarith only [(abs_le.mp h.whole).2]

theorem Aff.mean_le (p : Aff) : p.a+p.e ≤ p.hi := by
  unfold Aff.hi Aff.spread
  have := abs_nonneg p.b
  omega

structure Prefix where
  count : ℕ
  sum : ℤ
  bound : ℤ
  deriving Repr, DecidableEq

namespace Prefix

def zero : Prefix := ⟨0,0,0⟩

def next (r : Prefix) (p : Aff) : Prefix :=
  ⟨r.count+1, r.sum + (p.a+p.e), max r.bound (up (r.sum + p.hi) (r.count+1))⟩

structure Valid (r : Prefix) (a l : ℝ) (f : ℝ → ℝ) : Prop where
  len : l - a = (r.count:ℝ)/10000
  pos : 0 ≤ r.bound
  int : IntervalIntegrable f volume a l
  total : unit * (∫ t in a..l, f t) ≤ (r.sum:ℝ)/10000
  cap : (r.sum:ℝ) ≤ (r.bound:ℝ)*r.count
  all : ∀ x ∈ Icc a l, unit * (∫ t in a..x, f t) ≤ (r.bound:ℝ)*(x-a)

theorem zero_valid (a : ℝ) (f : ℝ → ℝ) : zero.Valid a a f := by
  constructor <;> simp [zero]

variable {r : Prefix}

theorem increase (r : Prefix) (p : Aff) : (r.bound:ℝ) ≤ (r.next p).bound := by
  exact_mod_cast le_max_left _ _

theorem price (r : Prefix) (p : Aff) :
    (r.sum:ℝ) + p.hi ≤ ((r.next p).bound:ℝ)*(r.count+1) := by
  have h := round_up (r.sum + p.hi) (show (0:ℤ) < r.count+1 by omega)
  rw [Int.cast_add,Int.cast_add,Int.cast_natCast,Int.cast_one] at h
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < r.count+1)]
  exact h.trans (by unfold next; exact_mod_cast le_max_right _ _)

theorem inside (hr : r.Valid a l f) (hx : x ∈ Icc l (edge l)) :
    (r.sum:ℝ)/10000 + (x-l)*p.hi ≤ ((r.next p).bound:ℝ)*(x-a) := by
  have hc := hr.cap.trans (mul_le_mul_of_nonneg_right (increase r p)
    (Nat.cast_nonneg _))
  have hl := congrArg (fun y => ((r.next p).bound:ℝ)*y) hr.len
  rcases le_total (p.hi:ℝ) ((r.next p).bound:ℝ) with h | h
  · linarith only [hc,hl,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.1)]
  · have hx' : x-l ≤ 1/10000 := by unfold edge at hx; linarith [hx.2]
    linarith only [hl, price r p, mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr h)]

theorem Valid.next (hr : r.Valid a l f) (h : Cell l p f) :
    (r.next p).Valid a (edge l) f := by
  refine ⟨?_,?_,hr.int.trans h.int,?_,?_,?_⟩
  · simp only [Prefix.next,Nat.cast_add,Nat.cast_one,edge]
    linarith only [hr.len]
  · exact hr.pos.trans (le_max_left _ _)
  · rw [← intervalIntegral.integral_add_adjacent_intervals hr.int h.int, mul_add]
    refine (add_le_add hr.total h.mean).trans_eq ?_
    simp only [Prefix.next,Int.cast_add]
    ring
  · have hh : (↑(p.a+p.e):ℝ) ≤ p.hi := by exact_mod_cast p.mean_le
    simp only [Prefix.next,Int.cast_add,Nat.cast_add,Nat.cast_one]
    rw [Int.cast_add] at hh
    exact (add_le_add_right hh _).trans (price r p)
  · intro x hx
    rcases le_total x l with hx' | hx'
    · exact (hr.all _ ⟨hx.1,hx'⟩).trans (mul_le_mul_of_nonneg_right
        (increase r p) (sub_nonneg.mpr hx.1))
    · have hi : IntervalIntegrable f volume l x :=
        h.int.mono_set (by rw [uIcc_of_le hx',uIcc_of_le (edge_le l)]
                           exact Icc_subset_Icc_right hx.2)
      rw [← intervalIntegral.integral_add_adjacent_intervals hr.int hi, mul_add]
      exact (add_le_add hr.total (h.upper ⟨hx',hx.2⟩)).trans (inside hr ⟨hx',hx.2⟩)

end Prefix

inductive Path (f : ℝ → ℝ) : ℝ → ℝ → List Aff → Prop
  | nil (b : ℝ) : Path f b b []
  | cons {l b : ℝ} {p : Aff} {ps : List Aff} (h : Cell l p f)
      (hs : Path f (edge l) b ps) : Path f l b (p :: ps)

theorem Path.append {ps : List Aff} {b : ℝ} {r : Prefix} (hs : Path f l b ps)
    (hr : r.Valid a l f) : (ps.foldl Prefix.next r).Valid a b f := by
  induction hs generalizing r with
  | nil => exact hr
  | cons h _ ih => exact ih (hr.next h)

def scanPrefix (ps : List Aff) := ps.foldl Prefix.next Prefix.zero

theorem Path.valid {ps : List Aff} {b : ℝ} (hs : Path f l b ps) :
    (scanPrefix ps).Valid l b f :=
  hs.append (Prefix.zero_valid l f)

def excess (p : Aff) : ℤ := up (max 0 p.hi) 10000

theorem positive_int {b : ℝ} (h : IntervalIntegrable f volume l b) :
    IntervalIntegrable (fun t => max 0 (f t)) volume l b := by
  simp_rw [max_comm (0:ℝ)]
  exact ⟨Integrable.pos_part h.1,Integrable.pos_part h.2⟩

theorem Cell.excess (h : Cell l p f) :
    unit * (∫ t in l..edge l, max 0 (f t)) ≤ (Enclosure.excess p:ℝ) := by
  have hU := scale_pos
  have hi := positive_int h.int
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo (edge_le l) (hi.const_mul (unit:ℝ))
    (intervalIntegrable_const (c:=(↑(max 0 p.hi):ℝ))) (by
      intro t ht
      change (unit:ℝ)*max 0 (f t) ≤ _
      rw [mul_max_of_nonneg _ _ hU.le,mul_zero,Int.cast_max,Int.cast_zero]
      exact max_le_max le_rfl ((h.valid t ht).bounds (coord_bound (Ioo_subset_Icc_self ht))).2)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hh
  refine hh.trans (le_trans ?_ (round_up _ (by decide)))
  rw [Int.cast_ofNat,edge]
  exact le_of_eq (by ring)

end Secretary.General.Enclosure
