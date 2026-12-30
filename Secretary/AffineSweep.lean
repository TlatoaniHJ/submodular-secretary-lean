import Secretary.AffinePrefix
import Secretary.PriceReversal

/-! Verification of the two scans in the general-matroid certificate.
Each input row encloses the coefficients before reversing the cumulative
terms. The suffix scan computes the two corrections, the J cap, the positive
V integral, the two objective constants and the list for the prefix scan. -/

open MeasureTheory Set
namespace Secretary.General.Enclosure
open Combination

structure Row where
  g : Aff
  n : Aff
  v : Aff
  phi : Aff
  j : Aff
  z : Aff
  N : Aff
  Q : Aff
  rhs : Aff

structure Row.Covers (w : Row) (l : ℝ) (D : Direct) : Prop where
  g : Cell l w.g D.g
  n : Cell l w.n D.n
  v : Cell l w.v D.v
  phi : Cell l w.phi D.phi
  j : Cell l w.j D.j
  z : Cell l w.z D.z
  N : Cell l w.N D.N
  Q : Cell l w.Q D.Q
  rhs : Cell l w.rhs (fun t => D.rhs t - D.base t * D.v t)

structure Sweep where
  eG : ℤ
  eJ : ℤ
  eV : ℤ
  Q : Tail
  N : Tail
  j : Tail
  z : Tail
  rhs : Tail
  path : List Aff

def Sweep.zero : Sweep := ⟨0,0,0,Tail.zero,Tail.zero,Tail.zero,Tail.zero,Tail.zero,[]⟩

def Sweep.step (r : Sweep) (w : Row) : Sweep :=
  let g := w.g + r.Q.here w.Q
  let n := w.n + r.N.here (w.N - w.Q)
  ⟨max r.eG (max g.hi (g+n).hi), max r.eJ (r.j.here w.j).hi, r.eV + excess w.v,
    r.Q.next w.Q, r.N.next (w.N-w.Q), r.j.next w.j, r.z.next w.z,
    r.rhs.next w.rhs, w.phi :: r.path⟩

variable {r : Sweep} {w : Row} {l b : ℝ} {D : Direct}
  {p q : Aff} {f k : ℝ → ℝ} {a : Tail}

theorem Cell.sub (h : Cell l p f) (u : Cell l q k) :
    Cell l (p-q) (fun t => f t - k t) :=
  ⟨h.int.sub u.int,fun t ht => (h.valid t ht).sub (u.valid t ht)⟩

structure Account (a : Tail) (l b : ℝ) (f : ℝ → ℝ) : Prop where
  int : IntervalIntegrable f volume l b
  ok : a.Holds (tail b f l)

theorem Account.zero (b : ℝ) (f : ℝ → ℝ) : Account Tail.zero b b f := by
  refine ⟨by simp,?_⟩
  simpa [tail] using Tail.zero_holds

theorem Account.next (h : Account a (edge l) b f) (u : Cell l p f) :
    Account (a.next p) l b f :=
  ⟨u.int.trans h.int,(h.ok.integral h.int u).1⟩

theorem Account.here (h : Account a (edge l) b f) (u : Cell l p f)
    {x : ℝ} (hx : x ∈ Icc l (edge l)) :
    (a.here p).Holds (coord l x) (tail b f x) :=
  (h.ok.integral h.int u).2 x hx

def Rate (D : Direct) (b t : ℝ) (m : ℤ) :=
  let g := D.g t + tail b D.Q t
  let n := D.n t + tail b (fun s => D.N s - D.Q s) t
  unit*g ≤ (m:ℝ) ∧ unit*(g+n) ≤ (m:ℝ)

structure Sweep.Valid (r : Sweep) (l b : ℝ) (D : Direct) : Prop where
  Q : Account r.Q l b D.Q
  N : Account r.N l b (fun t => D.N t - D.Q t)
  j : Account r.j l b D.j
  z : Account r.z l b D.z
  rhs : Account r.rhs l b (fun t => D.rhs t - D.base t * D.v t)
  path : Path D.phi l b r.path
  pos : 0 ≤ r.eJ
  rate : ∀ᵐ t, t ∈ Icc l b → Rate D b t r.eG
  right : ∀ t ∈ Icc l b, unit * tail b D.j t ≤ (r.eJ:ℝ)
  v : IntervalIntegrable (fun t => max 0 (D.v t)) volume l b
  excess : unit * (∫ t in l..b, max 0 (D.v t)) ≤ (r.eV:ℝ)

theorem Sweep.zero_valid (b : ℝ) (D : Direct) : zero.Valid b b D := by
  refine ⟨.zero _ _,.zero _ _,.zero _ _,.zero _ _,.zero _ _,.nil b,le_rfl,?_,?_,?_,?_⟩
  · filter_upwards [volume.ae_ne b] with t ht using fun h => (ht (le_antisymm h.2 h.1)).elim
  · simp [zero,tail]
  · simp
  · simp [zero]

theorem Sweep.Valid.rate_step (h : r.Valid (edge l) b D) (u : w.Covers l D) :
    ∀ᵐ t, t ∈ Icc l b → Rate D b t (r.step w).eG := by
  filter_upwards [h.rate,volume.ae_ne l] with t ht hn
  intro hx
  simp only [Rate, step, Int.cast_max]
  rcases lt_or_ge t (edge l) with h' | h'
  · have ho : t ∈ Ioo l (edge l) := ⟨lt_of_le_of_ne hx.1 hn.symm,h'⟩
    have hc := Ioo_subset_Icc_self ho
    have hg := (u.g.valid t ho).add (h.Q.here u.Q hc)
    have hk := (u.n.valid t ho).add (h.N.here (u.N.sub u.Q) hc)
    have hz := coord_bound hc
    exact ⟨le_max_of_le_right (le_max_of_le_left (hg.bounds hz).2),
      le_max_of_le_right (le_max_of_le_right ((hg.add hk).bounds hz).2)⟩
  · obtain ⟨hg,hk⟩ := ht ⟨h',hx.2⟩
    exact ⟨le_max_of_le_left hg,le_max_of_le_left hk⟩

theorem Sweep.Valid.step (h : r.Valid (edge l) b D) (u : w.Covers l D) :
    (r.step w).Valid l b D := by
  have hv := positive_int u.v.int
  refine ⟨h.Q.next u.Q,h.N.next (u.N.sub u.Q),h.j.next u.j,h.z.next u.z,
    h.rhs.next u.rhs,.cons u.phi h.path,h.pos.trans (le_max_left _ _),h.rate_step u,
    ?_,hv.trans h.v,?_⟩
  · intro t ht
    simp only [Sweep.step,Int.cast_max]
    rcases le_total t (edge l) with ht' | ht'
    · have hc : t ∈ Icc l (edge l) := ⟨ht.1,ht'⟩
      exact le_max_of_le_right ((h.j.here u.j hc).bounds (coord_bound hc)).2
    · exact le_max_of_le_left (h.right t ⟨ht',ht.2⟩)
  · rw [← intervalIntegral.integral_add_adjacent_intervals hv h.v,mul_add,add_comm]
    simp only [Sweep.step,Int.cast_add]
    exact add_le_add h.excess u.v.excess

def Sweep.den (r : Sweep) : ℤ := r.eG + 3*(scanPrefix r.path).bound + r.eJ

def Sweep.num (r : Sweep) : ℤ :=
  r.rhs.value - r.rhs.error - 2*r.eV - max 0 (r.z.value + r.z.error)

def Sweep.accept (r : Sweep) : Bool :=
  decide (0 < r.den ∧ 28121*r.den ≤ 100000*r.num)

noncomputable def Sweep.Valid.control (h : r.Valid l b D) :
    Control l b (effective l b D) where
  eG := (r.eG:ℝ)/unit
  eP := ((scanPrefix r.path).bound:ℝ)/unit
  eJ := (r.eJ:ℝ)/unit
  eV := (r.eV:ℝ)/unit
  ep := div_nonneg (by exact_mod_cast h.path.valid.pos) scale_pos.le
  ej := div_nonneg (by exact_mod_cast h.pos) scale_pos.le
  phi := h.path.valid.int
  j := h.j.int
  v := h.v
  rate := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h.rate] with t ht
    intro hx
    rw [le_div_iff₀' scale_pos,le_div_iff₀' scale_pos]
    exact ht hx
  left := by
    intro t ht
    rw [div_mul_eq_mul_div,le_div_iff₀' scale_pos]
    exact h.path.valid.all t ht
  right := by
    intro t ht
    rw [le_div_iff₀' scale_pos]
    exact h.right t ht
  excess := (le_div_iff₀' scale_pos).mpr h.excess

theorem Sweep.Valid.den_eq (h : r.Valid l b D) :
    (r.den:ℝ) = unit * (h.control.eG + 3*h.control.eP + h.control.eJ) := by
  have hU := scale_pos
  simp only [control,den,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  field_simp

theorem Sweep.Valid.num_le (h : r.Valid l b D) :
    (r.num:ℝ) ≤ unit * ((effective l b D).rhs - 2*h.control.eV - max 0 (effective l b D).z) := by
  have hU := scale_pos
  have hi : -(r.rhs.error:ℝ) ≤ unit * (effective l b D).rhs - r.rhs.value :=
    (abs_le.mp h.rhs.ok).1
  have hz : unit * (effective l b D).z - r.z.value ≤ (r.z.error:ℝ) :=
    (abs_le.mp h.z.ok).2
  have hz' : unit * max 0 (effective l b D).z ≤ max 0 ((r.z.value:ℝ) + r.z.error) := by
    rw [mul_max_of_nonneg _ _ hU.le,mul_zero]
    exact max_le_max le_rfl (by linarith only [hz])
  have hv : unit*h.control.eV = (r.eV:ℝ) := by
    simp only [control]; field_simp
  simp only [num,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_max,Int.cast_zero,Int.cast_add]
  linarith only [hi,hz',hv]

theorem Sweep.Valid.numeric (h : r.Valid l b D) (hc : r.accept = true) :
    0 < h.control.eG + 3*h.control.eP + h.control.eJ ∧
    0.28121 * (h.control.eG + 3*h.control.eP + h.control.eJ) ≤
      (effective l b D).rhs - 2*h.control.eV - max 0 (effective l b D).z := by
  obtain ⟨hd,hn⟩ := of_decide_eq_true hc
  have hd' : (0:ℝ) < r.den := by exact_mod_cast hd
  have hn' : 28121*(r.den:ℝ) ≤ 100000*(r.num:ℝ) := by exact_mod_cast hn
  rw [h.den_eq] at hd' hn'
  refine ⟨pos_of_mul_pos_right hd' scale_pos.le,?_⟩
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [hn',h.num_le]

end Secretary.General.Enclosure
