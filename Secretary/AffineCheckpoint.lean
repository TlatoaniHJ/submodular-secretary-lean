import Secretary.AffineRows

/-! Real checkpoint rows and their three truncated suffix integrals. -/
open MeasureTheory Set
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def invFactor (t : ℝ) := (factor t)⁻¹
def speed (t : ℝ) := (horizon t)⁻¹
def moments (t : ℝ) := horizon t * invFactor t
def prices (t : ℝ) := speed t * (1-horizon t) * invFactor t

def checkpointRow (c : Checkpoint) (t : ℝ) : Values :=
  if t < day c.last then
    let o := (c.weight:ℝ) / 10^12
    let g := factor t * tail (day c.last) invFactor t
    let gm := factor t * tail (day c.last) moments t
    let eta := speed t * (1 - horizon t - factor t * tail (day c.last) prices t)
    let lam := if t < day c.switch then 1 else factor (day c.switch) * invFactor t
    let u := 1 - speed t * g
    let m := if t < day c.switch then speed t else 0
    let alpha := u + horizon t * min (m * speed t * gm - lam) 0
    ⟨o,o*g,-(o*u),-(o*alpha),-(o*eta),0,
      o*m*(speed t*gm - g),0,0⟩
  else 0

theorem horizon_meas : Measurable horizon := measurable_id.min measurable_const
theorem speed_meas : Measurable speed := horizon_meas.inv
theorem factor_meas : Measurable factor := by
  unfold factor
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
theorem inv_meas : Measurable invFactor := factor_meas.inv
theorem moment_meas : Measurable moments := horizon_meas.mul inv_meas
theorem price_meas : Measurable prices :=
  (speed_meas.mul (measurable_const.sub horizon_meas)).mul inv_meas

structure Ready (k : ℕ) (p : Point) : Prop where
  gamma : 0 < p.gamma.lo
  point : ∀ t ∈ Ioo (tick k) (edge (tick k)), p.Holds (coord (tick k) t) t

variable {k : ℕ} {p : Point} {t : ℝ}

theorem Ready.inv (h : Ready k p) : Cell (tick k) p.gamma⁻¹ invFactor :=
  Cell.of_meas inv_meas fun t ht =>
    (h.point t ht).gamma.inv (coord_bound (Ioo_subset_Icc_self ht)) h.gamma

theorem Ready.mom (h : Ready k p) : Cell (tick k) (p.m * p.gamma⁻¹) moments :=
  Cell.of_meas moment_meas fun t ht =>
    (h.point t ht).m.mul (h.inv.valid t ht) (coord_bound (Ioo_subset_Icc_self ht))

theorem Ready.price (h : Ready k p) :
    Cell (tick k) (p.h * (one - p.m) * p.gamma⁻¹) prices := by
  apply Cell.of_meas price_meas
  intro t ht
  have hp := h.point t ht
  have hz := coord_bound (Ioo_subset_Icc_self ht)
  exact (hp.h.mul ((one_holds _).sub hp.m) hz).mul (h.inv.valid t ht) hz

/-- Once the scan reaches the checkpoint date, its suffix starts there
with zero length. -/
structure Memory.Valid (a : Memory) (l : ℝ) : Prop where
  gamma : Account a.gamma (min l (day a.c.last)) (day a.c.last) invFactor
  moment : Account a.moment (min l (day a.c.last)) (day a.c.last) moments
  eta : Account a.eta (min l (day a.c.last)) (day a.c.last) prices

theorem init_valid {c : Checkpoint} (hc : c.last ≤ 1000) :
    (initMem c).Valid 1 := by
  have h : day c.last ≤ 1 := by
    unfold day
    linarith [show (c.last:ℝ) ≤ 1000 by exact_mod_cast hc]
  constructor <;> simp only [initMem,min_eq_right h] <;> exact Account.zero _ _

theorem tick_before {d : ℕ} (h : k < d * 10) : edge (tick k) ≤ day d := by
  unfold edge tick day
  linarith [show (k:ℝ)+1 ≤ (d:ℝ)*10 by exact_mod_cast Nat.succ_le_of_lt h]

theorem tick_after {d : ℕ} (h : d * 10 ≤ k) : day d ≤ tick k := by
  unfold tick day
  linarith [show (d:ℝ)*10 ≤ k by exact_mod_cast h]

theorem early_iff (d : ℕ) (ht : t ∈ Ioo (tick k) (edge (tick k))) :
    t < day d ↔ k < d*10 := by
  constructor
  · intro h
    by_contra! hh
    exact (not_lt.mpr ((tick_after hh).trans ht.1.le)) h
  · exact fun h => ht.2.trans_le (tick_before h)

theorem weight_holds (w : ℕ) (z : ℝ) :
    (Aff.const w (10^12)).Holds z ((w:ℝ)/10^12) := by
  simpa only [Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] using
    Aff.const_holds w (show (0:ℤ) < 10^12 by norm_num) z

variable {a : Memory}

theorem Memory.Valid.step (h : a.Valid (edge (tick k))) (hp : Ready k p)
    (ho : (compareAt k p a).ok = true) :
    (compareAt k p a).state.c = a.c ∧ (compareAt k p a).state.Valid (tick k) ∧
      ∀ t ∈ Ioo (tick k) (edge (tick k)),
        Matches (compareAt k p a).row (coord (tick k) t) (checkpointRow a.c t) := by
  obtain ⟨hg,hm,he⟩ := h
  by_cases hc : a.c.last * 10 ≤ k
  · simp only [compareAt,ite_eq_left hc]
    have h₁ := tick_after hc
    have h₂ := h₁.trans (edge_le _)
    rw [min_eq_right h₂] at hg hm he
    refine ⟨trivial,?_,?_⟩
    · constructor <;> rw [min_eq_right h₁] <;> assumption
    · intro t ht
      rw [checkpointRow,ite_eq_right (not_lt.mpr (h₁.trans ht.1.le))]
      exact empty_matches _
  have h₂ := tick_before (lt_of_not_ge hc)
  have h₁ := (edge_le _).trans h₂
  rw [min_eq_left h₂] at hg hm he
  have hd : (atDate a.c.switch).ok = true := by
    simp only [compareAt,ite_eq_right hc,Bool.and_eq_true] at ho
    exact ho.2
  simp only [compareAt,ite_eq_right hc]
  refine ⟨trivial,?_,?_⟩
  · constructor
    · exact (min_eq_left h₁).symm ▸ hg.next hp.inv
    · exact (min_eq_left h₁).symm ▸ hm.next hp.mom
    · exact (min_eq_left h₁).symm ▸ he.next hp.price
  intro t ht
  rw [checkpointRow,ite_eq_left (ht.2.trans_le h₂)]
  have hi := Ioo_subset_Icc_self ht
  have hz := coord_bound hi
  have hs := hp.point t ht
  have hw := weight_holds a.c.weight (coord (tick k) t)
  have hg' := hs.gamma.mul (hg.here hp.inv hi) hz
  have hm' := hs.gamma.mul (hm.here hp.mom hi) hz
  have he' := hs.h.mul (((one_holds _).sub hs.m).sub
    (hs.gamma.mul (he.here hp.price hi) hz)) hz
  have hu := (one_holds _).sub (hs.h.mul hg' hz)
  let early := decide (k < a.c.switch * 10)
  let m := if t < day a.c.switch then speed t else 0
  let lam := if t < day a.c.switch then 1 else factor (day a.c.switch) * invFactor t
  have hmu : (if early then p.h else zero).Holds (coord (tick k) t) m := by
    simp only [early,m,decide_eq_true_eq,early_iff _ ht]
    split
    · exact hs.h
    · exact Aff.zero_holds _
  have hl : (if early then one else (atDate a.c.switch).gamma * p.gamma⁻¹).Holds
      (coord (tick k) t) lam := by
    simp only [early,lam,decide_eq_true_eq,early_iff _ ht]
    split
    · exact one_holds _
    · exact (atDate_holds hz hd).gamma.mul (hp.inv.valid t ht) hz
  have hh : (if early then Aff.const a.c.weight (10^12) * p.h else zero).Holds
      (coord (tick k) t) (((a.c.weight:ℝ)/10^12)*m) := by
    simp only [early,m,decide_eq_true_eq,early_iff _ ht]
    split
    · exact hw.mul hs.h hz
    · rw [mul_zero]; exact Aff.zero_holds _
  have halpha := hu.add (hs.m.mul ((((hmu.mul hs.h hz).mul hm' hz).sub hl).minZero hz) hz)
  exact ⟨hw,hw.mul hg' hz,(hw.mul hu hz).neg,(hw.mul halpha hz).neg,(hw.mul he' hz).neg,
    Aff.zero_holds _,hh.mul ((hs.h.mul hm' hz).sub hg') hz,Aff.zero_holds _,Aff.zero_holds _⟩

def checkpointSum : List Checkpoint → ℝ → Values
  | [], _ => 0
  | c :: cs, t => checkpointRow c t + checkpointSum cs t

def AllValid (l : ℝ) (as : List Memory) (cs : List Checkpoint) : Prop :=
  as.map Memory.c = cs ∧ ∀ a ∈ as, a.Valid l

theorem init_all {cs : List Checkpoint} (hc : ∀ c ∈ cs, c.last ≤ 1000) :
    AllValid 1 (cs.map initMem) cs := by
  constructor
  · simp [List.map_map,Function.comp_def,initMem]
  · intro a ha
    obtain ⟨c,hc',rfl⟩ := List.mem_map.mp ha
    exact init_valid (hc c hc')

theorem AllValid.step {as : List Memory} {cs : List Checkpoint}
    (h : AllValid (edge (tick k)) as cs) (hp : Ready k p)
    (ho : (comparisons k p as).ok = true) :
    AllValid (tick k) (comparisons k p as).state cs ∧
      ∀ t ∈ Ioo (tick k) (edge (tick k)),
        Matches (comparisons k p as).row (coord (tick k) t) (checkpointSum cs t) := by
  obtain ⟨rfl,h⟩ := h
  induction as with
  | nil => exact ⟨⟨rfl,by simp [comparisons]⟩,fun _ _ => empty_matches _⟩
  | cons a as ih =>
    simp only [comparisons,Bool.and_eq_true] at ho ⊢
    obtain ⟨ha,hb⟩ := ho
    obtain ⟨hc,hv,hm⟩ := (h _ List.mem_cons_self).step hp ha
    obtain ⟨⟨ht,hw⟩,hr⟩ := ih hb (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    refine ⟨⟨by rw [List.map_cons,List.map_cons,hc,ht],?_⟩,fun t hz => (hm t hz).add (hr t hz)⟩
    intro a' ha'
    rcases List.mem_cons.mp ha' with rfl | h'
    · exact hv
    · exact hw a' h'

theorem zero_each : Each (fun _ => 0) := fun _ => measurable_const

theorem Each.ite {P : ℝ → Prop} [DecidablePred P] (hm : MeasurableSet {t | P t})
    {u v : ℝ → Values} (hu : Each u) (hv : Each v) :
    Each (fun t => if P t then u t else v t) := by
  intro i
  have he : (fun t => (if P t then u t else v t).get i) =
      fun t => if P t then (u t).get i else (v t).get i := by
    ext t
    split <;> rfl
  rw [he]
  exact Measurable.ite hm (hu i) (hv i)

theorem checkpoint_each (c : Checkpoint) : Each (checkpointRow c) := by
  have hγ := factor_meas.mul (measurable_tail (day c.last) inv_meas)
  have hγm := factor_meas.mul (measurable_tail (day c.last) moment_meas)
  have hs : Measurable (fun t => if t < day c.switch then speed t else 0) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) speed_meas measurable_const
  have hl : Measurable (fun t =>
      if t < day c.switch then 1 else factor (day c.switch) * invFactor t) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const (measurable_const.mul inv_meas)
  have hu := (measurable_const (a:=(1:ℝ))).sub (speed_meas.mul hγ)
  have ha := hu.add (horizon_meas.mul
    ((((hs.mul speed_meas).mul hγm).sub hl).min (measurable_const (a:=(0:ℝ)))))
  have he := speed_meas.mul (((measurable_const (a:=(1:ℝ))).sub horizon_meas).sub
    (factor_meas.mul (measurable_tail (day c.last) price_meas)))
  unfold checkpointRow
  refine Each.ite (P:=fun t => t < day c.last)
    (measurableSet_lt measurable_id measurable_const) ?_ zero_each
  intro i
  cases i with
  | g | z | Q | rhs => exact measurable_const
  | n => exact measurable_const.mul hγ
  | v => exact (measurable_const.mul hu).neg
  | phi => exact (measurable_const.mul ha).neg
  | j => exact (measurable_const.mul he).neg
  | N => exact (measurable_const.mul hs).mul ((speed_meas.mul hγm).sub hγ)

theorem checkpoint_sum_each (cs : List Checkpoint) : Each (checkpointSum cs) := by
  induction cs with
  | nil => exact zero_each
  | cons c cs ih => exact (checkpoint_each c).add ih

end
end Secretary.General.Enclosure.Program
