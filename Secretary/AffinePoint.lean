import Secretary.AffineProgram

/-! Time, growth and visibility enclosures on each open cell and at
checkpoint dates. Both formulas agree at the freeze date. -/
open Set
namespace Secretary.General.Enclosure.Program
open Forecast

noncomputable def day (n : ℕ) : ℝ := n / 1000

theorem date_holds (d : ℕ) (z : ℝ) : (date d).Holds z (day d) := by
  simpa only [date,day,Int.cast_natCast,Int.cast_ofNat] using
    Aff.const_holds d (show (0:ℤ) < 1000 by decide) z

theorem time_holds {k : ℕ} {t : ℝ} (h : t ∈ Icc (tick k) (edge (tick k))) :
    (time k).Holds (coord (tick k) t) t := by
  have hb : (0:ℤ) < 20000 := by decide
  refine Aff.rounded_pair (a:=(2*k+1)*unit) (b:=unit) (e:=0)
    (v:=0) (coord_bound h) hb hb ?_ (by simp)
  simp only [coord,tick,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Int.cast_one,Int.cast_ofNat,abs_nonpos_iff]
  ring

theorem one_holds (z : ℝ) : one.Holds z 1 := by
  simpa [one] using Aff.const_holds 1 (show (0:ℤ) < 1 by decide) z

theorem initial_holds (z : ℝ) : initial.Holds z start := by
  have he : start = day 405 := by norm_num [day,start]
  rw [he]
  exact date_holds _ _

theorem frozen_holds (z : ℝ) : frozen.Holds z freeze := by
  have he : freeze = day 650 := by norm_num [day,freeze]
  rw [he]
  exact date_holds _ _

theorem initial_pos : 0 < initial.lo := by decide
theorem frozen_pos : 0 < frozen.lo := by decide

structure Point.Holds (p : Point) (z t : ℝ) : Prop where
  s : p.s.Holds z t
  gamma : p.gamma.Holds z (factor t)
  pi : p.pi.Holds z (prob t)
  m : p.m.Holds z (horizon t)
  h : p.h.Holds z (horizon t)⁻¹

variable {z t : ℝ} {s : Aff}

theorem early (hs : s.Holds z t) (hz : |z| ≤ 1) (ht : t ≤ freeze)
    (ok : (point s false).ok = true) : (point s false).Holds z t := by
  have hp : 0 < s.lo := of_decide_eq_true ok
  have hi := initial_holds z
  have hh : (Aff.const 1 2).Holds z (1/2) := by
    simpa using Aff.const_holds 1 (show (0:ℤ) < 2 by decide) z
  constructor
  · exact hs
  · rw [factor,ite_eq_left ht]
    exact hs.div hi hz initial_pos
  · rw [prob,ite_eq_left ht,earlyProb,pow_two,div_eq_mul_one_div]
    exact (hs.sub ((hi.mul hi hz).div hs hz hp)).mul hh hz
  · rw [horizon,min_eq_left ht]
    exact hs
  · rw [horizon,min_eq_left ht]
    exact hs.inv hz hp

theorem late (hs : s.Holds z t) (hz : |z| ≤ 1) (ht : freeze ≤ t)
    (ok : (point s true).ok = true) : (point s true).Holds z t := by
  let x := (s-frozen)*rate
  have hh : expOK x = true ∧ decide (0 < (x.exp+x.exp).lo) = true :=
    Bool.and_eq_true_iff.mp ok
  obtain ⟨ha,he⟩ := of_decide_eq_true hh.1
  have hd := of_decide_eq_true hh.2
  have hi := initial_holds z
  have hf := frozen_holds z
  have hr : rate.Holds z freeze⁻¹ := hf.inv hz frozen_pos
  have hx : x.Holds z ((t-freeze)/freeze) := by
    rw [div_eq_mul_inv]
    exact (hs.sub hf).mul hr hz
  have hg := hx.exp hz ha he
  have hfac : factor t = start⁻¹ * freeze * Real.exp ((t-freeze)/freeze) := by
    unfold factor
    split
    · rename_i h
      rw [le_antisymm h ht]
      simp [div_eq_mul_inv,mul_comm]
    · rw [div_eq_mul_inv freeze start,mul_comm freeze]
  have hpi : prob t = lateProb t := by
    unfold prob
    split
    · rename_i h
      rw [le_antisymm h ht,switch_join]
    · rfl
  constructor
  · exact hs
  · rw [hfac]
    exact ((hi.inv hz initial_pos).mul hf hz).mul hg hz
  · rw [hpi,lateProb,neg_div,Real.exp_neg,pow_two,
      show (freeze + start * start / freeze) / 2 * (Real.exp ((t-freeze)/freeze))⁻¹ =
        (freeze + start * start / freeze) /
          (Real.exp ((t-freeze)/freeze) + Real.exp ((t-freeze)/freeze)) by
        rw [← two_mul]; simp only [div_eq_mul_inv,mul_inv_rev]; ring]
    exact hf.sub ((hf.add ((hi.mul hi hz).div hf hz frozen_pos)).div (hg.add hg) hz hd)
  · rw [horizon,min_eq_right ht]
    exact hf
  · rw [horizon,min_eq_right ht]
    exact hr

theorem atDate_holds {d : ℕ} (hz : |z| ≤ 1) (ok : (atDate d).ok = true) :
    (atDate d).Holds z (day d) := by
  unfold atDate at *
  by_cases h : 650 ≤ d
  · rw [decide_eq_true h] at ok ⊢
    exact late (date_holds d z) hz (by unfold freeze day; linarith [show (650:ℝ) ≤ d by exact_mod_cast h]) ok
  · rw [decide_eq_false h] at ok ⊢
    exact early (date_holds d z) hz (by unfold freeze day; linarith [show (d:ℝ) < 650 by exact_mod_cast lt_of_not_ge h]) ok

theorem point_holds {k : ℕ} (ht : t ∈ Icc (tick k) (edge (tick k)))
    (ok : (point (time k) (decide (6500 ≤ k))).ok = true) :
    (point (time k) (decide (6500 ≤ k))).Holds (coord (tick k) t) t := by
  have hh := time_holds ht
  have hz := coord_bound ht
  obtain ⟨hl,hr⟩ := ht
  unfold edge tick at hr
  unfold tick at hl
  by_cases h : 6500 ≤ k
  · rw [decide_eq_true h] at ok ⊢
    exact late hh hz (by unfold freeze; linarith [show (6500:ℝ) ≤ k by exact_mod_cast h]) ok
  · rw [decide_eq_false h] at ok ⊢
    have h' : k ≤ 6499 := by omega
    exact early hh hz (by unfold freeze; linarith [show (k:ℝ) ≤ 6499 by exact_mod_cast h']) ok


/-- Linear interpolation in the original units. -/
noncomputable def interpolate (v : Band) (e : Ends) (t : ℝ) :=
  (e.1:ℝ)/10^12 + (t - day v.left) *
    (((e.2:ℝ) - e.1) / (((v.right:ℝ) - v.left) * 10^9))

theorem density_holds {v : Band} (e : Ends) (hv : v.left < v.right)
    (hz : |z| ≤ 1) (hs : s.Holds z t) :
    (density v e s).Holds z (interpolate v e t) := by
  have hd : (0:ℤ) < ((v.right:ℤ)-v.left)*10^9 :=
    mul_pos (sub_pos.mpr (by exact_mod_cast hv)) (by norm_num)
  have hb := Aff.const_holds ((e.2:ℤ)-e.1) hd z
  have ha := Aff.const_holds e.1 (show (0:ℤ) < 10^12 by norm_num) z
  simp only [Int.cast_natCast,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ha hb
  exact ha.add ((hs.sub (date_holds v.left z)).mul hb hz)

theorem interpolate_pos {v : Band} (e : Ends) (hv : v.left < v.right)
    (ht : t ∈ Icc (day v.left) (day v.right)) : 0 ≤ interpolate v e t := by
  have hl : (v.left:ℝ) < v.right := by exact_mod_cast hv
  obtain ⟨ha,hb⟩ := ht
  have h₁ := mul_nonneg (sub_nonneg.mpr hb) (Nat.cast_nonneg (α:=ℝ) e.1)
  have h₂ := mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg (α:=ℝ) e.2)
  have hd : 0 < ((v.right:ℝ)-v.left) * 10^9 := mul_pos (sub_pos.mpr hl) (by norm_num)
  unfold day at h₁ h₂
  unfold interpolate day
  rw [← neg_le_iff_add_nonneg',← mul_div_assoc,le_div_iff₀ hd]
  linarith only [h₁,h₂]

theorem band_mem {k : ℕ} {v : Band} (hv : v.contains k = true)
    (ht : t ∈ Icc (tick k) (edge (tick k))) : t ∈ Icc (day v.left) (day v.right) := by
  obtain ⟨ha,hb⟩ := of_decide_eq_true hv
  have hl : (v.left:ℝ)*10 ≤ k := by exact_mod_cast ha
  have hr : (k:ℝ)+1 ≤ (v.right:ℝ)*10 := by exact_mod_cast Nat.succ_le_of_lt hb
  obtain ⟨ha,hb⟩ := ht
  unfold edge tick at hb
  unfold tick at ha
  unfold day
  constructor <;> linarith

end Secretary.General.Enclosure.Program
