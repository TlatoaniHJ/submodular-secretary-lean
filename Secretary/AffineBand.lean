import Secretary.AffineCheckpoint

/-! Interpolated densities on the certificate grid and the scalar and
residual rows. All lookups in a cell use the same data interval. -/
open MeasureTheory Set
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def index (t : ℝ) := ⌊t * 10000⌋₊

theorem index_eq {t : ℝ} {k : ℕ} (ht : t ∈ Ioo (tick k) (edge (tick k))) : index t = k := by
  obtain ⟨ha,hb⟩ := ht
  unfold edge tick at hb
  unfold tick at ha
  apply Nat.floor_eq_iff (by linarith [show (0:ℝ) ≤ k by positivity] : 0 ≤ t*10000) |>.mpr
  constructor <;> linarith

def lookup (bs : List Band) (k : ℕ) : Band :=
  (bs.find? (fun v => v.contains k)).getD ⟨0,1,(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩

def rho (bs : List Band) (e : Band → Ends) (t : ℝ) :=
  let v := lookup bs (index t)
  interpolate v (e v) t

theorem rho_meas (bs : List Band) (e : Band → Ends) : Measurable (rho bs e) := by
  have h (a : Band → ℝ) : Measurable (fun t => a (lookup bs (index t))) :=
    (measurable_of_countable (fun k => a (lookup bs k))).comp
      ((measurable_id.mul_const (10000:ℝ)).nat_floor)
  exact (h fun v => ((e v).1:ℝ)/10^12).add
    ((measurable_id.sub (h fun v => day v.left)).mul (h fun v =>
      (((e v).2:ℝ) - (e v).1) / (((v.right:ℝ) - v.left) * 10^9)))

structure Loaded (bs : List Band) (k : ℕ) (v : Band) : Prop where
  found : bs.find? (fun v => v.contains k) = some v
  ok : v.ok k = true

variable {bs : List Band} {v : Band} {k : ℕ} {p : Point} {t : ℝ}

theorem Loaded.pos (h : Loaded bs k v) : v.left < v.right := (of_decide_eq_true h.ok).2.1

theorem Loaded.val (h : Loaded bs k v) (e : Band → Ends)
    (ht : t ∈ Ioo (tick k) (edge (tick k))) : rho bs e t = interpolate v (e v) t := by
  simp only [rho,lookup,index_eq ht,h.found,Option.getD_some]

theorem Loaded.bound (h : Loaded bs k v) (e : Band → Ends)
    (ht : t ∈ Ioo (tick k) (edge (tick k))) : 0 ≤ rho bs e t := by
  rw [h.val e ht]
  have hh := List.find?_some h.found
  exact interpolate_pos _ h.pos (band_mem hh (Ioo_subset_Icc_self ht))

theorem Loaded.holds (h : Loaded bs k v) (hp : Ready k p) (e : Band → Ends)
    (ht : t ∈ Ioo (tick k) (edge (tick k))) :
    (density v (e v) p.s).Holds (coord (tick k) t) (rho bs e t) := by
  rw [h.val e ht]
  exact density_holds _ h.pos (coord_bound (Ioo_subset_Icc_self ht)) (hp.point t ht).s

def basic (bs : List Band) (t : ℝ) : Values :=
  let res := rho bs Band.residual t
  let sc := rho bs Band.scalar t
  let cost := (speed t - 1)*sc
  ⟨0,-res,sc,res,cost,-((speed t-1)*prob t*sc),cost-speed t*res,0,(1-prob t)*sc⟩

theorem basic_meas (bs : List Band) : Each (basic bs) := by
  have hr := rho_meas bs Band.residual
  have hs := rho_meas bs Band.scalar
  have ht := speed_meas.sub_const 1
  intro i
  cases i with
  | g | Q => exact measurable_const
  | n => exact hr.neg
  | v => exact hs
  | phi => exact hr
  | j => exact ht.mul hs
  | z => exact ((ht.mul prob_meas).mul hs).neg
  | N => exact (ht.mul hs).sub (speed_meas.mul hr)
  | rhs => exact (measurable_const.sub prob_meas).mul hs

theorem basic_matches (h : Loaded bs k v) (hp : Ready k p)
    (ht : t ∈ Ioo (tick k) (edge (tick k))) :
    Matches (baseRow p v) (coord (tick k) t) (basic bs t) := by
  have hz := coord_bound (Ioo_subset_Icc_self ht)
  have hr := h.holds hp Band.residual ht
  have hs := h.holds hp Band.scalar ht
  have hu := hp.point t ht
  have ht' := hu.h.sub (one_holds _)
  have cost := ht'.mul hs hz
  exact ⟨Aff.zero_holds _,hr.neg,hs,hr,cost,((ht'.mul hu.pi hz).mul hs hz).neg,
    cost.sub (hu.h.mul hr hz),Aff.zero_holds _,((one_holds _).sub hu.pi).mul hs hz⟩

def growth (i : Kind) (t : ℝ) :=
  if day i.switch ≤ t then factor t * Real.exp (day i.switch - t) else factor t

def integrand (bs : List Band) (i : Kind) (t : ℝ) := rho bs i.ends t / growth i t

def forecastTail (bs : List Band) (i : Kind) (t : ℝ) :=
  growth i t * tail 1 (integrand bs i) t

theorem growth_meas (i : Kind) : Measurable (growth i) :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    (factor_meas.mul (measurable_const.sub measurable_id).exp) factor_meas

theorem integrand_meas (bs : List Band) (i : Kind) : Measurable (integrand bs i) :=
  (rho_meas bs i.ends).div (growth_meas i)

theorem forecastTail_meas (bs : List Band) (i : Kind) : Measurable (forecastTail bs i) :=
  (growth_meas i).mul (measurable_tail 1 (integrand_meas bs i))

theorem after_iff (d : ℕ) (ht : t ∈ Ioo (tick k) (edge (tick k))) :
    day d ≤ t ↔ d*10 ≤ k := by
  rw [← not_lt,← not_lt,early_iff d ht]

def grow (k : ℕ) (p : Point) (i : Kind) : Aff :=
  if decide (i.switch*10 ≤ k) then p.gamma * (date i.switch - p.s).exp else p.gamma

theorem growth_holds {i : Kind} (hp : Ready k p)
    (hok : (!decide (i.switch*10 ≤ k) || expOK (date i.switch-p.s)) = true)
    (ht : t ∈ Ioo (tick k) (edge (tick k))) :
    (grow k p i).Holds (coord (tick k) t) (growth i t) := by
  have hz := coord_bound (Ioo_subset_Icc_self ht)
  have hs := hp.point t ht
  simp only [grow,growth,after_iff _ ht,decide_eq_true_eq]
  split
  · rename_i he
    rw [decide_eq_true he,Bool.not_true,Bool.false_or] at hok
    obtain ⟨ha,hb⟩ := of_decide_eq_true hok
    exact hs.gamma.mul (((date_holds _ _).sub hs.s).exp hz ha hb) hz
  · exact hs.gamma

end
end Secretary.General.Enclosure.Program
