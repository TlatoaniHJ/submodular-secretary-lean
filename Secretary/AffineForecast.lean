import Secretary.AffineBand

/-! The four forecast rows, with the growth and price branches at each
forecast's switch time. -/
open MeasureTheory Set
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def forecastValues (bs : List Band) (kind : Kind) (t : ℝ) : Values :=
  let d := day kind.switch
  let after := decide (d ≤ t)
  let wgt := rho bs kind.ends t
  let S := growth kind t
  let u := forecastTail bs kind t
  let g := if after then wgt + u else wgt
  let q := if after then (speed t - freeze⁻¹)*u else 0
  let pi := 1 - prob t
  let refValue := 1 - prob d
  let den := refValue + prob t * factor t / factor d
  let inv := if after then 1 else den⁻¹
  match kind with
  | .ordered =>
    ⟨g,u,u,speed t*u - (1 - horizon t * invFactor t)*wgt,0,0,0,q,
      pi * (S⁻¹ + prob t) * wgt⟩
  | .thinned =>
    ⟨g,inv*u,0,0,0,prob t/S*wgt,0,q,pi/S*wgt⟩
  | .sample650 | .sample750 =>
    let psi := refValue⁻¹
    let w := u / factor t * psi
    let s := factor t / factor d
    let cost := (speed t - 1)*s*w
    if after then ⟨g,inv*u,0,0,0,0,0,q,pi/S*wgt*psi⟩
    else ⟨g,inv*u+(s-1)*w,s*w,0,cost,0,cost,q,pi/S*wgt*psi⟩

variable {bs : List Band} {k : ℕ} {p : Point} {v : Band} {a : Tail} {i : Kind}

structure Guards (k : ℕ) (p : Point) (i : Kind) : Prop where
  date_ok : (atDate i.switch).ok = true
  exp : (!decide (i.switch*10 ≤ k) || expOK (date i.switch-p.s)) = true
  S : 0 < (grow k p i).lo
  gamma : 0 < (atDate i.switch).gamma.lo
  refValue : 0 < (one-(atDate i.switch).pi).lo
  den : 0 < (one-(atDate i.switch).pi + p.pi*p.gamma/(atDate i.switch).gamma).lo

theorem guards_of_ok (ho : (forecast k p v i a).ok = true) : Guards k p i := by
  obtain ⟨h,hd⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨hd₁,hd₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,hc,he⟩ := of_decide_eq_true hd
  exact ⟨hd₁,hd₂,ha,hb,hc,he⟩

theorem integrand_cell (h : Loaded bs k v) (hp : Ready k p) (hg : Guards k p i) :
    Cell (tick k) (density v (i.ends v) p.s / grow k p i) (integrand bs i) := by
  apply Cell.of_meas (integrand_meas bs i)
  intro t ht
  exact (h.holds hp i.ends ht).div (growth_holds hp hg.exp ht)
    (coord_bound (Ioo_subset_Icc_self ht)) hg.S

theorem either_aff {x y : Bool} {u v : Aff} {r s z : ℝ} (he : x = y)
    (ha : u.Holds z r) (hb : v.Holds z s) :
    (if x then u else v).Holds z (if y then r else s) := by
  rw [he]
  split <;> assumption

theorem either_row {x y : Bool} {u v : Row} {r s : Values} {z : ℝ} (he : x = y)
    (ha : Matches u z r) (hb : Matches v z s) :
    Matches (if x then u else v) z (if y then r else s) := by
  rw [he]
  split <;> assumption

theorem pack {a b c d e f g h j : Aff} {A B C D E F G H J z : ℝ}
    (ha : a.Holds z A) (hb : b.Holds z B) (hc : c.Holds z C) (hd : d.Holds z D)
    (he : e.Holds z E) (hf : f.Holds z F) (hg : g.Holds z G) (hh : h.Holds z H)
    (hj : j.Holds z J) :
    Matches ⟨a,b,c,d,e,f,g,h,j⟩ z ⟨A,B,C,D,E,F,G,H,J⟩ :=
  ⟨ha,hb,hc,hd,he,hf,hg,hh,hj⟩

set_option maxHeartbeats 800000 in
theorem forecast_step (h : Loaded bs k v) (hp : Ready k p)
    (ha : Account a (edge (tick k)) 1 (integrand bs i))
    (ho : (forecast k p v i a).ok = true) :
    Account (forecast k p v i a).state (tick k) 1 (integrand bs i) ∧
    ∀ t ∈ Ioo (tick k) (edge (tick k)),
      Matches (forecast k p v i a).row (coord (tick k) t) (forecastValues bs i t) := by
  have hg := guards_of_ok ho
  have hc := integrand_cell h hp hg
  refine ⟨ha.next hc,?_⟩
  intro t ht
  have hcc := Ioo_subset_Icc_self ht
  have hz := coord_bound hcc
  have hs := hp.point _ ht
  have hd := atDate_holds hz hg.date_ok
  have hafter : decide (i.switch*10 ≤ k) = decide (day i.switch ≤ t) := by
    simp only [after_iff _ ht]
  have hzero := Aff.zero_holds (coord (tick k) t)
  have hone := one_holds (coord (tick k) t)
  have hw := h.holds hp i.ends ht
  have hS := growth_holds hp hg.exp ht
  have hu := hS.mul (ha.here hc hcc) hz
  have hG := either_aff hafter (hw.add hu) hw
  have hQ := either_aff hafter
    ((hs.h.sub ((frozen_holds _).inv hz frozen_pos)).mul hu hz) hzero
  have hpi := hone.sub hs.pi
  have hbase := hone.sub hd.pi
  have hden := hbase.add ((hs.pi.mul hs.gamma hz).div hd.gamma hz hg.gamma)
  have hinv := either_aff hafter hone (hden.inv hz hg.den)
  have hpsi := hbase.inv hz hg.refValue
  have hratio := hs.gamma.div hd.gamma hz hg.gamma
  have haux := (hu.div hs.gamma hz hp.gamma).mul hpsi hz
  have hcost := ((hs.h.sub hone).mul hratio hz).mul haux hz
  have hI := (hpi.div hS hz hg.S).mul hw hz
  have hsample := either_row hafter
    (pack hG (hinv.mul hu hz) hzero hzero hzero hzero hzero hQ (hI.mul hpsi hz))
    (pack hG ((hinv.mul hu hz).add ((hratio.sub hone).mul haux hz)) (hratio.mul haux hz)
      hzero hcost hzero hcost hQ (hI.mul hpsi hz))
  cases i with
  | sample650 | sample750 => exact hsample
  | ordered =>
    exact pack hG hu hu ((hs.h.mul hu hz).sub ((hone.sub (hs.m.mul (hp.inv.valid t ht)
      hz)).mul hw hz)) hzero hzero hzero hQ ((hpi.mul ((hS.inv hz hg.S).add hs.pi) hz).mul hw hz)
  | thinned =>
    exact pack hG (hinv.mul hu hz) hzero hzero hzero
      ((hs.pi.div hS hz hg.S).mul hw hz) hzero hQ hI

theorem each_pack {a b c d e f g h i : ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hd : Measurable d)
    (he : Measurable e) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hi : Measurable i) :
    Each (fun t => ⟨a t,b t,c t,d t,e t,f t,g t,h t,i t⟩) := by
  intro col
  cases col <;> simp only [Values.get] <;> assumption

theorem meas_ite {f g : ℝ → ℝ} {P : ℝ → Prop} [DecidablePred P]
    (h : MeasurableSet {t | P t}) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun t => if P t then f t else g t) :=
  Measurable.ite h hf hg

theorem forecast_each (bs : List Band) (i : Kind) : Each (forecastValues bs i) := by
  have hzero : Measurable (fun _ : ℝ => (0:ℝ)) := measurable_const
  have hafter : MeasurableSet {t : ℝ | decide (day i.switch ≤ t) = true} := by
    simp only [decide_eq_true_eq]
    exact measurableSet_le measurable_const measurable_id
  have hw := rho_meas bs i.ends
  have hS := growth_meas i
  have hu := forecastTail_meas bs i
  have hG := meas_ite hafter (hw.add hu) hw
  have hQ := meas_ite hafter ((speed_meas.sub_const (freeze⁻¹)).mul hu) hzero
  have hpi := (measurable_const (a:=(1:ℝ))).sub prob_meas
  have hden := (measurable_const (a:=1 - prob (day i.switch))).add
    ((prob_meas.mul factor_meas).div_const (factor (day i.switch)))
  have hinv := meas_ite hafter (measurable_const (a:=(1:ℝ))) hden.inv
  have hpsi : Measurable (fun _ : ℝ => (1-prob (day i.switch))⁻¹) := measurable_const
  have hratio := factor_meas.div_const (factor (day i.switch))
  have haux := (hu.div factor_meas).mul hpsi
  have hcost := ((speed_meas.sub_const 1).mul hratio).mul haux
  have hI := (hpi.div hS).mul hw
  have hsamp := Each.ite hafter
    (each_pack hG (hinv.mul hu) hzero hzero hzero hzero hzero hQ (hI.mul hpsi))
    (each_pack hG ((hinv.mul hu).add ((hratio.sub_const 1).mul haux)) (hratio.mul haux)
      hzero hcost hzero hcost hQ (hI.mul hpsi))
  cases i with
  | sample650 | sample750 => exact hsamp
  | ordered =>
    exact each_pack hG hu hu ((speed_meas.mul hu).sub
      (((measurable_const (a:=(1:ℝ))).sub (horizon_meas.mul inv_meas)).mul hw))
      hzero hzero hzero hQ ((hpi.mul (hS.inv.add prob_meas)).mul hw)
  | thinned =>
    exact each_pack hG (hinv.mul hu) hzero hzero hzero
      ((prob_meas.div hS).mul hw) hzero hQ hI

end
end Secretary.General.Enclosure.Program
