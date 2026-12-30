import Secretary.ProcessReduction

/-! From the three forecast statements to the four rows used by the certificate. -/
open Set MeasureTheory
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def orderedForecast (X : Profile) (opt t : ℝ) :=
  (1 - prob t) * (1 / factor t + prob t) * opt ≤
    X.g t + (∫ s in start..t, factor s / factor t *
      (X.n s + potential X opt s + speed s * X.phi s)) -
    (1 - horizon t / factor t) * X.phi t

def entryCharge (X : Profile) (i : Kind) (t : ℝ) :=
  (∫ s in start..day i.switch, factor s * X.n s / lambdaBar (day i.switch) s) / growth i t

def lossCharge (X : Profile) (i : Kind) (t : ℝ) :=
  ∫ s in day i.switch..t, growth i s / growth i t *
    (X.n s + X.g s + (speed s - speed t) * (cum start X.g s - cum start X.n s))

def sampleCharge (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) :=
  (1 - prob (day i.switch))⁻¹ / growth i t * (∫ s in start..day i.switch,
    theta X opt (day i.switch) s)

def thinnedForecast (X : Profile) (opt t : ℝ) :=
  ((1 - prob t) * opt - prob t * X.z) / growth .thinned t ≤
    X.g t + entryCharge X .thinned t + lossCharge X .thinned t

def sampleForecast (X : Profile) (opt : ℝ) (i : Kind) (t : ℝ) :=
  (1 - prob (day i.switch))⁻¹ * (1-prob t) * opt / growth i t ≤
    X.g t + entryCharge X i t + sampleCharge X opt i t + lossCharge X i t

variable {X : Profile} {opt t : ℝ} {i : Kind}

theorem ordered_gap (ht : t ∈ Ioo start 1) :
    0 ≤ forecastGap X opt .ordered t ↔ orderedForecast X opt t := by
  have ho : day Kind.ordered.switch = 1 := by norm_num [day,Kind.switch]
  have hg : growth .ordered t = factor t := by
    rw [growth,ho,ite_eq_right ht.2.not_ge]
  have he : cum start (driver X opt .ordered) t / growth .ordered t =
      ∫ s in start..t, factor s / factor t *
        (X.n s + potential X opt s + speed s * X.phi s) := by
    rw [hg,cum,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le ht.1.le]
    intro s hs
    simp only [driver,charge,growth,ho,ite_eq_right (hs.2.trans ht.2).not_ge]
    ring
  rw [forecastGap,he,instant,hg,orderedForecast]
  simp only [invFactor,div_eq_mul_inv]
  constructor <;> intro h <;> linarith only [h]

def premium (i : Kind) := if i = .thinned then 0 else (1-prob (day i.switch))⁻¹

theorem before_switch (hi : i ≠ .ordered) {s : ℝ} (hs : s ∈ Ioo start (day i.switch)) :
    driver X opt i s = factor s * X.n s / lambdaBar (day i.switch) s +
      premium i * theta X opt (day i.switch) s := by
  have hn := (factor_gt hs.1.le).ne'
  unfold driver growth
  rw [ite_eq_right hs.2.not_ge]
  cases i with
  | ordered => contradiction
  | thinned => simp [charge,hs.2.not_ge,premium,mul_div_assoc]
  | sample650 | sample750 =>
    simp only [charge,ite_eq_right hs.2.not_ge,premium,reduceCtorEq,ite_false,invFactor]
    rw [mul_add,← mul_div_assoc,← mul_assoc,← mul_assoc,mul_comm (factor s) (theta ..),
      mul_assoc (theta ..) (factor s),mul_inv_cancel₀ hn,mul_one,mul_comm (theta ..)]

theorem Inputs.driver_split (h : Inputs X) (opt : ℝ) (hi : i ≠ .ordered)
    (hu : day i.switch ≤ t) (ht : t ≤ 1) :
    cum start (driver X opt i) t / growth i t =
      entryCharge X i t + premium i / growth i t * (∫ s in start..day i.switch,
        theta X opt (day i.switch) s) + lossCharge X i t := by
  obtain ⟨hs,h₁⟩ := switch_range i
  have ha : day i.switch ∈ region := by rw [region,uIcc_of_le span]; exact ⟨hs.le,h₁⟩
  have hb : t ∈ region := by rw [region,uIcc_of_le span]; exact ⟨hs.le.trans hu,ht⟩
  have hsub := uIcc_subset_uIcc left_mem_uIcc ha
  have hd := h.driver_int opt i
  have hf : freeze ≤ day i.switch := by cases i <;> norm_num [day,Kind.switch,freeze]
  have hsp : speed t = freeze⁻¹ := by rw [speed,horizon,min_eq_right (hf.trans hu)]
  have he : FiniteInt (fun s => factor s * X.n s / lambdaBar (day i.switch) s) := by
    simp only [div_eq_mul_inv]
    exact (h.n.continuousOn_mul factor_cont.continuousOn).mul_continuousOn
      ((lambda_cont _).inv₀ fun _ hs' => (lambda_gt hs (member hs').1).ne')
  have hp := (h.theta_int opt (day i.switch)).const_mul (premium i)
  have hpre : (∫ s in start..day i.switch, driver X opt i s) =
      (∫ s in start..day i.switch, factor s * X.n s / lambdaBar (day i.switch) s) +
        premium i * ∫ s in start..day i.switch, theta X opt (day i.switch) s := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add
      (he.mono_set hsub) (hp.mono_set hsub)]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hs.le]
    exact fun _ h' => before_switch hi h'
  have hpost : (∫ s in day i.switch..t, driver X opt i s) / growth i t = lossCharge X i t := by
    rw [lossCharge,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hu]
    intro s hs'
    have hc : charge X opt i s = loss X s := by
      cases i with
      | ordered => contradiction
      | _ => simp only [charge,ite_eq_left hs'.1.le]
    simp only [driver,hc,loss,hsp]
    ring
  rw [cum,← intervalIntegral.integral_add_adjacent_intervals
      (hd.mono_set hsub) (hd.mono_set (uIcc_subset_uIcc ha hb)),add_div,hpost,hpre,entryCharge]
  ring

/-- The four specializations of the three estimates in mg:prop:rows. -/
def Forecasts (X : Profile) (opt t : ℝ) :=
  orderedForecast X opt t ∧
  (switchTime ≤ t → thinnedForecast X opt t) ∧
  (freeze ≤ t → sampleForecast X opt .sample650 t) ∧
  (3/4 ≤ t → sampleForecast X opt .sample750 t)

theorem Inputs.forecast_iff (h : Inputs X) (ht : t ∈ Ioo start 1) :
    (∀ i, Applicable i t → 0 ≤ forecastGap X opt i t) ↔ Forecasts X opt t := by
  have hs : day Kind.thinned.switch = switchTime := by norm_num [day,Kind.switch,switchTime]
  have hf : day Kind.sample650.switch = freeze := by norm_num [day,Kind.switch,freeze]
  have hv : day Kind.sample750.switch = 3/4 := by norm_num [day,Kind.switch]
  have hb (hu : day Kind.thinned.switch ≤ t) :
      0 ≤ forecastGap X opt .thinned t ↔ thinnedForecast X opt t := by
    rw [forecastGap,h.driver_split opt (by decide) hu ht.2.le]
    simp only [instant,thinnedForecast,premium,ite_true,div_eq_mul_inv]
    constructor <;> intro hh <;> linarith only [hh]
  have hc {j : Kind} (hj : j = .sample650 ∨ j = .sample750) (hu : day j.switch ≤ t) :
      0 ≤ forecastGap X opt j t ↔ sampleForecast X opt j t := by
    rcases hj with rfl|rfl <;>
      rw [forecastGap,h.driver_split opt (by decide) hu ht.2.le] <;>
      simp only [instant,sampleForecast,sampleCharge,premium,ite_false,reduceCtorEq,div_eq_mul_inv] <;>
      constructor <;> intro hh <;> linarith only [hh]
  constructor
  · intro hl
    refine ⟨(ordered_gap ht).mp (hl _ (.inl rfl)),?_,?_,?_⟩
    · rw [← hs]
      exact fun hu => (hb hu).mp (hl _ (.inr hu))
    · rw [← hf]
      exact fun hu => (hc (.inl rfl) hu).mp (hl _ (.inr hu))
    · rw [← hv]
      exact fun hu => (hc (.inr rfl) hu).mp (hl _ (.inr hu))
  · rintro ⟨ha,hb',hc',hd⟩ j (rfl|hu)
    · exact (ordered_gap ht).mpr ha
    cases j with
    | ordered => exact (ordered_gap ht).mpr ha
    | thinned => exact (hb hu).mpr (hb' (hs ▸ hu))
    | sample650 => exact (hc (.inl rfl) hu).mpr (hc' (hf ▸ hu))
    | sample750 => exact (hc (.inr rfl) hu).mpr (hd (hv ▸ hu))

end
end Secretary.General.Enclosure.Program
