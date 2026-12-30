import Secretary.RingRaceWinner

/-! The late clock is an exact inverse exponential draw. The strict
time comparisons at both ends give the same integral as a continuous
race, for arbitrary real tests of the next ring time. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (G : Items n) (w t : ℝ)

def waitRate := (G.card : ℝ) / freeze

def raceTime (u : ℝ) := w - Real.log (1-u) * freeze / G.card

def raceCdf (s : ℝ) := 1 - Real.exp ((w-s) * waitRate G)

theorem waitRate_pos (hG : G.Nonempty) : 0 < waitRate G := by
  have h : 0 < (G.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hG
  exact div_pos h (by norm_num [freeze])

theorem raceCdf_deriv (s : ℝ) : HasDerivAt (raceCdf G w)
    (Real.exp ((w-s) * waitRate G) * waitRate G) s := by
  have hd := ((((hasDerivAt_id' s).const_sub w).mul_const (waitRate G)).exp).const_sub 1
  simp only [neg_mul,one_mul,mul_neg,neg_neg] at hd
  exact hd

theorem raceCdf_bounds (hG : G.Nonempty) (ht : w ≤ t) : raceCdf G w t ∈ Icc (0:ℝ) 1 := by
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (waitRate_pos G hG).le
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr hh),sub_le_self _ (Real.exp_pos _).le⟩

theorem raceTime_eq (u : ℝ) :
    raceTime G w u = w - Real.log (1-u) / waitRate G := by
  simp only [raceTime,waitRate,div_div_eq_mul_div]

theorem raceTime_cdf (hG : G.Nonempty) (s : ℝ) :
    raceTime G w (raceCdf G w s) = s := by
  rw [raceTime_eq G w,raceCdf,sub_sub_cancel,Real.log_exp,
    mul_div_cancel_right₀ _ (waitRate_pos G hG).ne',sub_sub_cancel]

theorem raceTime_range (hG : G.Nonempty) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    w < raceTime G w u ∧ raceTime G w u < t ↔ u ∈ Ioo (0:ℝ) (raceCdf G w t) := by
  have h₀ := sub_pos.mpr hu.2
  have hn := Real.log_neg h₀ (sub_lt_self (1:ℝ) hu.1)
  have hp := waitRate_pos G hG
  rw [raceTime_eq G w,Set.mem_Ioo,and_iff_right hu.1,
    and_iff_right (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (div_neg_of_neg_of_pos hn hp)))]
  rw [sub_lt_comm,lt_div_iff₀ hp,Real.lt_log_iff_exp_lt h₀,raceCdf,lt_sub_comm]

theorem raceTime_integral (hG : G.Nonempty) (ht : w ≤ t) (g : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, if w < raceTime G w u ∧ raceTime G w u < t then
        g (raceTime G w u) else 0) =
      ∫ s in w..t, g s * (Real.exp ((w-s) * waitRate G) * waitRate G) := by
  let F := fun u => g (raceTime G w u)
  have hr := raceCdf_bounds G w t hG ht
  have h₀ : (∫ u in (0:ℝ)..1, if w < raceTime G w u ∧ raceTime G w u < t then
        g (raceTime G w u) else 0) =
      ∫ u in (0:ℝ)..1, (Set.Ioo 0 (raceCdf G w t)).indicator F u := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    by_cases hh : w < raceTime G w u ∧ raceTime G w u < t
    · rw [ite_eq_left hh,Set.indicator_of_mem ((raceTime_range G w t hG hu).mp hh)]
    · rw [ite_eq_right hh,Set.indicator_of_notMem (mt (raceTime_range G w t hG hu).mpr hh)]
  have h₁ : (∫ u in (0:ℝ)..1, (Set.Ioo 0 (raceCdf G w t)).indicator F u) =
      ∫ u in raceCdf G w w..raceCdf G w t, F u := by
    have hz : raceCdf G w w = 0 := by simp [raceCdf]
    rw [hz,intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl hr.2),
      intervalIntegral.integral_of_le hr.1,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have h₂ := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a:=w) (b:=t) (g:=F) (f:=raceCdf G w)
    (f':=fun s => Real.exp ((w-s) * waitRate G) * waitRate G)
    (fun s _ => (raceCdf_deriv G w s).continuousAt.continuousWithinAt)
    (fun s _ => raceCdf_deriv G w s)
    (fun s _ => mul_nonneg (Real.exp_pos _).le (waitRate_pos G hG).le)
  rw [h₀,h₁,← h₂]
  simp only [Function.comp_apply,F,raceTime_cdf G w hG]

/-- Integrate both uniforms. Each nominee has intensity 1/freeze
until the first ring. An empty nominee set contributes zero. -/
theorem race_integral (ht : w ≤ t) (e : Fin n) (g : ℝ → Fin n → ℝ) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      if G.Nonempty ∧ w < raceTime G w u ∧ raceTime G w u < t then
        g (raceTime G w u) (racePick G e v) else 0) =
      ∫ s in w..t, Real.exp ((w-s) * waitRate G) * (∑ i ∈ G, g s i) / freeze := by
  by_cases hG : G.Nonempty
  · let F := fun s => (G.card:ℝ)⁻¹ * ∑ i ∈ G, g s i
    have hh (u : ℝ) : (∫ v in (0:ℝ)..1,
        if G.Nonempty ∧ w < raceTime G w u ∧ raceTime G w u < t then
          g (raceTime G w u) (racePick G e v) else 0) =
        if w < raceTime G w u ∧ raceTime G w u < t then F (raceTime G w u) else 0 := by
      simp only [hG,true_and]
      split
      · exact racePick_uniform e _ G hG
      · simp
    simp only [hh]
    rw [raceTime_integral G w t hG ht F]
    apply intervalIntegral.integral_congr
    intro s _
    have hp : (G.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hG).ne'
    unfold F waitRate
    field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
    simp

end
end Secretary.General.Forecast.Rings
