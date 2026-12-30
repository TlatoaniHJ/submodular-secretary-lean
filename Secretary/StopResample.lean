import Secretary.StopGuarantee

/-! Resample each birth before a cutoff uniformly on the same interval.
This leaves the full birth law unchanged. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

open Set
variable (v : ℝ)

def redraw (z : ℝ × ℝ) := if z.1 ≤ v then v*z.2 else z.1

theorem redraw_meas : Measurable (redraw v) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_const.mul measurable_snd) measurable_fst

theorem redraw_early (hv : v ∈ Icc (0:ℝ) 1) (g : ℝ → ℝ) :
    v * (∫ y, g (v*y) ∂unitBirth) = ∫ x in Iic v, g x ∂unitBirth := by
  have he : Iic v ∩ Icc (0:ℝ) 1 = Icc 0 v := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hv.2⟩⟩
  rw [unitBirth,Measure.restrict_restrict measurableSet_Iic,he,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le hv.1,intervalIntegral.mul_integral_comp_mul_left,
    mul_zero,mul_one]

theorem redraw_mean (hv : v ∈ Icc (0:ℝ) 1) {g : ℝ → ℝ}
    (hi : Integrable g unitBirth) (hj : Integrable (g ∘ redraw v) (unitBirth.prod unitBirth)) :
    (∫ z, g (redraw v z) ∂unitBirth.prod unitBirth) = ∫ x, g x ∂unitBirth := by
  let C := ∫ y, g (v*y) ∂unitBirth
  have he (x : ℝ) : (∫ y, (g ∘ redraw v) (x,y) ∂unitBirth) =
      (Iic v).piecewise (fun _ => C) g x := by
    by_cases h : x ≤ v <;> simp [redraw,h,Set.piecewise,C]
  refine (integral_prod _ hj).trans ?_
  simp_rw [he]
  rw [integral_piecewise measurableSet_Iic (integrable_const _).integrableOn hi.integrableOn,
    ← integral_add_compl (s:=Iic v) measurableSet_Iic hi]
  congr 1
  have h : unitBirth.real (Iic v) = v := by
    have a := redraw_early v hv (fun _ => 1)
    simpa using a.symm
  rw [setIntegral_const,h,smul_eq_mul]
  exact redraw_early v hv g

theorem redraw_law (hv : v ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (redraw v) (unitBirth.prod unitBirth) unitBirth := by
  refine ⟨redraw_meas v,?_⟩
  ext S hS
  let F := S.indicator (fun _ : ℝ => (1:ℝ))
  have hi : Integrable F unitBirth := (integrable_const _).indicator hS
  have hj : Integrable (F ∘ redraw v) (unitBirth.prod unitBirth) := by
    have he : F ∘ redraw v = (redraw v ⁻¹' S).indicator (fun _ => (1:ℝ)) := by
      ext z
      exact (Set.indicator_comp_right (redraw v) (g:=fun _ => (1:ℝ))).symm
    rw [he]
    exact (integrable_const _).indicator (redraw_meas v hS)
  have h := (integral_map (μ:=unitBirth.prod unitBirth) (redraw_meas v).aemeasurable
    (f:=F) ((measurable_const.indicator hS).aestronglyMeasurable)).trans (redraw_mean v hv hi hj)
  simpa [F,integral_indicator_const _ hS,Measure.real_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] using h

def resample (b c : Fin n → ℝ) (i : Fin n) := redraw v (b i,c i)

theorem resample_law (hv : v ∈ Icc (0:ℝ) 1) :
    MeasurePreserving (Function.uncurry (resample (n:=n) v))
      ((birthLaw n).prod (birthLaw n)) (birthLaw n) :=
  (measurePreserving_pi _ _ (fun _ : Fin n => redraw_law v hv)).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => unitBirth) (fun _ => unitBirth)).symm

end
end Secretary.RankStop
