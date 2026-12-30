import Secretary.RingPrefixAverage

/-! Independent replacement of the proposal and acceptance uniforms
in the program tape. -/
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

open Residual (unitBirth)

theorem coin_replacement (j : Fin n × (Fin n ⊕ Fin 3)) :
    MeasurePreserving (fun p : ℝ × Arrival.Tape n => Function.update p.2 j p.1)
      (unitBirth.prod (Arrival.law n)) (Arrival.law n) := by
  let := Arrival.law_probability n
  have hm : Measurable (fun p : ℝ × Arrival.Tape n => Function.update p.2 j p.1) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = j
    · simp only [hi,Function.update_self]; exact measurable_fst
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply _).comp measurable_snd
  refine ⟨hm,Eq.symm ?_⟩
  change Measure.pi (fun _ : Fin n × (Fin n ⊕ Fin 3) => unitBirth) = _
  apply Measure.pi_eq
  intro S hS
  let T := fun i => if i = j then Set.univ else S i
  have he : (fun p : ℝ × Arrival.Tape n => Function.update p.2 j p.1) ⁻¹' Set.univ.pi S =
      S j ×ˢ Set.univ.pi T := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h j,fun i => ?_⟩
      by_cases hi : i = j
      · simp [hi,T]
      · simpa only [T,ite_eq_right hi,Function.update_of_ne hi] using h i
    · rintro ⟨h,g⟩ i
      by_cases hi : i = j
      · subst i; simpa using h
      · simpa only [T,ite_eq_right hi,Function.update_of_ne hi] using g i
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS),he,Measure.prod_prod,Arrival.law,
    Measure.pi_pi]
  change unitBirth (S j) * (∏ i, unitBirth (T i)) = ∏ i, unitBirth (S i)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => unitBirth (T i)) (Finset.mem_univ j)]
  have hj : unitBirth (T j) = 1 := by simp [T]
  rw [hj,one_mul,← Finset.mul_prod_erase Finset.univ (fun i => unitBirth (S i))
    (Finset.mem_univ j)]
  exact congrArg (unitBirth (S j) * ·) (Finset.prod_congr rfl fun i hi => by
    rw [show T i = S i from ite_eq_right (Finset.mem_erase.mp hi).1])

theorem redraw_law (e : Fin n) :
    MeasurePreserving (fun p : (ℝ × ℝ) × Draws n => redraw e p.1.1 p.1.2 p.2)
      ((unitBirth.prod unitBirth).prod (draws n)) (draws n) := by
  let := Arrival.law_probability n
  let := draws_probability n
  let ν := (Arrival.law n).prod (Arrival.law n)
  have h₁ := replace_fst_law ν (coin_replacement (e,.inr 1))
  have h₂ := replace_fst_law ν (coin_replacement (e,.inr 2))
  have hp := (Measure.measurePreserving_swap (μ:=unitBirth) (ν:=unitBirth)).prod
    (MeasurePreserving.id (draws n))
  exact h₂.comp (((MeasurePreserving.id unitBirth).prod h₁).comp
    ((measurePreserving_prodAssoc unitBirth unitBirth (draws n)).comp hp))

theorem resample_coins (e : Fin n) {F : Draws n → ℝ} (hi : Integrable F (draws n)) :
    (∫ d, F d ∂draws n) = ∫ d, ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      F (redraw e u v d) ∂volume ∂volume ∂draws n := by
  let := draws_probability n
  have h := redraw_law e
  have h₁ := h.integrable_comp_of_integrable hi
  have h₂ := integral_map h.measurable.aemeasurable
    (f:=F) (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at h₂
  rw [h₂]
  refine (integral_prod_symm _ h₁).trans ?_
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae] with d hd
  refine (integral_prod _ hd).trans ?_
  simp only [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set
    (Ioc_ae_eq_Icc (μ:=volume) (a:=(0:ℝ)) (b:=1)),unitBirth,Function.comp_apply]

end
end Secretary.General.Forecast.Rings
