import Secretary.RingDecisionMean

/-! Separate the independent uniform arrival clocks from the other
private draws. This permits averaging transitions with the entire
clock vector fixed, without conditioning on a null event. -/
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

open Residual (birthLaw unitBirth)
variable (c : RaceRow n) (d : Draws n)

def clockTape (r : Arrival.Tape n) : Arrival.Tape n :=
  fun a => if a.2 = .inr 0 then c a.1 else r a

def retime : Draws n := (clockTape c d.1,d.2)

theorem clockTape_meas :
    Measurable (fun p : RaceRow n × Arrival.Tape n => clockTape p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i.2 = .inr 0
  · simp only [clockTape,ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [clockTape,ite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

theorem clockTape_law :
    MeasurePreserving (fun p : RaceRow n × Arrival.Tape n => clockTape p.1 p.2)
      ((birthLaw n).prod (Arrival.law n)) (Arrival.law n) := by
  let := Arrival.law_probability n
  refine ⟨clockTape_meas,Eq.symm ?_⟩
  change Measure.pi (fun _ : Fin n × (Fin n ⊕ Fin 3) => unitBirth) = _
  apply Measure.pi_eq
  intro S hS
  let D := fun i => S (i,.inr 0)
  let T := fun a : Fin n × (Fin n ⊕ Fin 3) =>
    if a.2 = .inr 0 then Set.univ else S a
  have hpre : (fun p : RaceRow n × Arrival.Tape n => clockTape p.1 p.2) ⁻¹'
      Set.univ.pi S = Set.univ.pi D ×ˢ Set.univ.pi T := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_,?_⟩
      · simpa [clockTape,D] using h (i,.inr 0)
      rintro ⟨i,j⟩
      by_cases hj : j = Sum.inr (0 : Fin 3)
      · simp [T,hj]
      · simpa [clockTape,T,hj] using h (i,j)
    · rintro ⟨h,g⟩ ⟨i,j⟩
      by_cases hj : j = Sum.inr (0 : Fin 3)
      · subst j; simpa [clockTape,D] using h i
      · simpa [clockTape,T,hj] using g (i,j)
  rw [Measure.map_apply clockTape_meas (MeasurableSet.univ_pi hS),hpre,
    Measure.prod_prod,birthLaw,Arrival.law,Measure.pi_pi,Measure.pi_pi,
    Fintype.prod_prod_type,Fintype.prod_prod_type]
  symm
  change (∏ i, ∏ j, unitBirth (S (i,j))) = (∏ i, unitBirth (D i)) *
    ∏ i, ∏ j, unitBirth (T (i,j))
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hh : unitBirth (D i) = ∏ j, if j = Sum.inr (0 : Fin 3) then
      unitBirth (S (i,j)) else 1 :=
    (Fintype.prod_ite_eq' (.inr 0) (fun j => unitBirth (S (i,j)))).symm
  rw [hh,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = Sum.inr (0 : Fin 3) <;> simp [T,hj]

theorem retime_law :
    MeasurePreserving (fun p : RaceRow n × Draws n => retime p.1 p.2)
      ((birthLaw n).prod (draws n)) (draws n) := by
  let := Arrival.law_probability n
  exact replace_fst_law ((Arrival.law n).prod (Arrival.law n)) clockTape_law

theorem retime_meas : Measurable (retime c) :=
  retime_law.measurable.comp (measurable_const.prodMk measurable_id)

theorem retime_mean {F : Draws n → ℝ} (hi : Integrable F (draws n)) :
    (∫ d, F d ∂draws n) = ∫ c, ∫ d, F (retime c d) ∂draws n ∂birthLaw n := by
  let := draws_probability n
  have h := retime_law (n:=n)
  have h₁ := h.integrable_comp_of_integrable hi
  have h₂ := integral_map h.measurable.aemeasurable
    (f:=F) (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at h₂
  exact h₂.trans (integral_prod _ h₁)

theorem retime_bounded (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hd : TapeBounded d) :
    TapeBounded (retime c d) := by
  intro i
  simp only [retime,clockTape]
  split
  · exact hc _
  · exact hd _

theorem retime_redraw (e : Fin n) (u v : ℝ) :
    retime c (redraw e u v d) = redraw e u v (retime c d) := by
  refine Prod.ext ?_ rfl
  funext i
  rcases i with ⟨i,j⟩
  by_cases hj : j = .inr 0
  · subst j; simp [retime,clockTape,redraw]
  · simp [retime,clockTape,redraw,hj,Function.update_apply]

theorem retime_rows (e : Fin n) (x u v : RaceRow n) :
    retime c (replaceRows e x u v d) = replaceRows e x u v (retime c d) := by
  refine Prod.ext ?_ rfl
  funext i
  rcases i with ⟨i,j|j⟩ <;> simp [retime,clockTape,replaceRows,useRow]

end
end Secretary.General.Forecast.Rings
