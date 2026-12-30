import Secretary.RingUnseenRows

/-! Replacing the refresh row of a fixed label by independent
uniforms preserves the exact tape law of the counted program. -/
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
variable (e : Fin n)

theorem useRow_meas :
    Measurable (fun p : RaceRow n × Arrival.Tape n => useRow e p.2 p.1) := by
  apply Measurable.of_eval
  rintro ⟨i,j|j⟩
  · by_cases h : i = e
    · simp only [useRow,h,ite_true,Sum.elim_inl]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [useRow,h,ite_false]
      exact (measurable_pi_apply _).comp measurable_snd
  · simp only [useRow,Sum.elim_inr,ite_self]
    exact (measurable_pi_apply _).comp measurable_snd

theorem useRow_law :
    MeasurePreserving (fun p : RaceRow n × Arrival.Tape n => useRow e p.2 p.1)
      ((birthLaw n).prod (Arrival.law n)) (Arrival.law n) := by
  let := Arrival.law_probability n
  refine ⟨useRow_meas e,Eq.symm ?_⟩
  change Measure.pi (fun _ : Fin n × (Fin n ⊕ Fin 3) => unitBirth) = _
  apply Measure.pi_eq
  intro S hS
  let D := fun i => S (e,Sum.inl i)
  let T := fun a : Fin n × (Fin n ⊕ Fin 3) =>
    Sum.elim (fun _ => if a.1 = e then Set.univ else S a) (fun _ => S a) a.2
  have hpre : (fun p : RaceRow n × Arrival.Tape n => useRow e p.2 p.1) ⁻¹'
      Set.univ.pi S = Set.univ.pi D ×ˢ Set.univ.pi T := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_,?_⟩
      · simpa [useRow,D] using h (e,.inl i)
      rintro ⟨i,j|j⟩
      · by_cases hi : i = e
        · simp [T,hi]
        · simpa [useRow,T,hi] using h (i,.inl j)
      · simpa [useRow,T] using h (i,.inr j)
    · rintro ⟨h,g⟩ ⟨i,j|j⟩
      · by_cases hi : i = e
        · subst i; simpa [useRow,D] using h j
        · simpa [useRow,hi,T] using g (i,.inl j)
      · simpa [useRow,T] using g (i,.inr j)
  rw [Measure.map_apply (useRow_meas e) (MeasurableSet.univ_pi hS),hpre,
    Measure.prod_prod,birthLaw,Arrival.law,Measure.pi_pi,Measure.pi_pi,
    Fintype.prod_prod_type,Fintype.prod_prod_type]
  symm
  change (∏ i, ∏ j, unitBirth (S (i,j))) = (∏ i, unitBirth (D i)) *
    ∏ i, ∏ j, unitBirth (T (i,j))
  have hh : (∏ i, unitBirth (D i)) =
      ∏ i, if e = i then ∏ j, unitBirth (S (i,.inl j)) else 1 :=
    (Fintype.prod_ite_eq e (fun i => ∏ j, unitBirth (S (i,.inl j)))).symm
  rw [hh,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = e
  · subst i; simp [Fintype.prod_sum_type,T]
  · simp [Fintype.prod_sum_type,T,h,Ne.symm h]

section Product
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} (ρ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ρ] {U : α × β → β}

theorem replace_fst_law (h : MeasurePreserving U (μ.prod ν) ν) :
    MeasurePreserving (fun p : α × β × γ => (U (p.1,p.2.1),p.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod ρ) :=
  (h.prod (MeasurePreserving.id ρ)).comp (measurePreserving_prodAssoc μ ν ρ).symm

theorem replace_snd_law (h : MeasurePreserving U (μ.prod ν) ν) :
    MeasurePreserving (fun p : α × γ × β => (p.2.1,U (p.1,p.2.2)))
      (μ.prod (ρ.prod ν)) (ρ.prod ν) := by
  have h₁ := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ:=ρ) (ν:=ν))
  exact Measure.measurePreserving_swap.comp ((replace_fst_law ρ h).comp h₁)

end Product

def rowDrawLaw (n : ℕ) :=
  (birthLaw n).prod ((birthLaw n).prod ((birthLaw n).prod (draws n)))

theorem replaceRows_law :
    MeasurePreserving (fun p : RaceRow n × RaceRow n × RaceRow n × Draws n =>
      replaceRows e p.2.2.1 p.1 p.2.1 p.2.2.2) (rowDrawLaw n) (draws n) := by
  let := Arrival.law_probability n
  let ρ := Arrival.law n
  have h := useRow_law e
  have h₁ := replace_fst_law (ρ.prod ρ) h
  have h₂ := replace_snd_law ρ (replace_snd_law ρ h)
  have h₃ := replace_snd_law ρ (replace_fst_law ρ h)
  have hi := MeasurePreserving.id (birthLaw n)
  exact h₃.comp (hi.prod (h₂.comp (hi.prod h₁)))

theorem resample_rows {F : Draws n → ℝ} (hi : Integrable F (draws n)) :
    (∫ d, F d ∂draws n) = ∫ d, rowAverage (fun u v =>
      ∫ x, F (replaceRows e x u v d) ∂birthLaw n) ∂draws n := by
  let := draws_probability n
  let μ := birthLaw n
  let ν := draws n
  let R := fun p : ((RaceRow n × RaceRow n) × RaceRow n) × Draws n =>
    replaceRows e p.1.2 p.1.1.1 p.1.1.2 p.2
  have h : MeasurePreserving R (((μ.prod μ).prod μ).prod ν) ν :=
    (replaceRows_law e).comp ((measurePreserving_prodAssoc μ μ (μ.prod ν)).comp
      (measurePreserving_prodAssoc (μ.prod μ) μ ν))
  have h₁ : AEStronglyMeasurable F (Measure.map R (((μ.prod μ).prod μ).prod ν)) := by
    rw [h.map_eq]
    exact hi.aestronglyMeasurable
  have h₂ := h.integrable_comp_of_integrable hi
  have h₃ := integral_map h.measurable.aemeasurable h₁
  rw [h.map_eq] at h₃
  change (∫ d, F d ∂ν) = _
  rw [h₃]
  refine (integral_prod_symm _ h₂).trans ?_
  apply integral_congr_ae
  filter_upwards [h₂.prod_left_ae] with d hd
  exact (integral_prod _ hd).trans (integral_prod _ hd.integral_prod_left)

end
end Secretary.General.Forecast.Rings
