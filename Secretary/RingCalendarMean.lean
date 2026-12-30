import Secretary.RingAgenda

/-! Integrate the scheduled history against independent uniform
clocks. Measurability after sorting uses only finitely many label
comparisons, without choosing a measurable sorting permutation. -/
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

open Master.History (Observes StateTest unit_draws)
open Residual (birthLaw unitBirth)
variable {X : StateTest n} {B : ℝ}

theorem prefix_observe (xs : List (Fin n)) (h : Observes B X) :
    Measurable (atPrefix M f xs X) :=
  programLog_meas M f xs
    (fun d => X (projectBirths xs.toFinset (cacheAfter M f d xs).birth))
    (fun _ hl => h.1 ((project_meas _).comp (cacheBirth_meas M f xs)) hl)

theorem fixedMean_meas (xs : List (Fin n)) (h : Observes B X) :
    Measurable (fun b => fixedMean M f b xs X) := by
  let := draws_probability n
  have hm := (prefix_observe M f xs h).comp retime_law.measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=draws n)).measurable

theorem fixedMean_bound (b : RaceRow n) (xs : List (Fin n)) (h : Observes B X) :
    ‖fixedMean M f b xs X‖ ≤ B := by
  let := draws_probability n
  exact Master.mean_norm (fun _ => h.2 _ _)

theorem agenda_select {Ω : Type} [MeasurableSpace Ω] {b : Ω → RaceRow n}
    (hb : Measurable b) (F : List (Fin n) → Ω → ℝ) (hf : ∀ ys, Measurable (F ys)) :
    Measurable (fun w => F (agenda (b w)) w) := by
  let cmp := fun (w : Ω) (ij : Fin n × Fin n) => decide
    (-b w ij.2 < -b w ij.1 ∨ (-b w ij.1 = -b w ij.2 ∧ ij.1 ≤ ij.2))
  have hc : Measurable cmp := by
    apply Measurable.of_eval
    intro ij
    apply Arrival.measurable_decision
    have hj (j : Fin n) : Measurable (fun w => -b w j) := ((measurable_pi_apply j).comp hb).neg
    have h1 := measurableSet_lt (hj ij.2) (hj ij.1)
    have h2 := measurableSet_eq_fun (hj ij.1) (hj ij.2)
    by_cases h : ij.1 ≤ ij.2
    · simpa only [h,and_true,Set.ofPred_or,Pi.neg_apply] using h1.union h2
    · simpa only [h,and_false,or_false,Pi.neg_apply] using h1
  exact Arrival.select_real cmp hc
    (fun d => F (Finset.univ.toList.mergeSort (fun i j => d (i,j)))) (fun _ => hf _)

theorem byOrder_int (π : Equiv.Perm (Fin n)) (h : Observes B X) :
    Integrable (fun b => byOrder M f b X π) (birthLaw n) :=
  Master.bounded (fixedMean_meas M f _ h) (fun _ => fixedMean_bound M f _ _ h)

theorem byCalendar_int {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    (h : Observes B X) :
    Integrable (fun b => byCalendar M (zeroed f) b X) (birthLaw n) := by
  have hm := agenda_select measurable_id (fun xs b => fixedMean M f b xs X)
    (fun xs => fixedMean_meas M f xs h)
  refine (Master.bounded (μ:=birthLaw n) hm (B:=B)
    (fun b => fixedMean_bound M f b _ h)).congr ?_
  filter_upwards [unit_draws n, Master.no_ties n] with b hb hd
  exact (byCalendar_eq M hn hf hb hd h).symm

theorem permute_clock_law (ρ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun b : RaceRow n => b ∘ ρ) (birthLaw n) (birthLaw n) := by
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, Equiv.coe_fn_symm_mk, eq_rec_constant, birthLaw, Function.comp_def] using
    measurePreserving_piCongrLeft (fun _ : Fin n => unitBirth) ρ.symm

theorem permute_clock_mean (ρ : Equiv.Perm (Fin n)) (g : RaceRow n → ℝ) :
    (∫ b, g (b ∘ ρ) ∂birthLaw n) = ∫ b, g b ∂birthLaw n := by
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, Equiv.coe_fn_symm_mk, eq_rec_constant, birthLaw, Function.comp_def] using
    (measurePreserving_piCongrLeft (fun _ : Fin n => unitBirth) ρ.symm).integral_comp' g

variable {f}

theorem calendar_mean (hn : Nonnegative f) (hf : Submodular f) (h : Observes B X) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * (∑ π : Equiv.Perm (Fin n),
      ∫ d, atPrefix M f ((List.finRange n).map π) X d ∂draws n) =
      ∫ b, byCalendar M (zeroed f) b X ∂birthLaw n := by
  let := draws_probability n
  let g := fun b => byCalendar M (zeroed f) b X
  have hi (π : Equiv.Perm (Fin n)) :
      (∫ d, atPrefix M f ((List.finRange n).map π) X d ∂draws n) =
        ∫ b, byOrder M f b X π ∂birthLaw n :=
    retime_mean (Master.bounded (prefix_observe M f _ h) (fun _ => h.2 _ _))
  have he : (fun b => ∑ π, byOrder M f b X π) =ᵐ[birthLaw n]
      fun b => ∑ ρ : Equiv.Perm (Fin n), g (b ∘ ρ) := by
    filter_upwards [unit_draws n,Master.no_ties n] with b hb hd
    exact calendar_sum M hn hf hb hd h
  have hg : Integrable g (birthLaw n) := byCalendar_int M hn hf h
  have hρ (ρ : Equiv.Perm (Fin n)) : Integrable (fun b => g (b ∘ ρ)) (birthLaw n) :=
    (permute_clock_law ρ).integrable_comp_of_integrable hg
  have hnz : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  simp only [hi]
  rw [← integral_finsetSum _ (fun π _ => byOrder_int M f π h),integral_congr_ae he,
    integral_finsetSum _ (fun ρ _ => hρ ρ)]
  simp only [fun ρ => permute_clock_mean ρ g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hnz,one_mul]
  rfl

end
end Secretary.General.Forecast.Rings
