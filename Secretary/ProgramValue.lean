import Secretary.ProgramOrder

/-! Identify the counted online rule's expectation with the auxiliary terminal value using uniformity under each fixed clock permutation. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)


abbrev inputLaw (n : ℕ) := (birthLaw n).prod (rowLaw n)

theorem actual_int (π : Equiv.Perm (Fin n)) :
    Integrable (fun p => actual M f p π) (inputLaw n) :=
  (pack_law n).integrable_comp_of_integrable (Arrival.payoff_integrable M f π)

theorem actual_mean (π : Equiv.Perm (Fin n)) :
    (∫ u : Tape n, (algorithm n).payoff M f π u ∂Arrival.law n) =
      ∫ p, actual M f p π ∂inputLaw n := by
  have hm := pack_law n
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable
    (Arrival.payoff_measurable M f π).aestronglyMeasurable]
  rfl

theorem reassigned_int (ρ : Equiv.Perm (Fin n)) :
    Integrable (fun p => reassigned M f p ρ) (inputLaw n) := by
  have hm : Measurable (fun p : Inputs n => p.1 ∘ ρ) :=
    Measurable.of_eval fun i => (measurable_pi_apply (ρ i)).comp measurable_fst
  obtain ⟨A,_,h⟩ := univ.exists_max_image (fun A => ‖f A‖) univ_nonempty
  exact (integrable_const ‖f A‖).mono' (reward_meas M f f hm measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p =>
      h (bought (played M f (p.1 ∘ ρ) p.2 1).log) (mem_univ _))

theorem reassigned_mean (hn : 0 < n) (ρ : Equiv.Perm (Fin n)) :
    (∫ p, reassigned M f p ρ ∂inputLaw n) = outcome M f := by
  rw [integral_prod _ (reassigned_int M f ρ)]
  refine Eq.trans ?_ (reward_eq M f hn f)
  let G := fun b => ∫ r, reward M f f b r ∂rowLaw n
  have h := (measurePreserving_piCongrLeft (fun _ : Fin n => unitBirth) ρ.symm).integral_comp' G
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, Equiv.coe_fn_symm_mk, eq_rec_constant, birthLaw, Function.comp_def,
    reassigned, G] using h

theorem sum_mean (hn : 0 < n) :
    (∑ π, ∫ u : Tape n, (algorithm n).payoff M f π u ∂Arrival.law n) =
      ∑ _ρ : Equiv.Perm (Fin n), outcome M f := by
  simp only [actual_mean]
  rw [← integral_finsetSum _ (fun π _ => actual_int M f π)]
  have he : (fun p => ∑ π, actual M f p π) =ᵐ[inputLaw n]
      fun p => ∑ ρ, reassigned M f p ρ := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (no_ties n),
      Measure.quasiMeasurePreserving_fst.ae (all_early n),
      Measure.quasiMeasurePreserving_snd.ae (rows_good n)] with p hc ht hr
    exact payoff_sum M f p hc (fun i => (ht i).le) hr
  rw [integral_congr_ae he,integral_finsetSum _ (fun ρ _ => reassigned_int M f ρ)]
  exact sum_congr rfl (fun ρ _ => reassigned_mean M f hn ρ)

theorem program_value (hn : 0 < n) : (algorithm n).expected M f = outcome M f := by
  change (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    (∑ π, ∫ u : Tape n, (algorithm n).payoff M f π u ∂Arrival.law n) = _
  have hnz : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  rw [sum_mean M f hn,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hnz,one_mul]

end
end Secretary.Master.History.Online
