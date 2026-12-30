import Secretary.IncomeParts

/-! Threshold integration on the auxiliary clock. The signed drift
identity for the capped value turns the total income into the expected
gain of the final purchased set. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Height
open Payments Arrival Calendar Residual Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem price_sum (g : Probe n) :
    price M f (fun s => 1 - gamma s) g + price M f gamma g =
      ∫ s in cutoff..(1:ℝ), mean M f g 0 s / s := by
  have h := divided M f g 0
  have ha : ContinuousOn (fun s => 1 - gamma s) (Set.uIcc cutoff 1) :=
    continuousOn_const.sub gamma_smooth.continuousOn
  unfold price
  rw [← intervalIntegral.integral_add
    (h.continuousOn_mul ha)
    (h.continuousOn_mul gamma_smooth.continuousOn)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  ring

variable (O : List (Fin n))

theorem income_mass (hn : 0 < n) (hm : MonotoneObjective f) :
    Mass (income M f O)
      (mean M f (lift (payoff f (f O.toFinset))) 0 1 - f ∅) := by
  let V := f O.toFinset
  let g := drift M f (payoff f V)
  have ha := commute M f (fun s => 1 - gamma s)
    (continuousOn_const.sub gamma_smooth.continuousOn) (direct M f V) g
      (direct_mass M f V hm)
  have hb := commute M f gamma gamma_smooth.continuousOn (indirect M f O V) g
    (indirect_mass M f O V hm rfl)
  rw [funext (split_income M f O)]
  refine ⟨ha.1.add hb.1,?_⟩
  rw [integral_add ha.1 hb.1,ha.2,hb.2,price_sum]
  have he := drift_identity M f 0 1 (payoff f V) hn ⟨cutoff_bounds.2,le_rfl⟩
  have hi (b : Fin n → ℝ) : payoff f V (Recorder.save (n := n) []) (visible b 0) = f ∅ := by
    change min (f (bought [])) V = f ∅
    simp [bought,V,min_eq_left (hm ∅ O.toFinset (empty_subset _))]
  simp only [hi,integral_const,probReal_univ,one_smul] at he
  exact (eq_sub_of_add_eq' he.symm)

theorem income_zero {z : ℝ} (hz : z ≤ 0) : income M f O z = 0 := by
  have he (s : ℝ) : earning M f (f O.toFinset) z O s = 0 := by
    funext A U S
    simp [earning,payment,layer,Set.indicator,hz.not_gt,owners_zero f O _ _ hz]
  simp only [income,paymentRate,he,mean_zero,zero_div,intervalIntegral.integral_zero]

end
end Secretary.Master.Height
