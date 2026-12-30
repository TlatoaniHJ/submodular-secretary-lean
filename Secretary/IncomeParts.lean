import Secretary.WeightedProbe

/-! Integrating both parts of the per-threshold payment gives the
same capped marginal gain. Their time weights add to one. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Height
open Payments Arrival Calendar Residual Probe Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (O : List (Fin n)) (V z : ℝ)

def direct : Probe n := fun A U _ => ∑ i ∈ roster M f A U, layer (gain f V A i) z
def indirect : Probe n := fun A U _ => ∑ i ∈ roster M f A U,
  (Payments.owners f V O A z - Payments.owners f V O (insert i A) z)

def payoff : Value n := fun A _ => cap f V A

theorem sum_mass (S : Items n) (g : Fin n → ℝ → ℝ) (a : Fin n → ℝ)
    (h : ∀ i, Mass (g i) (a i)) : Mass (fun z => ∑ i ∈ S, g i z) (∑ i ∈ S, a i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact sum_congr rfl (fun i _ => (h i).2)

theorem direct_mass (hm : MonotoneObjective f) (A U S : Items n) :
    Mass (fun z => direct M f V z A U S) (drift M f (payoff f V) A U S) :=
  sum_mass (roster M f A U) (fun i => layer (gain f V A i)) (gain f V A)
    (fun i => layer_mass _ (gain_nonneg f V hm A i))

theorem indirect_mass (hm : MonotoneObjective f) (hV : V = f O.toFinset) (A U S : Items n) :
    Mass (fun z => indirect M f O V z A U S) (drift M f (payoff f V) A U S) := by
  refine sum_mass (roster M f A U) (fun i z => Payments.owners f V O A z -
    Payments.owners f V O (insert i A) z) (gain f V A) ?_
  intro i
  have full (B : Items n) : cap f V (B ∪ O.toFinset) = V :=
    min_eq_right (hV.le.trans (hm _ _ subset_union_right))
  obtain ⟨ha, ea⟩ := owner_mass f V hm O A
  obtain ⟨hb, eb⟩ := owner_mass f V hm O (insert i A)
  refine ⟨ha.sub hb,?_⟩
  rw [integral_sub ha hb,ea,eb,full,full]
  unfold gain
  ring

theorem split_income :
    income M f O z =
      price M f (fun s => 1 - gamma s) (direct M f (f O.toFinset) z) +
      price M f gamma (indirect M f O (f O.toFinset) z) := by
  let V := f O.toFinset
  have he (s : ℝ) : earning M f V z O s =
      (1 - gamma s) • direct M f V z + gamma s • indirect M f O V z := by
    funext A U S
    simp only [earning,payment,direct,indirect,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_sum,sum_add_distrib]
  change (∫ s in cutoff..1, mean M f (earning M f V z O s) 0 s / s) = _
  simp_rw [he,mean_add,mean_smul,add_div,mul_div_assoc]
  exact intervalIntegral.integral_add
    ((divided M f (direct M f V z) 0).continuousOn_mul (continuousOn_const.sub gamma_smooth.continuousOn))
    ((divided M f (indirect M f O V z) 0).continuousOn_mul gamma_smooth.continuousOn)

end
end Secretary.Master.Height
