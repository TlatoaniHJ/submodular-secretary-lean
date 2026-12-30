import Secretary.OwnerExpected
import Secretary.ReserveIntegral

/-! The price of the owner reserve is paid from the same nomination
intensities as all other terms of the per-height payment. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight
variable (V z : ℝ) (O : List (Fin n))

def highCount (X : Items n) : Probe n := fun A U _ =>
  ((roster M f A U ∩ high A U X f V z).card : ℝ)

def earning (s : ℝ) : Probe n := fun A U _ =>
  ∑ i ∈ roster M f A U, payment f V O A i s z

def paymentRate (s : ℝ) := mean M f (earning M f V z O s) 0 s / s

theorem high_sum (hz : 0 < z) (A U S X : Items n) (ha : A ⊆ U) (hi : M.indep A = true) :
    highCount M f V z X A U S =
      ∑ i ∈ roster M f A U, if i ∈ X then layer (gain f V A i) z else 0 := by
  have he : roster M f A U ∩ high A U X f V z =
      (roster M f A U).filter fun i => i ∈ X ∧ z ≤ gain f V A i := by
    ext i
    by_cases hr : i ∈ roster M f A U
    · have hu := (chosen M f A U ha hi
        (show ring (roster M f A U) i = some i by simp [ring,hr])).1
      simp [high,hr,hu]
    · simp [hr]
  unfold highCount
  rw [he,← sum_boole]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ X <;> simp [layer,Set.indicator,hz,h]

theorem rate_integral :
    IntervalIntegrable (paymentRate M f V z O) volume cutoff 1 := by
  let g : Probe n := fun A U _ => ∑ i ∈ roster M f A U, layer (gain f V A i) z
  let h : Probe n := fun A U _ => ∑ i ∈ roster M f A U,
    (Payments.owners f V O A z - Payments.owners f V O (insert i A) z)
  have he (s : ℝ) : earning M f V z O s = (1 - gamma s) • g + gamma s • h := by
    funext A U S
    simp only [earning,payment,g,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_add_distrib]
  unfold paymentRate
  simp_rw [he,mean_add,mean_smul,add_div,mul_div_assoc]
  exact ((divided M f g 0).continuousOn_mul
    (continuousOn_const.sub gamma_smooth.continuousOn)).add
      ((divided M f h 0).continuousOn_mul gamma_smooth.continuousOn)

theorem step_mean (hm : MonotoneObjective f) (hf : Submodular f) (hz : 0 < z)
    (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    K M f univ V z s + -gamma s * K M f (exterior f V z M O) V z s +
      gamma s * mean M f (current (lostCount M f V z O)) 0 s +
      gamma s * mean M f (drift M f (stock f V z O)) 0 s ≤
      mean M f (earning M f V z O s) 0 s := by
  have hK (X : Items n) : K M f X V z s = mean M f (highCount M f V z X) 0 s := rfl
  rw [hK,hK,← mean_smul,← mean_smul,← mean_smul,← mean_add,← mean_add,← mean_add]
  apply mean_le
  intro A U S ha hi
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,high_sum M f V z hz A U S _ ha hi,
    mem_univ,ite_true,current,lostCount,drift,accepted_items,next_items,stock,earning,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i h
  have hI := (chosen M f A U ha hi (show ring (roster M f A U) i = some i by
    simp [ring,h])).2
  have he := step_charge M f V z O A i s hm hf hz hs hI
  unfold target at he
  by_cases hx : i ∈ exterior f V z M O <;> simp only [hx,ite_true,ite_false] at he ⊢ <;>
    linarith only [he]

end
end Secretary.Master.Probe
