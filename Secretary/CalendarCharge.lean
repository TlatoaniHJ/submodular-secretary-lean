import Secretary.PaymentRate

/-! Owner charging (ms:lem:calendar) in intensity form. The integral
of paymentRate refers to the master clock. Its identification with
the payment mean of the stored-birth algorithm is a separate step. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight
variable (O : List (Fin n)) (z : ℝ)

def income := ∫ s in cutoff..1, paymentRate M f (f O.toFinset) z O s

def debit := ∫ s in cutoff..1, gamma s *
  (K M f (exterior f (f O.toFinset) z M O) (f O.toFinset) z s / s)

theorem rate_compare (hm : MonotoneObjective f) (hf : Submodular f) (hz : 0 < z)
    (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    let V := f O.toFinset
    K M f univ V z s / s + L s * chargeRate M f O z s +
      gamma s * changeRate M f V z O s ≤
      paymentRate M f V z O s + gamma s * (K M f (exterior f V z M O) V z s / s) := by
  let V := f O.toFinset
  have he := step_mean M f V z O hm hf hz s hs
  have hq : chargeRate M f O z s = mean M f (current (lostCount M f V z O)) 0 s := rfl
  have hp := cutoff_bounds.1.trans_le hs.1
  dsimp only [paymentRate,changeRate]
  rw [show L s * chargeRate M f O z s = gamma s * chargeRate M f O z s / s by
    rw [gamma,show Real.log (1/s) = L s from rfl]; field_simp]
  rw [hq,← mul_div_assoc,← mul_div_assoc,← add_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by unfold V at *; linarith only [he]) hp.le

theorem integrated_charge (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) :
    (buy M f univ (f O.toFinset) z).mean 1 +
    (∫ s in cutoff..1, L s * chargeRate M f O z s) ≤ income M f O z + debit M f O z := by
  let V := f O.toFinset
  let X := exterior f V z M O
  have hK (D : Items n) : IntervalIntegrable (fun s => K M f D V z s / s) volume cutoff 1 :=
    rate_integrable _ ((candidates M f D V z).observable_stat M f)
  have hC := (charge_integrable M f O z).continuousOn_mul log_smooth.continuousOn
  have hR := reserve_integrable M f V z O
  have hP := rate_integral M f V z O
  have hX := (hK X).continuousOn_mul gamma_smooth.continuousOn
  have he := intervalIntegral.integral_mono_on cutoff_bounds.2
    (((hK univ).add hC).add hR) (hP.add hX) (rate_compare M f O z hm hf hz)
  rw [intervalIntegral.integral_add ((hK univ).add hC) hR,
    intervalIntegral.integral_add (hK univ) hC,intervalIntegral.integral_add hP hX] at he
  rw [purchase_identity M f univ V z hn 1 ⟨cutoff_bounds.2,le_rfl⟩]
  exact (le_add_of_nonneg_right (reserve_integral M f V z O hn hm hf hd hz)).trans he

def difference (t : ℝ) := exposed M f O z t - loss M f O z (population M f O z) t

theorem calendar (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hi : M.indep O.toFinset = true) (ho : Optimal M f O) (hz : 0 < z) :
    cutoff * (owners f O z).card + cutoff * (∫ t in cutoff..b, surplus M f O z t / t^2) +
      (∫ t in cutoff..b, difference M f O z t / t^2) ≤ income M f O z + debit M f O z := by
  have ha : Set.uIcc cutoff b ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le pb.le,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right b1.le
  simp only [difference,sub_div]
  rw [intervalIntegral.integral_sub ((exposed_integrable M f O z).mono_set ha)
    ((loss_integrable M f O z (population M f O z)).mono_set ha)]
  linarith only [counting M f O z hn hm hf hi ho,owner_credit M f O z,
    integrated_charge M f O z hn hm hf hd hz]

end
end Secretary.Master.Probe
