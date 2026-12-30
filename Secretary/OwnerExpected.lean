import Secretary.OwnerPosterior
import Secretary.OwnerIntegral
import Secretary.Counting

/-! Integrate the owner posterior and absorb all owner-only rank
losses after the breakpoint. The remaining signed difference for
earlier horizons is retained for the tracking argument. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight
variable (O : List (Fin n)) (z : ℝ)

def exposed (t : ℝ) :=
  ∫ s in cutoff..t, mean M f (lostSample M f (f O.toFinset) z O) t s

def chargeRate (s : ℝ) :=
  mean M f (current (lostCount M f (f O.toFinset) z O)) s s

theorem exposed_integrable :
    IntervalIntegrable (fun t => exposed M f O z t / t^2) volume cutoff 1 :=
  square (triangle M f (lostSample M f (f O.toFinset) z O))

theorem charge_integrable :
    IntervalIntegrable (chargeRate M f O z) volume cutoff 1 :=
  interval M f (current (lostCount M f (f O.toFinset) z O)) measurable_id measurable_id

theorem cover (t : ℝ) (ht : t ∈ Set.Icc cutoff 1) :
    loss M f O z (owners f O z) t ≤ exposed M f O z t ∧
    exposed M f O z t ≤ t * ∫ s in cutoff..t, chargeRate M f O z s := by
  have he : IntervalIntegrable (fun s => mean M f (lostSample M f (f O.toFinset) z O) t s)
      volume cutoff t :=
    interval M f _ measurable_const measurable_id
  constructor
  · exact intervalIntegral.integral_mono_on ht.1
      (interval M f (damage M f (f O.toFinset) z (owners f O z))
        (measurable_const (a := t)) measurable_id) he
      (fun s _ => sampled_damage M f (f O.toFinset) z O t s)
  · rw [← intervalIntegral.integral_const_mul]
    have hc : IntervalIntegrable (chargeRate M f O z) volume cutoff t :=
      interval M f (current (lostCount M f (f O.toFinset) z O)) measurable_id measurable_id
    exact intervalIntegral.integral_mono_on ht.1 he (hc.const_mul t)
      (fun s _ => owner_posterior M f (f O.toFinset) z O t s
        ⟨cutoff_bounds.1.le.trans ht.1,ht.2⟩)

theorem owner_credit :
    (∫ t in cutoff..b, exposed M f O z t / t^2) +
      (∫ t in b..1, loss M f O z (owners f O z) t / t^2) ≤
    ∫ s in cutoff..1, L s * chargeRate M f O z s := by
  have ha : Set.uIcc cutoff b ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le pb.le,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right b1.le
  have hb : Set.uIcc b 1 ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le b1.le,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_left pb.le
  have hi := exposed_integrable M f O z
  apply le_trans _ (owner_integral (charge_integrable M f O z) hi
    (fun t ht => (cover M f O z t ht).2))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.mono_set ha) (hi.mono_set hb)]
  apply add_le_add le_rfl
  exact intervalIntegral.integral_mono_on b1.le
    ((loss_integrable M f O z (owners f O z)).mono_set hb) (hi.mono_set hb)
    (fun t ht => div_le_div_of_nonneg_right (cover M f O z t ⟨pb.le.trans ht.1,ht.2⟩).1
      (sq_nonneg t))

end
end Secretary.Master.Probe
