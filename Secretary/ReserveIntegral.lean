import Secretary.ProbeIdentity
import Secretary.ProbeLinear
import Secretary.OwnerIntegral

/-! At each purchase the payment can borrow from changes in the reserve.
Its expected signed change integrated against the decreasing price is
nonnegative, because the expected reserve starts at zero and stays
nonnegative. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
open Payments.Weight
variable (V z : ℝ) (O : List (Fin n))

def stock : Value n := fun A _ => reserve f V z O A
def changeRate (s : ℝ) := mean M f (drift M f (stock f V z O)) 0 s / s

theorem gamma_smooth : ContDiffOn ℝ 1 gamma (Set.uIcc cutoff 1) :=
  contDiffOn_id.mul log_smooth

theorem reserve_integrable :
    IntervalIntegrable (fun s => gamma s * changeRate M f V z O s) volume cutoff 1 :=
  (divided M f (drift M f (stock f V z O)) 0).continuousOn_mul gamma_smooth.continuousOn

theorem reserve_integral (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hz : 0 < z) :
    0 ≤ ∫ s in cutoff..1, gamma s * changeRate M f V z O s := by
  let J := fun s => ∫ v in cutoff..s, changeRate M f V z O v
  have hi : IntervalIntegrable (changeRate M f V z O) volume cutoff 1 :=
    divided M f (drift M f (stock f V z O)) 0
  have hac : AbsolutelyContinuousOnInterval J cutoff 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hJ (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) : 0 ≤ J s := by
    have he : mean M f (lift (stock f V z O)) 0 s = J s := by
      rw [drift_identity M f 0 s (stock f V z O) hn hs]
      have he : ∀ S, stock f V z O (Recorder.save (n := n) []) S = 0 := fun _ => reserve_empty f V z O hm hf hd hz
      simp only [he,integral_zero,zero_add]
      rfl
    rw [← he,← mean_zero M f 0 s]
    exact mean_le M f _ _ 0 s (fun A _ _ _ _ => reserve_nonneg f V z O A hm hf hd hz)
  have h := residual_integral cutoff_bounds.2 gamma_smooth.absolutelyContinuousOnInterval
    hac gamma_anti (by simp [J]) hJ
  rw [show gamma 1 = 0 by simp [gamma],zero_mul] at h
  apply h.trans_eq
  rw [intervalIntegral.integral_of_le cutoff_bounds.2,intervalIntegral.integral_of_le cutoff_bounds.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with t h ht
  have hu : t ∈ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le cutoff_bounds.2]; exact Set.Ioc_subset_Icc_self ht
  rw [show deriv J t = changeRate M f V z O t from (h hu cutoff (by simp)).deriv]

end
end Secretary.Master.Probe
