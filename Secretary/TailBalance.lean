import Secretary.TailPrice

/-! Averaging over all earlier buyers by integration by parts. -/
open Set MeasureTheory
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

theorem tail_eq : tailPrice = fun s => -(∫ t in b..s, alpha t / t) := by
  ext s
  exact intervalIntegral.integral_symm _ _

theorem tail_ac : AbsolutelyContinuousOnInterval tailPrice cutoff b := by
  rw [tail_eq]
  have hi : IntervalIntegrable (fun t => alpha t / t) volume cutoff b :=
    (alpha_cont cutoff_bounds.1 pb.le).intervalIntegrable
  exact (hi.absolutelyContinuousOnInterval_intervalIntegral (c := b) (by simp)).neg

theorem tail_balance {I : ℝ → ℝ} (hi : IntervalIntegrable I volume cutoff b)
    (N : ℝ → ℝ) (he : ∀ s, N s = ∫ t in cutoff..s, I t) :
    (∫ s in cutoff..b, tailPrice s * I s - alpha s * N s / s) = 0 := by
  have hN : AbsolutelyContinuousOnInterval N cutoff b := by
    rw [funext he]
    exact hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have h := tail_ac.integral_deriv_mul_eq_sub hN
  rw [show tailPrice b = 0 by simp [tailPrice],he cutoff,intervalIntegral.integral_same,
    zero_mul,mul_zero,sub_zero] at h
  rw [← h,intervalIntegral.integral_of_le pb.le,intervalIntegral.integral_of_le pb.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_of_ae (alpha_cont cutoff_bounds.1 pb.le).intervalIntegrable.ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with s hn ht hs
  have hu : s ∈ uIcc cutoff b := by rw [uIcc_of_le pb.le]; exact Ioc_subset_Icc_self hs
  have hd : deriv N s = I s := by
    rw [funext he]
    exact (hn hu cutoff (by simp)).deriv
  have ht' : deriv tailPrice s = -(alpha s / s) := by
    rw [tail_eq]
    exact (ht hu b (by simp)).neg.deriv
  rw [hd,ht']
  ring

end
end Secretary.Master.Allocation
