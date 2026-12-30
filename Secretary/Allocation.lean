import Secretary.RankFunctional
import Secretary.BuyerPrice

/-! Allocation of purchase gains, ms:lem:allocation. The rate K/s
is the density of dN on the interval, and net is the weighted rank
functional less the cost of the missed nominations, divided by s. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight Set

def intensity (s : ℝ) := K M f (outside M f O z) (f O.toFinset) z s / s

theorem intensity_integrable : IntervalIntegrable (intensity M f O z) volume cutoff b := by
  have hu : uIcc cutoff b ⊆ uIcc cutoff 1 := by
    rw [uIcc_of_le pb.le,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_right b1.le
  exact (rate_integrable _ ((candidates M f (outside M f O z) (f O.toFinset) z).observable_stat
    M f)).mono_set hu

theorem history_ac : AbsolutelyContinuousOnInterval (historyCost M f O z) cutoff b :=
  (intensity_integrable M f O z).absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem history_zero : historyCost M f O z cutoff = 0 := by
  change (∫ s in cutoff..cutoff, intensity M f O z s) = 0
  exact intervalIntegral.integral_same

theorem history_eq :
    (∫ s in cutoff..b, price s * historyCost M f O z s) =
      ∫ s in cutoff..b, delta s * intensity M f O z s := by
  rw [earlier (history_ac M f O z) (history_zero M f O z),
    intervalIntegral.integral_of_le pb.le,intervalIntegral.integral_of_le pb.le]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (intensity_integrable M f O z).ae_hasDerivAt_integral,
    ae_restrict_mem measurableSet_Ioc] with s h hs
  have hu : s ∈ uIcc cutoff b := by rw [uIcc_of_le pb.le]; exact Ioc_subset_Icc_self hs
  exact congrArg (delta s * ·) (h hu cutoff (by simp)).deriv

theorem price_integrable :
    IntervalIntegrable (fun s => price s * historyCost M f O z s) volume cutoff b := by
  have hp : ContinuousOn price (uIcc cutoff b) := by
    refine ((m_smooth.continuousOn.sub continuousOn_const).div continuousOn_id ?_).add
      continuousOn_const
    rw [uIcc_of_le pb.le]
    exact fun _ h => (cutoff_bounds.1.trans_le h.1).ne'
  exact (hp.mul (history_ac M f O z).continuousOn).intervalIntegrable

theorem net_integrable (hn : 0 < n) :
    IntervalIntegrable (net M f O z) volume cutoff b := by
  have hg : IntervalIntegrable (gap M f O z) volume cutoff b :=
    interval M f (leftover M f O z) measurable_id measurable_id
  have hi : ContinuousOn (fun s : ℝ => s⁻¹) (uIcc cutoff b) := by
    rw [uIcc_of_le pb.le]
    exact continuousOn_id.inv₀ fun _ h => (cutoff_bounds.1.trans_le h.1).ne'
  have he := (hg.continuousOn_mul (continuousOn_const (c := (1:ℝ)) |>.sub
    m_smooth.continuousOn)).mul_continuousOn hi
  apply (((allocated_integrable M f O z hn).add (price_integrable M f O z)).sub he).congr_uIoo
  rw [uIoo_of_le pb.le]
  intro s hs
  simp only [Pi.sub_apply,reduce M f O z s (Ioo_subset_Icc_self hs),div_eq_mul_inv]
  ring

theorem allocation (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hd : O.Nodup) (hi : M.indep O.toFinset = true) (ho : Optimal M f O) (hz : 0 < z) :
    cutoff * (Probe.owners f O z).card + (∫ s in cutoff..b, net M f O z s) ≤
      income M f O z + debit M f O z + ∫ s in cutoff..b, delta s * intensity M f O z s := by
  rw [← history_eq,← sub_le_iff_le_add,add_sub_assoc,
    ← intervalIntegral.integral_sub (net_integrable M f O z hn) (price_integrable M f O z)]
  refine le_trans (add_le_add le_rfl ?_) (allocated_bound M f O z hn hm hf hd hi ho hz)
  apply intervalIntegral.integral_mono_on pb.le
    ((net_integrable M f O z hn).sub (price_integrable M f O z)) (allocated_integrable M f O z hn)
  intro s hs
  rw [reduce M f O z s hs]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
    (sub_nonneg.mpr (m_le_one s hs.1 hs.2)) (gap_nonneg M f O z hm hf s))
    (cutoff_bounds.1.le.trans hs.1))

end
end Secretary.Master.Allocation
