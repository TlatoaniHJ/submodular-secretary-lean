import Secretary.AllocationFactor
import Secretary.BeforeDeletion

/-! The saved part of the entire buyer-rank drift has exactly the
coefficient required to cancel the earlier buyer-rank subtraction. -/
open MeasureTheory Set SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section

theorem balance {p t : ℝ} (hp : 0 < p) (ht : p ≤ t) {J G : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s => G s / s) volume p t)
    (hj : ∀ s ∈ Icc p t, J s = ∫ v in p..s, G v / v) :
    (∫ s in p..t, weight t s * J s + (1 - spent t s) * G s) = t * J t := by
  let F (s : ℝ) := ∫ v in p..s, G v / v
  have hF : AbsolutelyContinuousOnInterval F p t :=
    hg.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hA := (smooth hp ht).absolutelyContinuousOnInterval
  have he := hA.integral_deriv_mul_eq_sub hF
  rw [factor_end (hp.trans_le ht),show F p = 0 by simp [F],mul_zero,sub_zero,
    show F t = J t from (hj t (right_mem_Icc.mpr ht)).symm] at he
  rw [← he,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,ae_restrict_mem measurableSet_Ioc]
    with s hd hs
  have hs' := Ioc_subset_Icc_self hs
  have hu : s ∈ uIcc p t := by rwa [uIcc_of_le ht]
  have hpos := hp.trans hs.1
  rw [factor_deriv hpos (hp.trans_le ht),
    show deriv F s = G s / s from (hd hu p (by simp)).deriv,show F s = J s from (hj s hs').symm]
  unfold factor
  field_simp

variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

theorem saved (hn : 0 < n) (hi : M.indep O.toFinset = true)
    (t : ℝ) (ht : t ∈ Icc cutoff 1) :
    (∫ s in cutoff..t, weight t s * Virtual.value M f O z (j M) t s +
      (1 - spent t s) * Virtual.rate M f O z (j M) t s) =
      t * Virtual.value M f O z (j M) t t := by
  have hu : uIcc cutoff t ⊆ uIcc cutoff 1 := by
    rw [uIcc_of_le ht.1,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_right ht.2
  exact balance cutoff_bounds.1 ht.1
    ((divided M f (drift M f (Virtual.get M f O z (j M))) t).mono_set hu)
    (fun s hs => j_identity M f O z hn hi t s ⟨hs.1,hs.2.trans ht.2⟩)

end
end Secretary.Master.Allocation
