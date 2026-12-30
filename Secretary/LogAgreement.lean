import Secretary.LogComparison

/-! Iterate the weak equation on the class of tests supported on common histories. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open Forward Filter
variable (d : Fin n → ℝ) (e : Fin n)

def speed (n : ℕ) := 2 * (n:ℝ) / cutoff

theorem iterate_difference (hn : 0 < n) (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc cutoff 1)
    (ha : Adjacent b d e s) {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) (hc : Common M f d e φ) :
    ‖difference M f b d φ s‖ ≤ majorant (speed n) cutoff B j s := by
  induction j generalizing s B φ with
  | zero =>
    have hd := discount_bounds M b d e hs ha
    have hmul : ‖discount cutoff (rate M b d) s * mean M f b φ s‖ ≤ B := by
      rw [norm_mul,Real.norm_of_nonneg hd.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hd.2).trans (mean_bound M f b h s)
    apply (norm_sub_le _ _).trans
    simpa [majorant,two_mul] using add_le_add (mean_bound M f d h s) hmul
  | succ j ih =>
    rw [difference_eq M f b d e hn hs ha h hc,← step_integral]
    refine intervalIntegral.norm_integral_le_of_norm_le hs.1 (Eventually.of_forall ?_) ?_
    · intro v hv
      have hp := cutoff_bounds.1
      have hv' : v ∈ Set.Icc cutoff 1 := ⟨hv.1.le,hv.2.trans hs.2⟩
      have hh := ih hv' (ha.before hv.2) (drift_test M f d h v) (common_drift M f d e hc v)
      rw [norm_div,Real.norm_of_nonneg (hp.le.trans hv.1.le)]
      refine (div_le_div₀ (le_trans (norm_nonneg _) hh) hh hp hv.1.le).trans_eq ?_
      unfold majorant speed
      ring
    · exact (show Continuous (majorant (speed n) cutoff (speed n*B) j) by
        unfold majorant; fun_prop).intervalIntegrable _ _

theorem agreement (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Icc cutoff 1)
    (ha : Adjacent b d e s) {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) (hc : Common M f d e φ) :
    mean M f d φ s = discount cutoff (rate M b d) s * mean M f b φ s := by
  have hlim : Tendsto (fun j => majorant (speed n) cutoff B j s) atTop (nhds 0) := by
    have h' := (FloorSemiring.tendsto_pow_div_factorial_atTop
      (speed n * (s-cutoff))).const_mul (2*B)
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun j => ?_)
    rw [mul_pow]
    unfold majorant
    ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall fun j =>
    iterate_difference M f b d e hn j hs ha h hc)))

end
end Secretary.Master.History
