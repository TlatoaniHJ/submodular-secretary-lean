import Secretary.ClockMean
import Secretary.Quotient

/-! On the interval starting at 1/e the logarithmic bound is Lipschitz.
For high purchases plus residual rank, the other direction follows
directly from the monotonicity of the ratio. -/
open Set MeasureTheory SubmodularSecretary
open scoped NNReal
namespace Secretary.Master
open Arrival Residual Payments
noncomputable section
variable {n : ℕ} {s t : ℝ}

theorem log_bound (hs : cutoff ≤ s) (hst : s ≤ t) :
    Real.log t - Real.log s ≤ (t - s) / cutoff := by
  have hp := cutoff_bounds.1
  have hs' := hp.trans_le hs
  have ht := hs'.trans_le hst
  rw [← Real.log_div ht.ne' hs'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ht hs')).trans
  rw [show t / s - 1 = (t - s) / s by rw [sub_div,div_self hs'.ne']]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hst) hp hs

def slope (n : ℕ) := 2 * (n:ℝ) * n / cutoff

theorem Statistic.decline (F : Statistic n)
    (hs : s ∈ Icc cutoff 1) (ht : t ∈ Icc cutoff 1) (hst : s ≤ t)
    (h : ∀ l, F.read s l ≤ F.read t l) :
    F.mean s - F.mean t ≤ slope n * (t - s) := by
  apply (F.drop hs ht hst h).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (log_bound hs.1 hst) (Nat.cast_nonneg n)) (by positivity :
      (0:ℝ) ≤ 2*n)).trans_eq
  unfold slope
  ring

theorem regular_of_two_sided (n : ℕ) (g : ℝ → ℝ)
    (h : ∀ s ∈ Icc cutoff 1, ∀ t ∈ Icc cutoff 1, s ≤ t →
      g s - g t ≤ slope n * (t - s) ∧ g t - g s ≤ slope n * (t - s)) :
    AbsolutelyContinuousOnInterval g cutoff 1 := by
  have hp := cutoff_bounds.1
  let C : ℝ≥0 := ⟨slope n,by unfold slope; positivity⟩
  have he (s : ℝ) (hs : s ∈ Icc cutoff 1) (t : ℝ) (ht : t ∈ Icc cutoff 1) (hst : s ≤ t) :
      dist (g s) (g t) ≤ C * dist s t := by
    rw [Real.dist_eq,dist_comm s t,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
    obtain ⟨h1,h2⟩ := h s hs t ht hst
    exact abs_sub_le_iff.mpr ⟨h1,h2⟩
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := C)
  rw [uIcc_of_le cutoff_bounds.2,lipschitzOnWith_iff_dist_le_mul]
  intro s hs t ht
  rcases le_total s t with hst|hts
  · exact he s hs t ht hst
  · rw [dist_comm,dist_comm s]
    exact he t ht s hs hts

theorem Statistic.rise (F : Statistic n) (hn : 0 < n)
    (ha : AntitoneOn (fun s => F.mean s / s) (Icc cutoff 1))
    (hs : s ∈ Icc cutoff 1) (ht : t ∈ Icc cutoff 1) (hst : s ≤ t) :
    F.mean t - F.mean s ≤ slope n * (t - s) := by
  have hp := cutoff_bounds.1
  have hs' := hp.trans_le hs.1
  have ht' := hp.trans_le ht.1
  have hh : F.mean t * s ≤ F.mean s * t := (div_le_div_iff₀ ht' hs').mp (ha hs ht hst)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := (F.mean_bounds' s).2.trans (le_mul_of_one_le_right (by positivity) hn')
  have hr : F.mean s / s ≤ slope n := div_le_div₀ (by positivity) hu hp hs.1
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hst))
  rw [div_mul_eq_mul_div,le_div_iff₀ hs']
  nlinarith only [hh]

theorem regular (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)
    (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    AbsolutelyContinuousOnInterval (fun t => (combined M f X V z).mean t / t) cutoff 1 := by
  let F := combined M f X V z
  have hg : AbsolutelyContinuousOnInterval F.mean cutoff 1 := by
    apply regular_of_two_sided n
    intro s hs t ht hst
    exact ⟨F.decline hs ht hst (fun l => potential_mono M f X V z s l hst),
      F.rise hn (residual M f X V z hn hm hf) hs ht hst⟩
  have hi : ContDiffOn ℝ 1 (fun t : ℝ => t⁻¹) (uIcc cutoff 1) := by
    rw [uIcc_of_le cutoff_bounds.2]
    exact contDiffOn_id.inv (fun _ ht => (cutoff_bounds.1.trans_le ht.1).ne')
  simp only [div_eq_mul_inv]
  exact hg.mul hi.absolutelyContinuousOnInterval

end
end Secretary.Master
