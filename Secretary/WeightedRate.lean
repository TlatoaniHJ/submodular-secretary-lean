import Secretary.ExpectedRank
import Secretary.Weight

/-! Integrability of both terms in the truncated-horizon comparison.
Split the weight functions at b so their jumps cause no regularity
requirements on the nominee count. -/
open Set MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Payments Payments.Weight Arrival
noncomputable section

theorem split_weight {g q r : ℝ → ℝ} (hg : IntervalIntegrable g volume cutoff 1)
    (hq : ContinuousOn q (uIcc cutoff b)) (hr : ContinuousOn r (uIcc b 1)) :
    IntervalIntegrable (fun s => (if s ≤ b then q s else r s) * g s) volume cutoff 1 := by
  have hp := cutoff_bounds.2
  have h₁ := hg.mono_set (show uIcc cutoff b ⊆ uIcc cutoff 1 by
    rw [uIcc_of_le pb.le,uIcc_of_le hp]; exact Icc_subset_Icc le_rfl b1.le)
  have h₂ := hg.mono_set (show uIcc b 1 ⊆ uIcc cutoff 1 by
    rw [uIcc_of_le b1.le,uIcc_of_le hp]; exact Icc_subset_Icc pb.le le_rfl)
  apply IntervalIntegrable.trans (b := b)
  · apply (h₁.continuousOn_mul hq).congr_uIoo
    rw [uIoo_of_le pb.le]
    intro s hs
    simp [hs.2.le]
  · apply (h₂.continuousOn_mul hr).congr_uIoo
    rw [uIoo_of_le b1.le]
    intro s hs
    simp [hs.1.not_ge]

theorem cont_m : ContinuousOn m (uIcc cutoff b) := by
  have h (s : ℝ) (hs : s ∈ uIcc cutoff b) : 0 < s :=
    cutoff_bounds.1.trans_le (by rw [uIcc_of_le pb.le] at hs; exact hs.1)
  exact (continuousOn_const.div continuousOn_id (fun s hs => (h s hs).ne')).log
    fun s hs => (div_pos b_pos (h s hs)).ne'

theorem cont_gamma {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ContinuousOn gamma (uIcc u v) :=
  continuousOn_id.mul (show ContinuousOn L (uIcc u v) from fun _ hx =>
    (derivL ((lt_min hu hv).trans_le hx.1)).continuousAt.continuousWithinAt)

theorem int_phi {g : ℝ → ℝ} (hg : IntervalIntegrable g volume cutoff 1) :
    IntervalIntegrable (fun s => φ s * g s) volume cutoff 1 := by
  unfold φ
  apply split_weight hg
  · exact ((continuousOn_const.sub ((cont_m.pow 2).div_const _)).sub
      (cont_gamma cutoff_bounds.1 b_pos)).add
        ((continuousOn_const.sub (continuousOn_id.mul (continuousOn_const.add cont_m))).inf
          continuousOn_const)
  · exact (cont_gamma b_pos zero_lt_one).neg

theorem int_kappa {g : ℝ → ℝ} (hg : IntervalIntegrable g volume cutoff 1) :
    IntervalIntegrable (fun s => κ s * g s) volume cutoff 1 := by
  unfold κ
  apply split_weight hg
  · exact (continuousOn_const.sub cont_m).add (continuousOn_id.mul (continuousOn_const.inf
      ((cont_m.add ((cont_m.pow 2).div_const _)).sub continuousOn_const)))
  · exact continuousOn_const

variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

theorem ac : AbsolutelyContinuousOnInterval (N M f X V z) cutoff 1 :=
  primitive_ac _ ((candidates M f X V z).observable_stat M f)

theorem regular_sum (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    AbsolutelyContinuousOnInterval (fun s => (N M f X V z s + R M f X V z s) / s) cutoff 1 := by
  simp only [total_eq]
  exact regular M f X V z hn hm hf

theorem weighted (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f) :
    IntervalIntegrable (fun s => φ s * deriv (N M f X V z) s +
      κ s * ((R M f X V z s - K M f X V z s) / s)) volume cutoff 1 := by
  have hN := ac M f X V z
  apply (int_phi hN.intervalIntegrable_deriv).add
  apply int_kappa
  have hR : ContinuousOn (fun s => R M f X V z s / s) (uIcc cutoff 1) := by
    have hdiv := hN.continuousOn.div (continuousOn_id (s := uIcc cutoff (1:ℝ))) (by
      rw [uIcc_of_le cutoff_bounds.2]; exact fun s hs => (cutoff_bounds.1.trans_le hs.1).ne')
    have hsub := (regular_sum M f X V z hn hm hf).continuousOn.sub hdiv
    apply hsub.congr
    intro s _
    simp [Pi.sub_apply,Pi.div_apply,add_div]
  simp only [sub_div]
  exact hR.intervalIntegrable.sub (rate_integrable _ ((candidates M f X V z).observable_stat M f))

end
end Secretary.Master
