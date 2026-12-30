import Secretary.OwnerIntegral

/-! The purchase allocation at a fixed horizon. Multiplying the saved
fraction by the current time gives an integrating factor. Its derivative
is the logarithmic weight in the new rank comparison. -/
open MeasureTheory Set
namespace Secretary.Master.Allocation
open Payments Payments.Weight Arrival
noncomputable section

def weight (t s : ℝ) := 1 + Real.log (t/s)
def spent (t s : ℝ) := t/s - weight t s
def factor (t s : ℝ) := s * (1 - spent t s)

theorem spent_nonneg {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : 0 ≤ spent t s := by
  unfold spent weight
  linarith only [Real.log_le_sub_one_of_pos (div_pos (hs.trans_le hst) hs)]

theorem factor_end {t : ℝ} (ht : 0 < t) : factor t t = t := by
  simp [factor,spent,weight,div_self ht.ne']

theorem smooth {p t : ℝ} (hp : 0 < p) (ht : p ≤ t) :
    ContDiffOn ℝ 1 (factor t) (uIcc p t) := by
  rw [uIcc_of_le ht]
  have hs (s : ℝ) (h : s ∈ Icc p t) := hp.trans_le h.1
  have hc : ContDiffOn ℝ 1 (fun s => t/s) (Icc p t) :=
    contDiffOn_const.div contDiffOn_id (fun s h => (hs s h).ne')
  have hl := hc.log (fun s h => (div_pos (hp.trans_le ht) (hs s h)).ne')
  exact contDiffOn_id.mul (contDiffOn_const.sub (hc.sub (contDiffOn_const.add hl)))

theorem factor_deriv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (factor t) s = weight t s := by
  have hd := (hasDerivAt_const s t).div (hasDerivAt_id' s) hs.ne'
  have hl := hd.log (div_pos ht hs).ne'
  have h := (hasDerivAt_id' s).mul ((hd.sub (hl.const_add 1)).const_sub 1)
  unfold factor spent weight
  refine h.deriv.trans ?_
  simp only [Pi.div_apply, Pi.sub_apply]
  field_simp
  ring

end
end Secretary.Master.Allocation
