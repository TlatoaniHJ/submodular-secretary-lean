import Secretary.AllocationCost

/-! The comparison after allocating gains, before changing integration
order. The excess of the visible rank over the greedy basis is kept here
so that its total contribution can be discarded after integration. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Set

theorem integrable (hn : 0 < n) (t : ℝ) (ht : t ∈ Icc cutoff 1) :
    IntervalIntegrable (credit M f O z t) volume cutoff t ∧
    IntervalIntegrable (charge M f O z t) volume cutoff t := by
  have hpos (s : ℝ) (hs : s ∈ uIcc cutoff t) : 0 < s := by
    rw [uIcc_of_le ht.1] at hs
    exact cutoff_bounds.1.trans_le hs.1
  have hdiv : ContinuousOn (fun s => t/s) (uIcc cutoff t) :=
    continuousOn_const.div continuousOn_id (fun s hs => (hpos s hs).ne')
  have hw : ContinuousOn (weight t) (uIcc cutoff t) :=
    continuousOn_const.add (hdiv.log fun s hs =>
      (div_pos (cutoff_bounds.1.trans_le ht.1) (hpos s hs)).ne')
  have hc : ContinuousOn (spent t) (uIcc cutoff t) := hdiv.sub hw
  have ht' : Measurable (fun _ : ℝ => t) := measurable_const
  have hj : IntervalIntegrable (Virtual.value M f O z (j M) t) volume cutoff t :=
    interval M f (lift (Virtual.get M f O z (j M))) ht' measurable_id
  have hr : IntervalIntegrable (Virtual.rate M f O z (j M) t) volume cutoff t :=
    interval M f (drift M f (Virtual.get M f O z (j M))) ht' measurable_id
  have hd : IntervalIntegrable (deficit M f O z) volume cutoff t := by
    apply ((interval M f (width M f O z) ht' measurable_id).sub
      (interval M f (bids M f O z) ht' measurable_id)).congr_uIoo
    rw [uIoo_of_le ht.1]
    intro s hs
    exact congrArg₂ (· - ·) (width_mean M f O z hn t s ⟨hs.1.le,hs.2.le.trans ht.2⟩)
      (bids_mean M f O z t s)
  have hn' : IntervalIntegrable (historyCost M f O z) volume cutoff t := by
    apply (interval M f (Late.buyers M f O z) ht' measurable_id).congr_uIoo
    rw [uIoo_of_le ht.1]
    intro s hs
    exact buyer_mean M f (f O.toFinset) z O hn s ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hJ : IntervalIntegrable (joint M f O z t) volume cutoff t :=
    (interval M f (basisPart M f O z) ht' measurable_id).add hj
  have hg : IntervalIntegrable (gap M f O z) volume cutoff t :=
    interval M f (leftover M f O z) measurable_id measurable_id
  exact ⟨(hj.continuousOn_mul hw).add (hr.continuousOn_mul (continuousOn_const.sub hc)),
    (((hJ.continuousOn_mul hw).add (hg.continuousOn_mul hdiv)).add
      (hn'.continuousOn_mul (hdiv.sub continuousOn_const))).add (hd.continuousOn_mul hc)⟩

theorem fixed_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (t : ℝ) (ht : t ∈ Icc cutoff 1) :
    t * (joint M f O z t t + gap M f O z t) - (∫ s in cutoff..t, charge M f O z t s) ≤
      t * Virtual.value M f O z (q M) t t - Virtual.past M f O z t + growth M f O z t := by
  obtain ⟨hc,ha⟩ := integrable M f O z hn t ht
  have ht' : Measurable (fun _ : ℝ => t) := measurable_const
  have hq : IntervalIntegrable (Virtual.value M f O z (q M) t) volume cutoff t :=
    interval M f (lift (Virtual.get M f O z (q M))) ht' measurable_id
  have hr : IntervalIntegrable (Virtual.rate M f O z (j M) t) volume cutoff t :=
    interval M f (drift M f (Virtual.get M f O z (j M))) ht' measurable_id
  have h := intervalIntegral.integral_mono_on ht.1 ((hq.sub hr).add hc) ha
    (fun s hs => charge_bound M f O z hn hm hf t s ⟨hs.1,hs.2.trans ht.2⟩ hs.2 ht.2)
  have he : (∫ s in cutoff..t, credit M f O z t s) = t * Virtual.value M f O z (j M) t t :=
    saved M f O z hn hi t ht
  have hqr : IntervalIntegrable (fun s => Virtual.value M f O z (q M) t s -
      Virtual.rate M f O z (j M) t s) volume cutoff t := hq.sub hr
  rw [intervalIntegral.integral_add hqr hc,intervalIntegral.integral_sub hq hr,he] at h
  rw [diagonal]
  unfold Virtual.past growth
  linarith only [h]

end
end Secretary.Master.Allocation
