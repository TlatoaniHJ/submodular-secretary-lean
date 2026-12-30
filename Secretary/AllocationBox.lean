import Secretary.TriangleSwap
import Secretary.AllocationFixed

/-! All terms in the allocation charge are integrable on the full
time square, even before restricting to the time triangle. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
open Payments.Weight Set

abbrev box := Ioc cutoff b ×ˢ Ioc cutoff b
abbrev closedBox := Icc cutoff b ×ˢ Icc cutoff b

theorem box_meas : MeasurableSet box := measurableSet_Ioc.prod measurableSet_Ioc

theorem mean_box {α : Type} [Recorder n α] (g : Measurement n α) :
    IntegrableOn (fun x : ℝ × ℝ => mean M f g x.1 x.2) box (volume.prod volume) := by
  have : IsFiniteMeasure (boxLaw cutoff b) := ⟨by simp [boxLaw,Real.volume_Ioc]⟩
  obtain ⟨B,hB⟩ := bounded_probe g
  unfold IntegrableOn box
  rw [← Measure.prod_restrict]
  change Integrable _ ((boxLaw cutoff b).prod (boxLaw cutoff b))
  exact bounded (measurable_mean M f g) (B := B) fun x => mean_bound M f g x.1 x.2 hB

theorem with_weight {F H : ℝ × ℝ → ℝ}
    (h : IntegrableOn F box (volume.prod volume)) (hc : ContinuousOn H closedBox) :
    IntegrableOn (fun x => H x * F x) box (volume.prod volume) := by
  apply h.continuousOn_mul_of_subset hc (isCompact_Icc.prod isCompact_Icc) box_meas
  exact fun _ h => ⟨Ioc_subset_Icc_self h.1,Ioc_subset_Icc_self h.2⟩

theorem charge_box (hn : 0 < n) :
    Integrable (fun x : ℝ × ℝ => charge M f O z x.1 x.2 / x.1^2)
      ((boxLaw cutoff b).prod (boxLaw cutoff b)) := by
  have hj : IntegrableOn (fun x : ℝ × ℝ => joint M f O z x.1 x.2) box (volume.prod volume) :=
    (mean_box M f (basisPart M f O z)).add
      (mean_box M f (lift (Virtual.get M f O z (j M))))
  have hg : IntegrableOn (fun x : ℝ × ℝ => gap M f O z x.2) box (volume.prod volume) :=
    mean_box M f (leftover M f O z)
  have hs (x : ℝ × ℝ) (hx : x ∈ box) : x.2 ∈ Icc cutoff 1 :=
    ⟨hx.2.1.le,hx.2.2.trans b1.le⟩
  have hd : IntegrableOn (fun x : ℝ × ℝ => deficit M f O z x.2) box (volume.prod volume) := by
    refine ((mean_box M f (width M f O z)).sub (mean_box M f (bids M f O z))).congr_fun ?_ box_meas
    intro x hx
    exact congrArg₂ (· - ·) (width_mean M f O z hn x.1 x.2 (hs x hx))
      (bids_mean M f O z x.1 x.2)
  have hn' : IntegrableOn (fun x : ℝ × ℝ => historyCost M f O z x.2) box (volume.prod volume) := by
    refine (mean_box M f (Late.buyers M f O z)).congr_fun ?_ box_meas
    intro x hx
    exact buyer_mean M f (f O.toFinset) z O hn x.2 (hs x hx)
  have hp (x : ℝ × ℝ) (hx : x ∈ closedBox) :=
    And.intro (cutoff_bounds.1.trans_le hx.1.1) (cutoff_bounds.1.trans_le hx.2.1)
  have hv : ContinuousOn (fun x : ℝ × ℝ => x.1/x.2) closedBox :=
    continuousOn_fst.div continuousOn_snd (fun x hx => (hp x hx).2.ne')
  have hw : ContinuousOn (fun x : ℝ × ℝ => weight x.1 x.2) closedBox :=
    continuousOn_const.add (hv.log fun x hx => (div_pos (hp x hx).1 (hp x hx).2).ne')
  have hc : IntegrableOn (fun x : ℝ × ℝ => charge M f O z x.1 x.2) box (volume.prod volume) :=
    (((with_weight hj hw).add (with_weight hg hv)).add
      (with_weight hn' (hv.sub continuousOn_const))).add (with_weight hd (hv.sub hw))
  have hi : ContinuousOn (fun x : ℝ × ℝ => (x.1^2)⁻¹) closedBox :=
    (continuousOn_fst.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hp x hx).1.ne')
  unfold boxLaw
  rw [Measure.prod_restrict]
  simp only [div_eq_inv_mul]
  exact with_weight hc hi

end
end Secretary.Master.Allocation
