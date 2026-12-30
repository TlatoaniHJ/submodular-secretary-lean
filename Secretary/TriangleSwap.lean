import Secretary.LossIntegral

/-! Changing order on the time triangle. Both outer integrals are
integrable, including at the endpoints of the time interval. -/
open Set MeasureTheory
namespace Secretary.Master.Allocation
noncomputable section

def boxLaw (a b : ℝ) := volume.restrict (Ioc a b)

theorem swap {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ → ℝ}
    (h : Integrable (fun x : ℝ × ℝ => F x.1 x.2) ((boxLaw a b).prod (boxLaw a b))) :
    IntervalIntegrable (fun t => ∫ s in a..t, F t s) volume a b ∧
    IntervalIntegrable (fun s => ∫ t in s..b, F t s) volume a b ∧
    (∫ t in a..b, ∫ s in a..t, F t s) = ∫ s in a..b, ∫ t in s..b, F t s := by
  let μ := boxLaw a b
  have : IsFiniteMeasure μ := ⟨by simp [μ,boxLaw,Real.volume_Ioc]⟩
  let E := {x : ℝ × ℝ | x.2 ≤ x.1}
  let G := E.indicator (fun x : ℝ × ℝ => F x.1 x.2)
  have hg : Integrable G (μ.prod μ) :=
    h.indicator (measurableSet_le measurable_snd measurable_fst)
  have hl : (fun t => ∫ s, G (t,s) ∂μ) =ᵐ[μ] fun t => ∫ s in a..t, F t s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    have he : Iic t ∩ Ioc a b = Ioc a t := by
      ext s
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
    change (∫ s, (Iic t).indicator (F t) s ∂volume.restrict (Ioc a b)) = _
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
      intervalIntegral.integral_of_le ht.1.le]
  have hr : (fun s => ∫ t, G (t,s) ∂μ) =ᵐ[μ] fun s => ∫ t in s..b, F t s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with s hs
    have he : Ici s ∩ Ioc a b = Icc s b := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hs.1.trans_le h.1,h.2⟩⟩
    change (∫ t, (Ici s).indicator (fun t => F t s) t ∂volume.restrict (Ioc a b)) = _
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,he,
      integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hs.2]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  refine ⟨hg.integral_prod_left.congr hl,hg.integral_prod_right.congr hr,?_⟩
  exact (integral_congr_ae hl).symm.trans
    ((integral_integral_swap (f := fun t s => G (t,s)) hg).trans (integral_congr_ae hr))

end
end Secretary.Master.Allocation
