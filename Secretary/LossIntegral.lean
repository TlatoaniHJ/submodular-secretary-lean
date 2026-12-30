import Secretary.RankHorizon

/-! Integrability in the horizon of the accumulated loss. The triangle
s ≤ t is a measurable subset of a fixed square, with uniform bounds
because a probe has finite domain. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem triangle {α : Type} [Recorder n α] (g : Measurement n α) :
    IntervalIntegrable (fun t => ∫ s in cutoff..t, mean M f g t s) volume cutoff 1 := by
  let μ := volume.restrict (Set.Ioc cutoff 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  let F := fun p : ℝ × ℝ => mean M f g p.1 p.2
  let E := {p : ℝ × ℝ | p.2 ≤ p.1}
  obtain ⟨B,hB⟩ := bounded_probe g
  have hi : Integrable F (μ.prod μ) :=
    bounded (measurable_mean M f g) (B := B) fun p => mean_bound M f g p.1 p.2 hB
  have hj := (hi.indicator (show MeasurableSet E from
    measurableSet_le measurable_snd measurable_fst)).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cutoff_bounds.2]
  apply hj.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he : Set.Iic t ∩ Set.Ioc cutoff 1 = Set.Ioc cutoff t := by
    ext s
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans ht.2⟩⟩
  change (∫ s, (Set.Iic t).indicator (mean M f g t) s ∂volume.restrict (Set.Ioc cutoff 1)) =
    ∫ s in cutoff..t, mean M f g t s
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
    intervalIntegral.integral_of_le ht.1.le]

theorem square {G : ℝ → ℝ} (hG : IntervalIntegrable G volume cutoff 1) :
    IntervalIntegrable (fun t => G t / t^2) volume cutoff 1 := by
  simp only [div_eq_mul_inv]
  apply hG.mul_continuousOn
  rw [Set.uIcc_of_le cutoff_bounds.2]
  exact (continuousOn_id.pow 2).inv₀ fun _ h => pow_ne_zero _ (cutoff_bounds.1.trans_le h.1).ne'

variable (O : List (Fin n)) (z : ℝ)

theorem loss_integrable (D : Items n) :
    IntervalIntegrable (fun t => loss M f O z D t / t^2) volume cutoff 1 :=
  square (triangle M f (damage M f (f O.toFinset) z D))

theorem surplus_integrable (hn : 0 < n) :
    IntervalIntegrable (fun t => surplus M f O z t / t^2) volume cutoff 1 := by
  let H : Value n := fun _ S => extra M f O z S
  have he (t : ℝ) : mean M f (lift H) t cutoff = surplus M f O z t := by
    rw [drift_identity M f t cutoff H hn ⟨le_rfl,cutoff_bounds.2⟩,
      intervalIntegral.integral_same,add_zero]
    rfl
  apply square
  rw [← funext he]
  exact interval M f (lift H) measurable_id measurable_const

end
end Secretary.Master.Probe
