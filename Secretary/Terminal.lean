import Secretary.Jump
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing a truncation at the upper end of the horizon. The two
processes may be realized on different probability spaces. -/
open MeasureTheory Set Filter
open scoped Topology
namespace Secretary.Forward
noncomputable section
variable {Ω Ω' E : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
variable {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {p : ℝ} {X : ℝ → Ω → E} {Y : ℝ → Ω' → E}

def Stable (μ : Measure Ω) (X : ℝ → Ω → E) :=
  ∀ᵐ ω ∂μ, ∀ᶠ t in 𝓝[<] (1:ℝ), X t ω = X 1 ω

theorem event_limit (hp : p < 1) (hx : ∀ t ∈ Icc p 1, Measurable (X t))
    (hs : Stable μ X) {S : Set E} (hS : MeasurableSet S) :
    Tendsto (fun t => (μ.map (X t)).real S) (𝓝[<] 1) (𝓝 ((μ.map (X 1)).real S)) := by
  let g := fun t ω => S.indicator (1 : E → ℝ) (X t ω)
  have he (t : ℝ) (ht : t ∈ Icc p 1) :
      (∫ ω, g t ω ∂μ) = (μ.map (X t)).real S := by
    rw [← integral_indicator_one hS]
    have hm : Measurable (S.indicator (1 : E → ℝ)) := measurable_const.indicator hS
    exact (integral_map (hx t ht).aemeasurable hm.aestronglyMeasurable).symm
  have h : Tendsto (fun t => ∫ ω, g t ω ∂μ) (𝓝[<] 1) (𝓝 (∫ ω, g 1 ω ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · filter_upwards [Ico_mem_nhdsLT hp] with t ht
      exact ((measurable_const.indicator hS).comp (hx t ⟨ht.1,ht.2.le⟩)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun ω => by
        by_cases h : X t ω ∈ S <;> simp [g,h]
    · exact integrable_const _
    · filter_upwards [hs] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with t ht
      simp [g,ht]
  rw [he 1 ⟨hp.le,le_rfl⟩] at h
  refine h.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hp] with t ht
  exact he t ⟨ht.1,ht.2.le⟩

theorem terminal (hp : p < 1) (hx : ∀ t ∈ Icc p 1, Measurable (X t))
    (hy : ∀ t ∈ Icc p 1, Measurable (Y t))
    (hs : Stable μ X) (ht : Stable ν Y)
    (h : ∀ t ∈ Ico p 1, μ.map (X t) = ν.map (Y t)) :
    μ.map (X 1) = ν.map (Y 1) := by
  ext S hS
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply tendsto_nhds_unique _ (event_limit hp hy ht hS)
  refine (event_limit hp hx hs hS).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hp] with t ht'
  rw [h t ht']

end
end Secretary.Forward
