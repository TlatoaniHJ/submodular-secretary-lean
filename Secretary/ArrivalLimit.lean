import Secretary.Terminal
import Secretary.Integrability

/-! Real-valued observations of the actual arrival rule before time one.
The arrival count uses exactly the private clocks sorted by init. -/
open Finset MeasureTheory SubmodularSecretary Filter
open scoped Topology
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (π : Equiv.Perm (Fin n))
variable (g : Items n → ℝ)

def arrivedBy (t : ℝ) (u : Tape n) (i : Fin n) := decide (u (i,.inr 0) ≤ t)

def prefixValue (t : ℝ) (u : Tape n) :=
  let k := (univ.filter fun i => arrivedBy t u i = true).card
  g ((algorithm n).run M f u (((List.finRange n).map π).take k)).accepted

theorem prefix_measurable (t : ℝ) : Measurable (prefixValue M f π g t) := by
  have h : Measurable (arrivedBy (n := n) t) := by
    apply Measurable.of_eval
    intro i
    exact measurable_decision (measurableSet_le (measurable_pi_apply ((i,.inr 0) : Fin n × (Fin n ⊕ Fin 3))) measurable_const)
  exact select_real _ h (fun d u =>
    g ((algorithm n).run M f u (((List.finRange n).map π).take
      (univ.filter fun i => d i = true).card)).accepted)
    (fun _ => run_measurable M f _ (fun _ _ A => g A) (fun _ _ _ _ => measurable_const))

theorem prefix_complete (t : ℝ) (u : Tape n) (h : ∀ i : Fin n, u (i,.inr 0) ≤ t) :
    prefixValue M f π g t u = g ((algorithm n).finish M f u π).accepted := by
  have he : univ.filter (fun i => arrivedBy t u i = true) = univ := by
    ext i
    simp [arrivedBy,h i]
  have hle : ((List.finRange n).map π).length ≤ n := by simp
  rw [prefixValue,he,card_univ,Fintype.card_fin,List.take_of_length_le hle]
  rfl

theorem clocks_lt (n : ℕ) :
    ∀ᵐ u ∂law n, ∀ i : Fin n, u (i,.inr 0) < 1 := by
  let m := volume.restrict (Set.Icc (0:ℝ) 1)
  have : IsProbabilityMeasure m := ⟨by simp [m]⟩
  have h : ∀ᵐ x ∂m, x < 1 := by
    have hx : ∀ᵐ x ∂m, x ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [hx,m.ae_ne 1] with x h1 h2
    exact lt_of_le_of_ne h1.2 h2
  exact eventually_all.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n × (Fin n ⊕ Fin 3) => m) (i,.inr 0)).quasiMeasurePreserving.ae h

theorem prefix_stable : Forward.Stable (law n) (prefixValue M f π g) := by
  filter_upwards [clocks_lt n] with u hu
  have h : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i : Fin n, u (i,.inr 0) ≤ t :=
    eventually_all.mpr fun i => by
      filter_upwards [Ico_mem_nhdsLT (hu i)] with t ht
      exact ht.1
  filter_upwards [h] with t ht
  rw [prefix_complete _ _ _ _ t u ht,prefix_complete _ _ _ _ 1 u (fun i => (hu i).le)]

theorem prefix_final :
    (law n).map (prefixValue M f π g 1) =
    (law n).map (fun u : Tape n => g ((algorithm n).finish M f u π).accepted) := by
  apply Measure.map_congr
  filter_upwards [clocks_lt n] with u hu
  exact prefix_complete M f π g 1 u (fun i => (hu i).le)

theorem payoff_limit :
    Tendsto (fun t => ∫ u, prefixValue M f π f t u ∂law n) (𝓝[<] 1)
      (𝓝 (∫ u : Tape n, (algorithm n).payoff M f π u ∂law n)) := by
  have := law_probability n
  obtain ⟨B,_,hb⟩ := univ.exists_max_image (fun A => ‖f A‖) univ_nonempty
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f B‖)
  · exact Eventually.of_forall fun t => (prefix_measurable M f π f t).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hb _ (mem_univ _)
  · exact integrable_const _
  · filter_upwards [clocks_lt n,prefix_stable M f π f] with u hu h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with t ht
    rw [ht,prefix_complete _ _ _ _ 1 u (fun i => (hu i).le)]
    rfl

def prefixMean (t : ℝ) :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin n), ∫ u, prefixValue M f π f t u ∂law n

theorem expected_limit :
    Tendsto (prefixMean M f) (𝓝[<] 1) (𝓝 ((algorithm n).expected M f)) :=
  (tendsto_finsetSum univ (fun π _ => payoff_limit M f π)).const_mul _

end
end Secretary.Arrival
