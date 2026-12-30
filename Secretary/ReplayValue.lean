import Secretary.OnlineEquation

/-! Transfer the auxiliary 1/e bound to the replay with independent dated arrivals. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

open Filter Set
open scoped Topology

def reward (g : Objective n) (b : Fin n → ℝ) (r : Rows n) :=
  g (bought (played M f b r 1).log)

theorem reward_meas (g : Objective n) {Ω : Type} [MeasurableSpace Ω]
    {b : Ω → Fin n → ℝ} {r : Ω → Rows n} (hb : Measurable b) (hr : Measurable r) :
    Measurable (fun w => reward M f g (b w) (r w)) := by
  obtain ⟨C,hC⟩ := Probe.bounded_probe (fun A _ _ => g A : Probe n)
  exact observe_meas (played_tracks M f hb hr measurable_const)
    (payoff_obs g (B := C) (fun A => hC A ∅ ∅))

theorem last_value (g : Objective n) :
    law M f 1 (payoff g) = ∫ b, ∫ r, reward M f g b r ∂rowLaw n ∂birthLaw n := by
  simp only [law,conditional,frame_payoff,reward]

theorem all_early (n : ℕ) : ∀ᵐ b ∂birthLaw n, ∀ i, b i < 1 := by
  have : NullSingletonClass unitBirth := by unfold unitBirth; infer_instance
  have hi : ∀ᵐ u ∂unitBirth, u < 1 := by
    have hj : ∀ᵐ u ∂unitBirth, u ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
    filter_upwards [hj,unitBirth.ae_ne 1] with u hu hn
    exact lt_of_le_of_ne hu.2 hn
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => unitBirth) i).quasiMeasurePreserving.ae hi

theorem reward_limit (g : Objective n) :
    Tendsto (fun t => law M f t (payoff g)) (𝓝[<] 1) (𝓝 (law M f 1 (payoff g))) := by
  obtain ⟨C,hC⟩ := Probe.bounded_probe (fun A _ _ => g A : Probe n)
  have h := payoff_obs g (B := C) (fun A => hC A ∅ ∅)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun t => (conditional_meas M f h t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun b => conditional_bound M f b h t
  · exact integrable_const _
  · filter_upwards [all_early n] with b hb
    have he : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i, b i ≤ t :=
      eventually_all.mpr fun i => by
        filter_upwards [Ico_mem_nhdsLT (hb i)] with t ht
        exact ht.1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he,Ico_mem_nhdsLT (Payments.Weight.pb.trans Payments.Weight.b1)] with t ht ht'
    have hg (r : Rows n) := gap M f b r (show t ≤ 1 from ht'.2.le)
      (fun i h => h.1.not_ge (ht i))
    simp only [conditional,frame_payoff,hg]

theorem reward_eq (hn : 0 < n) (g : Objective n) :
    (∫ b, ∫ r, reward M f g b r ∂rowLaw n ∂birthLaw n) = observed M f g 1 := by
  rw [← last_value]
  have he : (fun t => law M f t (payoff g)) =ᶠ[𝓝[<] 1] observed M f g := by
    filter_upwards [Ico_mem_nhdsLT (Payments.Weight.pb.trans Payments.Weight.b1)] with t ht
    exact solved_value M f hn (solves M f) ht g
  exact tendsto_nhds_unique ((reward_limit M f g).congr' he) (observed_limit M f g hn)

theorem replay_value (hn : 0 < n) (hf : Nonnegative f) (hs : Submodular f)
    (hm : MonotoneObjective f) (A : Items n) (hi : M.indep A = true) :
    cutoff * f A ≤ ∫ b, ∫ r, reward M f f b r ∂rowLaw n ∂birthLaw n := by
  rw [reward_eq M f hn]
  exact master_value M f hn hf hs hm A hi

end
end Secretary.Master.History.Online
