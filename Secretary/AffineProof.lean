import Secretary.AffineForecast
import Secretary.AffineCertificate

/-! The real coefficient certificate. The row invariant is proved for
arbitrary input tables. The last two theorems use the closed integer test. -/
open Set
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def weights (bs : List Band) (cs : List Checkpoint) (t : ℝ) : Values :=
  checkpointSum cs t + basic bs t + forecastValues bs .ordered t +
    forecastValues bs .thinned t + forecastValues bs .sample650 t +
    forecastValues bs .sample750 t

theorem weights_each (bs : List Band) (cs : List Checkpoint) : Each (weights bs cs) :=
  (((((checkpoint_sum_each cs).add (basic_meas bs)).add (forecast_each bs .ordered)).add
    (forecast_each bs .thinned)).add (forecast_each bs .sample650)).add (forecast_each bs .sample750)

structure State.Valid (a : State) (l : ℝ) (bs : List Band) (cs : List Checkpoint) : Prop where
  points : AllValid l a.points cs
  ordered : Account a.ordered l 1 (integrand bs .ordered)
  thinned : Account a.thinned l 1 (integrand bs .thinned)
  sample650 : Account a.sample650 l 1 (integrand bs .sample650)
  sample750 : Account a.sample750 l 1 (integrand bs .sample750)

variable {bs : List Band} {cs : List Checkpoint} {a : State} {v : Band} {k : ℕ}

theorem state_init (h : ∀ c ∈ cs, c.last ≤ 1000) : (init cs).Valid 1 bs cs :=
  ⟨init_all h,.zero _ _,.zero _ _,.zero _ _,.zero _ _⟩

set_option maxHeartbeats 800000 in
theorem state_step (h : a.Valid (edge (tick k)) bs cs)
    (hf : bs.find? (fun v => v.contains k) = some v)
    (ho : (stepBand v k a).ok = true) :
    (stepBand v k a).state.Valid (tick k) bs cs ∧
    (stepBand v k a).row.Covers (tick k) (direct (weights bs cs)) := by
  let p := point (time k) (decide (6500 ≤ k))
  simp only [stepBand,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨⟨⟨⟨hv,hp⟩,hg⟩,hc⟩,hu⟩,ht⟩,hi⟩,hj⟩ := ho
  have hv' : Loaded bs k v := ⟨hf,hv⟩
  have hr : Ready k p := ⟨hg,fun _ ht => point_holds (Ioo_subset_Icc_self ht) hp⟩
  obtain ⟨hc₁,hc₂⟩ := h.points.step hr hc
  obtain ⟨hu₁,hu₂⟩ := forecast_step hv' hr h.ordered hu
  obtain ⟨ht₁,ht₂⟩ := forecast_step hv' hr h.thinned ht
  obtain ⟨hi₁,hi₂⟩ := forecast_step hv' hr h.sample650 hi
  obtain ⟨hj₁,hj₂⟩ := forecast_step hv' hr h.sample750 hj
  refine ⟨⟨hc₁,hu₁,ht₁,hi₁,hj₁⟩,?_⟩
  let q := plus (plus (plus (plus (plus (comparisons k p a.points).row (baseRow p v))
    (forecast k p v .ordered a.ordered).row) (forecast k p v .thinned a.thinned).row)
    (forecast k p v .sample650 a.sample650).row) (forecast k p v .sample750 a.sample750).row
  refine covers_of_matches (q:=q) (weights_each bs cs) hr.point ?_
  intro t hs
  exact (((((hc₂ t hs).add (basic_matches hv' hr hs)).add (hu₂ t hs)).add
    (ht₂ t hs)).add (hi₂ t hs)).add (hj₂ t hs)

theorem sound (bs : List Band) (h : ∀ c ∈ cs, c.last ≤ 1000) :
    Sound (step bs) (direct (weights bs cs)) (init cs) := by
  refine ⟨fun _ _ => rfl,fun k a => a.Valid (tick k) bs cs,?_,?_⟩
  · change (init cs).Valid (tick 10000) bs cs
    rw [show tick 10000 = 1 from tick_end]
    exact state_init h
  · intro k _ _ a ha he
    rw [tick_succ] at ha
    unfold step at he ⊢
    cases hf : bs.find? (fun v => v.contains k) with
    | none => simp [hf] at he
    | some v =>
      rw [hf] at he
      exact state_step ha hf he

def coefficients : Direct := direct (weights bands checkpoints)

theorem table_sound : Sound (step bands) coefficients (init checkpoints) := by
  apply sound
  decide

/-- A witness for all coefficient bounds, independent of the algorithm's
input. This does not assert the stochastic profile estimates. -/
theorem certified : Nonempty (Certificate coefficients) :=
  certificate_of_sound table_sound

open MeasureTheory SubmodularSecretary
/-- The numerical input is discharged. The hypotheses left here concern
the process and its integrated comparison with the specified weights. -/
theorem guarantee_of_process
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
      ∀ O, Best M f O → O.Nonempty → f ∅ < 0.28121 * f O →
      ∀ d, Caps (zeroed f) O d → ∃ X : Profile,
        Regular start 1 coefficients X ∧ Dynamics X (f O) ∧ X.z = star (zeroed f) d O ∧
        (∀ᵐ t ∂window, H (zeroed f) d O 1 (prob t) ≤ X.v t + (1-prob t)*f O) ∧
        (0 ≤ ∫ t in start..1, margin start (f O) coefficients X t) ∧
        total X ≤ positiveExpected M f) : GeneralMatroidGuarantee := by
  obtain ⟨cert⟩ := certified
  exact guarantee_of_profiles cert h

end
end Secretary.General.Enclosure.Program
