import Secretary.RingReplayEstimates

/-! Apply the certified coefficients to the independent-clock
process. The transfer to the counted arrival program is separate. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable {f} {O : Items n} {d : Fin n → ℝ}

theorem replay_local (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    ∀ᵐ t ∂window, LocalBounds (profile M f O d) (f O) t := by
  have hi := inputs M hn hp hf hd ho
  filter_upwards [interior,rank_rates M hn hf hd,(replay_estimates M hn hp hf hd ho).forecasts]
    with t ht ha hc
  have ht' := Ioo_subset_Icc_self ht
  refine ⟨?_,?_,(hi.forecast_iff ht).mpr hc⟩
  · change speed t * cum start (deriv (N M f d)) t + deriv (N M f d) t ≤ Phi M f d t
    rw [N_eq M hn hp hf hd ho ht']
    exact ha.1
  intro hu
  simp only [Scalar,profile,N_eq M hn hp hf hd ho ht',J,add_sub_cancel]
  simpa only [add_zero,speed] using Forecast.scalar hn hp hf hd ⟨t,ht.1,hu⟩
    (V:=V M f d t) (N:=offset M f d t) (J:=0)
    (by simpa only [add_zero] using (samples M hf hd ht').2)

/-- Uses the signed-integer coefficient check via regularity and certification. -/
theorem replay_ratio (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    0.28121 * f O ≤ G M f 1 := by
  have hi := inputs M hn hp hf hd ho
  have hr := regular hi.g hi.n hi.v hi.phi hi.j
  have hm := combined_margin hi hr (replay_estimates M hn hp hf hd ho).checkpoints
    (replay_local M hn hp hf hd ho)
  have hb := profile_bounds hn hp hf hd hr (dynamics M hn hp hf hd ho) rfl
    (interior.mono fun t ht => ((samples M hf hd (Ioo_subset_Icc_self ht)).1.trans_eq
      (profile_potential (M:=M) (O:=O) t).symm))
  obtain ⟨cert⟩ := certified
  exact (Combination.ratio span cert.C hb (weighted_of_direct span hr hm)
    cert.pos cert.numeric).trans_eq (profile_total hn hp ho)

/-- The bound for a nonempty optimum uses the very same certificate,
with the empty-set value first set to zero. -/
theorem zeroed_replay_ratio (hp : Nonnegative f) (hf : Submodular f)
    (ho : Best M f O) (hne : O.Nonempty) :
    0.28121 * f O ≤ G M (zeroed f) 1 := by
  obtain ⟨d,hd⟩ := caps_exist hp hf ho hne
  have hz : Normalized (zeroed f) := by simp [Normalized,zeroed]
  have h := replay_ratio M hz (zeroed_nonneg hp) (zeroed_submodular _ hp hf) hd
    (best_zeroed hp ho hne)
  rwa [show zeroed f O = f O from ite_eq_right hne.ne_empty] at h

/-- The only remaining hypothesis for the counted algorithm is the
comparison between the replay and the online positive purchases. -/
theorem guarantee_of_transfer
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n),
      Nonnegative f → Submodular f → G M (zeroed f) 1 ≤ positiveExpected M f) :
    GeneralMatroidGuarantee := by
  apply optimal_reduction
  intro n M f hp hf O ho hn _ _ _
  exact (zeroed_replay_ratio M hp hf ho hn).trans (h n M f hp hf)

end
end Secretary.General.Forecast.Rings
