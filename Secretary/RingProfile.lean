import Secretary.RingHorizon
import Secretary.ForecastRows

/-! Reduction using the actual purchases of the independent clocks. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : Items n) (d : Fin n → ℝ)

def profile : Profile where
  g := deriv (G M f)
  n := deriv (N M f d)
  phi := Phi M f d
  v t := V M f d t - (1-prob t)*f O
  j := J M f d
  z := Forecast.star f d O

structure Estimates : Prop where
  checkpoints : Comparisons (profile M f O d) (f O)
  forecasts : ∀ᵐ t ∂window, Forecasts (profile M f O d) (f O) t

variable {M f O d}

theorem residual (M : Constraint n)
    (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    AntitoneOn (Phi M f d) (Icc start 1) :=
  (Phi_anti M d hn hf hd).mono Icc_subset_Ici_self

theorem rank_rates (M : Constraint n) (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    ∀ᵐ t ∂window, speed t * N M f d t + deriv (N M f d) t ≤ Phi M f d t ∧
    Phi M f d t ≤ N M f d t / horizon t + deriv (G M f) t := by
  filter_upwards [interior,gains M f d hn hf hd.nonneg] with t ht ha
  rw [ha.1,ha.2]
  exact Phi_bounds M f d hd.nonneg ht.1.le

theorem profile_potential (t : ℝ) :
    potential (profile M f O d) (f O) t = V M f d t :=
  sub_add_cancel _ _

theorem inputs (M : Constraint n)
    (h₀ : Normalized f) (hn : Nonnegative f) (hf : Submodular f) (hd : Caps f O d) (ho : Best M f O) :
    Inputs (profile M f O d) := by
  have hp : AntitoneOn (Phi M f d) region := by
    rw [region,uIcc_of_le span]; exact residual M h₀ hf hd
  have hj : MonotoneOn (J M f d) region := (J_mono M f d h₀ hf hd).monotoneOn _
  exact ⟨(G_ac M hn ho).intervalIntegrable_deriv,
    (N_ac M h₀ hn hf hd ho).intervalIntegrable_deriv,(V_int M d hf).sub
    (((continuousOn_const.sub prob_cont).intervalIntegrable).mul_const (f O)),
    hp.intervalIntegrable,hj.intervalIntegrable⟩

theorem profile_total (hn : Normalized f) (hp : Nonnegative f) (ho : Best M f O) :
    total (profile M f O d) = G M f 1 :=
  G_eq M hn hp ho (right_mem_Icc.mpr span)

theorem dynamics (M : Constraint n)
    (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f) (hd : Caps f O d) (ho : Best M f O) :
    Dynamics (profile M f O d) (f O) := by
  refine ⟨rate_bounds M hn hf hd,residual M hn hf hd,Phi_nonneg M f d hn hf hd span,
    ?_,(J_mono M f d hn hf hd).monotoneOn _,?_,?_,?_,?_⟩
  · filter_upwards [interior,rank_rates M hn hf hd] with t ht ha
    change Phi M f d t ≤ cum start (deriv (N M f d)) t / horizon t + deriv (G M f) t
    rw [N_eq M hn hp hf hd ho (Ioo_subset_Icc_self ht)]
    exact ha.2
  · change 0 ≤ offset M f d start - N M f d start
    rw [initial_offset M d hn,← N_eq M hn hp hf hd ho (left_mem_Icc.mpr span),cum,
      intervalIntegral.integral_same,sub_zero]
  · rw [profile_total hn hp ho]
    change J M f d 1 ≤ _ - cum start (deriv (N M f d)) 1
    rw [N_eq M hn hp hf hd ho (right_mem_Icc.mpr span)]
    exact J_upper M f d hf hd.nonneg 1
  · filter_upwards [interior] with t ht
    change potential (profile M f O d) (f O) t ≤ f O + cum start (deriv (N M f d)) t
    rw [profile_potential,N_eq M hn hp hf hd ho (Ioo_subset_Icc_self ht)]
    exact V_bound M hn hf hd t
  · rw [profile_total hn hp ho]
    exact G_le M ho 1

theorem best_zeroed (hf : Nonnegative f) (ho : Best M f O) (hn : O.Nonempty) :
    Best M (zeroed f) O := by
  refine ⟨ho.1,fun S hi => ?_⟩
  have he : zeroed f O = f O := ite_eq_right hn.ne_empty
  rw [he,zeroed]
  split
  · exact hf _
  exact ho.2 S hi

/-- The scalar, sample and accounting bounds are discharged for the auxiliary
purchase process. The remaining analytic estimates and online transfer are
separate obligations. -/
theorem guarantee_of_replay
    (analysis : ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Normalized f →
      Nonnegative f → Submodular f → ∀ O, Best M f O → O.Nonempty →
      ∀ d, Caps f O d → Estimates M f O d)
    (transfer : ∀ (n : ℕ) (M : Constraint n) (f : Objective n),
      Nonnegative f → Submodular f → G M (zeroed f) 1 ≤ positiveExpected M f) :
    GeneralMatroidGuarantee := by
  apply guarantee_of_rows
  intro n M f hf hs O ho hn _ d hd
  have he : zeroed f O = f O := ite_eq_right hn.ne_empty
  have hz : Normalized (zeroed f) := by simp [Normalized,zeroed]
  have hm := zeroed_submodular _ hf hs
  have hb := best_zeroed hf ho hn
  have h := analysis n M (zeroed f) hz (zeroed_nonneg hf) hm O hb hn d hd
  have hi := inputs M hz (zeroed_nonneg hf) hm hd hb
  refine ⟨profile M (zeroed f) O d,hi,?_,rfl,?_,?_,?_,?_,?_⟩
  · rw [← he]
    exact dynamics M hz (zeroed_nonneg hf) hm hd hb
  · filter_upwards [interior] with t ht
    rw [← he,profile_potential]
    exact (samples M hm hd (Ioo_subset_Icc_self ht)).1
  · filter_upwards [interior] with t ht
    intro _
    have ha := (samples M hm hd (Ioo_subset_Icc_self ht)).2
    unfold EarlyEstimate
    rw [← he,profile_potential]
    change _ ≤ _ + _ * (cum start (deriv (N M (zeroed f) d)) t + J M (zeroed f) d t)
    rw [N_eq M hz (zeroed_nonneg hf) hm hd hb (Ioo_subset_Icc_self ht),J,add_sub_cancel]
    exact ha
  · rw [← he]
    exact h.checkpoints
  · filter_upwards [interior,rank_rates M hz hm hd,h.forecasts] with t ht ha hc
    constructor
    · change speed t * cum start (deriv (N M (zeroed f) d)) t + deriv (N M (zeroed f) d) t ≤ Phi M (zeroed f) d t
      rw [N_eq M hz (zeroed_nonneg hf) hm hd hb (Ioo_subset_Icc_self ht)]
      exact ha.1
    · rw [← he]
      exact (hi.forecast_iff ht).mpr hc
  · rw [profile_total hz (zeroed_nonneg hf) hb]
    exact transfer n M f hf hs

end
end Secretary.General.Forecast.Rings
