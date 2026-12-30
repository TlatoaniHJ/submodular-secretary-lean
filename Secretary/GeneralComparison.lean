import Secretary.PriceReversal
import Secretary.ForecastScalar

/-! Reduction of the guarantee for the counted program to the rate identities,
the integrated forecast bound and a certificate independent of the instance. -/
open MeasureTheory Set SubmodularSecretary
namespace Secretary.General.Combination
open _root_.Secretary.General.Forecast
noncomputable section

def total (X : Profile) := cum start X.g 1

def window := volume.restrict (Icc start 1)

structure Dynamics (X : Profile) (opt : ℝ) : Prop where
  rates : ∀ᵐ t ∂window, 0 ≤ X.n t ∧ X.n t ≤ X.g t
  residual : AntitoneOn X.phi (Icc start 1)
  nonneg : 0 ≤ X.phi 1
  upperRate : ∀ᵐ t ∂window, X.phi t ≤ cum start X.n t / horizon t + X.g t
  increasing : MonotoneOn X.j (Icc start 1)
  lower : 0 ≤ X.j start
  upper : X.j 1 ≤ total X - cum start X.n 1
  accounting : ∀ᵐ t ∂window, X.v t + (1-prob t)*opt ≤ opt + cum start X.n t
  optimal : total X ≤ opt

variable {X : Profile} {D : Direct} {opt : ℝ}

theorem span : start ≤ 1 := by norm_num [start]

theorem cum_le (hr : Regular start 1 D X) (h : Dynamics X opt)
    {t : ℝ} (ht : t ∈ Icc start 1) : cum start X.n t ≤ total X := by
  have hn : 0 ≤ᵐ[volume.restrict (Icc start 1)] X.n := h.rates.mono fun _ h' => h'.1
  have hn' : 0 ≤ᵐ[volume.restrict (Ioc start 1)] X.n :=
    hn.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  exact (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 hn' hr.n).trans
    (intervalIntegral.integral_mono_ae_restrict span hr.n hr.g (h.rates.mono fun _ h' => h'.2))

theorem residual_budget (hr : Regular start 1 D X) (h : Dynamics X opt) :
    (∫ t in start..1, X.phi t) ≤ 3*total X := by
  have ht : 0 ≤ total X :=
    intervalIntegral.integral_nonneg_of_ae_restrict span
      (h.rates.mono fun _ h' => h'.1.trans h'.2)
  have hi : IntervalIntegrable X.phi volume start 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le span]
    exact h.residual
  have hu : X.phi ≤ᵐ[window] fun t => total X / start + X.g t := by
    filter_upwards [h.upperRate,ae_restrict_mem (μ := volume) (measurableSet_Icc
      (a := start) (b := (1:ℝ)))] with t hφ ht'
    have he := (hor_range ht'.1).1
    exact hφ.trans (add_le_add_left
      ((div_le_div_of_nonneg_right (cum_le hr h ht') (start_lt.1.le.trans he)).trans
        (div_le_div_of_nonneg_left ht start_lt.1 he)) _)
  apply le_trans (intervalIntegral.integral_mono_ae_restrict span hi
    (intervalIntegrable_const.add hr.g) hu)
  rw [intervalIntegral.integral_add intervalIntegrable_const hr.g,
    intervalIntegral.integral_const,smul_eq_mul]
  change (1-start) * (total X/start) + total X ≤ _
  norm_num [start]
  linarith

variable {n : ℕ} {f : Objective n} {O : Items n} {d : Fin n → ℝ}

theorem profile_bounds (hf : Normalized f) (hn : Nonnegative f) (hs : Submodular f)
    (hd : Caps f O d) (hr : Regular start 1 D X) (h : Dynamics X (f O))
    (hz : X.z = star f d O)
    (hQ : ∀ᵐ t ∂window, H f d O 1 (prob t) ≤ X.v t + (1-prob t)*f O) :
    Bounds start 1 (f O) (total X) X := by
  have hi : IntervalIntegrable X.phi volume start 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le span]
    exact h.residual
  have hN : 0 ≤ cum start X.n 1 := intervalIntegral.integral_nonneg_of_ae_restrict span
    (h.rates.mono fun _ h' => h'.1)
  refine ⟨hn O,rfl,hr.g,h.rates,h.residual,h.nonneg,hi,residual_budget hr h,
    h.increasing,h.lower,h.upper.trans (sub_le_self _ hN),?_,hz.symm ▸ star_range hf hn hs hd⟩
  filter_upwards [hQ,h.accounting,ae_restrict_mem (μ := volume) (measurableSet_Icc
    (a := start) (b := (1:ℝ)))] with t hq ha ht
  have hl := scalar_lower hf hn hs hd ht.1 hq
  have hp := mul_nonneg (sub_nonneg.mpr (prob_mem ht.1).2) (hn O)
  have hu := (cum_le hr h ht).trans h.optimal
  constructor <;> linarith

/-- The numerical side of the reduction uses the same coefficients for all
ground sets and all objectives. -/
structure Certificate (D : Direct) where
  C : Control start 1 (effective start 1 D)
  base : ∀ t ∈ Icc start 1, D.base t = 1 - prob t
  pos : 0 < C.eG + 3*C.eP + C.eJ
  numeric : 0.28121 * (C.eG + 3*C.eP + C.eJ) ≤
    (effective start 1 D).rhs - 2*C.eV - max 0 (effective start 1 D).z

theorem guarantee_of_profiles (cert : Certificate D)
    (h : ∀ (n : ℕ) (M : Constraint n) (f : Objective n), Nonnegative f → Submodular f →
      ∀ O, Best M f O → O.Nonempty → f ∅ < 0.28121 * f O →
      ∀ d, Caps (zeroed f) O d → ∃ X : Profile,
        Regular start 1 D X ∧ Dynamics X (f O) ∧ X.z = star (zeroed f) d O ∧
        (∀ᵐ t ∂window, H (zeroed f) d O 1 (prob t) ≤ X.v t + (1-prob t)*f O) ∧
        (0 ≤ ∫ t in start..1, margin start (f O) D X t) ∧
        total X ≤ positiveExpected M f) : GeneralMatroidGuarantee := by
  apply optimal_reduction
  intro n M f hf hs O ho hn ht d hd
  obtain ⟨X,hr,hx,hz,hq,hm,hv⟩ := h n M f hf hs O ho hn ht d hd
  have he : zeroed f O = f O := ite_eq_right hn.ne_empty
  have u : Bounds start 1 (f O) (total X) X := by
    rw [← he] at hx hq ⊢
    exact profile_bounds (by simp [Normalized,zeroed]) (zeroed_nonneg hf)
      (zeroed_submodular _ hf hs) hd hr hx hz hq
  exact (ratio span cert.C u (weighted_of_direct span hr hm) cert.pos cert.numeric).trans hv

end
end Secretary.General.Combination
