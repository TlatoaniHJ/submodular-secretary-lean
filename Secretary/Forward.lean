import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-! Uniqueness of the weak forward equation on any truncated horizon.
We iterate the estimate directly on bounded measurable tests. This
avoids any measurability assumption on a supremum over all such tests. -/
open MeasureTheory Set Filter
namespace Secretary.Forward
noncomputable section
variable {H : Type} [MeasurableSpace H]

def Test (c : ℝ) (φ : H → ℝ) := Measurable φ ∧ ∀ x, ‖φ x‖ ≤ c

abbrev Generator (H : Type) := ℝ → (H → ℝ) → H → ℝ

def Bounded (G : Generator H) (p T L : ℝ) :=
  ∀ t ∈ Icc p T, ∀ c ≥ 0, ∀ φ, Test c φ → Test (L*c) (G t φ)

structure Solution (G : Generator H) (p T : ℝ) (μ : ℝ → Measure H) : Prop where
  prob : ∀ t ∈ Icc p T, IsProbabilityMeasure (μ t)
  weak : ∀ t ∈ Icc p T, ∀ c ≥ 0, ∀ φ, Test c φ →
    IntervalIntegrable (fun u => ∫ x, G u φ x ∂μ u) volume p t ∧
    (∫ x, φ x ∂μ t) - (∫ x, φ x ∂μ p) = ∫ u in p..t, ∫ x, G u φ x ∂μ u

theorem test_bound (μ : Measure H) [IsProbabilityMeasure μ] {c : ℝ} {φ : H → ℝ}
    (h : Test c φ) : ‖∫ x, φ x ∂μ‖ ≤ c := by
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := μ) (f := φ) (Eventually.of_forall h.2)

def majorant (L p c : ℝ) (j : ℕ) (t : ℝ) :=
  (2 * c * L ^ j / (j.factorial : ℝ)) * (t-p)^j

theorem step_integral (L p c t : ℝ) (j : ℕ) :
    (∫ u in p..t, majorant L p (L*c) j u) = majorant L p c (j+1) t := by
  unfold majorant
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x^j) p,
    integral_pow, sub_self,zero_pow (Nat.succ_ne_zero j),sub_zero, Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ L,div_mul_eq_div_div]
  ring

variable {G : Generator H} {p T L : ℝ} {μ ν : ℝ → Measure H}
variable (hL : 0 ≤ L) (hG : Bounded G p T L) (hm : Solution G p T μ)
variable (hn : Solution G p T ν) (he : μ p = ν p)

include hL hG hm hn he in
theorem iterate (j : ℕ) (t : ℝ) (ht : t ∈ Icc p T) {c : ℝ} (hc : 0 ≤ c)
    {φ : H → ℝ} (hφ : Test c φ) :
    ‖(∫ x, φ x ∂μ t) - (∫ x, φ x ∂ν t)‖ ≤ majorant L p c j t := by
  induction j generalizing t c φ with
  | zero =>
    have := hm.prob t ht
    have := hn.prob t ht
    refine (norm_sub_le _ _).trans ?_
    simpa [majorant,two_mul] using add_le_add (test_bound (μ t) hφ) (test_bound (ν t) hφ)
  | succ j ih =>
    obtain ⟨im,em⟩ := hm.weak t ht c hc φ hφ
    obtain ⟨inu,en⟩ := hn.weak t ht c hc φ hφ
    rw [he] at em
    rw [← sub_sub_sub_cancel_right _ _ (∫ x, φ x ∂ν p),em,en,
      ← intervalIntegral.integral_sub im inu,← step_integral]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_) ?_
    · intro u hu
      have hu' : u ∈ Icc p T := ⟨hu.1.le,hu.2.trans ht.2⟩
      exact ih u hu' (mul_nonneg hL hc) (hG u hu' c hc φ hφ)
    · exact (show Continuous (majorant L p (L*c) j) by unfold majorant; fun_prop).intervalIntegrable _ _

include hL hG hm hn he in
theorem unique (t : ℝ) (ht : t ∈ Icc p T) : μ t = ν t := by
  have := hm.prob t ht
  have := hn.prob t ht
  ext S hS
  have hφ : Test 1 (S.indicator (1 : H → ℝ)) := by
    refine ⟨measurable_const.indicator hS,fun x => ?_⟩
    by_cases h : x ∈ S <;> simp [h]
  have hlim : Tendsto (fun j => majorant L p 1 j t) atTop (nhds 0) := by
    have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (L * (t-p))).const_mul 2
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun j => ?_)
    rw [mul_pow]
    unfold majorant
    ring
  have h := ge_of_tendsto hlim (Eventually.of_forall fun j =>
    iterate hL hG hm hn he j t ht zero_le_one hφ)
  rw [integral_indicator_one hS,integral_indicator_one hS] at h
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (norm_le_zero_iff.mp h))

end
end Secretary.Forward
