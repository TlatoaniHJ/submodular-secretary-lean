import Secretary.RingOrderedPath

/-! Integrating the final-interval estimates with the factor Γ. -/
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

variable {s t : ℝ}

theorem factor_strict (hs : start ≤ s) : 0 < factor s := by
  rw [factor]
  split
  · exact div_pos (start_lt.1.trans_le hs) start_lt.1
  exact mul_pos (div_pos (start_lt.1.trans start_lt.2.1) start_lt.1) (Real.exp_pos _)

theorem factor_weight (t : ℝ) : TestWeight factor t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=start) (b:=t)).exists_bound_of_continuousOn
    factor_cont.continuousOn
  exact ⟨factor_meas,fun _ h => (factor_strict h.1.le).le,
    B,fun s h => (Real.le_norm_self _).trans (hB s ⟨h.1.le,h.2⟩)⟩

theorem afterDate_integral (hs : start ≤ s) (h : s ≤ t) (g : ℝ → ℝ) :
    (∫ y in start..t, afterDate s y * g y) = ∫ y in s..t, g y := by
  have he : (fun y => afterDate s y * g y) = (Ioi s).indicator g := by
    funext y
    by_cases hy : s < y <;> simp [afterDate,Set.indicator,hy]
  have hm : Ioi s ∩ Ioc start t = Ioc s t := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.trans_lt h.1,h.2⟩⟩
  rw [he,intervalIntegral.integral_of_le (hs.trans h),integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,hm,intervalIntegral.integral_of_le h]

theorem factor_loss_from {X : ℝ} {P b : ℝ → ℝ} (ht : t ∈ Icc start 1)
    (hp : FiniteInt (fun s => speed s * P s)) (hb : FiniteInt b)
    (h : ∀ s ∈ Icc start t, P s ≤ P t +
      (∫ y in s..t, speed y * P y) + ∫ y in s..t, b y)
    (hx : X ≤ P t + (∫ y in start..t, speed y * P y) + ∫ y in start..t, b y) :
    X ≤ factor t * P t + ∫ y in start..t, factor y * b y := by
  let R := cum start (fun s => speed s * P s)
  let B := cum start b
  let D := fun s => P s + R s + B s
  have hu (s) (hs : s ∈ Icc start t) : D s ≤ D t := by
    have ha := on_tail le_rfl hs.1 (hs.2.trans ht.2)
    have hz := on_tail hs.1 hs.2 ht.2
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (hp.mono_set ha) (hp.mono_set hz)
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hb.mono_set ha) (hb.mono_set hz)
    dsimp only [D,R,B,cum]
    linarith only [h s hs,h₁,h₂]
  have hs := on_tail le_rfl ht.1 ht.2
  obtain ⟨hi,he⟩ := slope_budget (P:=P) ht.1 ht.2 hp
  obtain ⟨hj,_,hr⟩ := reverse_price ht.1 (slope_int.mono_set hs) (hb.mono_set hs)
  have hl : (∫ s in start..t, slopeFactor s * (P s + R s) + slopeFactor s * B s) ≤
      ∫ s in start..t, slopeFactor s * D t := by
    refine intervalIntegral.integral_mono_on ht.1 (hi.add hj)
      ((slope_int.mono_set hs).mul_const _) ?_
    intro y hy
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hu y hy)
      (mul_nonneg (speed_positive hy.1).le (factor_strict hy.1).le)
  have hrev : (∫ y in start..t, b y * tail t slopeFactor y) =
      B t * factor t - ∫ y in start..t, factor y * b y := by
    rw [show B t = ∫ y in start..t, b y from rfl,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((hb.mono_set hs).mul_const _)
        ((hb.mono_set hs).continuousOn_mul factor_cont.continuousOn)]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le ht.1] at hy
    simp only [slope_tail hy.1 hy.2 ht.2]
    ring
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_mul_const,slope_cum ht.1 ht.2,
    he,hr,hrev] at hl
  have hstart : X ≤ D t := hx
  change factor t * R t + (B t * factor t - _) ≤ (factor t - 1) * D t at hl
  unfold D at hl hstart
  linarith only [hl,hstart]

theorem factor_loss {P b : ℝ → ℝ} (ht : t ∈ Icc start 1)
    (hp : FiniteInt (fun s => speed s * P s)) (hb : FiniteInt b)
    (h : ∀ s ∈ Icc start t, P s ≤ P t +
      (∫ y in s..t, speed y * P y) + ∫ y in s..t, b y) :
    P start ≤ factor t * P t + ∫ y in start..t, factor y * b y :=
  factor_loss_from ht hp hb h (h start ⟨le_rfl,ht.1⟩)

variable {f} {O : Items n} {d : Fin n → ℝ}

theorem ordered_factor (hf : Submodular f) (hd : Caps f O d) (ht : t ∈ Icc start 1) :
    orderedMean M f O d t start ≤ factor t * orderedMean M f O d t t +
      ∫ z, orderedSpend M f O d factor t z ∂joint n := by
  rw [orderedSpend_mean M f O d ht (factor_weight t)]
  refine factor_loss (P:=orderedMean M f O d t) (b:=fun s => orderedLossRate M f O d s t)
    ht ((orderedMean_int M f O d t).continuousOn_mul speed_cont)
      (orderedLossRate_int M f O d t) ?_
  intro s hs
  have hu := ordered_path_mean M hf hd hs.1 hs.2 ht.2
  have hv := contract_losses M hf hd ht (afterDate_weight s t)
  rw [afterDate_integral hs.1 hs.2] at hv
  rw [orderedSpend_mean M f O d ht (afterDate_weight s t),afterDate_integral hs.1 hs.2] at hu
  exact hu.trans (add_le_add (add_le_add le_rfl hv) le_rfl)

/-- Ordered weights alone, before the exterior-rank corrections. -/
theorem ordered_base (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : M.indep O = true) :
    ∀ᵐ t ∂window, (1 - prob t) * f O ≤ factor t * deriv (G M f) t +
      ∫ s in start..t, factor s * (deriv (N M f d) s + V M f d s - (1 - prob t) * f O) := by
  filter_upwards [interior,orderedMean_diagonal M hn hf hd] with t ht he
  have ht' := Ioo_subset_Icc_self ht
  have h := (orderedMean_start M hn hp hf hd ho ht').trans
    (mul_le_mul_of_nonneg_left (ordered_factor M hf hd ht') (speed_positive ht.1.le).le)
  rw [mul_add,mul_left_comm] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left he (factor_strict ht.1.le).le)
    (ordered_losses M hn hp hf hd ht' (factor_weight t)))


end
end Secretary.General.Forecast.Rings
