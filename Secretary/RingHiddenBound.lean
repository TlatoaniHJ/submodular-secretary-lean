import Secretary.RingBeforeResidual

/-! Posterior bounds for nonnegative charges that can depend on the
other birth times. Survival is constant for currently visible labels.
Its excess over that constant is supported on invisible labels, where
the charge agrees with the charge obtained by hiding the label. -/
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

variable {s u t : ℝ} {x : Fin n} {g : Seeds n → ℝ}

structure HiddenBound (x : Fin n) (s : ℝ) (g : Seeds n → ℝ) : Prop where
  int : Integrable g (joint n)
  same : ∀ z, x ∉ shown z s → g (hide x z) = g z
  bound : (∫ z, g z ∂joint n) ≤ ∫ z, g (hide x z) ∂joint n

theorem HiddenBound.visible (h : HiddenBound x s g) (hst : s ≤ t) (ht : start ≤ t) :
    (∫ z, included x g t z ∂joint n) ≤ horizon t * ∫ z, g z ∂joint n := by
  have he := separate x (born_meas (horizon t)).compl (g:=fun z => g (hide x z))
    (fun z r => by simp [hide])
  rw [measureReal_compl (born_meas _),probReal_univ,born_probability (hor_mem ht)] at he
  have hh (z : Seeds n) :
      (born (horizon t))ᶜ.indicator (fun _ => (1:ℝ)) (z x) * g (hide x z) =
        g z - included x g t z := by
    by_cases hx : x ∈ shown z t
    · have hm : z x ∉ (born (horizon t))ᶜ := fun h' => h' (shown_mem.mp hx)
      simp only [included,hx,↓reduceIte,Set.indicator_of_notMem hm,zero_mul,sub_self]
    have hm : z x ∈ (born (horizon t))ᶜ := fun h' => hx (shown_mem.mpr h')
    have hs : x ∉ shown z s := fun h' => hx (shown_mono z hst h')
    simp only [included,hx,↓reduceIte,Set.indicator_of_mem hm,one_mul,sub_zero,h.same z hs]
  simp_rw [hh] at he
  rw [integral_sub h.int (included_int x h.int t)] at he
  linarith only [he,mul_le_mul_of_nonneg_left h.bound (sub_nonneg.mpr (hor_mem ht).2)]

theorem survival_law (hs : start ≤ s) (h : s ≤ u) (hu : u ≤ 1) :
    (∫ z : Seed, survival s u z.1 ∂law) = lambdaBar u s := by
  rw [law,integral_fun_fst (survival s u),probReal_univ,one_smul,
    Residual.unitBirth,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    survival_integral hs h hu]

theorem survival_seed_int (hs : start ≤ s) (h : s ≤ u) (hu : u ≤ 1) :
    Integrable (fun z : Seed => survival s u z.1) law := by
  apply Integrable.of_bound ((survival_mono hs h hu).measurable.comp
    measurable_fst).aestronglyMeasurable 1
  filter_upwards with z
  exact Real.norm_of_nonneg (survival_range hs h z.1).1 ▸ (survival_range hs h z.1).2

theorem survival_mul_int (hs : start ≤ s) (h : s ≤ u) (hu : u ≤ 1)
    (hg : Integrable g (joint n)) (x : Fin n) :
    Integrable (fun z => survival s u (z x).1 * g z) (joint n) := by
  have hm : Measurable (fun z : Seeds n => survival s u (z x).1) :=
    (survival_mono hs h hu).measurable.comp (measurable_pi_apply x).fst
  apply hg.bdd_mul hm.aestronglyMeasurable (c:=1)
  filter_upwards with z
  rw [Real.norm_of_nonneg (survival_range hs h (z x).1).1]
  exact (survival_range hs h _).2

theorem HiddenBound.survival_le (hg : HiddenBound x s g) (hs : start ≤ s) (h : s ≤ u) (hu : u ≤ 1) :
    lambdaBar u s * (∫ z, g z ∂joint n) ≤ ∫ z, survival s u (z x).1 * g z ∂joint n := by
  let k := factor s / factor u
  have hk : k ≤ lambdaBar u s := by
    have hle (z : Seed) : k ≤ survival s u z.1 := by
      rcases le_total z.1 (horizon s) with hz|hz
      · exact (survival_visible hs h hu hz).symm.le
      exact (survival_visible hs h hu le_rfl).symm.le.trans (survival_mono hs h hu hz)
    simpa only [integral_const,probReal_univ,one_smul,survival_law hs h hu] using
      integral_mono (integrable_const k) (survival_seed_int hs h hu) hle
  have he := separate_value x (fun a => survival s u a.1 - k) (g:=fun z => g (hide x z))
    (fun z r => by simp [hide])
  have hh (z : Seeds n) : (survival s u (z x).1 - k) * g (hide x z) =
      survival s u (z x).1 * g z - k * g z := by
    by_cases hx : x ∈ shown z s
    · rw [survival_visible hs h hu (shown_mem.mp hx)]
      unfold k
      ring
    rw [hg.same z hx,sub_mul]
  simp_rw [hh] at he
  rw [integral_sub (survival_mul_int hs h hu hg.int x) (hg.int.const_mul k),
    integral_const_mul,integral_sub (survival_seed_int hs h hu) (integrable_const k),
    survival_law hs h hu,integral_const,probReal_univ,one_smul] at he
  linarith only [he,mul_le_mul_of_nonneg_left hg.bound (sub_nonneg.mpr hk)]

theorem HiddenBound.weighted (hg : HiddenBound x s g) (hs : start ≤ s)
    (h : s ≤ u) (hu : u ∈ Ioc start 1) (ht : u ≤ t) :
    lambdaBar u s * (speed t * ∫ z, included x g t z ∂joint n) ≤
      ∫ z, survival s u (z x).1 * g z ∂joint n := by
  have ht' := hs.trans (h.trans ht)
  have hv := mul_le_mul_of_nonneg_left (hg.visible (h.trans ht) ht') (speed_positive ht').le
  rw [← mul_assoc,speed_horizon ht',one_mul] at hv
  exact (mul_le_mul_of_nonneg_left hv (lambda_gt hu.1 hs).le).trans (hg.survival_le hs h hu.2)

end
end Secretary.General.Forecast.Rings
