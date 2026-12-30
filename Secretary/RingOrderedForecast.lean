import Secretary.RingAugFactor

/-! The ordered forecast for the replay profile, including the full
exterior-rank correction. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {t : ℝ}

theorem aug_factor (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (ht : t ∈ Icc start 1) :
    orderedMean M f O d t start ≤
      factor t * (augMean M f O d t t - horizon t * Phi M f d t) +
      horizon t * (horizon t * Phi M f d t) +
      (∫ y in start..t, factor y * (speed y * (horizon t * Phi M f d y))) +
        ∫ z, orderedSpend M f O d factor t z ∂joint n := by
  have he : horizon t * Phi M f d t = N M f d t + R M f d t := by
    rw [Phi,← mul_assoc,mul_comm (horizon t),speed_horizon ht.1,one_mul]
  have hi : FiniteInt (Phi M f d) := (inputs M hn hp hf hd ho).phi
  have hh := factor_corrected (P:=augMean M f O d t) (B:=fun y => horizon t * Phi M f d y)
    (b:=fun y => orderedLossRate M f O d y t) ht (augMean_int M f O d t)
    (hi.const_mul _) (orderedLossRate_int M f O d t)
    (fun s hs => by rw [he]; exact aug_final_bound M hn hf hd ho.1 hs.1 hs.2 ht.2)
    (aug_start_bound M hn hf hd ho.1 ht)
  rw [orderedSpend_mean M f O d ht (factor_weight t)]
  have hc : horizon t * Phi M f d t - (1 - horizon t) * (N M f d t + R M f d t) =
      horizon t * (horizon t * Phi M f d t) := by rw [he]; ring
  rw [hc] at hh
  exact hh

theorem aug_weighted (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    ∀ᵐ t ∂window, (1 - prob t) * f O ≤
      factor t * (deriv (G M f) t - Phi M f d t) + horizon t * Phi M f d t +
      (∫ y in start..t, factor y * (speed y * Phi M f d y)) +
      ∫ y in start..t, factor y * (deriv (N M f d) y + V M f d y - (1 - prob t) * f O) := by
  filter_upwards [interior,aug_diagonal M hn hf hd] with t ht he
  have ht' := Ioo_subset_Icc_self ht
  have h := (orderedMean_start M hn hp hf hd ho.1 ht').trans
    (mul_le_mul_of_nonneg_left (aug_factor M hn hp hf hd ho ht') (speed_positive ht.1.le).le)
  have hi : speed t * (∫ y in start..t, factor y * (speed y * (horizon t * Phi M f d y))) =
      ∫ y in start..t, factor y * (speed y * Phi M f d y) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [mul_left_comm (speed t),mul_left_comm (speed t),← mul_assoc (speed t),
      speed_horizon ht.1.le,one_mul]
  rw [mul_add,mul_add,mul_add,hi,mul_left_comm (speed t) (factor t),mul_sub,
    ← mul_assoc (speed t) (horizon t),speed_horizon ht.1.le,one_mul,
    ← mul_assoc (speed t) (horizon t),speed_horizon ht.1.le,one_mul] at h
  exact h.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub he le_rfl) (factor_strict ht.1.le).le)
    le_rfl) le_rfl) (ordered_losses M hn hp hf hd ht' (factor_weight t)))

theorem normalize_ordered {g p F : ℝ} {u v : ℝ → ℝ} (ht : t ∈ Icc start 1)
    (hu : FiniteInt u) (hv : FiniteInt v)
    (h : (1 - prob t) * F ≤ factor t * (g - p) + horizon t * p +
        (∫ s in start..t, factor s * v s) +
        ∫ s in start..t, factor s * (u s - (1 - prob t) * F)) :
    (1 - prob t) * (1 / factor t + prob t) * F ≤
      g + (∫ s in start..t, factor s / factor t * (u s + v s)) -
        (1 - horizon t / factor t) * p := by
  have hm := on_tail le_rfl ht.1 ht.2
  have hc := (factor_cont.intervalIntegrable start t (μ:=volume))
  have hi := (hu.mono_set hm).continuousOn_mul factor_cont.continuousOn
  have hj := (hv.mono_set hm).continuousOn_mul factor_cont.continuousOn
  have he : (∫ s in start..t, factor s / factor t * (u s + v s)) =
      ((∫ s in start..t, factor s * u s) + ∫ s in start..t, factor s * v s) / factor t := by
    rw [← intervalIntegral.integral_add hi hj,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring
  have hr : (∫ s in start..t, factor s * (u s - (1 - prob t) * F)) =
      (∫ s in start..t, factor s * u s) - prob t * factor t * ((1 - prob t) * F) := by
    simp only [mul_sub (factor _)]
    rw [intervalIntegral.integral_sub hi (hc.mul_const _),intervalIntegral.integral_mul_const,
      factor_integral ht]
  rw [hr] at h
  rw [he]
  have hpos := factor_strict ht.1
  field_simp
  linarith only [h]

/-- Part (a) of the forecast estimates for the general matroid replay. -/
theorem ordered_forecast (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    ∀ᵐ t ∂window, orderedForecast (profile M f O d) (f O) t := by
  filter_upwards [interior,aug_weighted M hn hp hf hd ho] with t ht h
  have hi := inputs M hn hp hf hd ho
  unfold orderedForecast
  simp only [profile_potential]
  exact normalize_ordered (u:=fun s => deriv (N M f d) s + V M f d s)
    (v:=fun s => speed s * Phi M f d s) (Ioo_subset_Icc_self ht)
    (hi.n.add (V_int M d hf)) (hi.phi.continuousOn_mul speed_cont) h

theorem estimates_of_thinning (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (hthin : ∀ᵐ t ∂window, switchTime ≤ t → thinnedForecast (profile M f O d) (f O) t)
    (h₆₅ : ∀ᵐ t ∂window, freeze ≤ t → sampleForecast (profile M f O d) (f O) Kind.sample650 t)
    (h₇₅ : ∀ᵐ t ∂window, 3/4 ≤ t → sampleForecast (profile M f O d) (f O) Kind.sample750 t) :
    Estimates M f O d := by
  apply estimates_of_forecasts M hn hp hf hd ho
  filter_upwards [ordered_forecast M hn hp hf hd ho,hthin,h₆₅,h₇₅] with t h i j k
  exact ⟨h,i,j,k⟩

end
end Secretary.General.Forecast.Rings
