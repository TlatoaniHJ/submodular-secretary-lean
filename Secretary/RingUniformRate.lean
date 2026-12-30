import Secretary.RingUniformFee

/-! Rate of the full one-mark loss in the uniform part of the
thinning process. -/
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

variable (O : Items n) (d : Fin n → ℝ)

def uniformRate (t s : ℝ) :=
  ∑ c, feeRate (assess M f O (uniformFee M f O d) t) c s

theorem uniformRate_int (t : ℝ) : FiniteInt (uniformRate M f O d t) := by
  exact (IntervalIntegrable.sum Finset.univ
    (fun c _ => (uniformFee_bounded M f O d t).rate_int c)).congr fun _ _ => Finset.sum_apply ..

variable {O d f} {s t u : ℝ}

theorem uniformRate_sum (hf : Submodular f) (hd : Caps f O d) (hs : s ∈ Icc start 1) (t : ℝ) :
    uniformRate M f O d t s ≤ speed s *
      ((∫ z, readTest M f O s t (uniformTest M f O d) z ∂joint n) +
        ((∫ z, readTest M f O s t (gapTotal M f O d) z ∂joint n) +
          ∫ z, readTest M f O s t (slopeTotal M f O d) z ∂joint n)) := by
  have hi (c) := (uniformFee_bounded M f O d t).mark_int c s
  have hu := readTest_int M f O s t (uniformTest M f O d)
  have hg := readTest_int M f O s t (gapTotal M f O d)
  have hp := readTest_int M f O s t (slopeTotal M f O d)
  unfold uniformRate feeRate
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun c _ => hi c),
    ← integral_add hg hp,← integral_add hu (hg.fun_add hp)]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_finsetSum _ (fun c _ => hi c))
    (hu.fun_add (hg.fun_add hp)) ?_) (speed_positive hs.1).le
  intro z
  simp only [assess,stateAt_eq M f _ hs.2,uniformFee]
  exact uniformFee_sum M hf hd (replay_valid M f s z).1 (replay_valid M f s z).2 _

theorem uniformRate_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hu : freeze ≤ u) (ht : t ≤ 1) :
    ∀ᵐ s ∂window, u ≤ s → s ≤ t →
      speed t * uniformRate M f O d t s ≤ (speed s - 1) * thinMean M f O d u t s +
        (deriv (N M f d) s + deriv (G M f) s) := by
  filter_upwards [interior,gap_rate M hn hf hd t,slope_rate M hn hf hd hu ht] with s hs hg hp
  intro hus hst
  have h := mul_le_mul_of_nonneg_left (uniformRate_sum M hf hd (Ioo_subset_Icc_self hs) t)
    (speed_positive (hs.1.le.trans hst)).le
  rw [mul_add,mul_add (speed s),mul_add,mul_add (speed t) (speed s * _),
    mul_left_comm (speed t) (speed s),← uniformMean_eq M hf hd hu hus hst ht] at h
  linarith only [h,hg (hu.trans hus) hst,hp hus hst]

end
end Secretary.General.Forecast.Rings
