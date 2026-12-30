import Secretary.StopEquation

/-! Expected rows of a random stop list. At time one the last
column sums to the expected generic guarantee. -/
open MeasureTheory Set SubmodularSecretary
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (L : ℝ → Ω → List Stop)

def rowMean (k : ℕ) (t : ℝ) (i : Slot k) :=
  ∫ ω, sampleRow k (L t ω) t i ∂μ

theorem rowMean_nonneg (k : ℕ) (t : ℝ) : 0 ≤ rowMean μ L k t :=
  fun i => integral_nonneg (fun ω => (sampleRow_bounds k (L t ω) t i).1)

theorem rowMean_start [IsProbabilityMeasure μ] (k : ℕ) {Q : ℕ} (hQ : 0 < Q)
    {a : ℝ} (h : ∀ᵐ ω ∂μ, L a ω = []) :
    rowMean μ L k a = vector Q (gridStart Q) := by
  ext i
  refine Eq.trans (integral_congr_ae (g := fun _ => vector Q (gridStart Q) i) ?_) (by simp)
  filter_upwards [h] with ω hω
  simp [hω,sampleRow_start k a hQ]

theorem rowMean_terminal (hk : 0 < k) (hlen : ∀ᵐ ω ∂μ, (L 1 ω).length ≤ k)
    (hi : ∀ i, Integrable (fun ω => sampleRow k (L 1 ω) 1 i) μ) :
    (∑ j : Row k, rowMean μ L k 1 (j,lastColumn k)) = ∫ ω, scheduleScalar (L 1 ω) k ∂μ := by
  unfold rowMean
  rw [← integral_finsetSum _ (fun j _ => hi (j,lastColumn k))]
  apply integral_congr_ae
  filter_upwards [hlen] with ω hω
  exact sampleRow_sum hk _ hω

theorem scheduleScalar_integrable (hk : 0 < k) (hlen : ∀ᵐ ω ∂μ, (L 1 ω).length ≤ k)
    (hi : ∀ i, Integrable (fun ω => sampleRow k (L 1 ω) 1 i) μ) :
    Integrable (fun ω => scheduleScalar (L 1 ω) k) μ := by
  apply (integrable_finsetSum Finset.univ (fun j _ => hi (j,lastColumn k))).congr
  filter_upwards [hlen] with ω hω
  exact sampleRow_sum hk _ hω

theorem scheduleMean_lower (hk : 0 < k) (hlen : ∀ᵐ ω ∂μ, (L 1 ω).length ≤ k)
    (hi : ∀ i, Integrable (fun ω => sampleRow k (L 1 ω) 1 i) μ)
    (hl : ∀ᵐ ω ∂μ, Chronological (L 1 ω))
    {n : ℕ} {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    (hv : Integrable (fun ω => scheduleValue f (L 1 ω)) μ)
    {O : Items n} (ho : O.card = k) :
    (∑ j : Row k, rowMean μ L k 1 (j,lastColumn k)) * f O ≤
      ∫ ω, scheduleValue f (L 1 ω) ∂μ := by
  rw [rowMean_terminal μ L hk hlen hi, ← integral_mul_const]
  apply integral_mono_ae ((scheduleScalar_integrable μ L hk hlen hi).mul_const _) hv
  filter_upwards [hl] with ω hω
  exact schedule_generic f _ _ O ho hn hf (Finset.card_pos.mp (by omega)) hω


end
end Secretary.RankStop
