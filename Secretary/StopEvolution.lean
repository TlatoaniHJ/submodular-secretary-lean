import Secretary.StopMeanRows

/-! From integrated pathwise rates to the generic ratio for a random
schedule. The hypotheses refer to the schedule and hold independently
of the objective. The construction of a law satisfying them is separate. -/
open MeasureTheory Set SubmodularSecretary
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (L : ℝ → Ω → List Stop)

def meanChange (r : Row k → ℕ) (i : Slot k) (t : ℝ) : ℝ :=
  (∫ ω, changeRate r t (sampleRow k (L t ω) t) i ∂μ) / t

structure MeanEvolution (k : ℕ) : Prop where
  start : ∀ᵐ ω ∂μ, L (tick (gridSize k) (firstTick k)) ω = []
  finish : ∀ᵐ ω ∂μ, (L 1 ω).length ≤ k ∧ Chronological (L 1 ω)
  integrable : ∀ t i, Integrable (fun ω => sampleRow k (L t ω) t i) μ
  regular : ∀ B, firstTick k ≤ B → B < gridSize k → ∀ i,
    IntervalIntegrable (meanChange μ L (ranks k B) i) volume
      (tick (gridSize k) B) (tick (gridSize k) (B+1))
  balance : ∀ B, firstTick k ≤ B → B < gridSize k → ∀ i,
    ∀ t ∈ Icc (tick (gridSize k) B) (tick (gridSize k) (B+1)),
      rowMean μ L k t i = rowMean μ L k (tick (gridSize k) B) i +
        ∫ s in tick (gridSize k) B..t, meanChange μ L (ranks k B) i s

theorem meanChange_eq (h : MeanEvolution μ L k) (r : Row k → ℕ) (i : Slot k) :
    meanChange μ L r i = cellRate r (rowMean μ L k) i := by
  ext t
  rw [meanChange,rate_integral (h.integrable t)]
  rfl

theorem mean_flow [IsProbabilityMeasure μ] (h : MeanEvolution μ L k) :
    OrdinaryFlow (precision k) (gridSize k) (firstTick k) (ranks k) (rowMean μ L k) := by
  refine ⟨(rowMean_start μ L k (precision_pos k) h.start).symm.le,?_⟩
  intro B ha hb
  apply equation_cell _ (ranks_le k B) hb ((firstTick_bounds k).1.trans_le ha) _
    (fun t _ => rowMean_nonneg μ L k t)
  constructor
  · intro i
    rw [← meanChange_eq μ L h]
    exact h.regular B ha hb i
  · intro i t ht
    rw [← meanChange_eq μ L h]
    exact h.balance B ha hb i t ht

theorem calendar_of_evolution [IsProbabilityMeasure μ]
    (h₁ : 25 ≤ k) (h₂ : k < 92) (h : MeanEvolution μ L k)
    {n : ℕ} {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    (hv : Integrable (fun ω => scheduleValue f (L 1 ω)) μ)
    {O : Items n} (ho : O.card = k) :
    (32337:ℝ)/100000 * f O ≤ ∫ ω, scheduleValue f (L 1 ω) ∂μ := by
  apply (mul_le_mul_of_nonneg_right
    (ordinary_certificate h₁ h₂ (mean_flow μ L h)) (hn O)).trans
  exact scheduleMean_lower μ L (by omega : 0 < k) (h.finish.mono fun _ hω => hω.1)
    (h.integrable 1) (h.finish.mono fun _ hω => hω.2) hn hf hv ho


end
end Secretary.RankStop
