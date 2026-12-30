import Secretary.StopValueMeas

/-! Fundamental theorem of calculus between consecutive calendar events. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


theorem curve_continuous (l : List Stop) (g : (ℝ → ℕ) → ℝ) (hg : depends l g) (c : ℕ)
    {a b : ℝ} (ha : 0 < a) (hl : ∀ e ∈ l, e.time ≤ a) :
    ContinuousOn (fun t => curve g t c) (Icc a b) := by
  have ht : ∀ t ∈ Icc a b, t ≠ 0 := fun t h => (ha.trans_le h.1).ne'
  apply ContinuousOn.congr (f := fun t => binomial (a / t) c (curve g a))
  · unfold binomial
    fun_prop (disch := exact ht)
  exact fun _ h => curve_split l g hg c ha h.1 hl

theorem sampleRow_continuous (k : ℕ) (l : List Stop) (i : Slot k) {a b : ℝ}
    (ha : 0 < a) (hl : ∀ e ∈ l, e.time ≤ a) :
    ContinuousOn (fun t => sampleRow k l t i) (Icc a b) := by
  unfold sampleRow readColumn
  split_ifs
  all_goals try exact continuousOn_const
  unfold normalized moments
  refine continuousOn_const.mul ?_
  exact (curve_continuous l _ (position_depends k (plain k) l Prod.snd) _ ha hl)

theorem sampleRow_ftc (k : ℕ) (l : List Stop) (i : Slot k) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hl : ∀ e ∈ l, e.time ≤ a) :
    (∫ t in a..b, aging (sampleRow k l t) i / t) =
      sampleRow k l b i - sampleRow k l a i := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (sampleRow_continuous k l i ha hl) (fun t h =>
      sampleRow_deriv k l i (ha.trans h.1) (fun e he => (hl e he).trans_lt h.1)) ?_
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine ContinuousOn.div ?_ continuousOn_id (fun t h => (ha.trans_le h.1).ne')
  exact (continuousOn_const.mul (sampleRow_continuous k l (i.1,before i.2) ha hl)).sub
    (continuousOn_const.mul (sampleRow_continuous k l i ha hl))

end
end Secretary.RankStop
