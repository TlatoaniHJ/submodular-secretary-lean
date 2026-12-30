import Secretary.StopCapacity

/-! Measurable bounded densities for the arrival and purchase counts. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)

variable {Ω : Type} [MeasurableSpace Ω] {b : Ω → Fin n → ℝ}
  {v : Ω → List Stop} {t : Ω → ℝ}

theorem absent_meas (hb : Measurable b) :
    Measurable (fun ω => absent x (b ω)) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = x
  · subst i
    simp [absent]
  · simp only [absent,Function.update_of_ne h]
    exact hb.eval

theorem matches_meas (ht : Measurable t) (hb : Measurable b) :
    MeasurableSet {ω | (visible (b ω) (t ω)).erase x = S} :=
  ((measurable_of_countable (fun A : Items n => A.erase x)).comp
    (visible_meas hb ht)) (measurableSet_singleton S)

theorem roomAt_meas (hv : Measurable v) (ht : Measurable t) (hb : Measurable b) :
    Measurable (fun ω => roomAt f S r x (v ω) (t ω) (b ω)) :=
  Measurable.ite (matches_meas S x ht hb)
    (weightAt_meas f (absent_meas x hb) hv [] r) measurable_const

theorem proposedAt_meas (hv : Measurable v) (ht : Measurable t) (hb : Measurable b) :
    MeasurableSet {ω | proposedAt p f S r x (v ω) (t ω) (b ω)} := by
  refine (matches_meas S x ht hb).inter ?_
  exact ((visible_meas hb ht).prodMk (stopRank_meas p hv ht))
    (Set.to_countable {z : Items n × ℕ | x ∈ live f r.toFinset z.1 z.2}).measurableSet

theorem eligible_meas (hv : Measurable v) (ht : Measurable t) :
    MeasurableSet {ω | eligible p (v ω) (t ω)} :=
  (measurableSet_lt measurable_const ht).inter ((measurableSet_le ht measurable_const).inter
    (measurableSet_lt measurable_const (stopRank_meas p hv ht)))

theorem buyAt_meas (hv : Measurable v) (ht : Measurable t) (hb : Measurable b) :
    Measurable (fun ω => buyAt p f S r x (v ω) (t ω) (b ω)) :=
  Measurable.ite ((eligible_meas p hv ht).inter (proposedAt_meas p f S r x hv ht hb))
    ((weightAt_meas f hb hv [] r).div ht) measurable_const

theorem integral_bounded {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ} {C : ℝ}
    (hm : Measurable h) (hb : ∀ ω, h ω ∈ Set.Icc (0:ℝ) C) : Integrable h μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun ω =>
    (Real.norm_of_nonneg (hb ω).1).le.trans (hb ω).2)

end
end Secretary.RankStop
