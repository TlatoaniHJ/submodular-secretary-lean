import Secretary.StopContinuity

/-! Uniform integrable bounds for the drift and the jumps. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


/-- A bounded statistic of the list of stops, differentiable between
events in logarithmic time. Both ordinary and refined calendar columns
satisfy these conditions. -/
structure Observation (k : ℕ) where
  read : List Stop → ℝ → ℝ
  rate : List Stop → ℝ → ℝ
  bounded : ∀ l t, read l t ∈ Icc (0:ℝ) 1
  rate_bound : ∀ l t, ‖rate l t‖ ≤ k
  measured : ∀ {Ω : Type} [MeasurableSpace Ω] {l : Ω → List Stop} {t : Ω → ℝ},
    Measurable l → Measurable t → Measurable (fun w => read (l w) (t w))
  rate_measured : ∀ {Ω : Type} [MeasurableSpace Ω] {l : Ω → List Stop} {t : Ω → ℝ},
    Measurable l → Measurable t → Measurable (fun w => rate (l w) (t w))
  integral : ∀ (l : List Stop) {a b : ℝ}, 0 < a → a ≤ b → (∀ e ∈ l, e.time ≤ a) →
    (∫ t in a..b, rate l t / t) = read l b - read l a

theorem aging_bound (i : Slot k) (l : List Stop) (t : ℝ) : ‖aging (sampleRow k l t) i‖ ≤ k := by
  have hb (c : ℕ) (hc : c ≤ k) (j : Slot k) :
      (c:ℝ) * sampleRow k l t j ∈ Icc (0:ℝ) k := by
    obtain ⟨ha, hb⟩ := sampleRow_bounds k l t j
    exact ⟨mul_nonneg (by positivity) ha, (mul_le_of_le_one_right
      (Nat.cast_nonneg c) hb).trans (by exact_mod_cast hc)⟩
  obtain ⟨h₁,h₂⟩ := hb (i.2.val-1-1) (by omega) (i.1,before i.2)
  obtain ⟨h₃,h₄⟩ := hb (i.2.val-1) (by omega) i
  rw [Real.norm_eq_abs,abs_le]
  simp only [aging,countDrift,rowAt]
  constructor <;> linarith

def ordinaryObservation (j : Slot k) : Observation k where
  read l t := sampleRow k l t j
  rate l t := aging (sampleRow k l t) j
  bounded l t := sampleRow_bounds k l t j
  rate_bound := aging_bound j
  measured hl ht := sampleRow_meas k hl ht j
  rate_measured hl ht := by
    have hm := sampleRow_meas k hl ht
    exact ((hm (j.1,before j.2)).const_mul _).sub ((hm j).const_mul _)
  integral l _ _ ha hab hl := sampleRow_ftc k l j ha hab hl

variable (p : Plan k) (i : Observation k)

def upto (w : Events ℝ) (t : ℝ) := picks p (w.filter (fun e => e.1 ≤ t))

def drift (w : Events ℝ) (t : ℝ) := i.rate (upto p w t) t / t

def jump (l : List Stop) (e : ℝ × ℝ) :=
  i.read (visit p l e) e.1 - i.read l e.1

def charge (a b : ℝ) (w : Events ℝ) (e : ℝ × ℝ) :=
  if e.1 ∈ Ioc a b then jump p i (picks p w) e else 0

variable {Ω : Type} [MeasurableSpace Ω] {w : Ω → Events ℝ} {t : Ω → ℝ}

theorem drift_meas (hw : Measurable w) (ht : Measurable t) :
    Measurable (fun ω => drift p i (w ω) (t ω)) := by
  have hu : Measurable (fun ω => upto p (w ω) (t ω)) :=
    picks_meas p (select_meas hw (fun ω e => e.1 ≤ t ω)
      (fun _ he => measurableSet_le he.fst ht))
  exact (i.rate_measured hu ht).div ht

theorem jump_meas {v : Ω → List Stop} {e : Ω → ℝ × ℝ} (hv : Measurable v)
    (he : Measurable e) : Measurable (fun ω => jump p i (v ω) (e ω)) :=
  (i.measured (visit_meas p hv he) he.fst).sub (i.measured hv he.fst)

theorem charge_meas (a b : ℝ) : Measurable (Function.uncurry (charge p i a b)) :=
  Measurable.ite (measurable_snd.fst measurableSet_Ioc)
    (jump_meas p i (picks_meas p measurable_fst) measurable_snd) measurable_const

theorem jump_bound (l : List Stop) (e : ℝ × ℝ) : ‖jump p i l e‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le,jump]
  have h₁ := i.bounded (visit p l e) e.1
  have h₂ := i.bounded l e.1
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem charge_bound (a b : ℝ) (w : Events ℝ) (e : ℝ × ℝ) : ‖charge p i a b w e‖ ≤ 1 := by
  unfold charge
  split
  · exact jump_bound p i _ _
  · simp

theorem drift_bound (w : Events ℝ) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    ‖drift p i w t‖ ≤ k / a := by
  rw [drift,norm_div,Real.norm_of_nonneg (ha.le.trans ht)]
  exact div_le_div₀ (by positivity) (i.rate_bound _ _) ha ht

theorem drift_integrable (w : Events ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (drift p i w) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound (drift_meas p i measurable_const measurable_id).aestronglyMeasurable
    (k/a) ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => drift_bound p i w ha h.1.le)

end
end Secretary.RankStop
