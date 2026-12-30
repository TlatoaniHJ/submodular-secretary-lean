import Secretary.RingSignedFee

/-! Test the whole purchase log with births fixed. The fee for a
ring is the change of the test when that ring causes a purchase. -/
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

open Master.History (Path)
abbrev LogTest {n : ℕ} := @Master.History.Test n

variable (b : RaceRow n) (φ : Calendar.Log n → ℝ) (t : ℝ)

def logJump (i : Fin n) (l : Calendar.Log n) :=
  if proposes M f Finset.univ b t i l then φ (l ++ [(t,i)]) - φ l else 0

def logDrift (l : Calendar.Log n) :=
  ∑ i, speed t * logJump M f b φ t i l

def pinnedMean :=
  ∫ z, φ (replayLog M f (pinned b z) t) ∂joint n

def logFee : Fee n := fun i z y =>
  logJump M f b φ (min y 1) i (replayLog M f (pinned b z) (min y 1))

variable {φ} {B : ℝ} {Ω : Type} [MeasurableSpace Ω] {L : Ω → Calendar.Log n}
    {y : Ω → ℝ} {w : Ω → Seeds n}

theorem variableLog_meas (hw : Measurable w) (hy : Measurable y) (hu : ∀ u, y u ≤ 1)
    (Y : Ω → Calendar.Log n → ℝ)
    (h : ∀ l : Ω → Calendar.Log n, Path l → Measurable (fun u => Y u (l u))) :
    Measurable (fun u => Y u (replayLog M f (w u) (y u))) :=
  along (f:=fun u l => Y u (recordSlots M f (w u) (∅,∅) l))
    (variableSchedule_meas hw hy hu) (fun l => variableSlots_meas M f _ l hw Y h)

theorem proposes_meas (i : Fin n) (hy : Measurable y) (hl : Path L) :
    MeasurableSet {u | proposes M f Finset.univ b (y u) i (L u)} := by
  obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
  simp only [proposes,hq]
  exact measurableSet_setOfPred.mpr ((measurable_of_countable
    (fun S => i ∈ choices M f S q)).comp (frozenVisible_meas Finset.univ measurable_const hy))

theorem logJump_meas (i : Fin n) (h : LogTest B φ) (hy : Measurable y) (hl : Path L) :
    Measurable (fun u => logJump M f b φ (y u) i (L u)) :=
  Measurable.ite (proposes_meas M f b i hy hl)
    ((h.1 (hl.append i hy)).sub (h.1 hl)) measurable_const

theorem logJump_bound (i : Fin n) (h : LogTest B φ) (l : Calendar.Log n) :
    ‖logJump M f b φ t i l‖ ≤ B+B := by
  rw [logJump]
  split
  · exact (norm_sub_le _ _).trans (add_le_add (h.2 _) (h.2 _))
  have hp := (norm_nonneg _).trans (h.2 [])
  rw [norm_zero]
  exact add_nonneg hp hp

theorem logFee_meas (h : LogTest B φ) (i : Fin n) :
    Measurable (Function.uncurry (logFee M f b φ i)) :=
  variableLog_meas M f (pinned_meas (measurable_const (a:=b)) measurable_fst)
    (measurable_snd.min (measurable_const (a:=(1:ℝ)))) (fun _ => min_le_right _ _)
    (fun p => logJump M f b φ (min p.2 1) i)
    (fun _ hl => logJump_meas M f b i h (measurable_snd.min measurable_const) hl)

theorem pinned_int (h : LogTest B φ) :
    Integrable (fun z => φ (replayLog M f (pinned b z) t)) (joint n) :=
  Master.bounded ((replayLog_meas M f t (fun _ => φ) (fun _ hl => h.1 hl)).comp
    (pinned_meas measurable_const measurable_id)) (fun _ => h.2 _)

theorem pinned_bound (h : LogTest B φ) : ‖pinnedMean M f b φ t‖ ≤ B :=
  Master.mean_norm (fun _ => h.2 _)

end
end Secretary.General.Forecast.Rings
