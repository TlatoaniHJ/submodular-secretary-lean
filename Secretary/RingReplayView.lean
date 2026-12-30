import Secretary.RingReplayLog

/-! Common observations of the arrived set, projected birth vector
and purchase log. Initial and terminal values for the clock replay. -/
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

open Master.History (Observes StateTest Path)
open Residual (birthLaw unitBirth)

abbrev FullTest (n : ℕ) := Items n → StateTest n

def Reads (B : ℝ) (X : FullTest n) := ∀ S, Observes B (X S)

def arrived (b : RaceRow n) (t : ℝ) :=
  Finset.univ.filter (fun i => b i ≤ t)

theorem arrived_iff {b : RaceRow n} {t : ℝ} {i : Fin n} :
    i ∈ arrived b t ↔ b i ≤ t := by simp [arrived]

theorem arrived_meas {Ω : Type} [MeasurableSpace Ω] {b : Ω → RaceRow n}
    {t : Ω → ℝ} (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun w => arrived (b w) (t w)) := by
  refine measurable_finset_iff.mpr fun i => ?_
  simp only [arrived_iff]
  exact measurableSet_setOfPred.mp (measurableSet_le ((measurable_pi_apply i).comp hb) ht)

theorem seedBirths_law (n : ℕ) :
    MeasurePreserving seedBirths (joint n) (birthLaw n) :=
  measurePreserving_pi (fun _ : Fin n => law) (fun _ => unitBirth)
    (f:=fun _ => Prod.fst) (fun _ => measurePreserving_fst)

def replayView (t : ℝ) (X : FullTest n) (z : Seeds n) :=
  let b := seedBirths z
  let S := arrived b t
  X S (projectBirths S b) (replayLog M f z t)

def replayLaw (t : ℝ) (X : FullTest n) := ∫ z, replayView M f t X z ∂joint n

def sampleView (X : FullTest n) (b : RaceRow n) :=
  X (arrived b start) (projectBirths (arrived b start) b) []

def terminal : FullTest n := fun _ => logPay f

variable {B : ℝ} {X : FullTest n}

theorem replayView_meas (t : ℝ) (h : Reads B X) : Measurable (replayView M f t X) := by
  apply Arrival.select_real _ (arrived_meas seedBirths_meas (measurable_const (a:=t)))
    (fun S z => X S (projectBirths S (seedBirths z)) (replayLog M f z t))
  intro S
  exact replayLog_meas M f t (fun z => X S (projectBirths S (seedBirths z)))
    (fun _ hl => (h S).1 ((project_meas S).comp seedBirths_meas) hl)

theorem replayView_int (t : ℝ) (h : Reads B X) :
    Integrable (replayView M f t X) (joint n) :=
  Master.bounded (replayView_meas M f t h) (fun _ => (h _).2 _ _)

theorem replayLaw_bound (t : ℝ) (h : Reads B X) : ‖replayLaw M f t X‖ ≤ B :=
  Master.mean_norm (fun _ => (h _).2 _ _)

theorem sampleView_meas (h : Reads B X) : Measurable (sampleView X) :=
  Arrival.select_real _ (arrived_meas measurable_id (measurable_const (a:=start)))
    (fun S b => X S (projectBirths S b) [])
    (fun S => (h S).1 (project_meas S) .nil)

theorem replayLaw_start (h : Reads B X) :
    replayLaw M f start X = ∫ b, sampleView X b ∂birthLaw n := by
  have hm := seedBirths_law n
  have hh := integral_map (μ:=joint n) hm.measurable.aemeasurable (sampleView_meas h).aestronglyMeasurable
  rw [hm.map_eq] at hh
  rw [hh]
  simp only [replayLaw,replayView,replayLog,schedule_start,recordSlots,sampleView]

theorem terminal_reads : ∃ B, Reads B (terminal f) := by
  obtain ⟨B,h⟩ := logPay_obs f
  exact ⟨B,fun _ => h⟩

theorem replayLaw_terminal (t : ℝ) : replayLaw M f t (terminal f) = G M f t := by
  simp only [replayLaw,replayView,terminal,logPay,replayLog_state,G,reward]

end
end Secretary.General.Forecast.Rings
