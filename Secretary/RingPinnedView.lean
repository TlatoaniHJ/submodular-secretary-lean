import Secretary.RingPinnedProposal

/-! Disintegrate the replay by the independent uniform birth
coordinates. Only the Poisson clocks remain random in a pinned view. -/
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

open Residual (birthLaw unitBirth)
variable (b : RaceRow n) (t : ℝ) (X : FullTest n)

def readAt (l : Calendar.Log n) := X (arrived b t) (projectBirths (arrived b t) b) l

def pinnedView := pinnedMean M f b (readAt b t X) t

theorem pinned_law (n : ℕ) :
    MeasurePreserving (Function.uncurry (pinned (n:=n))) ((birthLaw n).prod (joint n)) (joint n) := by
  have hm := measurePreserving_pi (fun _ : Fin n => law) (fun _ => clockLaw)
    (f:=fun _ => Prod.snd) (fun _ => measurePreserving_snd)
  exact (measurePreserving_arrowProdEquivProdArrow ℝ Clock (Fin n)
      (fun _ => unitBirth) (fun _ => clockLaw)).symm.comp ((MeasurePreserving.id (birthLaw n)).prod hm)

variable {b t X} {B : ℝ}

theorem readAt_test (b : RaceRow n) (t : ℝ) (h : Reads B X) : LogTest B (readAt b t X) :=
  ⟨fun hl => (h _).1 measurable_const hl,fun _ => (h _).2 _ _⟩

theorem pinnedView_meas {Ω : Type} [MeasurableSpace Ω] {c : Ω → RaceRow n}
    {s : Ω → ℝ} {Y : Ω → FullTest n} (hc : Measurable c) (hs : Measurable s)
    (hu : ∀ w, s w ≤ 1) (h : ∀ S, TestFamily (fun w => Y w S)) :
    Measurable (fun w => pinnedView M f (c w) (s w) (Y w)) := by
  have hh (S) : TestFamily (fun p : Ω × Seeds n => Y p.1 S) := fun hp hb hl => h S hp.fst hb hl
  have hm := variableReplay_meas M f (Y:=fun p : Ω × Seeds n => Y p.1)
    (pinned_meas (hc.comp measurable_fst) measurable_snd) (hs.comp measurable_fst)
    (fun p => hu p.1) hh
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=joint n)).measurable

theorem pinnedView_int (t : ℝ) (h : Reads B X) :
    Integrable (fun b => pinnedView M f b t X) (birthLaw n) :=
  ((pinned_law n).integrable_comp_of_integrable (replayView_int M f t h)).integral_prod_left

theorem replayLaw_pinned (t : ℝ) (h : Reads B X) :
    replayLaw M f t X = ∫ b, pinnedView M f b t X ∂birthLaw n := by
  have hm := pinned_law n
  have he := integral_map (μ:=(birthLaw n).prod (joint n)) hm.measurable.aemeasurable
    (replayView_meas M f t h).aestronglyMeasurable
  rw [hm.map_eq] at he
  exact he.trans (integral_prod _ (hm.integrable_comp_of_integrable (replayView_int M f t h)))

end
end Secretary.General.Forecast.Rings
