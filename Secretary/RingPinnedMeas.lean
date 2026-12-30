import Secretary.RingPinnedGap

/-! Joint measurability and uniform bounds for the two drift
observations, with the birth vector and time both variable. -/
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

open Master.History (Path update_meas)
variable {X : FullTest n} {B : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {c d : Ω → RaceRow n} {s : Ω → ℝ} {l : Ω → Calendar.Log n}

theorem variablePurchase_meas (hc : Measurable c) (hd : Measurable d) (hs : Measurable s)
    (hl : Path l) (h : Reads B X) (e : Fin n) :
    Measurable (fun w => if proposes M f Finset.univ (c w) (s w) e (l w) then
      readAt (c w) (s w) X (l w ++ [(s w,e)]) -
        X (arrived (c w) (s w)) (projectBirths (arrived (c w) (s w)) (d w)) (l w) else 0) := by
  obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
  have hp : MeasurableSet {w | proposes M f Finset.univ (c w) (s w) e (l w)} := by
    simp only [proposes,hq]
    exact measurableSet_setOfPred.mpr ((measurable_of_countable
      (fun S => e ∈ choices M f S q)).comp (frozenVisible_meas Finset.univ hc hs))
  refine Measurable.ite hp ?_ measurable_const
  exact Arrival.select_real _ (arrived_meas hc hs) (fun S w =>
    X S (projectBirths S (c w)) (l w ++ [(s w,e)]) - X S (projectBirths S (d w)) (l w))
    (fun S => ((h S).1 ((project_meas S).comp hc) (hl.append e hs)).sub
      ((h S).1 ((project_meas S).comp hd) hl))

theorem pinnedDrift_meas (hc : Measurable c) (hs : Measurable s)
    (hu : ∀ w, s w ≤ 1) (h : Reads B X) :
    Measurable (fun w => pinnedDrift M f (c w) X (s w)) := by
  have hb := hc.comp (show Measurable (fun p : Ω × Seeds n => p.1) from measurable_fst)
  have ht := hs.comp (show Measurable (fun p : Ω × Seeds n => p.1) from measurable_fst)
  have hm := variableLog_meas M f (pinned_meas hb measurable_snd) ht (fun p => hu p.1)
    (fun p => logDrift M f (c p.1) (readAt (c p.1) (s p.1) X) (s p.1))
    (fun _ hl => Finset.measurable_sum _ fun i _ =>
      (ht.min measurable_const).inv.mul (variablePurchase_meas M f hb hb ht hl h i))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=joint n)).measurable

theorem buyMean_meas (hc : Measurable c) (hs : Measurable s)
    (hu : ∀ w, s w ≤ 1) (h : Reads B X) (e : Fin n) :
    Measurable (fun w => buyMean M f e (s w) X (c w)) := by
  have hb := hc.comp (show Measurable (fun p : Ω × Seeds n => p.1) from measurable_fst)
  have ht := hs.comp (show Measurable (fun p : Ω × Seeds n => p.1) from measurable_fst)
  have hm := variableLog_meas M f (pinned_meas hb measurable_snd) ht (fun p => hu p.1)
    (fun p => liveBuy M f (arrived (c p.1) (s p.1)) (c p.1) (s p.1) e (X (arrived (c p.1) (s p.1))))
    (fun _ hl => variablePurchase_meas M f hb (update_meas hb e ht) ht hl h e)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=joint n)).measurable

variable (b : RaceRow n) {t : ℝ}

theorem pinnedDrift_bound (ht : start ≤ t) (h : Reads B X) :
    ‖pinnedDrift M f b X t‖ ≤ logBound n * B :=
  pinned_bound M f b t (logDrift_test M f b ht (readAt_test b t h))

theorem buyMean_bound (t : ℝ) (h : Reads B X) (e : Fin n) :
    ‖buyMean M f e t X b‖ ≤ B+B :=
  pinned_bound M f b t (liveBuy_test M f _ _ _ _ (h _))

theorem pinnedDrift_int (ht : t ∈ Icc start 1) (h : Reads B X) :
    IntervalIntegrable (pinnedDrift M f b X) volume start t := by
  have hm : Measurable (fun s : ℝ => pinnedDrift M f b X (min s 1)) :=
    pinnedDrift_meas M f measurable_const (measurable_id.min measurable_const)
      (fun _ => min_le_right _ _) h
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  refine (integrableOn_congr_fun (g:=fun s => pinnedDrift M f b X (min s 1)) ?_ measurableSet_Icc).mpr ?_
  · intro s hs
    dsimp only
    rw [min_eq_left (hs.2.trans ht.2)]
  refine (integrable_const (logBound n * B)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact pinnedDrift_bound M f b (le_min hs.1 span) h

end
end Secretary.General.Forecast.Rings
