import Secretary.RingEntryOperator

/-! Jointly measurable gap averages with variable endpoints, initial
births and continuations. The choice of label for a fresh row disappears
from the averaged operator. -/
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

open Master.History (Observes StateTest Path batch_meas)
open Residual (birthLaw)
variable (S : Items n) (q : State n) (e : Fin n)
variable {Ω : Type} [MeasurableSpace Ω] {s t : Ω → ℝ} {b : Ω → RaceRow n}
    {g : Ω → RaceRow n → ℝ}

theorem meanRow_meas {G : Ω → RaceRow n → ℝ}
    (hm : Measurable (fun p : Ω × RaceRow n => G p.1 p.2)) :
    Measurable (fun w => ∫ u, G w u ∂birthLaw n) :=
  (hm.stronglyMeasurable.integral_prod_right' (ν:=birthLaw n)).measurable

theorem variableRowTest_meas (hb : Measurable b) (hs : Measurable s)
    (hg : Measurable (Function.uncurry g)) (V : Items n) :
    Measurable (fun w => rowTest M f S q (b w) (s w) (g w) V) := by
  apply meanRow_meas
  have hm : Measurable (fun p : Ω × RaceRow n => frozenRow M f S q (b p.1) (s p.1) p.2) :=
    Measurable.ite (measurableSet_lt (hs.comp measurable_fst) measurable_const)
      (batch_meas _ (hb.comp measurable_fst) (hs.comp measurable_fst) measurable_const
        measurable_snd) (hb.comp measurable_fst)
  exact hg.comp (measurable_fst.prodMk ((retain_meas V).comp hm))

theorem variableLate_meas {U : Ω → Items n → ℝ} (h : ∀ V, Measurable (fun w => U w V))
    (hs : Measurable s) (ht : Measurable t) (V : Items n) :
    Measurable (fun w => lateAverage M f q e (U w) (List.finRange n) V (s w) (t w)) := by
  apply meanRow_meas
  apply meanRow_meas
  let p := fun z : (Ω × RaceRow n) × RaceRow n => z.1.1
  have hp : Measurable p := measurable_fst.fst
  exact Arrival.select_real _
    (raceLoop_meas M f q e measurable_fst.snd measurable_snd (ht.comp hp) (hs.comp hp)
      (List.finRange n) V) (fun W z => U (p z) W) (fun W => (h W).comp hp)

theorem variableGap_meas (hb : Measurable b) (hs : Measurable s) (ht : Measurable t)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun w => gapAverage M f S q (b w) (s w) e (t w) (g w)) := by
  apply Measurable.ite (measurableSet_lt ht measurable_const)
  · apply meanRow_meas
    exact hg.comp (measurable_fst.prodMk ((project_meas S).comp (batch_meas _
      (hb.comp measurable_fst) (hs.comp measurable_fst) (ht.comp measurable_fst) measurable_snd)))
  exact Arrival.select_real _ (frozenVisible_meas S hb (measurable_const (a:=freeze)))
    (fun V w => lateAverage M f q e (rowTest M f S q (b w) (s w) (g w))
      (List.finRange n) V (max (s w) freeze) (t w))
    (variableLate_meas M f q e (variableRowTest_meas M f S q hb hs hg)
      (hs.max measurable_const) ht)

def waitTest (s t : ℝ) (X : StateTest n) : StateTest n :=
  fun c l => gapAverage M f S (closeLog f (∅,∅) l) c s e t (fun d => X d l)

theorem waitTest_meas {l : Ω → Calendar.Log n} (hb : Measurable b) (hs : Measurable s)
    (ht : Measurable t) (hl : Path l) {X : Ω → StateTest n}
    (hx : Measurable (fun p : Ω × RaceRow n => X p.1 p.2 (l p.1))) :
    Measurable (fun w => waitTest M f S e (s w) (t w) (X w) (b w) (l w)) := by
  obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
  simp only [waitTest,hq]
  exact variableGap_meas M f S q e hb hs ht (g:=fun w d => X w d (l w)) hx

theorem gapAverage_bound {X : RaceRow n → ℝ} {B : ℝ} (h : ∀ c, ‖X c‖ ≤ B)
    (b : RaceRow n) (s t : ℝ) : ‖gapAverage M f S q b s e t X‖ ≤ B := by
  unfold gapAverage
  split
  · exact Master.mean_norm fun _ => h _
  · exact Master.mean_norm fun _ => Master.mean_norm fun _ => Master.mean_norm fun _ => h _

theorem waitTest_obs (s t : ℝ) {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Observes B (waitTest M f S e s t X) := by
  refine ⟨?_,fun b l => gapAverage_bound M f S _ e (fun _ => h.2 _ l) b s t⟩
  intro Ω _ b l hb hl
  exact waitTest_meas M f S e hb measurable_const measurable_const hl (X:=fun _ => X)
    (h.1 measurable_snd (hl.comp measurable_fst))

theorem waitTest_label (j : Fin n) {s t : ℝ} (ht : s ≤ t) (X : StateTest n) :
    waitTest M f S e s t X = waitTest M f S j s t X := by
  funext c l
  simp only [waitTest,gapAverage]
  split
  · rfl
  next h =>
    have hh := max_le ht (le_of_not_gt h)
    rw [lateAverage_eq M f _ e _ (List.nodup_finRange n) _ hh,
      lateAverage_eq M f _ j _ (List.nodup_finRange n) _ hh]

end
end Secretary.General.Forecast.Rings
