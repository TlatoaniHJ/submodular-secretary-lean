import Secretary.RingWaitTest

/-! Projecting invisible births commutes with waiting. The arrival
and refresh operators therefore compose on the projected history. -/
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

open Master.History (Observes StateTest batch batch_apply)
variable (S : Items n) (q : State n) (b : RaceRow n) (s : ℝ) (e : Fin n)
    (t : ℝ) (X : RaceRow n → ℝ)

theorem project_batch (G : Items n) (u : RaceRow n) :
    projectBirths S (batch (projectBirths S b) G s t u) =
      projectBirths S (batch b G s t u) := by
  ext i
  have h := congrFun (project_twice S b) i
  rw [project_apply,project_apply S (batch b _ _ _ _),batch_apply,batch_apply]
  split
  · rfl
  · simpa only [project_apply] using h

theorem rowTest_project {V : Items n} (hv : V ⊆ General.visible S b freeze) :
    rowTest M f S q (projectBirths S b) s X V = rowTest M f S q b s X V := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  apply congrArg X
  apply retain_congr
  intro i hi
  have h : projectBirths S b i = b i := by
    rw [project_apply,ite_eq_left (Finset.mem_filter.mp (hv hi))]
  simp only [frozenRow,apply_ite (fun a : RaceRow n => a i),batch_apply,h]

theorem gapAverage_project :
    gapAverage M f S q (projectBirths S b) s e t X = gapAverage M f S q b s e t X := by
  simp only [gapAverage,visible_project]
  split
  · simp only [earlyAverage,readBirths,project_batch]
  · unfold lateAverage
    apply congrArg rowAverage
    funext u v
    exact rowTest_project M f S q b s X (raceLoop_subset ..)

def previousTime (c : RaceRow n) (xs : List (Fin n)) : ℝ :=
  xs.reverseRecOn start fun ys _ _ => max start (nextTime c ys)

variable {M f e} {xs : List (Fin n)} {c : RaceRow n}

theorem retime_previous (hn : Nonnegative f) (hf : Submodular f)
    (c : RaceRow n) (d : Draws n) (hx : xs.Nodup) :
    (cacheAfter M f (retime c d) xs).previous = previousTime c xs := by
  induction xs using List.reverseRecOn with
  | nil => rw [previousTime,List.reverseRecOn_nil]; rfl
  | append_singleton xs i _ =>
    have hh := (List.nodup_append.mp hx).1
    obtain ⟨hseen,h⟩ := execution_sound M f hn hf (retime c d) xs hh
    rw [hseen] at h
    rw [cacheAfter_step,hseen,(nextCache_clock h i).1,previousTime,List.reverseRecOn_concat]
    exact congrArg (max start) (retime_time c hn hf d hh)

theorem fixed_wait (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hx : xs.Nodup) (he : e ∉ xs)
    (ht : previousTime c xs < nextTime c xs) {B : ℝ} {Y : StateTest n} (h : Observes B Y) :
    fixedReady M f c xs e Y = fixedMean M f c xs
      (waitTest M (zeroed f) xs.toFinset e (previousTime c xs) (nextTime c xs) Y) := by
  rw [fixed_refresh hn hf c hx he h]
  apply integral_congr_ae
  filter_upwards [tapeBounded_ae n] with d hd
  have hd' := retime_bounded c d hc hd
  obtain ⟨hseen,hs⟩ := execution_sound M f hn hf (retime c d) xs hx
  have hl := execution_stores M f hn hf (retime c d) xs hx
  dsimp only at hl
  rw [hseen] at hs hl
  change Sound M f (cacheAfter M f (retime c d) xs) xs.toFinset
    (outAfter M f (retime c d) xs) at hs
  change Stores _ (cacheAfter M f (retime c d) xs) _ _ at hl
  have htime := execution_cacheTime M hn hf hd' hx
  rw [← retime_previous (M:=M) hn hf c d hx] at ht
  rw [countedAverage_eq e hs htime.started ht (execution_frozen_visible M hn hf hd' hx)
    htime.births,atPrefix,waitTest,gapAverage_project,hl.state,retime_previous hn hf c d hx]

end
end Secretary.General.Forecast.Rings
