import Secretary.RingSeenLog

/-! Test the difference between buying the potential new nominee
and moving its stored birth to the observation time. Restrict to
the histories on which buying it is consistent. -/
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

open Master.History (Observes StateTest)
variable (S : Items n) (d : RaceRow n) (t : ℝ) (e : Fin n)

def buyMove (X : StateTest n) (l : Calendar.Log n) :=
  X (projectBirths S d) (l ++ [(t,e)]) -
    X (projectBirths S (Function.update d e t)) l

def liveBuy (X : StateTest n) (l : Calendar.Log n) :=
  if proposes M f Finset.univ d t e l then buyMove S d t e X l else 0

def sharedBuy (X : StateTest n) (l : Calendar.Log n) :=
  if consistentLog M f Finset.univ d (∅,∅) l ∧ e ∉ (closeLog f (∅,∅) l).1 then
    liveBuy M f S d t e X l else 0

variable {B : ℝ} {X : StateTest n}

theorem sharedBuy_support (X : StateTest n) :
    SharedLog M f d e (sharedBuy M f S d t e X) := by
  intro l hl
  by_cases h : consistentLog M f Finset.univ d (∅,∅) l ∧ e ∉ (closeLog f (∅,∅) l).1
  · simpa only [closeLog_buyers,Finset.empty_union] using h
  exact (hl (ite_eq_right h)).elim

theorem liveBuy_test (h : Observes B X) : LogTest (B+B) (liveBuy M f S d t e X) := by
  constructor
  · intro W _ l hl
    exact Measurable.ite (proposes_meas M f d e measurable_const hl)
      ((h.1 measurable_const (hl.append e measurable_const)).sub
        (h.1 measurable_const hl)) measurable_const
  intro l
  rw [liveBuy]
  split
  · exact (norm_sub_le _ _).trans (add_le_add (h.2 _ _) (h.2 _ _))
  have hp := (norm_nonneg _).trans (h.2 0 [])
  rw [norm_zero]
  exact add_nonneg hp hp

theorem sharedBuy_test (h : Observes B X) : LogTest (B+B) (sharedBuy M f S d t e X) := by
  have hh := liveBuy_test M f S d t e h
  constructor
  · intro W _ l hl
    obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
    simp only [sharedBuy,hq]
    exact Measurable.ite ((consistent_meas M f Finset.univ measurable_const hl _).inter
      (MeasurableSet.const _)) (hh.1 hl) measurable_const
  intro l
  rw [sharedBuy]
  split
  · exact hh.2 _
  rw [norm_zero]
  exact (norm_nonneg _).trans (hh.2 l)

theorem pinned_sharedBuy (X : StateTest n) :
    pinnedMean M f d (sharedBuy M f S d t e X) t =
      pinnedMean M f d (liveBuy M f S d t e X) t := by
  unfold pinnedMean
  apply integral_congr_ae
  filter_upwards with z
  let l := replayLog M f (pinned d z) t
  have hc : consistentLog M f Finset.univ d (∅,∅) l := replayLog_consistent M f (pinned d z) t
  have hv := pinned_state M f d z t
  change sharedBuy M f S d t e X l = liveBuy M f S d t e X l
  by_cases he : e ∈ (closeLog f (∅,∅) l).1
  · have hn : ¬ proposes M f Finset.univ d t e l :=
      fun h => (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 h)).2 he
    simp [sharedBuy,liveBuy,hn]
  rw [sharedBuy,ite_eq_left (And.intro hc he)]

end
end Secretary.General.Forecast.Rings
