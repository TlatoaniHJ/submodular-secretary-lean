import Secretary.RingReplayDrift

/-! The random replay satisfies the same history equation as the
counted online algorithm. Uniqueness identifies their terminal payoffs. -/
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

variable {t B : ℝ} {X : FullTest n}

theorem replay_split (ht : t ∈ Ioo start 1) (h : Reads B X) :
    replayLaw M f t (generator M f t X) =
      (∑ e, replayLaw M f t (offerRate M f t X e)) + replayLaw M f t (refreshRate M f t X) := by
  have hi (e : Fin n) := replayView_int M f t (offerRate_reads M f ht.2.le h e)
  have hj : Reads _ (refreshRate M f t X) := fun S => refreshRate_obs M f S ht.1.le h
  simp only [generator_offers,replayLaw,replayView,Pi.add_apply,Finset.sum_apply]
  refine (integral_add (integrable_finsetSum Finset.univ (fun e _ => hi e))
    (replayView_int M f t hj)).trans ?_
  exact congrArg (· + _) (integral_finsetSum Finset.univ (fun e _ => hi e))

theorem replay_equation : HistoryEquation M f (replayLaw M f) := by
  intro t B X ht h
  refine (pinned_average M f ht h).trans ?_
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le ht.1]
  intro v hv
  have hu : v ∈ Ioo start 1 := ⟨hv.1,hv.2.trans ht.2⟩
  dsimp only
  rw [replay_split M f hu h]
  simp only [pinnedFlow,fun i => mean_pinned_offer M f i hu h, Finset.sum_add_distrib,
    mean_pinnedDrift M f hu h]
  ring

theorem replay_transfer {f : Objective n} (hn : Nonnegative f) (hf : Submodular f) :
    G M (zeroed f) 1 = positiveExpected M f :=
  transfer_of_replay M hn hf (replay_equation M (zeroed f))

end
end Secretary.General.Forecast.Rings
