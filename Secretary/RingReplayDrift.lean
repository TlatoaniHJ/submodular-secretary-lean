import Secretary.RingOfferAverage

/-! Split the replay log drift into the change in the purchase log
and the change due to refreshing a birth coordinate. -/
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

open Residual (birthLaw)
variable {t B : ℝ} {X : FullTest n}

theorem project_update_project (S : Items n) (b : RaceRow n) (e : Fin n) (t : ℝ) :
    projectBirths S (Function.update (projectBirths S b) e t) =
      projectBirths S (Function.update b e t) := by
  funext i
  by_cases hi : i = e
  · simp [hi,project_apply]
  have hh := congrFun (project_twice S b) i
  simp only [project_apply,Function.update_of_ne hi] at hh ⊢
  exact hh

theorem logDrift_split (b : RaceRow n) (t : ℝ) (X : FullTest n) (l : Calendar.Log n) :
    logDrift M f b (readAt b t X) t l =
      (∑ e, speed t * liveBuy M f (arrived b t) b t e (X (arrived b t)) l) +
      readAt b t (refreshRate M f t X) l := by
  have hf : Finset.univ.filter (fun i => proposes M f Finset.univ b t i l) =
      choices M f (visible Finset.univ b t) (closeLog f (∅,∅) l) := by
    apply Finset.ext
    intro i
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
    rfl
  simp only [logDrift,readAt,refreshRate,refreshDrift,visible_project,
    visible_arrived le_rfl Finset.Subset.rfl,readBirths,project_update_project,project_twice]
  rw [← hf,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : proposes M f Finset.univ b t i l <;>
    simp only [logJump,liveBuy,buyMove,hi,ite_true,ite_false,readAt] <;> ring

theorem pinnedDrift_split (b : RaceRow n) (ht : start ≤ t) (h : Reads B X) :
    pinnedDrift M f b X t =
      (∑ e, speed t * buyMean M f e t X b) + pinnedView M f b t (refreshRate M f t X) := by
  have hi (e : Fin n) := (pinned_int M f b t
    (liveBuy_test M f (arrived b t) b t e (h (arrived b t)))).const_mul (speed t)
  have hj := pinned_int M f b t
    (readAt_test b t (X:=refreshRate M f t X) (fun S => refreshRate_obs M f S ht h))
  simp only [pinnedDrift,pinnedView,buyMean,pinnedMean,logDrift_split]
  rw [integral_add (integrable_finsetSum _ (fun e _ => hi e)) hj,
    integral_finsetSum _ (fun e _ => hi e)]
  simp only [integral_const_mul]

theorem mean_pinnedDrift (ht : t ∈ Ioo start 1) (h : Reads B X) :
    (∫ b, pinnedDrift M f b X t ∂birthLaw n) =
      (∑ e, speed t * ∫ b, buyMean M f e t X b ∂birthLaw n) +
      replayLaw M f t (refreshRate M f t X) := by
  have hi (e : Fin n) := (buyMean_int M f e ht.2.le h).const_mul (speed t)
  have hj : Reads _ (refreshRate M f t X) := fun S => refreshRate_obs M f S ht.1.le h
  simp only [fun b => pinnedDrift_split M f b ht.1.le h]
  rw [integral_add (integrable_finsetSum _ (fun e _ => hi e)) (pinnedView_int M f t hj),
    integral_finsetSum _ (fun e _ => hi e), replayLaw_pinned M f t hj]
  simp only [integral_const_mul]

end
end Secretary.General.Forecast.Rings
