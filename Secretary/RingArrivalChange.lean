import Secretary.RingDecisionLaw

/-! Arrival correction as a function only of the arrived set,
projected births, purchase log and the new label and time. -/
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

open Master.History (StateTest)
variable (S : Items n) (b : RaceRow n) (l : Calendar.Log n) (e : Fin n) (t : ℝ)

theorem project_insert (v : ℝ) :
    projectBirths (insert e S) (Function.update (projectBirths S b) e v) =
      projectBirths (insert e S) (Function.update b e v) := by
  ext i
  by_cases hi : i = e
  · simp only [hi,project_apply,Function.update_self]
  have h := congrFun (project_twice S b) i
  simp only [project_apply,Finset.mem_insert,hi,false_or,Function.update_of_ne hi] at h ⊢
  exact h

theorem rankIntegral_project :
    rankIntegral M S (projectBirths S b) t = rankIntegral M S b t := by
  simp only [rankIntegral,rankIntensity,visible_project]

theorem consistent_project (q : State n) :
    consistentLog M f S (projectBirths S b) q l ↔ consistentLog M f S b q l := by
  unfold consistentLog
  simp only [visible_project]

theorem birthWeight_project :
    birthWeight M f S (projectBirths S b) t l = birthWeight M f S b t l := by
  simp only [birthWeight,consistent_project,rankIntegral_project]

def acceptChange (X : StateTest n) (β : ℝ) :=
  birthWeight M f (insert e S) (Function.update b e β) t (l ++ [(t,e)]) *
    (X (projectBirths (insert e S) (Function.update b e β)) (l ++ [(t,e)]) -
      X (projectBirths (insert e S) (Function.update b e t)) l)

def arrivalChange (X : StateTest n) :=
  Real.exp (rankIntegral M S b t) *
    (speed t * ∫ β in (0:ℝ)..horizon t, acceptChange M f S b l e t X β)

theorem acceptChange_project (X : StateTest n) (β : ℝ) :
    acceptChange M f S (projectBirths S b) l e t X β = acceptChange M f S b l e t X β := by
  unfold acceptChange
  rw [project_insert,project_insert,← birthWeight_project,project_insert,birthWeight_project]

theorem arrivalChange_project (X : StateTest n) :
    arrivalChange M f S (projectBirths S b) l e t X = arrivalChange M f S b l e t X := by
  simp only [arrivalChange,rankIntegral_project,acceptChange_project]

variable {M f S l e t} {m : Data n} {out : Items n}

theorem trial_arrival (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (hv : m.purchases ⊆ General.visible S b t) (he : e ∉ S)
    (ht : t ∈ Icc start 1) (X : StateTest n) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, trialChange M f m S out e t b l
      (fun c => X (projectBirths (insert e S) c)) u v) =
      arrivalChange M (zeroed f) S b l e t X := by
  let Y := fun c => X (projectBirths (insert e S) c)
  let g := fun β => Y (Function.update b e β) (l ++ [(t,e)]) - Y (Function.update b e t) l
  have heq : trialChange M f m S out e t b l Y = trialGain M f m S out e t b g := by
    funext u v
    simp only [trialChange,trial_birth b h he,trialGain,g]
    split <;> simp
  have hx : (∫ β in (0:ℝ)..horizon t, acceptChange M (zeroed f) S b l e t X β) =
      ∫ β in (0:ℝ)..horizon t, if candidate M f m S e t b then
        insertedGain M f m S out e t b g β else 0 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (hor_mem ht.1).1]
    exact fun _ hβ => (trial_inserted b h hs hv he g hβ.2).symm
  have hh : Real.exp (-rankIntegral M S b t) *
      (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, trialGain M f m S out e t b g u v) =
      speed t * ∫ β in (0:ℝ)..horizon t, acceptChange M (zeroed f) S b l e t X β := by
    rw [hx,trial_integral b h hv he ht]
    by_cases hp : candidate M f m S e t b <;> simp [hp]
  rw [heq,arrivalChange,← hh,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end
end Secretary.General.Forecast.Rings
