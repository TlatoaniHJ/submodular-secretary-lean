import Secretary.RingRaceEquation

/-! History tests may retain all births through the freeze. A later
birth is never visible and is represented by the fixed marker 2.
The set of arrived labels is kept separately. -/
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


variable (S : Items n) (b : RaceRow n)

def retainBirths (V : Items n) (c : RaceRow n) : RaceRow n :=
  fun i => if i ∈ V then c i else 2

def projectBirths (c : RaceRow n) := retainBirths (General.visible S c freeze) c

def readBirths (X : RaceRow n → ℝ) (c : RaceRow n) := X (projectBirths S c)

theorem retain_meas (V : Items n) : Measurable (retainBirths V) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ V
  · simp only [retainBirths,h,ite_true]; exact measurable_pi_apply _
  · simp only [retainBirths,h,ite_false]; exact measurable_const

theorem project_meas : Measurable (projectBirths S) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ S
  · simp only [projectBirths,retainBirths,General.visible,Finset.mem_filter,h,true_and]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const)
      (measurable_pi_apply _) measurable_const
  · simp only [projectBirths,retainBirths,General.visible,Finset.mem_filter,h,false_and,ite_false]
    exact measurable_const

theorem visible_project (t : ℝ) :
    General.visible S (projectBirths S b) t = General.visible S b t := by
  ext i
  have ht : horizon t ≤ freeze := min_le_right _ _
  have h₂ : horizon t < 2 := ht.trans_lt (by norm_num [freeze])
  simp only [General.visible,Finset.mem_filter,projectBirths,retainBirths]
  by_cases h : i ∈ S ∧ b i ≤ horizon freeze
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  exact iff_of_false (fun hh => h₂.not_ge hh.2)
    fun hh => h ⟨hh.1,hh.2.trans (by simp [horizon])⟩

theorem project_twice : projectBirths S (projectBirths S b) = projectBirths S b := by
  unfold projectBirths
  change retainBirths (General.visible S (projectBirths S b) freeze) _ = _
  rw [visible_project]
  ext i
  by_cases h : i ∈ General.visible S b freeze <;> simp [retainBirths,h]

theorem project_apply (i : Fin n) :
    projectBirths S b i = if i ∈ S ∧ b i ≤ horizon freeze then b i else 2 := by
  simp [projectBirths,retainBirths,General.visible]

theorem project_update (i : Fin n) (v : ℝ) :
    projectBirths S (Function.update (projectBirths S b) i v) =
      projectBirths S (Function.update b i v) := by
  ext j
  by_cases h : j = i
  · simp only [h,project_apply,Function.update_self]
  have hh := congrFun (project_twice S b) j
  simp only [project_apply,Function.update_of_ne h] at hh ⊢
  exact hh

theorem refreshDrift_project (q : State n) (X : RaceRow n → ℝ) (t : ℝ) :
    refreshDrift M f S q (readBirths S X) t (projectBirths S b) =
      refreshDrift M f S q (readBirths S X) t b := by
  simp only [refreshDrift,visible_project,readBirths,project_twice,project_update]

theorem visible_retain {V : Items n} (hv : V ⊆ General.visible S b freeze)
    {t : ℝ} (ht : freeze ≤ t) :
    General.visible S (retainBirths V b) t = V := by
  ext i
  by_cases h : i ∈ V
  · obtain ⟨hi,hb⟩ := Finset.mem_filter.mp (hv h)
    exact iff_of_true (Finset.mem_filter.mpr ⟨hi,by
      simpa only [retainBirths,ite_eq_left h,horizon,min_eq_right ht,min_self] using hb⟩) h
  · simp [General.visible,retainBirths,h,horizon,min_eq_right ht,
      show ¬(2:ℝ) ≤ freeze by norm_num [freeze]]

theorem project_hide {V : Items n} (hv : V ⊆ General.visible S b freeze)
    {t : ℝ} (ht : freeze < t) (i : Fin n) :
    projectBirths S (Function.update (retainBirths V b) i t) = retainBirths (V.erase i) b := by
  unfold projectBirths
  rw [hide_winner S _ i ht,visible_retain S b hv le_rfl]
  ext j
  by_cases h : j = i
  · simp [h,retainBirths]
  · by_cases hj : j ∈ V <;> simp [retainBirths,h,hj]

theorem refreshDrift_late (q : State n) (X : RaceRow n → ℝ)
    {V : Items n} (hv : V ⊆ General.visible S b freeze) {t : ℝ} (ht : freeze < t) :
    refreshDrift M f S q (readBirths S X) t (retainBirths V b) =
      raceField M f q (fun U => X (retainBirths U b)) V := by
  have he : projectBirths S (retainBirths V b) = retainBirths V b := by
    rw [projectBirths,visible_retain S b hv le_rfl]
    ext i
    by_cases h : i ∈ V <;> simp [retainBirths,h]
  simp only [refreshDrift,visible_retain S b hv ht.le,readBirths,project_hide S b hv ht,
    he,raceField,speed,horizon,min_eq_right ht.le,div_eq_mul_inv,Finset.sum_mul]

end
end Secretary.General.Forecast.Rings
