import Secretary.RingPinnedPast

/-! Observe the replay between consecutive births. The continuous
part comes entirely from the fixed-birth log equation. -/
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

variable (b : RaceRow n) (X : FullTest n) (t : ℝ)

def pinnedDrift := pinnedMean M f b (logDrift M f b (readAt b t X) t) t

def pinnedJump (e : Fin n) :=
  pinnedView M f (Function.update b e t) t X - pinnedView M f (Function.update b e 1) t X

variable {b X t} {a B : ℝ} {e : Fin n}

theorem readAt_update (he : e ∉ arrived b a) (u : ℝ)
    (ha : arrived (Function.update b e u) t = arrived b a) (X : FullTest n) :
    readAt (Function.update b e u) t X = readAt b a X := by
  have hh : projectBirths (arrived b a) (Function.update b e u) =
      projectBirths (arrived b a) b := by
    ext i
    by_cases hi : i = e
    · simp [hi,project_apply,he]
    simp [project_apply,hi]
  unfold readAt
  rw [ha,hh]

theorem pinnedView_hidden (he : t < b e) (ht : t < 1) (X : FullTest n) :
    pinnedView M f (Function.update b e 1) t X = pinnedView M f b t X := by
  have ha : arrived (Function.update b e 1) t = arrived b t := by
    ext i
    by_cases hi : i = e
    · simp [hi,arrived_iff,he.not_ge,ht.not_ge]
    simp [arrived_iff,hi]
  have hn : e ∉ arrived b t := fun hh => he.not_ge (arrived_iff.mp hh)
  rw [pinnedView,pinnedView,readAt_update hn _ ha,pinnedMean_congr M f (past_update he.le ht.le)]

theorem arrived_gap (hat : a ≤ t) (hg : ∀ i, ¬ (a < b i ∧ b i ≤ t)) :
    arrived b t = arrived b a := by
  rw [← agendaTo_set,← agendaTo_set,agenda_gap hat hg]

theorem pinned_gap (b : RaceRow n) (ha : start ≤ a) (hat : a ≤ t) (ht : t ≤ 1)
    (h : Reads B X) (hg : ∀ i, ¬ (a < b i ∧ b i < t)) :
    pinnedMean M f b (readAt b a X) t - pinnedView M f b a X =
      ∫ v in a..t, pinnedDrift M f b X v := by
  have hh := readAt_test b a h
  obtain ⟨hi,he⟩ := pinned_forward M f b hh ⟨ha.trans hat,ht⟩
  obtain ⟨hj,hd⟩ := pinned_forward M f b hh ⟨ha,hat.trans ht⟩
  have hk : Set.uIcc a t ⊆ Set.uIcc start t := by
    rw [Set.uIcc_of_le hat,Set.uIcc_of_le (ha.trans hat)]
    exact Set.Icc_subset_Icc ha le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hj (hi.mono_set hk)] at he
  rw [pinnedView,← sub_sub_sub_cancel_right _ _ (readAt b a X []),he,hd,add_sub_cancel_left]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le hat]
  intro v hv
  unfold pinnedDrift readAt
  simp only [arrived_gap hv.1.le (fun i hi => hg i ⟨hi.1,hi.2.trans_lt hv.2⟩)]

end
end Secretary.General.Forecast.Rings
