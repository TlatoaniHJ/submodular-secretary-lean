import Secretary.RingPinnedMeas

/-! The replay at fixed births has discrete arrival jumps and
a continuous contribution from the conditional log law. -/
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

open Master.History (events)
variable {b : RaceRow n} {a t B : ℝ} {e : Fin n} {X : FullTest n}

theorem pinned_before (hd : Function.Injective b) (he : a < b e) (ht : b e < 1)
    (hg : ∀ i, ¬ (a < b i ∧ b i < b e)) (X : FullTest n) :
    pinnedView M f (Function.update b e 1) (b e) X =
      pinnedMean M f b (readAt b a X) (b e) := by
  have hn : e ∉ arrived b a := fun hi => he.not_ge (arrived_iff.mp hi)
  have ha : arrived (Function.update b e 1) (b e) = arrived b a := by
    ext i
    rw [arrived_iff,arrived_iff]
    by_cases hi : i = e
    · simp [hi,ht.not_ge,he.not_ge]
    rw [Function.update_of_ne hi]
    exact ⟨fun h => le_of_not_gt (fun hl => hg i ⟨hl,lt_of_le_of_ne h (hi ∘ @hd _ _)⟩),
      fun h => h.trans he.le⟩
  rw [pinnedView,readAt_update hn _ ha,pinnedMean_congr M f (past_update le_rfl ht.le)]

theorem pinned_path (hd : Function.Injective b) (ht : t ∈ Ico start 1) (h : Reads B X) :
    pinnedView M f b t X - pinnedView M f b start X =
      (∑ i ∈ events b start t, pinnedJump M f b X (b i) i) +
        ∫ v in start..t, pinnedDrift M f b X v := by
  apply Master.History.calendar_sum b (fun v => pinnedView M f b v X) _ _ ht.1 hd
    (pinnedDrift_int M f b ⟨ht.1,ht.2.le⟩ h)
  · intro a ha hat hg
    have hh : readAt b t X = readAt b a X := by
      unfold readAt
      rw [arrived_gap hat hg]
    rw [pinnedView,hh]
    exact pinned_gap M f b ha hat ht.2.le h (fun i hi => hg i ⟨hi.1,hi.2.le⟩)
  intro a ha i hi hit hg
  have hi' := hit.trans_lt ht.2
  rw [pinnedJump,Function.update_eq_self,pinned_before M f hd hi hi' hg X,
    ← pinned_gap M f b ha hi.le hi'.le h hg]
  ring

end
end Secretary.General.Forecast.Rings
