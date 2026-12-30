import Secretary.RingLogAgreement

/-! Only labels visible up to the observation time affect the
consistency and integrated rank of a prefix of the replay. -/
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

variable {b : RaceRow n} {S : Items n} {e : Fin n} {t s : ℝ}

theorem visible_within (hs : s ≤ t) :
    General.visible Finset.univ b s ⊆ arrived b t := by
  intro i hi
  exact arrived_iff.mpr ((Finset.mem_filter.mp hi).2.trans
    ((min_le_left s freeze).trans hs))

theorem visible_arrived (hs : s ≤ t) (ha : arrived b t ⊆ S) :
    General.visible S b s = General.visible Finset.univ b s := by
  ext i
  exact ⟨fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩,
    fun hi => Finset.mem_filter.mpr ⟨ha (visible_within hs hi),(Finset.mem_filter.mp hi).2⟩⟩

theorem arrived_update {β : ℝ} (hβ : β ≤ t) :
    arrived (Function.update b e β) t = insert e (arrived b t) := by
  ext i
  by_cases hi : i = e
  · simp [hi,arrived_iff,hβ]
  simp [arrived_iff,hi]

theorem extends_update (he : t < b e) (β : ℝ) :
    ExtendsBirth b (Function.update b e β) e t := by
  intro v hv
  have hh (i) (hi : i ≠ e) :
      i ∈ General.visible Finset.univ (Function.update b e β) v ↔
      i ∈ General.visible Finset.univ b v := by
    simp only [General.visible,Finset.mem_filter,Function.update_of_ne hi]
  constructor
  · intro i hi
    have hne : i ≠ e := fun h => he.not_ge
      (arrived_iff.mp (visible_within hv (h ▸ hi : e ∈ General.visible Finset.univ b v)))
    exact (hh i hne).mpr hi
  intro i hi
  exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr fun h => (hh i h).mp hi)

theorem rankIntegral_arrived (ht : start ≤ t) (ha : arrived b t ⊆ S) :
    rankIntegral M S b t = rankIntegral M Finset.univ b t := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  intro v hv
  rw [rankIntensity,visible_arrived hv.2 ha,rankIntensity]

theorem consistent_arrived (ha : arrived b t ⊆ S) (l : Calendar.Log n)
    (hl : ∀ p ∈ l, p.1 ≤ t) (q : State n) :
    consistentLog M f S b q l ↔ consistentLog M f Finset.univ b q l := by
  induction l generalizing q with
  | nil => simp [consistentLog,atPurchase]
  | cons p l ih =>
    obtain ⟨v,i⟩ := p
    have hv : v ≤ t := hl (v,i) (by simp)
    unfold consistentLog at *
    rw [atPurchase,atPurchase,visible_arrived hv ha,
      ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))]

theorem pinned_past (b : RaceRow n) (z : Seeds n) (t : ℝ) :
    ∀ p ∈ replayLog M f (pinned b z) t, p.1 ≤ t :=
  fun _ hp => (replayLog_times M f _ t hp).2.2

theorem pinned_state (b : RaceRow n) (z : Seeds n) (t : ℝ) :
    let q := closeLog f (∅,∅) (replayLog M f (pinned b z) t)
    Valid M q ∧ q.1 ⊆ General.visible Finset.univ b t := by
  dsimp only
  rw [replayLog_state]
  exact replay_valid M f t (pinned b z)

end
end Secretary.General.Forecast.Rings
