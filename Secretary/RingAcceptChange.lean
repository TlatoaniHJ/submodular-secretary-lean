import Secretary.RingSharedBuy

/-! The signed decision correction for an inserted birth equals
the additional replay's buy-minus-move observation in expectation.
This is pointwise in the proposed birth time. -/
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
variable {b : RaceRow n} {t β B : ℝ} {e : Fin n} {X : StateTest n}

theorem acceptChange_shared (ht : start ≤ t) (he : t < b e) (hβ : β ≤ t)
    (X : StateTest n) (z : Seeds n) :
    let d := Function.update b e β
    let l := replayLog M f (pinned b z) t
    acceptChange M f (arrived b t) b l e t X β =
      Real.exp (-rankIntegral M Finset.univ d t) * sharedBuy M f (arrived d t) d t e X l := by
  let d := Function.update b e β
  let l := replayLog M f (pinned b z) t
  have ha := (pinned_state M f b z t).2
  have hv : (closeLog f (∅,∅) l).1 ⊆ General.visible Finset.univ d t :=
    ha.trans ((extends_update he β t le_rfl).1)
  have hn : e ∉ (closeLog f (∅,∅) l).1 :=
    fun h => he.not_ge (arrived_iff.mp (visible_within le_rfl (ha h)))
  have hl : ∀ p ∈ l ++ [(t,e)], p.1 ≤ t := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact pinned_past M f b z t _ h
    · obtain rfl := List.mem_singleton.mp h
      exact le_rfl
  have hs : arrived d t ⊆ insert e (arrived b t) := (arrived_update hβ).le
  change acceptChange M f (arrived b t) b l e t X β =
    Real.exp (-rankIntegral M Finset.univ d t) * sharedBuy M f (arrived d t) d t e X l
  rw [acceptChange,birthWeight,consistent_arrived M f hs _ hl,consistent_snoc M f hv,
    rankIntegral_arrived M ht hs,sharedBuy,liveBuy,buyMove]
  simp only [d,arrived_update hβ,Function.update_idem,hn]
  split_ifs <;> simp_all

theorem acceptChange_mean (ht : t ∈ Icc start 1) (he : t < b e) (hβ : β ≤ t)
    (h : Observes B X) :
    let d := Function.update b e β
    Real.exp (rankIntegral M (arrived b t) b t) *
      pinnedMean M f b (fun l => acceptChange M f (arrived b t) b l e t X β) t =
        pinnedMean M f d (liveBuy M f (arrived d t) d t e X) t := by
  let d := Function.update b e β
  let S := arrived d t
  have hh : pinnedMean M f b (fun l => acceptChange M f (arrived b t) b l e t X β) t =
      Real.exp (-rankIntegral M Finset.univ d t) *
        pinnedMean M f b (sharedBuy M f S d t e X) t := by
    unfold pinnedMean
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      acceptChange_shared M f ht.1 he hβ X z)
  dsimp only
  rw [← pinned_sharedBuy, pinned_agreement M f b d e ht (extends_update he β)
      (sharedBuy_test M f S d t e h) (sharedBuy_support M f S d t e X),
    extra_discount_eq M b d ht,hh,rankIntegral_arrived M ht.1 Finset.Subset.rfl,mul_assoc]

end
end Secretary.General.Forecast.Rings
