import Secretary.RingAcceptChange

/-! Average the insertion correction over the actual proposal
interval. Proposals beyond the freeze contribute zero to the extended
unit-interval integral. -/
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
open Residual (unitBirth)
variable {b : RaceRow n} {t B : ℝ} {e : Fin n} {X : StateTest n}

theorem pinned_proposal (ht : t ∈ Icc start 1) (he : t < b e) (h : Observes B X) :
    pinnedMean M f b (fun l => arrivalChange M f (arrived b t) b l e t X) t =
      speed t * ∫ β in (0:ℝ)..horizon t, pinnedMean M f (Function.update b e β)
        (liveBuy M f (arrived (Function.update b e β) t) (Function.update b e β) t e X) t := by
  let S := arrived b t
  let F := fun z β => Real.exp (rankIntegral M S b t) *
    acceptChange M f S b (replayLog M f (pinned b z) t) e t X β
  have hm : Measurable (Function.uncurry F) := by
    apply Measurable.const_mul
    exact variableLog_meas M f (pinned_meas measurable_const measurable_fst)
      (measurable_const (a:=t)) (fun _ => ht.2)
      (fun p l => acceptChange M f S b l e t X p.2)
      (fun _ hl => acceptChange_meas M f S e measurable_const measurable_const hl h measurable_snd)
  have hn : e ∉ S := fun hi => he.not_ge (arrived_iff.mp hi)
  have hi : Integrable (Function.uncurry F) ((joint n).prod (volume.restrict (Ioc 0 (horizon t)))) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (B+B)
    filter_upwards with p
    exact acceptChange_bound M f b hn ht _ h _
  have hp := (hor_mem ht.1).1
  calc
    _ = speed t * ∫ z, (∫ β in Ioc 0 (horizon t), F z β) ∂joint n := by
      simp only [pinnedMean,arrivalChange,intervalIntegral.integral_of_le hp,F,S,integral_const_mul]
      ring
    _ = speed t * ∫ β in (0:ℝ)..horizon t, ∫ z, F z β ∂joint n := by
      rw [intervalIntegral.integral_of_le hp,integral_integral_swap hi]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hp]
      intro β hβ
      simp only [F,integral_const_mul]
      exact acceptChange_mean M f ht he (hβ.2.trans (min_le_left _ _)) h

def buyMean (e : Fin n) (t : ℝ) (X : FullTest n) (b : RaceRow n) :=
  pinnedMean M f b (liveBuy M f (arrived b t) b t e (X (arrived b t))) t

theorem buyMean_hidden (hh : horizon t < b e) (X : FullTest n) :
    buyMean M f e t X b = 0 := by
  unfold buyMean pinnedMean
  apply integral_eq_zero_of_ae
  filter_upwards with z
  have hv := pinned_state M f b z t
  have hn : ¬ proposes M f Finset.univ b t e (replayLog M f (pinned b z) t) := by
    intro hc
    exact hh.not_ge (Finset.mem_filter.mp
      (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 hc)).1).2
  rw [liveBuy,ite_eq_right hn]; rfl

theorem pinned_correction {Y : FullTest n} (ht : t ∈ Icc start 1) (he : t < b e)
    (h : Reads B Y) :
    pinnedMean M f b (fun l => arrivalChange M f (arrived b t) b l e t (Y (insert e (arrived b t)))) t =
      speed t * ∫ β, buyMean M f e t Y (Function.update b e β) ∂unitBirth := by
  rw [pinned_proposal M f ht he (h _)]
  let F := fun β => buyMean M f e t Y (Function.update b e β)
  have hp := hor_mem ht.1
  have hu : Ioc 0 (horizon t) ⊆ Icc (0:ℝ) 1 := fun _ h => ⟨h.1.le,h.2.trans hp.2⟩
  have hh : (∫ β, F β ∂unitBirth) = ∫ β in (0:ℝ)..horizon t, F β := by
    have heq : F =ᵐ[unitBirth] (Ioc 0 (horizon t)).indicator F := by
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:ℝ)),
        ae_restrict_mem measurableSet_Icc] with β hβ hm
      by_cases ha : β ≤ horizon t
      · exact (Set.indicator_of_mem (show β ∈ Ioc 0 (horizon t) from
          ⟨lt_of_le_of_ne hm.1 (Ne.symm hβ),ha⟩) F).symm
      rw [Set.indicator_of_notMem (show β ∉ Ioc 0 (horizon t) from fun h => ha h.2)]
      exact buyMean_hidden M f (by rw [Function.update_self]; exact lt_of_not_ge ha) Y
    rw [integral_congr_ae heq,integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hp.1,unitBirth,Measure.restrict_restrict_of_subset hu]
  rw [hh]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hp.1]
  intro β hβ
  simp only [F,buyMean,arrived_update (hβ.2.trans (min_le_left t freeze))]

end
end Secretary.General.Forecast.Rings
