import Secretary.RingGapAverage

/-! A single forward equation on every gap, including gaps crossing
the freeze. No continuity of the history test is required. -/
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


variable (S : Items n) (q : State n) (b : RaceRow n) (s : ℝ) (e : Fin n)
variable (X : RaceRow n → ℝ)

def gapDrift (t : ℝ) :=
  gapAverage M f S q b s e t (refreshDrift M f S q (readBirths S X) t)

variable {s X} {t B : ℝ}

theorem gap_first (hs : start ≤ s) (h : s < freeze) (hst : s ≤ t) (ht : t ≤ freeze)
    (hb : ∀ i ∈ S, b i ≤ s) (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    IntervalIntegrable (gapDrift M f S q b s e X) volume s t ∧
      gapAverage M f S q b s e t X - readBirths S X b =
        ∫ v in s..t, gapDrift M f S q b s e X v := by
  obtain ⟨hi,he⟩ := early_equation M f S q b s t (readBirths S X) hs hst ht hb
    (hm.comp (project_meas S)) (B:=B) (fun _ => hB _)
  have heq : (fun v => batchDrift M f S q b s v (readBirths S X)) =ᵐ[volume.restrict
      (Set.uIoc s t)] gapDrift M f S q b s e X := by
    rw [Set.uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [gapDrift,gap_early M f S q b e hs h hb (hv.2.trans ht)]
    unfold batchDrift earlyAverage
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun u => (refreshDrift_project M f S _ q X v).symm
  rw [gap_early M f S q b e hs h hb ht]
  exact ⟨hi.congr_ae heq,he.trans (intervalIntegral.integral_congr_ae_restrict heq)⟩

theorem gap_second (hs : start ≤ s) (hst : s ≤ t) (ht : freeze ≤ t)
    (hb : s < freeze → ∀ i ∈ S, b i ≤ s) (hq : q.1 ⊆ General.visible S b freeze)
    (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    IntervalIntegrable (gapDrift M f S q b s e X) volume (max s freeze) t ∧
      gapAverage M f S q b s e t X - rowTest M f S q b s X (General.visible S b freeze) =
        ∫ v in (max s freeze)..t, gapDrift M f S q b s e X v := by
  have h := max_le hst ht
  let F := rowTest M f S q b s X
  obtain ⟨hi,he⟩ := late_forward M f q e F _ hq h
  have heq : lateAverage M f q e (raceField M f q F) (List.finRange n)
      (General.visible S b freeze) (max s freeze) =ᵐ[volume.restrict (Set.uIoc (max s freeze) t)]
        gapDrift M f S q b s e X := by
    rw [Set.uIoc_of_le h]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact (gap_late_field M f S q b e hs hb hm hB ((le_max_right _ _).trans_lt hv.1)).symm
  rw [gapAverage,ite_eq_right ht.not_gt]
  exact ⟨hi.congr_ae heq,he.trans (intervalIntegral.integral_congr_ae_restrict heq)⟩

theorem gap_forward (hs : start ≤ s) (hst : s ≤ t)
    (hb : s < freeze → ∀ i ∈ S, b i ≤ s) (hq : q.1 ⊆ General.visible S b freeze)
    (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) :
    IntervalIntegrable (gapDrift M f S q b s e X) volume s t ∧
      gapAverage M f S q b s e t X - readBirths S X b =
        ∫ v in s..t, gapDrift M f S q b s e X v := by
  rcases lt_or_ge t freeze with ht | ht
  · exact gap_first M f S q b e hs (hst.trans_lt ht) hst ht.le (hb (hst.trans_lt ht)) hm hB
  have h₂ := gap_second M f S q b e hs hst ht hb hq hm hB
  rcases lt_or_ge s freeze with h | h
  · obtain ⟨hi,he⟩ := gap_first M f S q b e hs h h.le le_rfl (hb h) hm hB
    rw [max_eq_right h.le,rowTest_freeze M f S q b hs h (hb h),
      ← gap_early M f S q b e hs h (hb h) le_rfl] at h₂
    refine ⟨hi.trans h₂.1,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi h₂.1,← he,← h₂.2]
    ring
  rw [max_eq_left h,rowTest_after M f S q b h] at h₂
  exact h₂

end
end Secretary.General.Forecast.Rings
