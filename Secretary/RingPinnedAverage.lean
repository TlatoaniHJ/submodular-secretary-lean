import Secretary.RingPinnedBox

/-! Average the conditional replay equation over the independent
uniform birth vector, resampling one label at a time for the jumps. -/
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

open Master.History (events integrated_jump)
open Residual (birthLaw)
variable {t B : ℝ} {X : FullTest n}

theorem pinnedDrift_average (ht : t ∈ Ico start 1) (h : Reads B X) :
    IntervalIntegrable (fun v => ∫ b, pinnedDrift M f b X v ∂birthLaw n) volume start t ∧
    Integrable (fun b => ∫ v in start..t, pinnedDrift M f b X v) (birthLaw n) ∧
    (∫ b, (∫ v in start..t, pinnedDrift M f b X v) ∂birthLaw n) =
      ∫ v in start..t, ∫ b, pinnedDrift M f b X v ∂birthLaw n := by
  have hi := pinned_box (F:=fun v b => pinnedDrift M f b X v) ht.2.le
    (pinnedDrift_meas M f measurable_snd (measurable_fst.min measurable_const)
      (fun _ => min_le_right _ _) h) (fun _ hv b => pinnedDrift_bound M f b hv.1.le h)
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht.1]
  simp only [intervalIntegral.integral_of_le ht.1]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem pinnedJump_average (e : Fin n) (ht : t ∈ Ico start 1) (h : Reads B X) :
    IntervalIntegrable (fun v => ∫ b, pinnedJump M f b X v e ∂birthLaw n)
      volume start t ∧
    (∫ b, if start < b e ∧ b e ≤ t then pinnedJump M f b X (b e) e
      else 0 ∂birthLaw n) = ∫ v in start..t, ∫ b, pinnedJump M f b X v e ∂birthLaw n := by
  let F := fun v b => pinnedJump M f b X v e
  have hi := pinned_box (F:=F) ht.2.le
    (pinnedJump_meas M f e measurable_snd (measurable_fst.min measurable_const)
      (fun _ => min_le_right _ _) h) (fun _ _ _ => pinnedJump_bound M f e _ _ h)
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht.1]
  exact ⟨hi.integral_prod_left,integrated_jump e F start_lt.1.le ht.1 ht.2.le
    (pinnedJump_realized M f e t h) (fun s b v => by simp only [F,pinnedJump,Function.update_idem])⟩

def pinnedFlow (f : Objective n) (X : FullTest n) (v : ℝ) :=
  (∑ i, ∫ b, pinnedJump M f b X v i ∂birthLaw n) +
    (∫ b, pinnedDrift M f b X v ∂birthLaw n)

theorem pinned_average
    (ht : t ∈ Ico start 1) (h : Reads B X) :
    replayLaw M f t X - replayLaw M f start X =
      ∫ v in start..t, pinnedFlow M f X v := by
  obtain ⟨hi,hj,he⟩ := pinnedDrift_average M f ht h
  have hk (i : Fin n) := (pinnedJump_average M f i ht h).1
  have hl (i : Fin n) := pinnedJump_realized M f i t h
  have hp : IntervalIntegrable (fun v => ∑ i, ∫ b, pinnedJump M f b X v i
      ∂birthLaw n) volume start t := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun i _ => intervalIntegrable_iff.mp (hk i)
  have hq : (fun b => pinnedView M f b t X -
      pinnedView M f b start X) =ᵐ[birthLaw n]
      fun b => (∑ i, if start < b i ∧ b i ≤ t then pinnedJump M f b X (b i) i else 0) +
        ∫ v in start..t, pinnedDrift M f b X v := by
    filter_upwards [Master.no_ties n] with b hd
    simpa only [events,Finset.sum_filter] using pinned_path M f hd ht h
  unfold pinnedFlow
  rw [intervalIntegral.integral_add hp hi,intervalIntegral.integral_finsetSum (fun i _ => hk i)]
  rw [replayLaw_pinned M f t h,replayLaw_pinned M f start h]
  rw [← integral_sub (pinnedView_int M f t h) (pinnedView_int M f start h),
    integral_congr_ae hq,integral_add (integrable_finsetSum _ (fun i _ => hl i)) hj,he,
    integral_finsetSum _ (fun i _ => hl i)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => (pinnedJump_average M f i ht h).2)

end
end Secretary.General.Forecast.Rings
