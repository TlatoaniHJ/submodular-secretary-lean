import Secretary.RingLogRestriction

/-! Integrate the extra exit rate for histories shared between the
two birth vectors. This compares full timed logs at fixed births. -/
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

open Master.History (discount discounted)
variable (b d : RaceRow n) (e : Fin n) {φ : Calendar.Log n → ℝ} {B t : ℝ}

def logDifference (φ : Calendar.Log n → ℝ) (s : ℝ) :=
  pinnedMean M f d φ s - Master.History.discount start (extraIntensity M b d) s * pinnedMean M f b φ s

theorem extraIntensity_int (ht : t ∈ Icc start 1) :
    IntervalIntegrable (extraIntensity M b d) volume start t :=
  ((rankIntensity_int M Finset.univ d).sub (rankIntensity_int M Finset.univ b)).mono_set
    (on_tail le_rfl ht.1 ht.2)

theorem extra_discount (ht : t ∈ Icc start 1) (ha : ExtendsBirth b d e t) :
    Master.History.discount start (extraIntensity M b d) t ∈ Icc (0:ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
  apply intervalIntegral.integral_nonneg ht.1
  intro s hs
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (M.rank_mono (ha s hs.2).1)) (speed_positive hs.1).le)

theorem pinned_loss (ht : start ≤ t) (ha : ExtendsBirth b d e t)
    (h : LogTest B φ) (hc : SharedLog M f d e φ) :
    pinnedMean M f b (logDrift M f b φ t) t -
      extraIntensity M b d t * pinnedMean M f b φ t =
        pinnedMean M f b (logDrift M f d φ t) t := by
  unfold pinnedMean
  rw [← integral_const_mul,← integral_sub (pinned_int M f b t (logDrift_test M f b ht h))
    ((pinned_int M f b t h).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  have hv := replay_valid M f t (pinned b z)
  obtain ⟨hs,ht'⟩ := ha t le_rfl
  exact logDrift_restrict M f b d e hc t hs ht' _
    (by rw [replayLog_state]; exact hv.2) (by rw [replayLog_state]; exact hv.1.2)

theorem ExtendsBirth.before {b d : RaceRow n} {e : Fin n} {s : ℝ} (h : ExtendsBirth b d e t)
    (hs : s ≤ t) : ExtendsBirth b d e s := fun v hv => h v (hv.trans hs)

theorem logDifference_eq (ht : t ∈ Icc start 1) (ha : ExtendsBirth b d e t)
    (h : LogTest B φ) (hc : SharedLog M f d e φ) :
    logDifference M f b d φ t =
      ∫ s in start..t, logDifference M f b d (logDrift M f d φ s) s := by
  obtain ⟨hi,he⟩ := discounted ht.1 (F:=pinnedMean M f b φ) (a:=φ [])
    (H:=fun s => pinnedMean M f b (logDrift M f d φ s) s) (extraIntensity_int M b d ht)
    (pinned_forward M f b h ht).1
    (fun s hs => sub_eq_iff_eq_add'.mp
      (pinned_forward M f b h ⟨hs.1,hs.2.trans ht.2⟩).2)
    (fun s hs => pinned_loss M f b d e hs.1 (ha.before hs.2) h hc)
  obtain ⟨hj,hh⟩ := pinned_forward M f d h ht
  unfold logDifference
  rw [he,sub_eq_iff_eq_add'.mp hh,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub hj hi]

end
end Secretary.General.Forecast.Rings
