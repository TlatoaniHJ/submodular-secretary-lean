import Secretary.RingPinnedView

/-! The log at a fixed time does not depend on any birth at or
after that time. A ring exactly on the boundary has probability zero. -/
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

variable {t : ℝ} {b d : RaceRow n} {z : Seeds n}

theorem avoids_time (t : ℝ) :
    ∀ᵐ z ∂joint n, ∀ a, validSlot z a → time z a ≠ t := by
  rw [ae_all_iff]
  intro a
  let F := fun (_ : Seeds n) (y : ℝ) => if y = t then (1:ℝ≥0∞) else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      measurable_const measurable_const
  have hh : ∀ᵐ y ∂pointLaw, y ≠ t :=
    (show pointLaw ≪ volume from
      (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous).ae_le
        (volume.ae_ne _)
  have he (w : Seeds n) : (∫⁻ y, F w y ∂pointLaw) = 0 :=
    (lintegral_eq_zero_iff (hm.of_uncurry_left (x:=w))).mpr
      (hh.mono fun _ hy => ite_eq_right hy)
  have h := marked_average a.1 hm
  simp only [he,lintegral_zero,mul_zero] at h
  filter_upwards [(lintegral_eq_zero_iff (marked_meas a.1 hm)).mp h] with z hz
  intro ha hbad
  have hl : F (remove a.1 a.2 z) (time z a) ≤ markedSum a.1 F z :=
    Finset.single_le_sum (f:=fun j => F (remove a.1 j z) (time z (a.1,j)))
      (fun _ _ => bot_le) (Finset.mem_range.mpr ha)
  rw [hz] at hl
  simp [F,hbad] at hl

def SamePast (b d : RaceRow n) (t : ℝ) :=
  ∀ s < t, General.visible Finset.univ b s = General.visible Finset.univ d s

theorem pinned_schedule_congr (hp : SamePast b d t)
    (hz : ∀ a, validSlot z a → time z a ≠ t) :
    schedule t (pinned b z) = schedule t (pinned d z) := by
  have he (i : Fin n) : points t (pinned b z) i (List.range (z i).2.1) =
      points t (pinned d z) i (List.range (z i).2.1) := by
    unfold points
    congr 1
    apply List.filter_congr
    intro j hj
    have hn := hz (i,j) (List.mem_range.mp hj)
    by_cases hh : time z (i,j) ≤ t
    · have hv := Finset.ext_iff.mp (hp _ (lt_of_le_of_ne hh hn)) i
      simp only [General.visible,Finset.mem_filter,Finset.mem_univ,true_and] at hv
      simp only [pinned_time,active,Set.mem_inter_iff,Set.mem_ofPred_eq,show (pinned b z i).1 = b i from rfl,
        show (pinned d z i).1 = d i from rfl,hv]
    simp [active,pinned_time,hh]
  have hraw : raw t (pinned b z) = raw t (pinned d z) := by
    unfold raw
    exact congrArg (fun g => (List.finRange n).flatMap g) (funext he)
  rw [schedule,schedule,hraw]
  exact sort_eq (fun _ _ => rfl)

theorem pinned_log_congr (hp : SamePast b d t)
    (hz : ∀ a, validSlot z a → time z a ≠ t) :
    replayLog M f (pinned b z) t = replayLog M f (pinned d z) t := by
  have he (l : List (Slot n)) (q : State n) (hl : ∀ a ∈ l, time z a < t) :
      recordSlots M f (pinned b z) q l = recordSlots M f (pinned d z) q l := by
    induction l generalizing q with
    | nil => rfl
    | cons a l ih =>
      simp only [recordSlots,pinned_time,pinned_shown,hp _ (hl a (by simp)),
        fun p => ih p (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
      split <;> rename_i h <;> simp [h]
  rw [replayLog,replayLog,pinned_schedule_congr hp hz]
  refine he _ _ fun a ha => ?_
  obtain ⟨hv,_,_,hu⟩ := mem_schedule.mp ha
  exact lt_of_le_of_ne hu (hz a hv)

theorem pinnedMean_congr (hp : SamePast b d t) (φ : Calendar.Log n → ℝ) :
    pinnedMean M f b φ t = pinnedMean M f d φ t := by
  unfold pinnedMean
  apply integral_congr_ae
  filter_upwards [avoids_time t] with z hz
  exact congrArg φ (pinned_log_congr M f hp hz)

theorem past_update {e : Fin n} {u : ℝ} (he : t ≤ b e) (hu : t ≤ u) :
    SamePast (Function.update b e u) b t := by
  intro s hs
  ext i
  by_cases h : i = e
  · have hl : horizon s < t := (min_le_left _ _).trans_lt hs
    simp [General.visible,h,(hl.trans_le hu).not_ge,(hl.trans_le he).not_ge]
  simp [General.visible,h]

end
end Secretary.General.Forecast.Rings
