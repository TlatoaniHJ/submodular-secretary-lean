import Secretary.RingWeightMeas

/-! The arrival correction is itself a bounded history observation.
Insertion can only increase the integrated visible rank. -/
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
variable {S : Items n} (b : RaceRow n) {e : Fin n} {t : ℝ}

theorem rankIntegral_insert_le (he : e ∉ S) (ht : t ∈ Icc start 1) (β : ℝ) :
    rankIntegral M S b t ≤ rankIntegral M (insert e S) (Function.update b e β) t := by
  have hi (U : Items n) (c : RaceRow n) :
      IntervalIntegrable (rankIntensity M U c) volume start t := by
    apply (rankIntensity_int M U c).mono_set
    rw [Set.uIcc_of_le ht.1,Set.uIcc_of_le (ht.1.trans ht.2)]
    exact Set.Icc_subset_Icc_right ht.2
  apply intervalIntegral.integral_mono_on ht.1 (hi _ _) (hi _ _)
  intro y hy
  rw [rankIntensity,rankIntensity,visible_insert b he]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (hor_mem hy.1).1)
  apply Nat.cast_le.mpr
  apply M.rank_mono
  split
  · exact Finset.subset_insert ..
  · exact Finset.Subset.rfl

theorem birthWeight_ratio_le (he : e ∉ S) (ht : t ∈ Icc start 1)
    (l : Calendar.Log n) (β : ℝ) :
    ‖Real.exp (rankIntegral M S b t) *
      birthWeight M f (insert e S) (Function.update b e β) t l‖ ≤ 1 := by
  rw [birthWeight]
  split
  · rw [← Real.exp_add,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff,
      ← sub_eq_add_neg,sub_nonpos]
    exact rankIntegral_insert_le M b he ht β
  · simp

variable {B : ℝ} {X : StateTest n}

theorem acceptChange_bound (he : e ∉ S) (ht : t ∈ Icc start 1)
    (l : Calendar.Log n) (h : Observes B X) (β : ℝ) :
    ‖Real.exp (rankIntegral M S b t) * acceptChange M f S b l e t X β‖ ≤ B+B := by
  rw [acceptChange,← mul_assoc]
  exact (norm_mul_le_of_le (birthWeight_ratio_le M f b he ht _ β)
    ((norm_sub_le _ _).trans (add_le_add (h.2 _ _) (h.2 _ _)))).trans_eq (one_mul _)

theorem arrivalChange_bound (he : e ∉ S) (ht : t ∈ Icc start 1)
    (l : Calendar.Log n) (h : Observes B X) :
    ‖arrivalChange M f S b l e t X‖ ≤ B+B := by
  have hp : 0 < horizon t := lt_min (start_lt.1.trans_le ht.1) (start_lt.1.trans start_lt.2.1)
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=horizon t) (fun β _ => acceptChange_bound M f b he ht l h β)
  rw [arrivalChange,mul_left_comm,← intervalIntegral.integral_const_mul,norm_mul,speed,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [sub_zero,abs_of_pos hp,mul_comm (B+B),← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

theorem purchaseStep_obs (he : e ∉ S) (ht : t ≤ 1) (h : Observes B X) :
    Observes (B+B) (purchaseStep M f S e t X) := by
  refine ⟨fun hb hl => purchaseStep_meas M f S e hb measurable_const hl h,?_⟩
  intro c l
  rw [purchaseStep]
  split
  next hs => exact arrivalChange_bound M f c he ⟨hs.le,ht⟩ l h
  next =>
    have hp := (norm_nonneg _).trans (h.2 c l)
    rw [norm_zero]
    exact add_nonneg hp hp

end
end Secretary.General.Forecast.Rings
