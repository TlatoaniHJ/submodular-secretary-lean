import Secretary.RingHeights
import Secretary.RingAward

/-! Joint measurability of the replay at the current and later horizons.
The record is stopped at one outside the interval of interest. -/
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

variable (H G : Items n → Items n)

theorem record_joint : Measurable (fun p : Seeds n × ℝ => record (min p.2 1) p.1) := by
  have hm : Measurable (fun p : Seeds n × ℝ => (lit p.1,min p.2 1)) :=
    (lit_meas.comp measurable_fst).prodMk (measurable_snd.min measurable_const)
  have hp : Measurable (fun p : Seeds n × ℝ => plan (min p.2 1) p.1) := by
    have he (p : Seeds n × ℝ) :
        plan (min p.2 1) p.1 = (schedule 1 (lit p.1)).filter (through (lit p.1) (min p.2 1)) := by
      rw [plan,schedule,schedule,filter_sort,raw_filter _ (min_le_right _ _)]
    simp_rw [he]
    exact along (f:=fun p l => l.filter (through (lit p.1) (min p.2 1)))
      ((schedule_meas 1).comp (lit_meas.comp measurable_fst)) fun l => (through_meas l).comp hm
  exact along (f:=fun p l => marks p.1 l) hp fun l => (marks_meas _).comp measurable_fst

theorem mean_joint (F : Record n → Items n → ℝ) :
    Measurable (fun p : ℝ × ℝ => ∫ z, F (record (min p.1 1) z) (shown z p.2) ∂joint n) := by
  have hr : Measurable (fun p : (ℝ × ℝ) × Seeds n => record (min p.1.1 1) p.2) :=
    record_joint.comp (measurable_snd.prodMk measurable_fst.fst)
  have ht : Measurable (fun p : (ℝ × ℝ) × Seeds n => shown p.2 p.1.2) :=
    shown_joint.comp (measurable_snd.prodMk measurable_fst.snd)
  have he : Measurable (Function.uncurry (fun (p : ℝ × ℝ) (z : Seeds n) =>
      F (record (min p.1 1) z) (shown z p.2))) :=
    along (f:=fun p S => F (record (min p.1.1 1) p.2) S) ht fun S =>
      (measurable_of_countable (fun l => F l S)).comp hr
  exact he.stronglyMeasurable.integral_prod_right.measurable

theorem mixture_meas {p : ℝ → ℝ} (hp : Measurable p) :
    Measurable (fun a : ℝ × ℝ => mixture M f H G (min a.1 1) (p a.1) a.2) :=
  ((hp.comp measurable_fst).mul
    (mean_joint (fun l T => jointRank M H G (trace M f l) T T))).add
      ((measurable_const.sub (hp.comp measurable_fst)).mul (mean_joint (observed M f H)))

def rankSlice (L u s : ℝ) :=
  mixture M f H G (min s 1) (switchWeight u s) s -
    ∫ t in Ioc s L, debit M f H G (min s 1) (switchMix u s) t

theorem rankSlice_eq (L u s : ℝ) (hs : s ≤ L) (hL : L ≤ 1) :
    rankSlice M f H G L u s = rankContribution M f H G L u s := by
  rw [rankSlice,min_eq_left (hs.trans hL),rankContribution,intervalIntegral.integral_of_le hs]

theorem rankSlice_meas (L u : ℝ) : Measurable (rankSlice M f H G L u) := by
  have hw : Measurable (switchWeight u) :=
    Measurable.ite measurableSet_Iio measurable_const (measurable_const.mul inv_meas)
  have hm : Measurable (switchMix u) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hd : Measurable (fun p : ℝ × ℝ => debit M f H G (min p.1 1) (switchMix u p.1) p.2) :=
    (((factor_meas.comp (measurable_fst.min measurable_const)).mul
      (inv_meas.comp measurable_snd)).mul (speed_meas.comp measurable_snd)).mul
        (mixture_meas M f H G hm)
  have hi : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioc p.1 L} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have he : Measurable (Function.uncurry (fun s => (Ioc s L).indicator
      (debit M f H G (min s 1) (switchMix u s)))) := hd.indicator hi
  unfold rankSlice
  simp_rw [← integral_indicator measurableSet_Ioc]
  exact ((mixture_meas M f H G hw).comp (measurable_id.prodMk measurable_id)).sub
    he.stronglyMeasurable.integral_prod_right.measurable

end
end Secretary.General.Forecast.Rings
