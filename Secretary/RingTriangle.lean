import Secretary.RingBalance

/-! Reversing the triangular time integral in the rank payment. -/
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

open Master.Allocation (boxLaw)
variable (H G : Items n → Items n)
variable {u L : ℝ}

def kernel (u t s : ℝ) := speed s * debit M f H G s (switchMix u s) t

theorem kernel_int (u : ℝ) (h : start ≤ L) (hL : L ≤ 1) :
    Integrable (fun p : ℝ × ℝ => kernel M f H G u p.1 p.2)
      ((boxLaw start L).prod (boxLaw start L)) := by
  let μ := boxLaw start L
  have : IsFiniteMeasure μ := ⟨by simp [μ,boxLaw,Real.volume_Ioc]⟩
  have hu := on_tail le_rfl h hL
  have hi : Integrable (fun t => speed t * invFactor t) μ :=
    ((speed_cont.mul inv_cont).mono hu).intervalIntegrable.1
  have hj : Integrable (fun s => speed s * factor s) μ :=
    ((speed_cont.mul factor_cont.continuousOn).mono hu).intervalIntegrable.1
  have hs : ∀ᵐ s ∂μ, s ∈ Ioc start L := ae_restrict_mem measurableSet_Ioc
  have hm : Measurable (switchMix u) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  let g := fun p : ℝ × ℝ => mixture M f H G (min p.2 1) (switchMix u p.2) p.1
  have hg : Measurable g := (mixture_meas M f H G hm).comp measurable_swap
  have hb : ∀ᵐ p ∂μ.prod μ, ‖g p‖ ≤ (n:ℝ) + n := by
    filter_upwards with p
    apply mixture_norm
    unfold switchMix
    split <;> simp
  refine ((hi.mul_prod hj).mul_bdd hg.aestronglyMeasurable hb).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with p hp
  dsimp only [kernel,debit,g]
  rw [min_eq_left (hp.2.trans hL)]
  ring

def initialTerm (u t : ℝ) := speed t * mixture M f H G t (switchWeight u t) t

theorem initialTerm_int (hu : start ≤ u) (h : start ≤ L) (hL : L ≤ 1) :
    IntervalIntegrable (initialTerm M f H G u) volume start L := by
  have hi := (speed_cont.mono (on_tail le_rfl h hL)).intervalIntegrable (μ:=volume)
  have hw : Measurable (switchWeight u) :=
    Measurable.ite measurableSet_Iio measurable_const (measurable_const.mul inv_meas)
  have hm := (mixture_meas M f H G hw).comp (measurable_id.prodMk measurable_id)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
  have ha := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mp hi
  have hb : ∀ᵐ s ∂volume.restrict (Ioc start L),
      ‖mixture M f H G (min s 1) (switchWeight u s) s‖ ≤ (n:ℝ) + n := by
    filter_upwards with s
    apply mixture_norm
    unfold switchWeight
    split
    · simp
    next h => exact factor_bound hu (le_of_not_gt h)
  refine (Integrable.mul_bdd ha hm.aestronglyMeasurable hb).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [initialTerm,min_eq_left (hs.2.trans hL)]

def outer (u t : ℝ) :=
  initialTerm M f H G u t - ∫ s in start..t, kernel M f H G u t s

def inner (L u s : ℝ) := speed s * rankContribution M f H G L u s

theorem time_swap (hu : start ≤ u) (h : start ≤ L) (hL : L ≤ 1) :
    IntervalIntegrable (outer M f H G u) volume start L ∧
      IntervalIntegrable (inner M f H G L u) volume start L ∧
      (∫ s in start..L, inner M f H G L u s) = ∫ t in start..L, outer M f H G u t := by
  have ha := initialTerm_int M f H G hu h hL
  obtain ⟨hi,hj,he⟩ := Master.Allocation.swap h (F:=kernel M f H G u)
    (kernel_int M f H G u h hL)
  have hh : inner M f H G L u = fun s =>
      initialTerm M f H G u s - ∫ t in s..L, kernel M f H G u t s := by
    funext s
    simp only [inner,initialTerm,rankContribution,kernel,intervalIntegral.integral_const_mul,mul_sub]
  rw [hh]
  refine ⟨ha.sub hi,ha.sub hj,?_⟩
  unfold outer
  rw [intervalIntegral.integral_sub ha hj,intervalIntegral.integral_sub ha hi,he]

end
end Secretary.General.Forecast.Rings
