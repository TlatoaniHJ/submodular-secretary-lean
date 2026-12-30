import Secretary.RingThinSlope

/-! Integrable bills for individual labels. Erasing a competitor
preserves every other item in the greedy extension. -/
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

variable (O : Items n) (d : Fin n → ℝ) (U A B T : Items n)

theorem uniformCoin_cont (l : List (Fin n)) (F : Objective n) (J : Items n) :
    Continuous fun x : ℝ => coinMean l (fun _ => x) F J := by
  induction l generalizing J with
  | nil => exact continuous_const
  | cons i l ih =>
    exact ((continuous_const.sub continuous_id').mul (ih J)).add
      (continuous_id'.mul (ih (insert i J)))

theorem moving_sum_int {P : ℝ → Items n} (hp : Measurable P)
    {B : Fin n → ℝ → ℝ} (hb : ∀ i, Continuous (B i)) :
    IntervalIntegrable (fun r => ∑ i ∈ P r, B i r) volume 0 1 := by
  have hc : Continuous fun r => ∑ i, |B i r| := continuous_finsetSum _ fun i _ => (hb i).abs
  have hm : Measurable (fun p : Items n × ℝ => ∑ i ∈ p.1, B i p.2) := by
    apply measurable_from_prod_countable_right
    exact fun S => Finset.measurable_fun_sum _ fun i _ => (hb i).measurable
  refine (hc.intervalIntegrable 0 1).mono_fun'
    (hm.comp (hp.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with r
  simp only [Real.norm_eq_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _))

theorem uniformPacking_meas :
    Measurable fun r : ℝ => packing M B T (thinWeight f O d U A (fun _ => r)) := by
  have hh : Measurable (fun r : ℝ => fun _ : Fin n => r) := Measurable.of_eval fun _ => measurable_id
  have hv : Measurable (fun r : ℝ => thinWeight f O d U A (fun _ => r)) :=
    (thinWeight_meas f O d).comp ((measurable_const (a:=(U,A))).prodMk
      hh)
  exact (packing_meas M).comp ((measurable_const (a:=(B,T))).prodMk hv)

theorem slopeBill_int (c : Fin n) :
    IntervalIntegrable (fun r => slopeBill M f O d U A B T r c) volume 0 1 := by
  unfold slopeBill
  simp_rw [Finset.mul_sum]
  refine moving_sum_int (uniformPacking_meas M f O d U A B T)
    (B:=fun i r => (1 - r) * thinSlope f O d U A (fun _ => r) i c) ?_
  intro i
  apply (continuous_const.sub continuous_id').mul
  by_cases h : i ∈ O \ A ∧ c ∈ O \ A
  · simp only [thinSlope,h]
    exact (uniformCoin_cont _ _ _).neg
  simp only [thinSlope,h]
  exact continuous_const

def slopeTab (c : Fin n) := ∫ r in (0:ℝ)..1, slopeBill M f O d U A B T r c

def uniformMean := ∫ r in (0:ℝ)..1, uniformWorth M f O d U A B T r

variable {f O d}

theorem slopeTab_total (hs : Submodular f) (hd : Caps f O d) (ha : M.indep B = true) :
    ∑ c ∈ O, slopeTab M f O d U A B T c =
      uniformWorth M f O d U A B T 0 - uniformMean M f O d U A B T := by
  have e := slopeBill_integral M U A B T hs hd ha
  rwa [intervalIntegral.integral_finsetSum (f:=fun c r => slopeBill M f O d U A B T r c)
    (fun c _ => slopeBill_int _ _ _ _ _ _ _ _ _)] at e

theorem slopeTab_nonneg (hs : Submodular f) (hd : Caps f O d) (c : Fin n) :
    0 ≤ slopeTab M f O d U A B T c :=
  intervalIntegral.integral_nonneg zero_le_one fun _r hr =>
    mul_nonneg (sub_nonneg.mpr hr.2) (Finset.sum_nonneg fun i _ =>
      thinSlope_nonneg U A hs hd (fun _ => hr) i c)

theorem packing_erase (ha : M.indep A = true) (w : Fin n → ℝ) (c : Fin n) (S : Items n) :
    (packing M A (O ∩ S) w).erase c ⊆ packing M A (O ∩ S.erase c) w := by
  intro i hi
  obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
  obtain ⟨ho,hS⟩ := Finset.mem_inter.mp
    (Finset.mem_sdiff.mp ((packing_valid M A _ w ha).1 hi)).1
  exact Arrival.nominees_restrict M univ A (S:=A ∪ O ∩ S) (T:=A ∪ O ∩ S.erase c) w
    Finset.subset_union_left (Finset.union_subset_union_right
      (Finset.inter_subset_inter (Finset.Subset.refl O) (erase_subset _ _)))
    (subset_univ _) ha (Finset.mem_inter.mpr ⟨hi,Finset.mem_union_right _ (Finset.mem_inter.mpr
      ⟨ho,Finset.mem_erase.mpr ⟨hne,hS⟩⟩)⟩)

theorem slopeTab_erase (hs : Submodular f) (hd : Caps f O d) (ha : M.indep B = true)
    (c : Fin n) (S : Items n) :
    slopeTab M f O d U A B (O ∩ S) c ≤ slopeTab M f O d U A B (O ∩ S.erase c) c := by
  refine intervalIntegral.integral_mono_on zero_le_one (slopeBill_int ..) (slopeBill_int ..) ?_
  intro r hr
  unfold slopeBill
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hr.2)
  rw [← Finset.sum_erase (f:=fun i => thinSlope f O d U A (fun _ => r) i c) _ (thinSlope_self ..)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (packing_erase M B ha _ c S)
    fun i _ _ => thinSlope_nonneg U A hs hd (fun _ => hr) i c

end
end Secretary.General.Forecast.Rings
