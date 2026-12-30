import Secretary.RingJoint

/-! Uniform integrable bounds for the checkpoint rank payment. -/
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

theorem rank_norm (U : Items n) : ‖(M.rank U : ℝ)‖ ≤ n := by
  have hb := (Arrival.nominee_basis M U ∅ U (fun _ => 0)
    (Finset.empty_subset _) Finset.Subset.rfl M.empty).2.1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),← hb.card]
  exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

theorem joint_norm (s t : ℝ) : ‖jointMean M f H G s t t‖ ≤ (n:ℝ) + n := by
  unfold jointMean
  refine (norm_integral_le_of_norm_le_const (C:=(n:ℝ)+n) ?_).trans_eq ?_
  · filter_upwards with z
    exact (norm_sub_le _ _).trans (add_le_add (rank_norm M _) (rank_norm M _))
  rw [probReal_univ,mul_one]

theorem level_norm (s t : ℝ) : ‖level M f H s t‖ ≤ (n:ℝ) + n := by
  have h (U : Items n) : ‖(U.card : ℝ)‖ ≤ n := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin n)
  unfold level
  refine (norm_integral_le_of_norm_le_const (C:=(n:ℝ)+n) ?_).trans_eq ?_
  · filter_upwards with z
    exact (norm_add_le _ _).trans (add_le_add (h _) (h _))
  rw [probReal_univ,mul_one]

theorem mixture_norm (s t : ℝ) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    ‖mixture M f H G s p t‖ ≤ (n:ℝ) + n := by
  unfold mixture
  have hh := sub_nonneg.mpr hp.2
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Real.norm_of_nonneg hp.1,Real.norm_of_nonneg hh]
  exact (add_le_add (mul_le_mul_of_nonneg_left (joint_norm M f H G s t) hp.1)
    (mul_le_mul_of_nonneg_left (level_norm M f H s t) hh)).trans_eq (by ring)

variable {u s t L : ℝ}

theorem speed_bound (hs : start ≤ s) : speed s ∈ Icc (0:ℝ) start⁻¹ :=
  ⟨inv_nonneg.mpr (hor_mem hs).1,inv_anti₀ start_lt.1 (hor_range hs).1⟩

theorem factor_bound (hs : start ≤ s) (h : s ≤ t) :
    factor s * invFactor t ∈ Icc (0:ℝ) 1 := by
  have ht := factor_gt (hs.trans h)
  rw [invFactor,← div_eq_mul_inv]
  exact ⟨(div_pos (factor_gt hs) ht).le,(div_le_one ht).mpr (factor_increasing h)⟩

theorem debit_norm (hs : start ≤ s) (hst : s ≤ t) (u : ℝ) :
    ‖debit M f H G s (switchMix u s) t‖ ≤ start⁻¹ * ((n:ℝ) + n) := by
  have hp : switchMix u s ∈ Icc (0:ℝ) 1 := by unfold switchMix; split <;> simp
  have ha := factor_bound hs hst
  have hb := speed_bound (hs.trans hst)
  rw [debit,norm_mul,norm_mul,Real.norm_of_nonneg ha.1,Real.norm_of_nonneg hb.1]
  have he := (mul_le_of_le_one_left hb.1 ha.2).trans hb.2
  exact mul_le_mul he (mixture_norm M f H G s t hp) (norm_nonneg _) (hb.1.trans hb.2)

def totalBound (n : ℕ) : ℝ := (n:ℝ) + n + start⁻¹ * ((n:ℝ) + n)

theorem contribution_norm (hu : start ≤ u) (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) :
    ‖rankContribution M f H G L u s‖ ≤ totalBound n := by
  have hp : switchWeight u s ∈ Icc (0:ℝ) 1 := by
    unfold switchWeight
    split
    · simp
    next h => exact factor_bound hu (le_of_not_gt h)
  have ht := start_lt.1
  have hl : |L - s| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=debit M f H G s (switchMix u s)) (a:=s) (b:=L) (C:=start⁻¹ * ((n:ℝ) + n))
    (fun t ht => debit_norm M f H G hs (by rw [uIoc_of_le h] at ht; exact ht.1.le) u)
  exact (norm_sub_le _ _).trans (add_le_add (mixture_norm M f H G s s hp)
    (he.trans (mul_le_of_le_one_right (by positivity) hl)))

variable (d : Fin n → ℝ)

def slices (L u s : ℝ) := ∫ v, rankSlice M f (exteriors f d v) (owners f d v) L u s

theorem slices_meas (L u : ℝ) : Measurable (slices M f d L u) := by
  have he : Measurable (Function.uncurry (fun s v =>
      rankSlice M f (exteriors f d v) (owners f d v) L u s)) :=
    along (f:=fun p b => rankSlice M f b.1 b.2 L u p.1)
      ((bands_meas f d).comp measurable_snd)
        (fun b => (rankSlice_meas M f b.1 b.2 L u).comp measurable_fst)
  exact he.stronglyMeasurable.integral_prod_right.measurable

theorem slices_eq (h : s ≤ L) (hL : L ≤ 1) :
    slices M f d L u s = ∫ v, rankContribution M f (exteriors f d v) (owners f d v) L u s := by
  unfold slices
  simp_rw [rankSlice_eq M f _ _ L u s h hL]

theorem slices_norm (hd : ∀ i, 0 ≤ d i) (hu : start ≤ u) (hs : start ≤ s)
    (h : s ≤ L) (hL : L ≤ 1) :
    ‖slices M f d L u s‖ ≤
      ∫ v, (Ioc 0 (ceiling f)).indicator (fun _ => totalBound n) v := by
  have hi : IntegrableOn (fun _ => totalBound n) (Ioc 0 (ceiling f)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  rw [slices_eq M f d h hL]
  refine norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_Ioc).mpr hi) ?_
  filter_upwards with v
  by_cases hv : v ∈ Ioc 0 (ceiling f)
  · rw [Set.indicator_of_mem hv]
    exact contribution_norm M f _ _ hu hs h hL
  change ‖rankContribution M f (bands f d v).1 (bands f d v).2 L u s‖ ≤ _
  rw [bands_off f d hd hv,blank_contribution,norm_zero,Set.indicator_of_notMem hv]

theorem rankPayment_int (hd : ∀ i, 0 ≤ d i) (hu : start ≤ u)
    (h : start ≤ L) (hL : L ≤ 1) :
    IntervalIntegrable (rankPayment M f d L u) volume start L := by
  have hi : IntervalIntegrable (slices M f d L u) volume start L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    let c := ∫ v, (Ioc 0 (ceiling f)).indicator (fun _ => totalBound n) v
    have hc : IntegrableOn (fun _ => c) (Ioc start L) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    apply Integrable.mono' hc (slices_meas M f d L u).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact slices_norm M f d hd hu hs.1.le hs.2 hL
  refine IntervalIntegrable.congr ?_
    (hi.continuousOn_mul (speed_cont.mono (on_tail le_rfl h hL)))
  intro s hs
  rw [uIoc_of_le h] at hs
  exact congrArg (fun a : ℝ => speed s * a) (slices_eq M f d hs.2 hL)

end
end Secretary.General.Forecast.Rings
