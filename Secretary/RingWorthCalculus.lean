import Secretary.RingThinChanges

/-! Calculus for the maximum-weight independent extension. At a tie
any maximizing set gives the derivative wherever the maximum and its
individual weights are differentiable. -/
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

variable {A : Items n} (T : Items n) {w v : Fin n → ℝ}

theorem worth_delta (ha : M.indep A = true) (hv : ∀ i, 0 ≤ v i) (w : Fin n → ℝ) :
    worth M A T w - worth M A T v ≤ ∑ i, dist (w i) (v i) := by
  obtain ⟨hs,hi⟩ := packing_valid M A T w ha
  refine le_trans (sub_le_sub le_rfl (worth_upper M A T v hv hs hi)) ?_
  rw [worth,← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum (fun i _ => (le_abs_self (w i - v i)).trans_eq (Real.dist_eq _ _).symm)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => dist_nonneg))

theorem worth_dist (ha : M.indep A = true) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) :
    dist (worth M A T w) (worth M A T v) ≤ ∑ i, dist (w i) (v i) := by
  rw [Real.dist_eq,abs_le']
  refine ⟨worth_delta M T ha hv w,?_⟩
  simp only [neg_sub,dist_comm (w _) (v _)]
  exact worth_delta M T ha hw v

variable {a b x : ℝ} {W : ℝ → Fin n → ℝ}

open AbsolutelyContinuousOnInterval in
theorem worth_ac (ha : M.indep A = true)
    (hw : ∀ y ∈ Set.uIcc a b, ∀ i, 0 ≤ W y i)
    (hi : ∀ i, AbsolutelyContinuousOnInterval (fun y => W y i) a b) :
    AbsolutelyContinuousOnInterval (fun y => worth M A T (W y)) a b := by
  unfold AbsolutelyContinuousOnInterval at *
  have h := tendsto_finsetSum (f:=fun i (E : ℕ × (ℕ → ℝ × ℝ)) =>
    ∑ j ∈ Finset.range E.1, dist (W (E.2 j).1 i) (W (E.2 j).2 i))
    (a:=fun _ => (0:ℝ)) Finset.univ (fun i _ => hi i)
  rw [Finset.sum_const_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
  rw [Filter.eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j hj =>
    worth_dist M T ha (hw _ (hE.1 j hj).1) (hw _ (hE.1 j hj).2)

theorem worth_deriv (ha : M.indep A = true)
    (hw : ∀ᶠ y in nhds x, ∀ i, 0 ≤ W y i)
    (hi : ∀ i, HasDerivAt (fun y => W y i) (v i) x)
    (hs : DifferentiableAt ℝ (fun y => worth M A T (W y)) x) :
    deriv (fun y => worth M A T (W y)) x = ∑ i ∈ packing M A T (W x), v i := by
  let K := packing M A T (W x)
  have hk := packing_valid M A T (W x) ha
  have hd := HasDerivAt.fun_sum (u:=K) (A:=fun i y => W y i) (A':=v) (fun i _ => hi i)
  have he : IsLocalMin (fun y => worth M A T (W y) - ∑ i ∈ K, W y i) x := by
    filter_upwards [hw] with y hy
    change (∑ i ∈ K, W x i) - (∑ i ∈ K, W x i) ≤ _
    rw [sub_self]
    exact sub_nonneg.mpr (worth_upper M A T _ hy hk.1 hk.2)
  exact sub_eq_zero.mp (he.hasDerivAt_eq_zero (hs.hasDerivAt.sub hd))

theorem worth_deriv_ae (ha : M.indep A = true)
    (hw : ∀ y ∈ Icc a b, ∀ i, 0 ≤ W y i)
    (hi : ∀ i, AbsolutelyContinuousOnInterval (fun y => W y i) a b) (hab : a ≤ b)
    {V : ℝ → Fin n → ℝ}
    (hd : ∀ᵐ y ∂volume.restrict (Ioo a b), ∀ i, HasDerivAt (fun x => W x i) (V y i) y) :
    ∀ᵐ y ∂volume.restrict (Ioo a b), deriv (fun x => worth M A T (W x)) y =
      ∑ i ∈ packing M A T (W y), V y i := by
  have hc := worth_ac M T ha (by rwa [Set.uIcc_of_le hab]) hi
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hd,
    ae_restrict_of_ae hc.ae_differentiableAt] with y hy he h
  have hx : y ∈ Set.uIcc a b := Set.uIcc_of_le hab ▸ Ioo_subset_Icc_self hy
  exact worth_deriv M T ha (Filter.eventually_of_mem (Icc_mem_nhds hy.1 hy.2)
    (fun x hx => hw x hx)) he (h hx)

theorem tilt_integral {P : ℝ → ℝ} (hp : AbsolutelyContinuousOnInterval P 0 1) :
    (∫ y in (0:ℝ)..1, (1 - y) * -deriv P y) = P 0 - ∫ y in (0:ℝ)..1, P y := by
  let w := fun y : ℝ => 1 - y
  have hw : AbsolutelyContinuousOnInterval w 0 1 :=
    ((LipschitzWith.const (1:ℝ)).sub LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
  have hm := hw.mul hp
  have he : (fun y => (1-y) * -deriv P y) =ᵐ[volume.restrict (uIoc 0 1)]
      fun y => -deriv (w * P) y - P y := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hp.ae_differentiableAt]
      with y hy h
    have hx : y ∈ Set.uIcc (0:ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hy
    have hd : HasDerivAt w (-1) y := (hasDerivAt_id' y).const_sub 1
    rw [(hd.mul (h hx).hasDerivAt).deriv]
    unfold w
    ring
  have hn : IntervalIntegrable (fun y => -deriv (w * P) y) volume 0 1 :=
    hm.intervalIntegrable_deriv.neg
  rw [intervalIntegral.integral_congr_ae_restrict he,
    intervalIntegral.integral_sub hn hp.continuousOn.intervalIntegrable,
    intervalIntegral.integral_neg,hm.integral_deriv_eq_sub]
  simp [w]

end
end Secretary.General.Forecast.Rings
