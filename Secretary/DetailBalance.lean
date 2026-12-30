import Secretary.DetailGenerator

/-! The generator commutes with averaging over the calendar.
Integrate the pathwise jump and drift to recover the exact equation. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

variable (d : Detail k) (p : Plan k)

def detailMean (t : ℝ) (i : Address k) :=
  ∫ w, detailRow d (pathAt p t w) t i ∂pathLaw p

theorem detailMean_integrable (t : ℝ) (i : Address k) :
    Integrable (fun w => detailRow d (pathAt p t w) t i) (pathLaw p) :=
  observation_integrable p (detailObservation d i) t

theorem detailMean_nonneg (t : ℝ) : 0 ≤ detailMean d p t :=
  fun i => integral_nonneg (fun w => (detail_bounds d (pathAt p t w) t i).1)

def detailForm (r : Row k → ℕ) (t : ℝ) (i : Address k) :
    (Address k → ℝ) →ₗ[ℝ] ℝ where
  toFun x := detailRate d r t x i
  map_add' := by
    intro x y
    simp only [detailRate,detailIn,detailDrift,feed,Pi.add_apply]
    ring
  map_smul' := by
    intro a x
    simp only [detailRate,detailIn,detailDrift,feed,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem detail_average (r : Row k → ℕ) (t : ℝ) (i : Address k) :
    (∫ w, detailRate d r t (detailRow d (pathAt p t w) t) i ∂pathLaw p) =
      detailRate d r t (detailMean d p t) i := by
  let Y := fun w => detailRow d (pathAt p t w) t
  have h : Integrable Y (pathLaw p) := integrable_pi_iff.mpr (detailMean_integrable d p t)
  have he : detailMean d p t = ∫ w, Y w ∂pathLaw p := by
    ext j
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Address k => ℝ) j).integral_comp_comm h
  rw [he]
  exact (detailForm d r t i).toContinuousLinearMap.integral_comp_comm h

def detailRhs (r : Row k → ℕ) (i : Address k) (t : ℝ) :=
  detailRate d r t (detailMean d p t) i / t

variable (i : Address k)

theorem detail_time_rate (hk : 0 < k) {t : ℝ} (ht : cutoffTime p < t) (ht' : t ≤ 1) :
    driftMean p (detailObservation d i) t +
      jumpMean p (detailObservation d i) t =
      detailRhs d p (p.row (cellIndex p t)) i t := by
  let j := detailObservation d i
  have hd : Integrable (fun w => drift p j (timeSort w) t) (pathLaw p) :=
    Integrable.of_bound (drift_meas p j (timeSort_meas measurable_id)
      measurable_const).aestronglyMeasurable _ (Filter.Eventually.of_forall
        fun w => drift_bound p j _ (cutoffTime_pos p) ht.le)
  have hj : Integrable (fun v : Events ℝ × ℝ =>
      jump p j (pathAt p t v.1) (t,v.2)) ((pathLaw p).prod unitBirth) :=
    Integrable.of_bound (jump_meas p j (pathAt_meas p measurable_const measurable_fst)
      (measurable_const.prodMk measurable_snd)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => jump_bound p j _ _)
  rw [driftMean,jumpMean,← integral_const_mul,
    ← integral_add hd (hj.integral_prod_left.const_mul _),detailRhs,← detail_average,
    ← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    (detail_conditional d (pathAt p t w) p i hk ht ht').symm)


theorem detail_cell_rate {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    {t : ℝ} (ht : t ∈ Ioc (tick p.den B) (tick p.den (B+1))) :
    driftMean p (detailObservation d i) t + jumpMean p (detailObservation d i) t =
      detailRhs d p (p.row B) i t := by
  obtain ⟨h₁,_,h₂⟩ := tick_bounds p ha hb
  rw [detail_time_rate d p i hk (h₁.trans_lt ht.1) (ht.2.trans h₂),cellIndex_eq p ht]

theorem detail_regular {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den) :
    IntervalIntegrable (detailRhs d p (p.row B) i) volume
      (tick p.den B) (tick p.den (B+1)) := by
  obtain ⟨h₁,h₂,_⟩ := tick_bounds p ha hb
  refine IntervalIntegrable.congr ?_ ((driftMean_integrable p (detailObservation d i)
    ((cutoffTime_pos p).trans_le h₁) h₂).add (jumpMean_integrable p (detailObservation d i) h₂))
  rw [uIoc_of_le h₂]
  exact fun _ ht => detail_cell_rate d p i hk ha hb ht

theorem detail_balance {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    (t : ℝ) (ht : t ∈ Icc (tick p.den B) (tick p.den (B+1))) :
    detailMean d p t i =
      detailMean d p (tick p.den B) i +
        ∫ s in tick p.den B..t, detailRhs d p (p.row B) i s := by
  obtain ⟨h₁,_,h₂⟩ := tick_bounds p ha hb
  change (∫ w, (detailObservation d i).read (pathAt p t w) t ∂pathLaw p) = _
  rw [path_increment p (detailObservation d i) ((cutoffTime_pos p).trans_le h₁) ht.1 (ht.2.trans h₂)]
  apply congrArg (_ + ·)
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact Filter.Eventually.of_forall fun _ hs =>
    detail_cell_rate d p i hk ha hb ⟨hs.1,hs.2.trans ht.2⟩

end
end Secretary.RankStop
