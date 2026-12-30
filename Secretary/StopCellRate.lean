import Secretary.StopConditional

/-! On each grid cell, the expected jump and drift give the rate
in the certified column equations, including at the right endpoint. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Slot k)

theorem path_rate (hk : 0 < k) {t : ℝ} (ht : cutoffTime p < t) (ht' : t ≤ 1) :
    driftMean p (ordinaryObservation i) t + jumpMean p (ordinaryObservation i) t =
      meanChange (pathLaw p) (pathAt p) (p.row (cellIndex p t)) i t := by
  have hd : Integrable (fun w => drift p (ordinaryObservation i) (timeSort w) t) (pathLaw p) :=
    Integrable.of_bound (drift_meas p (ordinaryObservation i) (timeSort_meas measurable_id)
      measurable_const).aestronglyMeasurable _ (Filter.Eventually.of_forall
        fun w => drift_bound p (ordinaryObservation i) _ (cutoffTime_pos p) ht.le)
  have hj : Integrable (fun v : Events ℝ × ℝ =>
      jump p (ordinaryObservation i) (pathAt p t v.1) (t,v.2)) ((pathLaw p).prod unitBirth) :=
    Integrable.of_bound (jump_meas p (ordinaryObservation i) (pathAt_meas p measurable_const measurable_fst)
      (measurable_const.prodMk measurable_snd)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => jump_bound p (ordinaryObservation i) _ _)
  rw [driftMean,jumpMean,← integral_const_mul,
    ← integral_add hd (hj.integral_prod_left.const_mul _),meanChange,← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w =>
    (conditional_rate p i hk (pathAt p t w) ht ht').symm)

theorem tick_bounds {B : ℕ} (ha : p.first ≤ B) (hb : B < p.den) :
    cutoffTime p ≤ tick p.den B ∧ tick p.den B ≤ tick p.den (B+1) ∧
      tick p.den (B+1) ≤ 1 := by
  have hp : (0:ℝ) < p.den := by exact_mod_cast p.pos.trans p.lt
  unfold cutoffTime tick
  refine ⟨div_le_div_of_nonneg_right ?_ hp.le,
    div_le_div_of_nonneg_right ?_ hp.le,(div_le_one hp).mpr ?_⟩ <;> exact_mod_cast (by omega)

theorem cell_rate {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    {t : ℝ} (ht : t ∈ Ioc (tick p.den B) (tick p.den (B+1))) :
    driftMean p (ordinaryObservation i) t + jumpMean p (ordinaryObservation i) t =
      meanChange (pathLaw p) (pathAt p) (p.row B) i t := by
  obtain ⟨h₁,_,h₂⟩ := tick_bounds p ha hb
  rw [path_rate p i hk (h₁.trans_lt ht.1) (ht.2.trans h₂),cellIndex_eq p ht]

theorem cell_regular {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den) :
    IntervalIntegrable (meanChange (pathLaw p) (pathAt p) (p.row B) i) volume
      (tick p.den B) (tick p.den (B+1)) := by
  obtain ⟨h₁,h₂,_⟩ := tick_bounds p ha hb
  refine IntervalIntegrable.congr ?_ ((driftMean_integrable p (ordinaryObservation i)
    ((cutoffTime_pos p).trans_le h₁) h₂).add (jumpMean_integrable p (ordinaryObservation i) h₂))
  rw [uIoc_of_le h₂]
  exact fun _ ht => cell_rate p i hk ha hb ht

theorem cell_balance {B : ℕ} (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    (t : ℝ) (ht : t ∈ Icc (tick p.den B) (tick p.den (B+1))) :
    rowMean (pathLaw p) (pathAt p) k t i =
      rowMean (pathLaw p) (pathAt p) k (tick p.den B) i +
        ∫ s in tick p.den B..t, meanChange (pathLaw p) (pathAt p) (p.row B) i s := by
  obtain ⟨h₁,_,h₂⟩ := tick_bounds p ha hb
  change (∫ w, (ordinaryObservation i).read (pathAt p t w) t ∂pathLaw p) = _
  rw [path_increment p (ordinaryObservation i) ((cutoffTime_pos p).trans_le h₁) ht.1 (ht.2.trans h₂)]
  apply congrArg (_ + ·)
  apply intervalIntegral.integral_congr_ae
  rw [uIoc_of_le ht.1]
  exact Filter.Eventually.of_forall fun _ hs =>
    cell_rate p i hk ha hb ⟨hs.1,hs.2.trans ht.2⟩

end
end Secretary.RankStop
