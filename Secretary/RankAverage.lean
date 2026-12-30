import Secretary.Weight

/-! Average the two rank inequalities with dt/t². The owner term
has the same coefficient on the two intervals, and its logarithm
integrates to one for the chosen cutoff. -/
open MeasureTheory Set
namespace Secretary.Master
open Arrival Payments Payments.Weight
variable {r : ℝ} {G E D : ℝ → ℝ}

theorem average_piece {a c : ℝ} (hp : 0 < a) (hc : a ≤ c)
    (hG : IntervalIntegrable (fun t => G t / t) volume a c)
    (hE : IntervalIntegrable (fun t => E t / t^2) volume a c)
    (hD : IntervalIntegrable (fun t => D t / t^2) volume a c)
    (h : ∀ t ∈ Icc a c, cutoff * (t * r + E t) ≤ t * G t + D t) :
    cutoff * r * Real.log (c/a) + cutoff * (∫ t in a..c, E t / t^2) ≤
      (∫ t in a..c, G t / t) + ∫ t in a..c, D t / t^2 := by
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t) volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hc]
    exact continuousOn_const.div continuousOn_id fun t ht => (hp.trans_le ht.1).ne'
  rw [← integral_one_div_of_pos hp (hp.trans_le hc),
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hE.const_mul _),
    ← intervalIntegral.integral_add hG hD]
  apply intervalIntegral.integral_mono_on hc ((hi.const_mul _).add (hE.const_mul _)) (hG.add hD)
  intro t ht
  have ht0 := hp.trans_le ht.1
  convert! div_le_div_of_nonneg_right (h t ht) (sq_nonneg t) using 1 <;> field_simp

theorem rank_average {D' : ℝ → ℝ}
    (hG : IntervalIntegrable (fun t => G t / t) volume cutoff 1)
    (hE : IntervalIntegrable (fun t => E t / t^2) volume cutoff 1)
    (hD : IntervalIntegrable (fun t => D t / t^2) volume cutoff 1)
    (hD' : IntervalIntegrable (fun t => D' t / t^2) volume cutoff 1)
    (h : ∀ t ∈ Icc cutoff 1,
      cutoff * (t * r + E t) ≤ t * G t + D t ∧ cutoff * (t * r) ≤ t * G t + D' t) :
    cutoff * r + cutoff * (∫ t in cutoff..b, E t / t^2) ≤
      (∫ t in cutoff..1, G t / t) +
      (∫ t in cutoff..b, D t / t^2) + ∫ t in b..1, D' t / t^2 := by
  have ha : uIcc cutoff b ⊆ uIcc cutoff 1 := by
    rw [uIcc_of_le pb.le,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_right b1.le
  have hb : uIcc b 1 ⊆ uIcc cutoff 1 := by
    rw [uIcc_of_le b1.le,uIcc_of_le cutoff_bounds.2]
    exact Icc_subset_Icc_left pb.le
  have h1 := average_piece (r := r) cutoff_bounds.1 pb.le (hG.mono_set ha)
    (hE.mono_set ha) (hD.mono_set ha) (fun t ht => (h t ⟨ht.1,ht.2.trans b1.le⟩).1)
  have h2 := average_piece (r := r) (E := fun _ => 0) b_pos b1.le (hG.mono_set hb)
    (by simp) (hD'.mono_set hb)
    (fun t ht => by simpa using (h t ⟨pb.le.trans ht.1,ht.2⟩).2)
  simp only [zero_div,intervalIntegral.integral_zero,mul_zero,add_zero] at h2
  have he : Real.log (b / cutoff) + Real.log (1 / b) = 1 := by
    rw [Real.log_div b_pos.ne' cutoff_bounds.1.ne',Real.log_div one_ne_zero b_pos.ne',
      Real.log_one,show Real.log cutoff = -1 by simp [cutoff,one_div]]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hG.mono_set ha) (hG.mono_set hb)]
  linarith only [h1,h2,congrArg (fun x => cutoff * r * x) he]

end Secretary.Master
