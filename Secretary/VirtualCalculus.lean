import Secretary.RankCalculus

/-! The product rule for the virtual exterior rank R. Applying the
earlier integrating factor to -R reverses the direction, and the
erasure inequality bounds the sum of the two drifts G and J. -/
open MeasureTheory Set
namespace Secretary.Master.Virtual

theorem product_bound {p t r : ℝ} (hp : 0 < p) (ht : p ≤ t)
    {R G J E D : ℝ → ℝ}
    (hg : IntervalIntegrable (fun s => G s / s) volume p t)
    (hr : IntervalIntegrable R volume p t)
    (hj : IntervalIntegrable J volume p t)
    (he : IntervalIntegrable E volume p t)
    (hd : IntervalIntegrable D volume p t)
    (hr' : ∀ s ∈ Icc p t, R s = r + ∫ v in p..s, G v / v)
    (h : ∀ s ∈ Icc p t, G s + J s ≤ E s - D s) :
    t * R t - (∫ s in p..t, R s) + (∫ s in p..t, J s) ≤
      p * r + ((∫ s in p..t, E s) - ∫ s in p..t, D s) := by
  have hG : IntervalIntegrable (fun s => -G s / s) volume p t := by
    simp only [neg_div]
    exact hg.neg
  have hR (s : ℝ) (hs : s ∈ Icc p t) : -R s = -r + ∫ v in p..s, -G v / v := by
    simp only [neg_div,intervalIntegral.integral_neg,hr' s hs]
    ring
  have hc := rank_calculus hp ht (R := fun s => -R s) (G := fun s => -G s)
    hG ((hr.add (he.sub hd)).sub hj) hR (by
      intro s hs
      linarith only [h s hs])
  rw [intervalIntegral.integral_sub (hr.add (he.sub hd)) hj,
    intervalIntegral.integral_add hr (he.sub hd),intervalIntegral.integral_sub he hd] at hc
  linarith only [hc]

end Secretary.Master.Virtual
