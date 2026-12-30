import Secretary.RingPayments
import Secretary.LogTime

/-! A rate identity for the master clock. If the conditional expected
increase at the next uniform mark is K/n, its unconditional rate in
physical time is the expected K divided by time. -/
open MeasureTheory ProbabilityTheory Set
namespace Secretary.Master
open Arrival Residual
noncomputable section
variable {n : ℕ} (K : Statistic n)

def Observable : Prop := ∀ m : ℕ, Measurable fun p : ℝ × (Fin m → ℝ) =>
  K.read p.1 (rings (schedule p.2) p.1)

theorem observable_mean (hK : Observable K) : Measurable K.mean := by
  have hm : Measurable (fun p : ℝ × ℕ => K.given p.1 p.2) :=
    measurable_from_prod_countable_left fun m =>
      ((hK m).stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := poissonMeasure n)).measurable

theorem pay_measurable (hK : Observable K) (s : ℝ) (m : ℕ) :
    Measurable (paymentTest K.read s m) := by
  have ht : Measurable (fun p : ℝ × (Fin m → ℝ) => time p.1) :=
    (measurable_fst.sub_const _).exp
  exact Measurable.ite (measurableSet_le ht measurable_const)
    ((hK m).comp (ht.prodMk measurable_snd)) measurable_const

theorem pay_bound (s : ℝ) (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    ‖paymentTest K.read s m p‖ ≤ 2 * (n:ℝ) := by
  unfold paymentTest
  split
  · exact (Real.norm_of_nonneg (K.bounds _ _).1).le.trans (K.bounds _ _).2
  · simp

theorem pay_mean (s a : ℝ) :
    (∫ m, ∫ u, paymentTest K.read s m (a,u) ∂birthLaw m ∂poissonMeasure n) =
      if time a ≤ s then K.mean (time a) else 0 := by
  by_cases h : time a ≤ s <;> simp [paymentTest,h,Statistic.mean,Statistic.given]

theorem rate_identity (hK : Observable K) (hn : 0 < n)
    (P : List ℝ → ℝ) (h0 : P [] = 0)
    (h : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → ∀ t, (∀ a ∈ l, a ≤ t) →
      (n:ℝ) * P (l ++ [t]) = n * P l + K.read t l)
    (s : ℝ) (hs : s ∈ Icc cutoff 1) :
    (∫ m, ∫ u, P (rings (schedule u) s) ∂birthLaw m ∂poissonMeasure n) =
      ∫ t in cutoff..s, K.mean t / t := by
  have he (m : ℕ) : (∫ u, pointSum (paymentTest K.read s) m u ∂birthLaw m) =
      (n:ℝ) * ∫ u, P (rings (schedule u) s) ∂birthLaw m := by
    rw [← integral_const_mul]
    exact integral_congr_ae (sum_identity K.read s (fun l => n * P l)
      (by simp [h0]) h m)
  have hp := add_point n _ (pay_measurable K hK s) (pay_bound K s)
  simp only [he,pay_mean,NNReal.coe_natCast] at hp
  rw [integral_const_mul,time_integral s hs K.mean] at hp
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) hp

theorem rate_integrable (hK : Observable K) :
    IntervalIntegrable (fun s => K.mean s / s) volume cutoff 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le Payments.cutoff_bounds.2]
  have hp := Payments.cutoff_bounds.1
  apply (integrable_const (2 * (n:ℝ) / cutoff)).mono'
    ((observable_mean K hK).div measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change ‖K.mean s / s‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg (K.mean_bounds' s).1 (hp.le.trans hs.1))]
  exact div_le_div₀ (by positivity) (K.mean_bounds' s).2 hp hs.1

def primitive (s : ℝ) := ∫ t in cutoff..s, K.mean t / t

theorem primitive_ac (hK : Observable K) :
    AbsolutelyContinuousOnInterval (primitive K) cutoff 1 :=
  (rate_integrable K hK).absolutelyContinuousOnInterval_intervalIntegral (by simp)

theorem primitive_rate (hK : Observable K) :
    ∀ᵐ s ∂volume.restrict (Icc cutoff 1), deriv (primitive K) s = K.mean s / s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(rate_integrable K hK).ae_hasDerivAt_integral] with s hd hs
  exact (hd (by rwa [uIcc_of_le Payments.cutoff_bounds.2]) cutoff (by simp)).deriv

end
end Secretary.Master
