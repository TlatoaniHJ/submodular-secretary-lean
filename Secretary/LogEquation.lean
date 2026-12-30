import Secretary.LogDrift

/-! Weak forward equation for the full log, conditional on all birth times. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {φ : Log n → ℝ} {B : ℝ}

theorem equation (hn : 0 < n) (h : Test B φ) (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    mean M f b φ s = φ [] + ∫ v in cutoff..s, mean M f b (drift M f b φ v) v / v := by
  let K := fun v => avg M f b (drift M f b φ v)
  let P := fun l => n * (avg M f b φ l - φ [])
  have hz : P [] = 0 := by simp [P,initial]
  have hi (l : List ℝ) (v : ℝ) : P (l ++ [v]) = P l + K v l := by
    simp only [P,K,mul_sub,increment M f b φ hn]
    ring
  have he (m : ℕ) : (∫ u, pointSum (paymentTest K s) m u ∂birthLaw m) =
      (n:ℝ) * ∫ u, avg M f b φ (rings (schedule u) s) - φ [] ∂birthLaw m := by
    rw [← integral_const_mul]
    exact integral_congr_ae (sum_identity K s P hz (fun l _ v _ => hi l v) m)
  have hm (m : ℕ) : Measurable (paymentTest K s m) := by
    have ht : Measurable (fun p : ℝ × (Fin m → ℝ) => time p.1) :=
      (measurable_fst.sub_const _).exp
    exact Measurable.ite (measurableSet_le ht measurable_const)
      (avg_meas M f measurable_const measurable_snd
        (fun hl => drift_meas M f b h.1 hl ht) ht) measurable_const
  have hb (m : ℕ) (p : ℝ × (Fin m → ℝ)) : ‖paymentTest K s m p‖ ≤ n*(B+B) := by
    unfold paymentTest
    split
    · exact avg_bound M f b (drift_test M f b h _) _
    · simpa using (norm_nonneg _).trans ((drift_test M f b h 0).2 [])
  have hp := add_point n _ hm hb
  let G := fun v => mean M f b (drift M f b φ v) v
  have hv (a : ℝ) :
      (∫ m, ∫ u, paymentTest K s m (a,u) ∂birthLaw m ∂poissonMeasure n) =
        if time a ≤ s then G (time a) else 0 := by
    by_cases ht : time a ≤ s <;> simp [paymentTest,ht,G,K,mean,given]
  simp only [he,hv,NNReal.coe_natCast] at hp
  rw [integral_const_mul,center M f b h,time_integral s hs G] at hp
  exact eq_add_of_sub_eq' (mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) hp)

end
end Secretary.Master.History
