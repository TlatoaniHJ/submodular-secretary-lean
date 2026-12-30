import Secretary.ProbeDrift

/-! Integrate a signed drift against the master clock, keeping the
sample horizon fixed. No conditional distribution at a zero-probability
time is needed. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable {α : Type} [Recorder n α] (g : Measurement n α) (t s : ℝ)

set_option maxHeartbeats 800000 in
theorem pay_measurable (m : ℕ) :
    Measurable (paymentTest (read M f g t) s m) := by
  have ht : Measurable (fun p : ℝ × (Fin m → ℝ) => time p.1) :=
    (measurable_fst.sub_const _).exp
  exact Measurable.ite (measurableSet_le ht measurable_const)
    ((measurable_read M f g m).comp
      (((measurable_const (a := t)).prodMk ht).prodMk measurable_snd)) measurable_const

theorem pay_mean (a : ℝ) :
    (∫ m, ∫ u, paymentTest (read M f g t) s m (a,u) ∂birthLaw m ∂poissonMeasure n) =
      if time a ≤ s then mean M f g t (time a) else 0 := by
  by_cases h : time a ≤ s <;> simp [paymentTest,h,mean,given]

theorem signed_rate (hn : 0 < n) (hs : s ∈ Set.Icc cutoff 1)
    (P : List ℝ → ℝ) (h0 : P [] = 0)
    (h : ∀ l : List ℝ, ∀ v : ℝ,
      (n:ℝ) * P (l ++ [v]) = n * P l + read M f g t v l) :
    (∫ m, ∫ u, P (rings (schedule u) s) ∂birthLaw m ∂poissonMeasure n) =
      ∫ v in cutoff..s, mean M f g t v / v := by
  have he (m : ℕ) : (∫ u, pointSum (paymentTest (read M f g t) s) m u ∂birthLaw m) =
      (n:ℝ) * ∫ u, P (rings (schedule u) s) ∂birthLaw m := by
    rw [← integral_const_mul]
    exact integral_congr_ae (sum_identity _ s (fun l => n * P l)
      (by simp [h0]) (fun l _ v _ => h l v) m)
  obtain ⟨B,hB⟩ := bounded_probe g
  have hb (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
      ‖paymentTest (read M f g t) s m p‖ ≤ B := by
    unfold paymentTest
    split
    · exact read_bound M f g t _ _ hB
    · simpa using (norm_nonneg _).trans (hB (Recorder.save (n := n) []) ∅ ∅)
  have hp := add_point n _ (pay_measurable M f g t s) hb
  simp only [he,pay_mean,NNReal.coe_natCast] at hp
  rw [integral_const_mul,time_integral s hs (mean M f g t)] at hp
  exact mul_left_cancel₀ (by positivity : (n:ℝ) ≠ 0) hp

theorem center (c : ℝ) :
    (∫ m, ∫ u, read M f g t s (rings (schedule u) s) - c ∂birthLaw m ∂poissonMeasure n) =
      mean M f g t s - c := by
  have he (m : ℕ) :
      (∫ u, read M f g t s (rings (schedule u) s) - c ∂birthLaw m) =
        given M f g t s m - c := by
    rw [integral_sub (integrable_read M f g t s m) (integrable_const c)]
    simp [given]
  simp only [he]
  rw [integral_sub (integrable_given M f g t s) (integrable_const c)]
  simp [mean]

theorem drift_identity [Dynamics n α] (H : α → Items n → ℝ) (hn : 0 < n) (hs : s ∈ Set.Icc cutoff 1) :
    mean M f (lift H) t s =
      (∫ b, H (Recorder.save (n := n) []) (visible b t) ∂birthLaw n) +
      ∫ v in cutoff..s, mean M f (drift M f H) t v / v := by
  let L := read M f (lift H) t s
  have h (l : List ℝ) (v : ℝ) : (n:ℝ) * (L (l ++ [v]) - L []) =
      n * (L l - L []) + read M f (drift M f H) t v l := by
    have he : (n:ℝ) * L (l ++ [v]) = n * L l + read M f (drift M f H) t v l :=
      read_increment M f H t v l hn
    rw [mul_sub,mul_sub,he]
    ring
  have he := signed_rate M f (drift M f H) t s hn hs (fun l => L l - L []) (sub_self _) h
  unfold L at he
  rw [center,read_initial] at he
  exact eq_add_of_sub_eq' he

end
end Secretary.Master.Probe
