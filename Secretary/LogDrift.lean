import Secretary.LogMean

/-! The mark average changes by the log generator divided by n. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {φ : Log n → ℝ} {B : ℝ}

theorem initial (φ : Log n → ℝ) : avg M f b φ [] = φ [] := by
  change (∑ _ : Unit, φ []) / (Fintype.card Unit : ℝ) = _
  simp

theorem increment (φ : Log n → ℝ) (hn : 0 < n) (l : List ℝ) (s : ℝ) :
    (n:ℝ) * avg M f b φ (l ++ [s]) =
    n * avg M f b φ l + avg M f b (drift M f b φ s) l := by
  let R := run M f (visible b) l ∅
  let e := appendMark n s l
  have he (w : Marks n l) :
      (∑ i, φ (run M f (visible b) (l ++ [s]) ∅ (e (w,i)))) =
        n * φ (R w) + drift M f b φ s (R w) := by
    let G := roster M f (bought (R w)) (visible b s)
    have h (i : Fin n) : φ (run M f (visible b) (l ++ [s]) ∅ (e (w,i))) =
        φ (R w) + if i ∈ G then φ (R w ++ [(s,i)]) - φ (R w) else 0 := by
      simp only [e,run_append,empty_union,ring]
      by_cases hi : i ∈ G <;> simp only [G,R] at hi ⊢ <;> simp [hi]
    simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← sum_filter]
    simp [G,drift]
  unfold avg total
  rw [← Equiv.sum_comp e,← Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,← mul_sum]
  rw [mul_div_assoc',mul_div_assoc',← add_div]
  rw [mul_comm (n:ℝ) (_ + _),mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]

theorem int_avg (h : Test B φ) (s : ℝ) (m : ℕ) :
    Integrable (fun u => avg M f b φ (rings (schedule u) s)) (birthLaw m) :=
  bounded (avg_meas M f measurable_const measurable_id (fun hl => h.1 hl) measurable_const)
    (B := B) fun _ => avg_bound M f b h _

theorem int_given (h : Test B φ) (s : ℝ) :
    Integrable (given M f b φ s) (poissonMeasure n) :=
  bounded (measurable_of_countable _) (given_bound M f b h s)

theorem center (h : Test B φ) (s c : ℝ) :
    (∫ m, ∫ u, avg M f b φ (rings (schedule u) s) - c ∂birthLaw m ∂poissonMeasure n) =
      mean M f b φ s - c := by
  have he (m : ℕ) :
      (∫ u, avg M f b φ (rings (schedule u) s) - c ∂birthLaw m) =
        given M f b φ s m - c := by
    rw [integral_sub (int_avg M f b h s m) (integrable_const c)]
    simp [given]
  simp only [he]
  rw [integral_sub (int_given M f b h s) (integrable_const c)]
  simp [mean]

theorem drift_integrable (h : Test B φ) :
    IntervalIntegrable (fun v => mean M f b (drift M f b φ v) v / v) volume cutoff 1 := by
  have hm : Measurable (fun p : ℝ × ℕ => given M f b (drift M f b φ p.1) p.1 p.2) := by
    apply measurable_from_prod_countable_left
    intro m
    have hg : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        avg M f b (drift M f b φ p.1) (rings (schedule p.2) p.1)) :=
      avg_meas M f measurable_const measurable_snd
        (fun hl => drift_meas M f b h.1 hl measurable_fst) measurable_fst
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  have hh : Measurable (fun v => mean M f b (drift M f b φ v) v) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := poissonMeasure n)).measurable
  have hi : IntervalIntegrable (fun v => mean M f b (drift M f b φ v) v) volume cutoff 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le cutoff_bounds.2]
    exact bounded hh (B := n*(B+B)) fun v => mean_bound M f b (drift_test M f b h v) v
  have hc : ContinuousOn (fun v : ℝ => v⁻¹) (Set.uIcc cutoff 1) := by
    rw [Set.uIcc_of_le cutoff_bounds.2]
    exact continuousOn_id.inv₀ (fun _ h => (cutoff_bounds.1.trans_le h.1).ne')
  simp only [div_eq_mul_inv]
  exact hi.mul_continuousOn hc

end
end Secretary.Master.History
