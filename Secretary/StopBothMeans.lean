import Secretary.StopArrivalMean

/-! Linearity of the two averages, first over the calendar clock,
then over all birth coordinates. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem integrate_bills {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : ℕ) (F : Items n → Purchases n → Fin n → Ω → ℝ)
    (h : ∀ A u i, Integrable (F A u i) μ) :
    (∫ ω, ∑ i, ∑ A, ∑ u ∈ sequences n k, F A u i ω ∂μ) =
      ∑ i, ∑ A, ∑ u ∈ sequences n k, ∫ ω, F A u i ω ∂μ := by
  have hi A i := integrable_finsetSum (sequences n k) (fun u _ => h A u i)
  have hj i := integrable_finsetSum univ (fun A _ => hi A i)
  rw [integral_finsetSum _ (fun i _ => hj i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun A _ => hi A i)]
  exact sum_congr rfl fun A _ => integral_finsetSum _ (fun u _ => h A u i)

variable (V : Potential n)

def billMean (b : Fin n → ℝ) := labelMean p f S r x b * onArrival S r x V +
  pointMean p f S r x b * onPurchase S r x V

theorem totalBill_integral (hk : 0 < k) (b : Fin n → ℝ) :
    Integrable (totalBill p f S r x b V) (pathLaw p) ∧
      (∫ w, totalBill p f S r x b V w ∂pathLaw p) = billMean p f S r x V b := by
  have ha : Integrable (labelBill p f S r x b) (pathLaw p) :=
    integral_bounded (labelBill_meas _ _ _ _ _ measurable_const measurable_id)
      (labelBill_bounds _ _ _ _ _ _)
  have he := (pointBill_mean p f S r x b hk).1
  refine ⟨(ha.mul_const _).add (he.mul_const _),?_⟩
  unfold totalBill
  rw [integral_add (ha.mul_const _) (he.mul_const _),integral_mul_const,integral_mul_const]
  rfl

theorem billMean_integral (hk : 0 < k) :
    Integrable (billMean p f S r x V) (birthLaw n) ∧
      (∫ b, billMean p f S r x V b ∂birthLaw n) =
        arrivals p f S r x * onArrival S r x V + purchases p f S r x * onPurchase S r x V := by
  have ha := labelMean_integrable p f S r x
  obtain ⟨hi,he⟩ := pointMean_integral p f S r x hk
  refine ⟨(ha.mul_const _).add (hi.mul_const _),?_⟩
  unfold billMean
  rw [integral_add (ha.mul_const _) (hi.mul_const _),integral_mul_const,integral_mul_const,
    labelMean_integral,he]

end
end Secretary.RankStop
