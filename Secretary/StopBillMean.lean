import Secretary.StopBillSum

/-! Integrate the purchase charges first over the random calendar,
holding the vector of birth times fixed. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


variable (b : Fin n → ℝ)

theorem eventBill_mean (hk : 0 < k) (t : ℝ) :
    (intensityCap p:ℝ) *
      (∫ u, ∫ w, pointBill p f S r x b (earlierMarks w t) (t,u) ∂pathLaw p ∂unitBirth) =
      ∫ w, demand p f S r x (t,w,b) ∂pathLaw p := by
  have hi : Integrable (Function.uncurry
      (fun u w => eventBill p f S r x b (pathAt p t w) (t,u))) (unitBirth.prod (pathLaw p)) :=
    integral_bounded (eventBill_meas p f S r x measurable_const
      (pathAt_meas p measurable_const measurable_snd) (measurable_const.prodMk measurable_fst))
      (fun _ => eventBill_bounds _ _ _ _ _ _ _ _)
  have he (u : ℝ) :
      (∫ w, pointBill p f S r x b (earlierMarks w t) (t,u) ∂pathLaw p) =
        ∫ w, eventBill p f S r x b (pathAt p t w) (t,u) ∂pathLaw p :=
    integral_congr_ae ((past_path p t).mono fun _ h =>
      congrArg (fun l => eventBill p f S r x b l (t,u)) h)
  simp only [he]
  rw [integral_integral_swap hi,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ =>
    eventBill_integral p f S r x b hk _ t)

theorem pointBill_mean (hk : 0 < k) :
    Integrable (fun w => feesInOrder (pointBill p f S r x b) (timeSort w)) (pathLaw p) ∧
      (∫ w, feesInOrder (pointBill p f S r x b) (timeSort w) ∂pathLaw p) =
        ∫ t, ∫ w, demand p f S r x (t,w,b) ∂pathLaw p ∂unitBirth := by
  have hm : Measurable (Function.uncurry (pointBill p f S r x b)) :=
    eventBill_meas p f S r x measurable_const (picks_meas p measurable_fst) measurable_snd
  have hu (w e) : ‖pointBill p f S r x b w e‖ ≤ 1 := by
    obtain ⟨h₀,h₁⟩ := eventBill_bounds p f S r x b (picks p w) e
    exact (Real.norm_of_nonneg h₀).le.trans h₁
  obtain ⟨hi,he⟩ := feesInOrder_mean unitBirth _ (intensityCap p) hm zero_le_one hu
    (timed_distinct unitBirth (intensityCap p))
  refine ⟨hi,he.trans ?_⟩
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (eventBill_mean p f S r x b hk))

end
end Secretary.RankStop
