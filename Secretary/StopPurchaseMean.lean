import Secretary.StopBillMean

/-! After averaging over the remaining births, the charges are
exactly the integrated purchase counts in the acceptance probability. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


def pointMean (b : Fin n → ℝ) :=
  ∫ w, feesInOrder (pointBill p f S r x b) (timeSort w) ∂pathLaw p

theorem pointMean_integral (hk : 0 < k) :
    Integrable (pointMean p f S r x) (birthLaw n) ∧
      (∫ b, pointMean p f S r x b ∂birthLaw n) = purchases p f S r x := by
  have hi : Integrable (fun v : (ℝ × Events ℝ) × (Fin n → ℝ) =>
      demand p f S r x (v.1.1,v.1.2,v.2)) ((unitBirth.prod (pathLaw p)).prod (birthLaw n)) :=
    integral_bounded (buyAt_meas _ _ _ _ _
      (pathAt_meas p measurable_fst.fst measurable_fst.snd) measurable_fst.fst measurable_snd)
        (fun _ => buyAt_bounds _ _ _ _ _ _ _ _)
  have he : pointMean p f S r x = fun b =>
      ∫ y, demand p f S r x (y.1,y.2,b) ∂unitBirth.prod (pathLaw p) := by
    ext b
    have hj : Integrable (fun y : ℝ × Events ℝ => demand p f S r x (y.1,y.2,b))
        (unitBirth.prod (pathLaw p)) :=
      integral_bounded (buyAt_meas _ _ _ _ _
        (pathAt_meas p measurable_fst measurable_snd) measurable_fst measurable_const)
          (fun _ => buyAt_bounds _ _ _ _ _ _ _ _)
    exact (pointBill_mean p f S r x b hk).2.trans (integral_prod _ hj).symm
  rw [he,purchases,trial_integral p (demand_int p f S r x)]
  refine ⟨hi.integral_prod_right,?_⟩
  exact (integral_prod_symm _ hi).symm.trans ((integral_prod _ hi).trans
    (integral_prod _ hi.integral_prod_left))

end
end Secretary.RankStop
