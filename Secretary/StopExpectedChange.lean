import Secretary.StopBothMeans

/-! The complete averaged change of a test is its finite weighted
sum. This argument uses no regularity of the test on purchase lists. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


variable (V : Potential n)

theorem path_expected (hk : 0 < k) (b : Fin n → ℝ) (hb : Function.Injective b) :
    (∫ w, projection f b V (pathAt p 1 w) univ - V ∅ [] ∂pathLaw p) =
      ∑ i, ∑ A, ∑ u ∈ sequences n k, billMean p f A u i V b := by
  have ht : ∀ᵐ w ∂pathLaw p, ∀ i, ∀ e ∈ w, e.1 ≠ b i :=
    ae_all_iff.mpr fun i => timed_avoid unitBirth (intensityCap p) (b i)
  have he : ∀ᵐ w ∂pathLaw p, projection f b V (pathAt p 1 w) univ - V ∅ [] =
      ∑ i, ∑ A, ∑ u ∈ sequences n k, totalBill p f A u i b V w := by
    filter_upwards [timed_distinct unitBirth (intensityCap p),
      timed_unit unitBirth (intensityCap p),ht] with w hw hu h
    exact sum_bill p f b V hb w hw hu fun e he i => (h i e he).symm
  refine (integral_congr_ae he).trans ((integrate_bills k
    (fun A u i => totalBill p f A u i b V)
    (fun A u i => (totalBill_integral p f A u i V hk b).1)).trans ?_)
  simp only [fun A u i => (totalBill_integral p f A u i V hk b).2]

theorem expected_change (hk : 0 < k) :
    (∫ b, ∫ w, projection f b V (pathAt p 1 w) univ - V ∅ [] ∂pathLaw p ∂birthLaw n) =
      changeTotal p f V := by
  have he := (Master.no_ties n).mono fun b hb => path_expected p f V hk b hb
  refine (integral_congr_ae he).trans ((integrate_bills k
    (fun A u i => billMean p f A u i V)
    (fun A u i => (billMean_integral p f A u i V hk).1)).trans ?_)
  simp only [changeTotal,fun A u i => (billMean_integral p f A u i V hk).2]

end
end Secretary.RankStop
