import Secretary.StopPurchaseMean
import Secretary.UniformJump

/-! Resample the birth of a single arrival. Almost surely all the
stops before that birth see exactly the prefix with this label removed. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem pathAt_avoid (t : ℝ) :
    ∀ᵐ w ∂pathLaw p, ∀ e ∈ pathAt p t w, e.time < t := by
  filter_upwards [timed_avoid unitBirth (intensityCap p) t] with w hw
  intro e he
  obtain ⟨_,a,ha,ht⟩ := picks_times p _ e he
  refine lt_of_le_of_ne (pathAt_times p t w e he).2 ?_
  rw [ht]
  exact hw a ((List.perm_insertionSort dated w).mem_iff.mp (List.mem_filter.mp ha).1)

theorem labelBill_update (b : Fin n → ℝ) (t : ℝ) (w : Events ℝ)
    (hw : ∀ e ∈ pathAt p t w, e.time < t) :
    labelBill p f S r x (Function.update b x t) w = supply p f S r x (t,w,b) := by
  let c := Function.update b x t
  have he : weightAt f (visible c) (pathAt p t w) [] r =
      weightAt f (visible (absent x c)) (pathAt p t w) [] r := by
    apply weightAt_visible
    intro e hh
    have hx : x ∉ visible c e.time := by
      rw [Calendar.mem_visible,show c x = t from Function.update_self _ _ _]
      exact (hw e hh).not_ge
    rw [absent_visible _ _ e.hi,erase_eq_of_notMem hx]
  rw [labelBill,Function.update_self,he]
  exact roomAt_update f S r x _ t b t

def labelMean (b : Fin n → ℝ) := ∫ w, labelBill p f S r x b w ∂pathLaw p

theorem labelMean_integrable :
    Integrable (labelMean p f S r x) (birthLaw n) := by
  have hi : Integrable (Function.uncurry (labelBill p f S r x))
      ((birthLaw n).prod (pathLaw p)) :=
    integral_bounded (labelBill_meas _ _ _ _ _ measurable_fst measurable_snd)
      (fun _ => labelBill_bounds _ _ _ _ _ _ _)
  exact hi.integral_prod_left

theorem labelMean_integral :
    (∫ b, labelMean p f S r x b ∂birthLaw n) = arrivals p f S r x := by
  rw [Master.History.resample x _ (labelMean_integrable p f S r x),
    arrivals,trial_integral p (supply_int p f S r x)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hi : Integrable (Function.uncurry (fun w b => supply p f S r x (t,w,b)))
      ((pathLaw p).prod (birthLaw n)) :=
    integral_bounded (roomAt_meas _ _ _ _
      (pathAt_meas p measurable_const measurable_fst) measurable_const measurable_snd)
        (fun _ => roomAt_bounds _ _ _ _ _ _ _)
  dsimp only
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun b => integral_congr_ae ((pathAt_avoid p t).mono
    fun w hw => labelBill_update p f S r x b t w hw)

end
end Secretary.RankStop
