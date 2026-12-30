import Secretary.StopExpectedChange

/-! Value transfer for an arbitrary bounded rank plan. The acceptance
probability is computed from the allowed oracle table. Only the finite
online recursion, with no arrival timestamps, remains on the right. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem projection_future (hf : Submodular f) (b : Fin n → ℝ) (l : List Stop) :
    projection f b (future p f) l univ = value f (visible b) l (initial n) true := by
  rw [projection,initial_live _ _ hf,show future p f univ = fun u => f u.toFinset from
    funext (future_terminal p f),predict_value]
  rfl

theorem value_joint :
    Integrable (Function.uncurry (fun w b =>
      value f (visible b) (pathAt p 1 w) (initial n) true))
        ((pathLaw p).prod (birthLaw n)) := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun S => ‖f S‖).bddAbove
  exact Integrable.of_bound (value_meas f
    (pathAt_meas p measurable_const measurable_fst) measurable_snd _ _).aestronglyMeasurable
    C (Filter.Eventually.of_forall fun _ => value_bounded f (C := C)
      (fun S => hC ⟨S,rfl⟩) _ _ _ _)

theorem future_calendar (hk : 0 < k) (hf : Submodular f) :
    (∫ w, scheduleValue f (pathAt p 1 w) ∂pathLaw p) = future p f ∅ [] := by
  have he := expected_change p f (future p f) hk
  rw [changeTotal_zero] at he
  simp only [projection_future p f hf] at he
  have hi := value_joint p f
  have hsub := hi.sub (integrable_const (future p f ∅ []))
  have hs := (integral_prod_symm _ hsub).trans he
  simp only [Pi.sub_apply] at hs
  rw [integral_sub hi (integrable_const _),integral_prod _ hi,integral_const,
    probReal_univ,one_smul] at hs
  exact sub_eq_zero.mp hs

theorem ordinary_future (h₁ : 25 ≤ k) (h₂ : k < 92)
    (hn : Nonnegative f) (hf : Submodular f) :
    0.32337 * optimum k f ≤ future (ordinaryPlan h₁) f ∅ [] := by
  rw [← future_calendar _ _ (by omega) hf]
  exact ordinary_optimum f h₁ h₂ hn hf

end
end Secretary.RankStop
