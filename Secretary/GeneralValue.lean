import Secretary.GeneralDecision
import Secretary.GeneralOutput

/-! Integrability of the actual frozen-calendar policy. This proof works with
any oracle on the finite ground set, with no shape assumptions on f. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.General
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem batch_constant {m : Draws n → Data n} (hm : Stable m) (S A : Items n)
    (e : Fin n) (u : Draws n) :
    (step (m u) S A e).answers S f = (step (m 0) S A e).answers S f := by
  funext i
  simp only [step, Batch.answers, request,hm.score u,hm.pos u,hm.buyers u]
  rfl

/-- An induction over arrivals with arbitrary measurable continuations.
The continuation does not inspect the accounting counters. -/
theorem run_measurable (l : List (Fin n)) (k : Data n → Items n → Items n → ℝ)
    (hk : ∀ (m : Draws n → Data n) (S A : Items n), Stable m →
      Measurable (fun u => k (m u) S A)) :
    Measurable (fun u : Draws n =>
      let s := (algorithm n).run M f u l
      k s.memory s.seen s.accepted) := by
  induction l using List.reverseRecOn generalizing k with
  | nil => exact hk _ ∅ ∅ (stable_init (f ∅))
  | append_singleton l e ih =>
    let next := fun (m : Data n) (S A : Items n) =>
      let U := insert e S
      let d := step m U A e
      let r := ((d.next (d.answers U f)).run M U).1
      k r.1 U (if r.2 && M.indep (insert e A ∩ U) then insert e A else A)
    have eq (u : Draws n) := Rule.snoc (algorithm n) M f u l e
    simp only [eq]
    refine ih next ?_
    intro m S A hm
    let U := insert e S
    let ans := (step (m 0) U A e).answers U f
    let decideNext := fun r : Data n × Bool =>
      k r.1 U (if r.2 && M.indep (insert e A ∩ U) then insert e A else A)
    have hout := step_pass M U A e hm ans
    have h : Measurable (fun u => decideNext (((step (m u) U A e).next ans).run M U).1) := by
      apply hout decideNext
      rintro b ⟨hb,c,he⟩
      simp only [decideNext,he]
      exact hk _ U _ hb
    convert h using 1
    funext u
    simp only [next,decideNext,U,ans,batch_constant f hm _ _ _ u]

theorem payoff_measurable (π : Equiv.Perm (Fin n)) :
    Measurable (fun u : Draws n => (algorithm n).payoff M f π u) :=
  run_measurable M f ((List.finRange n).map π) (fun _ _ A => f A)
    (fun _ _ _ _ => measurable_const)

theorem payoff_integrable (π : Equiv.Perm (Fin n)) :
    Integrable (fun u : Draws n => (algorithm n).payoff M f π u) (draws n) := by
  let := draws_probability n
  obtain ⟨A, _, h⟩ := univ.exists_max_image (fun B => ‖f B‖) univ_nonempty
  exact (integrable_const ‖f A‖).mono' (payoff_measurable M f π).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u =>
      h ((algorithm n).finish M f u π).accepted (mem_univ _))

/-- Value of the positive purchases under the zeroed objective. -/
def purchasedValue (π : Equiv.Perm (Fin n)) (u : Draws n) :=
  zeroed f (show Data n from ((algorithm n).finish M f u π).memory).positive

theorem purchased_integrable (π : Equiv.Perm (Fin n)) :
    Integrable (purchasedValue M f π) (draws n) := by
  have hm : Measurable (purchasedValue M f π) := by
    apply run_measurable M f ((List.finRange n).map π) (fun m _ _ => zeroed f m.positive)
    intro m _ _ h
    have eq : (fun u => zeroed f (m u).positive) = fun _ : Draws n => zeroed f (m 0).positive :=
      funext fun u => congrArg (zeroed f) (h.pos u)
    rw [eq]
    exact measurable_const
  let := draws_probability n
  obtain ⟨A, _, h⟩ := univ.exists_max_image (fun B => ‖zeroed f B‖) univ_nonempty
  exact (integrable_const ‖zeroed f A‖).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u =>
      h (show Data n from ((algorithm n).finish M f u π).memory).positive (mem_univ _))

def positiveExpected :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π, ∫ u, purchasedValue M f π u ∂draws n

theorem expected_dominates (hf : Nonnegative f) (hs : Submodular f) :
    max (f ∅) (positiveExpected M f) ≤ (algorithm n).expected M f := by
  let := draws_probability n
  have bound (π : Equiv.Perm (Fin n)) :
      max (f ∅) (∫ u, purchasedValue M f π u ∂draws n) ≤
        ∫ u : Draws n, (algorithm n).payoff M f π u ∂draws n := by
    apply max_le
    · have h := integral_mono (μ := draws n) (integrable_const (f ∅))
        (payoff_integrable M f π) (payoff_lower M f hf hs π)
      simpa using h
    · exact integral_mono (purchased_integrable M f π) (payoff_integrable M f π) (fun u =>
        (max_le_iff.mp (execution_sound M f hf hs u _
          ((List.nodup_finRange n).map π.injective)).2.dominates).2)
  apply max_le
  · have he : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have h := sum_le_sum (s := univ) (fun π _ => (le_max_left _ _).trans (bound π))
    have h' := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ by positivity)
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ he,one_mul] at h'
    exact h'
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) (fun π _ => (le_max_right _ _).trans (bound π))) (by positivity)

end
end Secretary.General
