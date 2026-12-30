import Secretary.Decision

/-! Integrability of the actual stored-birth policy. This proof works with
any oracle on the finite ground set, with no shape assumptions on f. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem batch_constant {m : Tape n → Memory n} (hm : Regular m) (S A : Items n)
    (e : Fin n) (u : Tape n) :
    (step (m u) S A e).answers S f = (step (m 0) S A e).answers S f := by
  funext i
  simp only [step, Batch.answers, request,hm.base i u 0]
  rfl

/-- An induction over arrivals with arbitrary measurable continuations.
The continuation does not inspect the accounting counters. -/
theorem run_measurable (l : List (Fin n)) (k : Memory n → Items n → Items n → ℝ)
    (hk : ∀ (m : Tape n → Memory n) (S A : Items n), Regular m →
      Measurable (fun u => k (m u) S A)) :
    Measurable (fun u : Tape n =>
      let s := (algorithm n).run M f u l
      k s.memory s.seen s.accepted) := by
  induction l using List.reverseRecOn generalizing k with
  | nil => exact hk _ ∅ ∅ (init_regular n (f ∅))
  | append_singleton l e ih =>
    let next := fun (m : Memory n) (S A : Items n) =>
      let U := insert e S
      let d := step m U A e
      let r := ((d.next (d.answers U f)).run M U).1
      k r.1 U (if r.2 && M.indep (insert e A ∩ U) then insert e A else A)
    have eq (u : Tape n) := Rule.snoc (algorithm n) M f u l e
    simp only [eq]
    refine ih next ?_
    intro m S A hm
    let U := insert e S
    let ans := (step (m 0) U A e).answers U f
    let decideNext := fun r : Memory n × Bool =>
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
    Measurable (fun u : Tape n => (algorithm n).payoff M f π u) :=
  run_measurable M f ((List.finRange n).map π) (fun _ _ A => f A)
    (fun _ _ _ _ => measurable_const)

theorem payoff_integrable (π : Equiv.Perm (Fin n)) :
    Integrable (fun u : Tape n => (algorithm n).payoff M f π u) (law n) := by
  let := law_probability n
  obtain ⟨A, _, h⟩ := univ.exists_max_image (fun B => ‖f B‖) univ_nonempty
  exact (integrable_const ‖f A‖).mono' (payoff_measurable M f π).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u =>
      h ((algorithm n).finish M f u π).accepted (mem_univ _))

end
end Secretary.Arrival
