import SubmodularSecretary.Limits

/-! Eliminate a common-randomness-space restriction from a family of
lower bounds on adversarial instances. -/
namespace Secretary
open MeasureTheory SubmodularSecretary MonotoneSettled

/-- Put all the private laws on one product space and keep the expectation
of each policy on every instance. No uniformity in the choice of laws. -/
theorem commonTape {k : ℕ} (A : ∀ n, Strategy k n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law ∧ ∃ P : ∀ n, Policy Ω n,
      (∀ n, Admissible law (P n) k) ∧
      ∀ n f, competitiveRatio law (P n) k f = (A n).value f / optimum k f := by
  letI (n : ℕ) : MeasurableSpace (A n).Seed := (A n).measurableSpace
  letI (n : ℕ) : IsProbabilityMeasure (A n).law := (A n).probability
  let law := Measure.infinitePi (fun n => (A n).law)
  have hp (n : ℕ) : MeasurePreserving (fun z : (n : ℕ) → (A n).Seed => z n) law (A n).law :=
    measurePreserving_eval_infinitePi (fun n => (A n).law) n
  let P := fun n => Paper.reseed (A n).policy (fun z : (n : ℕ) → (A n).Seed => z n)
  refine ⟨_, inferInstance, law, inferInstance, P, fun n =>
    Paper.reseed_admissible _ _ k _ _ (hp n) (A n).admissible, ?_⟩
  intro n f
  exact congrArg (fun x => x / optimum k f)
    (Paper.reseed_expectedValue _ _ k _ _ (hp n) (A n).admissible f)

end Secretary
