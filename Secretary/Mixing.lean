import Secretary.Mixture
import Secretary.Profile

/-! From profile guarantees to one online algorithm. A branch label
is drawn before the first arrival. No objective value is used to choose it. -/
open Finset MeasureTheory SubmodularSecretary SubmodularSecretary.Beyond
namespace Secretary.Profiles
noncomputable section
variable {n k : ℕ} {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]

/-- The lower bound at a profile is integrated over the shares of the
padded core. The actual policy runs on the unpadded instance. -/
def Guarantee {E : Type} [MeasurableSpace E] (k cap : ℕ) (μ : Measure E)
    (P : QueryPolicy E n) (R : Rate) : Prop :=
  ∀ f : Objective n, Nonnegative f → Submodular f →
    ∀ (O : Items (n+k)) (q : Fin (n+k) → ℝ),
      O.card = k → IsOptimum k (pad k f) O → Shares (pad k f) O q →
      (∫ z, reward (pad k f) O q cap R z) ≤ expectedValue μ P.toPolicy k f

/-- The query cost is inherited on each realized branch, even one
having probability zero. Only the value guarantee is averaged. -/
theorem mixing (hk : 1 ≤ k) (cap B : ℕ) (ρ : ℝ)
    (P : ∀ i, QueryPolicy (Ω i) n) (μ : ∀ i, Measure (Ω i))
    (w : ι → ℝ) (R : ι → Rate)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, IsProbabilityMeasure (μ i)) (ha : ∀ i, Admissible (μ i) (P i).toPolicy k)
    (hv : ∀ i, Guarantee k cap (μ i) (P i) (R i))
    (hb : ∀ i f u π, queryCount (P i) k f u π ≤ B)
    (h : ∀ u a v, valid k cap u a v → ρ ≤ ∑ i, w i * R i u a v) :
    IsProbabilityMeasure (Mixture.law w μ) ∧
    Admissible (Mixture.law w μ) (Mixture.policy P).toPolicy k ∧
    (∀ f seed π, (output (Mixture.policy P).toPolicy k f seed π).card ≤ k) ∧
    (∀ f : Objective n, Nonnegative f → Submodular f →
      ρ * optimum k f ≤ expectedValue (Mixture.law w μ) (Mixture.policy P).toPolicy k f) ∧
    (∀ f seed π, queryCount (Mixture.policy P) k f seed π ≤ B) := by
  refine ⟨Mixture.probability w μ hp hw hs, Mixture.admissible P w μ ha,output_cap _ k,?_,?_⟩
  · intro f hn hf
    obtain ⟨O,q,hO,ho,hq,hm⟩ := core k f hk hn hf
    rw [Mixture.value P w μ hw ha]
    refine (weighted_lower (pad k f) O q cap hq hO hm R w ρ h).trans ?_
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i f hn hf O q hO ho hq) (hw i)
  · rintro f ⟨i,u⟩ π
    rw [Mixture.calls]
    exact hb i f u π

end
end Secretary.Profiles
