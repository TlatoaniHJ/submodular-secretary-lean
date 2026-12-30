import Mathlib
import SubmodularSecretary.Cardinality
import SubmodularSecretary.Model

/-! ## PolicyAverages -/
section
namespace SubmodularSecretary
open Finset MeasureTheory

/-- Finite random-instance bounds can be integrated over any admissible private
random tape and averaged over the independently uniform arrival permutation. -/
theorem expectedValue_sum_le {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {n k : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (ha : Admissible law P k)
    (f : ι → Objective n) (C : ℝ)
    (h : ∀ seed π, (∑ i, f i (output P k (f i) seed π)) ≤ C) :
    ∑ i, expectedValue law P k (f i) ≤ C := by
  classical
  have hπ (π : Equiv.Perm (Fin n)) :
      (∑ i, ∫ seed, f i (output P k (f i) seed π) ∂law) ≤ C := by
    rw [← integral_finsetSum _ (fun i _ => ha _ π)]
    have hi := integrable_finsetSum _ (fun i (_ : i ∈ (univ : Finset ι)) => ha (f i) π)
    calc
      _ ≤ ∫ _seed : Ω, C ∂law := integral_mono hi (integrable_const C) (fun seed => h seed π)
      _ = C := by simp
  unfold expectedValue
  rw [← mul_sum, sum_comm]
  have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => hπ π)) (by positivity)
    _ = C := by simp [hN]

theorem expectedValue_nonnegative {Ω : Type} [MeasurableSpace Ω] {n k : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (f : Objective n) (hf : Nonnegative f) :
    0 ≤ expectedValue law P k f := by
  unfold expectedValue
  exact mul_nonneg (by positivity) (sum_nonneg (fun π _ => integral_nonneg (fun seed => hf _)))

end SubmodularSecretary
end

/-! ## AdviceModel -/
section
/-! A small extension of Policy that discloses public data, the full arrival
permutation, and a bounded advice message before initialization. Once these
are fixed the execution is literally Model.lean's Policy execution. -/
namespace SubmodularSecretary
open Finset MeasureTheory

/-- Before any decision, the policy receives public context C (which will
contain the pairing, histogram parameters, and hence public optimum), the entire
arrival permutation, and a message in Fin (2^b). Objective access is still only
through Model.lean's revealed-set oracle. Its private seed is independent of the
hidden instance, permutation and encoder randomness. -/
structure DisclosedPolicy (C Ω : Type) (n b : ℕ) where
  disclosed : C → Equiv.Perm (Fin n) → Fin (2^b) → Policy Ω n

/-- A finite stochastic encoder. Dependence on the hidden instance and full
permutation is unrestricted. The weights include independently randomized
encoders and alphabets of smaller size, by zero-padding to 2^b messages. -/
structure AdviceKernel (ι : Type) (n b : ℕ) where
  weight : ι → Equiv.Perm (Fin n) → Fin (2^b) → ℝ
  nonneg : ∀ x π z, 0 ≤ weight x π z
  total : ∀ x π, ∑ z, weight x π z = 1

/-- Integrability only on executions whose disclosed and actual permutations
agree; no assumption about counterfactual incorrect disclosures is imposed. -/
def DisclosedAdmissible {C Ω : Type} [MeasurableSpace Ω] {n b : ℕ}
    (law : Measure Ω) (P : DisclosedPolicy C Ω n b) (cap : ℕ) : Prop :=
  ∀ (c : C) (f : Objective n) (π : Equiv.Perm (Fin n)) (z : Fin (2^b)), Integrable (fun seed => f (output (P.disclosed c π z) cap f seed π)) law

noncomputable def disclosedExpectedValue {C Ω ι : Type} [MeasurableSpace Ω] {n b : ℕ}
    (law : Measure Ω) (P : DisclosedPolicy C Ω n b) (cap : ℕ)
    (c : C) (encoder : AdviceKernel ι n b) (x : ι) (f : Objective n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, ∑ z,
    encoder.weight x π z * ∫ seed, f (output (P.disclosed c π z) cap f seed π) ∂law

/-- Advance disclosure does not remove the cardinality cap or oracle restriction. -/
theorem disclosed_output_cap {C Ω : Type} {n b : ℕ} (P : DisclosedPolicy C Ω n b)
    (cap : ℕ) (c : C) (π : Equiv.Perm (Fin n)) (z : Fin (2^b))
    (f : Objective n) (seed : Ω) :
    (output (P.disclosed c π z) cap f seed π).card ≤ cap := output_cap _ _ _ _ _

theorem disclosedExpectedValue_le {C Ω ι : Type} [MeasurableSpace Ω] {n b : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : DisclosedPolicy C Ω n b)
    (cap : ℕ) (ha : DisclosedAdmissible law P cap) (c : C)
    (encoder : AdviceKernel ι n b) (x : ι) (f : Objective n) (W : ℝ)
    (hW : ∀ S, f S ≤ W) : disclosedExpectedValue law P cap c encoder x f ≤ W := by
  have hp (π : Equiv.Perm (Fin n)) :
      (∑ z, encoder.weight x π z * ∫ seed, f (output (P.disclosed c π z) cap f seed π) ∂law) ≤ W := by
    calc
      _ ≤ ∑ z, encoder.weight x π z * W := sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_left
          ((integral_mono (ha c f π z) (integrable_const W) (fun seed => hW _)).trans_eq (by simp))
          (encoder.nonneg x π z))
      _ = W := by rw [← sum_mul, encoder.total, one_mul]
  unfold disclosedExpectedValue
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), W :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => hp π)) (by positivity)
    _ = _ := by simp [hcard]

end SubmodularSecretary
end

/-! ## HalfStatements -/
section
/-! Auditable statements for the half-barrier and budget-rich Greedy targets.
The underlying objective, policy, oracle, cap and expectation definitions are unchanged. -/
namespace SubmodularSecretary
open Finset MeasureTheory

/-- A two-element objective; a is light and b is heavy. -/
noncomputable def muDigon {n : ℕ} (μ K : ℝ) (a b : Fin n) (j : ℕ) : Objective n :=
  fun S => if a ∈ S then (if b ∈ S then μ*K^(j+1) else K^j)
    else (if b ∈ S then K^(j+1) else 0)

noncomputable def digonLevels (ε : ℝ) : ℕ := max 1 ⌈1/ε⌉₊

/-- This finite family is specified before the policy or its private law. -/
noncomputable def muDigonFamily (n : ℕ) (μ ε : ℝ) : Finset (Objective n) := by
  classical
  exact ((univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).biUnion
    (fun p => (range (digonLevels ε)).image (muDigon μ (digonLevels ε+1) p.1 p.2))

def MuDigonBarrier : Prop :=
  ∀ n k, 2 ≤ n → 1 ≤ k → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ P : Policy Ω n, Admissible law P k →
      ∃ f ∈ muDigonFamily n μ ε, Nonnegative f ∧ Submodular f ∧ Normalized f ∧
        MonotonicityRatio μ f ∧ 0 < optimum k f ∧
        competitiveRatio law P k f ≤ (1+μ)/2+ε

/-- Deterministic Greedy observes only the revealed oracle and the accepted set.
The Model runner enforces the cap; memory stores the last accepted value. -/
noncomputable def greedyPolicy (n : ℕ) : Policy Unit n where
  State := ℝ
  initial := fun _ emptyValue => emptyValue
  step := fun v o =>
    let w := o.value (insert o.current o.accepted)
    if v < w then (w,true) else (v,false)

noncomputable def greedyLaw : Measure Unit := Measure.dirac ()
noncomputable def greedyBeta (n s : ℕ) : ℝ :=
  (s : ℝ)/n * ∑ l ∈ Ico s n, (1 : ℝ)/l
noncomputable def greedySigma (n : ℕ) : ℕ := max 1 ⌊(n : ℝ)/Real.exp 1⌋₊

def BudgetRichGreedy : Prop :=
  ∀ (n k s : ℕ), 2 ≤ n → 1 ≤ s → s ≤ n-1 → n-s ≤ k → ∀ f : Objective n,
    Nonnegative f → Submodular f →
      (s : ℝ)/n*f ∅ + greedyBeta n s*optimum n f ≤
        expectedValue greedyLaw (greedyPolicy n) k f

def GreedyBetaStrict : Prop :=
  ∀ n, 2 ≤ n → Real.exp (-1) < greedyBeta n (greedySigma n)

/-- Corollary 1; the strict comparison explicitly requires positive optimum. -/
def GreedyLargeBudget : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → n-greedySigma n ≤ k → ∀ f : Objective n,
    Nonnegative f → Submodular f →
      greedyBeta n (greedySigma n)*optimum n f ≤ expectedValue greedyLaw (greedyPolicy n) k f ∧
      (0 < optimum n f → Real.exp (-1)*optimum n f < expectedValue greedyLaw (greedyPolicy n) k f)

def GreedyLargeBudgetSufficient : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → (1-Real.exp (-1))*(n : ℝ)+1 ≤ k → n-greedySigma n ≤ k

/-- Corollary 2, against the unconstrained optimum. -/
def GreedyFractionBudget : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → k < n-greedySigma n → ∀ f : Objective n,
    Nonnegative f → Submodular f →
      (1-(k : ℝ)/n)*Real.log (1/(1-(k : ℝ)/n))*optimum n f ≤
        expectedValue greedyLaw (greedyPolicy n) k f

/-- Corollary 3 uses the real-valued n/2 budget threshold. -/
def GreedyHalfBudget : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → (n : ℝ)/2 ≤ k → ∀ f : Objective n,
    Nonnegative f → Submodular f →
      Real.log 2/2*optimum n f ≤ expectedValue greedyLaw (greedyPolicy n) k f

/-- Corollary 4 expresses exact optimality by a lower bound and arbitrary-ε
hard instances for every competing admissible randomized policy. -/
def GreedyExactHalf : Prop :=
  ∀ (n k : ℕ), (n = 2 ∧ 1 ≤ k) ∨ (n = 3 ∧ 2 ≤ k) →
    (∀ f : Objective n, Nonnegative f → Submodular f → 0 < optimum k f →
      1/2 ≤ competitiveRatio greedyLaw (greedyPolicy n) k f) ∧
    (∀ ε : ℝ, 0 < ε → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law → ∀ P : Policy Ω n, Admissible law P k →
        ∃ f ∈ muDigonFamily n 0 ε, Nonnegative f ∧ Submodular f ∧ Normalized f ∧
          0 < optimum k f ∧ competitiveRatio law P k f ≤ 1/2+ε)

/-- Public fixed-histogram parameters of source 3753. -/
def digonD (K ell : ℕ) : ℕ := ∑ j ∈ range ell, K^j
def digonPairCount (K ell H : ℕ) : ℕ := H*digonD K ell
noncomputable def digonW (K ell H : ℕ) : ℝ := H*ell*(K : ℝ)^ell
noncomputable def digonC (K : ℕ) : ℝ :=
  (1-1/(K : ℝ))*Real.sqrt (1+1/(K : ℝ))/(2*(1-1/Real.sqrt K))
noncomputable def digonRho (K ell H b : ℕ) : ℝ :=
  (1+1/(K : ℝ))/2 + (1-1/(K : ℝ))/(2*ell) + digonC K/(ell*Real.sqrt H) +
    (1/(ell : ℝ))*Real.sqrt (digonD K ell*b*Real.log 2/(2*H))

/-- The public pairing. The type indices disclose K, ell, H and n, hence the
histogram, singleton multiset and exact optimum. Labels outside this embedding
are the public dummies. This whole value is passed to DisclosedPolicy. -/
structure PublicDigonData (K ell H n : ℕ) where
  pair : (Fin (digonPairCount K ell H) × Bool) ↪ Fin n

/-- An actual hidden type assignment and orientation, with the exact public
histogram. There is no independence assumption on these coordinates. -/
abbrev HistogramInstance (K ell H : ℕ) :=
  {q : (Fin (digonPairCount K ell H) → Fin ell) × (Fin (digonPairCount K ell H) → Bool) //
    ∀ j : Fin ell, ((univ : Finset (Fin (digonPairCount K ell H))).filter
      (fun i => q.1 i = j)).card = H*K^(ell-1-j.val)}

noncomputable instance histogramInstanceFintype (K ell H : ℕ) : Fintype (HistogramInstance K ell H) := by
  classical
  infer_instance

noncomputable def publicDigonObjective {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (x : HistogramInstance K ell H) : Objective n := fun S =>
  ∑ i, muDigon 0 K (data.pair (i,x.val.2 i)) (data.pair (i,!(x.val.2 i))) (x.val.1 i).val S

noncomputable def publicDigonFamily {K ell H n : ℕ} (data : PublicDigonData K ell H n) :
    Finset (Objective n) := by
  classical
  exact univ.image (publicDigonObjective data)

/-- A query-free policy chooses one labelled endpoint of each public pair.
Its private tape is uniform on all Boolean endpoint choices. -/
noncomputable def randomEndpointPolicy {K ell H n : ℕ} (data : PublicDigonData K ell H n) :
    Policy (Fin (digonPairCount K ell H) → Bool) n where
  State := Finset (Fin n)
  initial := fun bits _ => univ.image (fun i => data.pair (i,bits i))
  step := fun chosen o => (chosen, decide (o.current ∈ chosen))

noncomputable def endpointLaw (L : ℕ) : Measure (Fin L → Bool) :=
  (PMF.uniformOfFintype (Fin L → Bool)).toMeasure

/-- A reusable bound in the disclosed-policy model. For arbitrary cap this is
normalized by the public unconstrained optimum W. When L ≤ cap, W also equals
optimum cap f, giving exactly the usual competitive ratio. -/
def PublicDigonBoundAt (K ell H n cap b : ℕ) (q : ℝ) : Prop :=
  ∀ data : PublicDigonData K ell H n,
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ P : DisclosedPolicy (PublicDigonData K ell H n) Ω n b,
      DisclosedAdmissible law P cap → ∀ encoder : AdviceKernel (HistogramInstance K ell H) n b,
        ∃ x : HistogramInstance K ell H,
          disclosedExpectedValue law P cap data encoder x (publicDigonObjective data x)/digonW K ell H ≤ q

def PublicDigonFamilyProperties : Prop :=
  ∀ K ell H n, 2 ≤ K → 2 ≤ ell → 1 ≤ H → 2*digonPairCount K ell H ≤ n →
    Nonempty (PublicDigonData K ell H n) ∧ Nonempty (HistogramInstance K ell H) ∧
    ∀ (data : PublicDigonData K ell H n) (x : HistogramInstance K ell H),
      Nonnegative (publicDigonObjective data x) ∧ Submodular (publicDigonObjective data x) ∧
      Normalized (publicDigonObjective data x) ∧ 0 < digonW K ell H ∧
      (∀ cap, digonPairCount K ell H ≤ cap → optimum cap (publicDigonObjective data x) = digonW K ell H) ∧
      (∀ S, publicDigonObjective data x S ≤ digonW K ell H) ∧
      (∀ i, ∃ w : ℕ, publicDigonObjective data x {i} = w ∧ w ≤ K^ell) ∧
      (∃ i, publicDigonObjective data x {i} = (K : ℝ)^ell)

def PublicDigonHardness : Prop :=
  ∀ K ell H n, 2 ≤ K → 2 ≤ ell → 1 ≤ H → 2*digonPairCount K ell H ≤ n →
    ∀ cap b, PublicDigonBoundAt K ell H n cap b (digonRho K ell H b)

def RandomEndpointGuarantee : Prop :=
  ∀ K ell H n, 2 ≤ K → 2 ≤ ell → 1 ≤ H →
    ∀ data : PublicDigonData K ell H n, ∀ cap, digonPairCount K ell H ≤ cap →
      Admissible (endpointLaw (digonPairCount K ell H)) (randomEndpointPolicy data) cap ∧
      ∀ x : HistogramInstance K ell H, ∀ π : Equiv.Perm (Fin n),
        (∀ bits, (output (randomEndpointPolicy data) cap (publicDigonObjective data x) bits π).card ≤
          digonPairCount K ell H) ∧
        (∫ bits, publicDigonObjective data x
          (output (randomEndpointPolicy data) cap (publicDigonObjective data x) bits π)
          ∂endpointLaw (digonPairCount K ell H)) = (1+1/(K : ℝ))*digonW K ell H/2

def PublicDigonConstantBound : Prop := ∀ K : ℕ, 4 ≤ K → digonC K ≤ 3/2

def PublicDigonLinearAdvice : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
    let ell := ⌈4/ε⌉₊
    let D := digonD ell ell
    ∀ k b : ℕ, 2*D ≤ k → b ≤ ⌊ε^2*ell^2*k/(32*(D : ℝ)^2)⌋₊ →
      let H := k/D
      PublicDigonBoundAt ell ell H (2*k) k b (1/2+7*ε/8) ∧
      1/2+7*ε/8 < 1/2+ε ∧
      ∀ (data : PublicDigonData ell ell H (2*k)) (x : HistogramInstance ell ell H) (i : Fin (2*k)),
        (∃ w : ℕ, publicDigonObjective data x {i} = w ∧ w ≤ ell^ell) ∧
        publicDigonObjective data x {i}/digonW ell ell H ≤ 2*D/((ell : ℝ)*k)

def largestDigonParameter (k : ℕ) : ℕ := Nat.findGreatest (fun r => 4 ≤ r ∧ r^(2*r) ≤ k) k

def PublicDigonVanishing : Prop :=
  (∀ k : ℕ, 4^8 ≤ k →
    let ell := largestDigonParameter k
    let H := k/digonD ell ell
    PublicDigonBoundAt ell ell H (2*k) k 0
      (1/2+1/(ell : ℝ)+3*Real.sqrt 2/(2*ell*(k : ℝ)^(1/4 : ℝ))) ∧
    (∀ (data : PublicDigonData ell ell H (2*k)) (x : HistogramInstance ell ell H) (i : Fin (2*k)),
      (∃ w : ℕ, publicDigonObjective data x {i} = w ∧ (w : ℝ) ≤ Real.sqrt k) ∧
      publicDigonObjective data x {i}/digonW ell ell H ≤ 2/((ell : ℝ)*Real.sqrt k))) ∧
  (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 4^8 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    let ell := largestDigonParameter k
    let H := k/digonD ell ell
    PublicDigonBoundAt ell ell H (2*k) k 0 (1/2+ε)) ∧
  Filter.Tendsto (fun k : ℕ => (1/2 : ℝ)+1/(2*largestDigonParameter k)) Filter.atTop (nhds (1/2))

end SubmodularSecretary
end

/-! ## DigonStructure -/
section
namespace SubmodularSecretary
open Finset

theorem muDigon_nonnegative {n : ℕ} (μ K : ℝ) (hμ : 0 ≤ μ) (hK : 0 ≤ K)
    (a b : Fin n) (j : ℕ) : Nonnegative (muDigon μ K a b j) := by
  intro S
  unfold muDigon
  split_ifs <;> positivity

theorem muDigon_normalized {n : ℕ} (μ K : ℝ) (a b : Fin n) (j : ℕ) :
    Normalized (muDigon μ K a b j) := by simp [Normalized, muDigon]

theorem muDigon_submodular {n : ℕ} (μ K : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hK : 0 ≤ K) (a b : Fin n) (j : ℕ) : Submodular (muDigon μ K a b j) := by
  have hp : 0 ≤ K^j := pow_nonneg hK _
  have hq : 0 ≤ K^(j+1) := pow_nonneg hK _
  have hm := mul_le_mul_of_nonneg_right hμ1 hq
  intro A B
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases ha' : a ∈ B <;> by_cases hb' : b ∈ B <;>
    simp [muDigon, ha, hb, ha', hb'] <;> nlinarith

theorem muDigon_monotonicity {n : ℕ} (μ K : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hK : 1 ≤ K) (a b : Fin n) (j : ℕ) : MonotonicityRatio μ (muDigon μ K a b j) := by
  have hp : 0 ≤ K^j := pow_nonneg (by linarith) _
  have hq : 0 ≤ K^(j+1) := pow_nonneg (by linarith) _
  have hpq : K^j ≤ K^(j+1) := by rw [pow_succ]; nlinarith
  have hm := mul_le_mul_of_nonneg_right hμ1 hp
  have hm' := mul_le_mul_of_nonneg_right hμ1 hq
  have hmm := mul_le_mul_of_nonneg_right hμ1 (mul_nonneg hμ0 hq)
  have hmpq := mul_le_mul_of_nonneg_left hpq hμ0
  intro A B hAB
  have haa : a ∈ A → a ∈ B := fun h => hAB h
  have hbb : b ∈ A → b ∈ B := fun h => hAB h
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    by_cases ha' : a ∈ B <;> by_cases hb' : b ∈ B <;>
    simp_all [muDigon] <;> nlinarith

theorem muDigon_le {n : ℕ} (μ K : ℝ) (hμ1 : μ ≤ 1) (hK : 1 ≤ K)
    (a b : Fin n) (j : ℕ) (S : Finset (Fin n)) : muDigon μ K a b j S ≤ K^(j+1) := by
  have hp : 0 ≤ K^j := pow_nonneg (by linarith) _
  have hq : 0 ≤ K^(j+1) := pow_nonneg (by linarith) _
  have hpq : K^j ≤ K^(j+1) := by rw [pow_succ]; nlinarith
  have hm := mul_le_mul_of_nonneg_right hμ1 hq
  unfold muDigon
  split_ifs <;> linarith

theorem muDigon_optimum {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ K : ℝ)
    (hμ1 : μ ≤ 1) (hK : 1 ≤ K) (a b : Fin n) (hab : a ≠ b) (j : ℕ) :
    optimum k (muDigon μ K a b j) = K^(j+1) := by
  apply le_antisymm
  · unfold optimum
    exact sup'_le _ _ (fun S _ => muDigon_le μ K hμ1 hK a b j S)
  · have h := le_optimum k (muDigon μ K a b j) {b} (by simpa using hk)
    simpa [muDigon, hab] using h

end SubmodularSecretary
end

/-! ## PublicDigonStructure -/
section
namespace SubmodularSecretary
open Finset

theorem publicDigon_nonnegative {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (x : HistogramInstance K ell H) : Nonnegative (publicDigonObjective data x) := by
  intro S
  exact sum_nonneg (fun i _ => muDigon_nonnegative 0 K (by norm_num) (Nat.cast_nonneg _) _ _ _ S)

theorem publicDigon_submodular {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (x : HistogramInstance K ell H) : Submodular (publicDigonObjective data x) := by
  intro A B
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (digonPairCount K ell H)))) =>
    muDigon_submodular 0 K (by norm_num) (by norm_num) (Nat.cast_nonneg _) (data.pair (i,x.val.2 i)) (data.pair (i,!(x.val.2 i))) (x.val.1 i).val A B)
  simpa only [publicDigonObjective, sum_add_distrib] using h

theorem publicDigon_normalized {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (x : HistogramInstance K ell H) : Normalized (publicDigonObjective data x) := by
  simp [Normalized, publicDigonObjective, muDigon]

theorem publicDigon_mem_family {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (x : HistogramInstance K ell H) : publicDigonObjective data x ∈ publicDigonFamily data := by
  classical
  exact mem_image.mpr ⟨x,mem_univ _,rfl⟩

theorem public_pair_ne {K ell H n : ℕ} (data : PublicDigonData K ell H n)
    (i : Fin (digonPairCount K ell H)) (bit : Bool) : data.pair (i,bit) ≠ data.pair (i,!bit) := by
  intro h
  have hbit := congrArg Prod.snd (data.pair.injective h)
  cases bit <;> simp at hbit

/-- The source's numerical constant is uniformly at most 3/2 for K ≥ 4. -/
theorem publicDigonConstantBound : PublicDigonConstantBound := by
  intro K hK
  have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  have hs2 : 2 ≤ Real.sqrt (K : ℝ) := (Real.le_sqrt (by norm_num) hK0.le).mpr (by nlinarith)
  have hinv : 1/(K : ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hK4
  have hinvs : 1/Real.sqrt (K : ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hs2
  have hden : 1 ≤ 2*(1-1/Real.sqrt (K : ℝ)) := by linarith
  have hroot : Real.sqrt (1+1/(K : ℝ)) ≤ 3/2 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith
  have hnum : (1-1/(K : ℝ))*Real.sqrt (1+1/(K : ℝ)) ≤ 3/2 := by
    have h := mul_le_mul_of_nonneg_right
      (show 1-1/(K : ℝ) ≤ 1 by linarith [one_div_nonneg.mpr hK0.le]) (Real.sqrt_nonneg (1+1/(K : ℝ)))
    linarith
  unfold digonC
  apply (div_le_iff₀ (show 0 < 2*(1-1/Real.sqrt (K : ℝ)) by linarith)).mpr
  nlinarith

end SubmodularSecretary
end

/-! ## DigonNumeric -/
section
namespace SubmodularSecretary
open Finset

theorem inverse_sqrt_step (r : ℕ) (hr : 1 ≤ r) :
    1/Real.sqrt (r : ℝ) ≤ 2*(Real.sqrt (r : ℝ)-Real.sqrt ((r-1 : ℕ) : ℝ)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr0
  have he : ((r-1 : ℕ) : ℝ) = (r : ℝ)-1 := by rw [Nat.cast_sub hr]; norm_num
  have hsq := Real.sq_sqrt hr0.le
  have hprev := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (r-1))
  apply (div_le_iff₀ hs).mpr
  nlinarith [sq_nonneg (Real.sqrt (r : ℝ)-Real.sqrt ((r-1 : ℕ) : ℝ))]

theorem inverse_sqrt_sum (L : ℕ) :
    (∑ r ∈ range L, 1/Real.sqrt ((r+1 : ℕ) : ℝ)) ≤ 2*Real.sqrt (L : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ]
    have h := inverse_sqrt_step (L+1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    linarith

theorem inverse_sqrt_remaining_sum (L : ℕ) :
    (∑ t : Fin L, 1/Real.sqrt ((L-t.val : ℕ) : ℝ)) ≤ 2*Real.sqrt (L : ℝ) := by
  have he := Equiv.sum_comp (Fin.revPerm (n := L)) (fun t => 1/Real.sqrt ((t.val+1 : ℕ) : ℝ))
  have hh (t : Fin L) : (Fin.revPerm t).val+1 = L-t.val := by simp [Fin.revPerm,Fin.rev]; omega
  simp_rw [hh] at he
  rw [he,Fin.sum_univ_eq_sum_range (f := fun r => 1/Real.sqrt ((r+1 : ℕ) : ℝ))]
  exact inverse_sqrt_sum L

theorem sqrt_geometric_sum (K : ℝ) (hK : 1 < K) (m : ℕ) :
    (∑ j ∈ range m, K^j*Real.sqrt (K^(m-j))) ≤ K^m/(Real.sqrt K-1) := by
  have hK0 : 0 < K := by linarith
  have hs : 1 < Real.sqrt K := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
    exact hK
  have he (j : ℕ) (hj : j < m) : K^j*Real.sqrt (K^(m-j)) = (Real.sqrt K)^m*(Real.sqrt K)^j := by
    have hsqrt : Real.sqrt (K^(m-j)) = (Real.sqrt K)^(m-j) := by
      apply (Real.sqrt_eq_iff_eq_sq (pow_nonneg hK0.le _) (pow_nonneg (Real.sqrt_nonneg _) _)).mpr
      rw [← pow_mul, mul_comm (m-j) 2, pow_mul, Real.sq_sqrt hK0.le]
    rw [hsqrt]
    have hpow : K^j = (Real.sqrt K)^(2*j) := by rw [pow_mul,Real.sq_sqrt hK0.le]
    rw [hpow,← pow_add,← pow_add]
    congr 1
    omega
  calc
    _ = (Real.sqrt K)^m*∑ j ∈ range m, (Real.sqrt K)^j := by
      rw [mul_sum]
      exact sum_congr rfl (fun j hj => he j (mem_range.mp hj))
    _ ≤ K^m/(Real.sqrt K-1) := by
      apply (le_div_iff₀ (sub_pos.mpr hs)).mpr
      have hgeom := geom_sum_mul (Real.sqrt K) m
      have hpow : (Real.sqrt K)^m*(Real.sqrt K)^m = K^m := by
        rw [← mul_pow,← pow_two,Real.sq_sqrt hK0.le]
      have hn : 0 ≤ (Real.sqrt K)^m := pow_nonneg (Real.sqrt_nonneg _) _
      rw [mul_assoc,hgeom,mul_sub,mul_one,hpow]
      linarith

/-- An algebraically convenient form of the source's constant. -/
theorem digonC_eq (K : ℕ) (hK : 2 ≤ K) :
    digonC K = ((K : ℝ)-1)*Real.sqrt ((K : ℝ)+1)/(2*K*(Real.sqrt (K : ℝ)-1)) := by
  have hk : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hk0 : (0 : ℝ) < K := by linarith
  have hs0 : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hk0
  have hs : 1 < Real.sqrt (K : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast hk
  have he : 1+1/(K : ℝ) = ((K : ℝ)+1)/K := by field_simp <;> ring
  unfold digonC
  rw [he,Real.sqrt_div (by linarith : (0 : ℝ) ≤ (K : ℝ)+1)]
  field_simp <;> ring

end SubmodularSecretary
end
