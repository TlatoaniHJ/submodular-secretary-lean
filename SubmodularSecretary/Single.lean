import SubmodularSecretary.Coverage
import SubmodularSecretary.FanModel
import SubmodularSecretary.Limits
import SubmodularSecretary.Model
import SubmodularSecretary.Pricing

/-! ## MonotoneSettled.AdditiveBridge -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- Additive instances reveal exactly the weights of the observed labels. -/
def additiveObjective {n : ℕ} (w : Fin n → ℝ) : Objective n := fun S => ∑ i ∈ S, w i

theorem additive_properties {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Normalized (additiveObjective w) ∧ Nonnegative (additiveObjective w) ∧
      Submodular (additiveObjective w) ∧ MonotoneObjective (additiveObjective w) := by
  classical
  refine ⟨by simp [Normalized, additiveObjective], ?_, ?_, ?_⟩
  · intro S
    exact sum_nonneg fun i _ => hw i
  · intro S T
    exact le_of_eq (Finset.sum_union_inter)
  · intro S T hST
    exact sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => hw i)

/-- A feasible one-element set is empty or a singleton. -/
theorem one_set_cases {n : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ 1) :
    S = ∅ ∨ ∃ i, S = {i} := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := h
    right
    refine ⟨i, ?_⟩
    ext a
    constructor
    · intro ha
      exact mem_singleton.mpr (Finset.card_le_one.mp hS a ha i hi)
    · intro ha
      simpa only [mem_singleton.mp ha] using hi

theorem additive_optimum_one {n : ℕ} (w : Fin n → ℝ) (j : Fin n)
    (hpos : 0 ≤ w j) (hmax : ∀ i, w i ≤ w j) :
    optimum 1 (additiveObjective w) = w j := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro S hS
    have hcard : S.card ≤ 1 := (mem_filter.mp hS).2
    rcases one_set_cases S hcard with rfl | ⟨i, rfl⟩
    · simpa [additiveObjective] using hpos
    · simpa [additiveObjective] using hmax i
  · simpa [additiveObjective] using le_optimum 1 (additiveObjective w) {j} (by simp)

/-- On a separated additive instance, failure to select the unique maximum
loses all but a δ fraction of OPT. The cap is the actual audited output cap. -/
theorem separated_payoff_bound {Ω : Type} {n : ℕ} (P : Policy Ω n)
    (w : Fin n → ℝ) (j : Fin n) (δ : ℝ) (hδ : 0 ≤ δ) (hwj : 0 ≤ w j)
    (hsep : ∀ i, i ≠ j → w i ≤ δ * w j) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    additiveObjective w (output P 1 (additiveObjective w) seed π) ≤
      w j * ((if j ∈ output P 1 (additiveObjective w) seed π then 1 else 0) + δ) := by
  classical
  rcases one_set_cases _ (output_cap P 1 (additiveObjective w) seed π) with h | ⟨i, h⟩
  · rw [h]
    simp only [additiveObjective, sum_empty, notMem_empty, ↓reduceIte, zero_add]
    positivity
  · rw [h]
    simp only [additiveObjective, sum_singleton, mem_singleton]
    by_cases hij : i = j
    · subst i
      simp only [↓reduceIte]
      nlinarith
    · simp only [Ne.symm hij, ↓reduceIte, zero_add]
      simpa [mul_comm] using hsep i hij

/-- Selection of the unique positive maximum is determined by the numerical
payoff, so admissibility already gives a measurable indicator; no additional
measurability assumption on the internal Policy state is needed. -/
theorem maximum_indicator_eq {Ω : Type} {n : ℕ} (P : Policy Ω n)
    (w : Fin n → ℝ) (j : Fin n) (hwj : 0 < w j)
    (hmax : ∀ i, i ≠ j → w i < w j) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    (if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) =
      if additiveObjective w (output P 1 (additiveObjective w) seed π) = w j then 1 else 0 := by
  classical
  rcases one_set_cases _ (output_cap P 1 (additiveObjective w) seed π) with h | ⟨i, h⟩
  · simp [h, additiveObjective, ne_of_gt hwj, ne_of_gt hwj |>.symm]
  · rw [h]
    simp only [additiveObjective, sum_singleton, mem_singleton]
    by_cases hij : i = j
    · simp [hij]
    · simp [Ne.symm hij, ne_of_lt (hmax i hij)]

theorem maximum_indicator_integrable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (hP : Admissible law P 1) (w : Fin n → ℝ) (j : Fin n) (hwj : 0 < w j)
    (hmax : ∀ i, i ≠ j → w i < w j) (π : Equiv.Perm (Fin n)) :
    Integrable (fun seed => if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) law := by
  classical
  simp_rw [maximum_indicator_eq P w j hwj hmax]
  have hm : Measurable (fun x : ℝ => if x = w j then (1 : ℝ) else 0) := by
    exact measurable_const.ite (measurableSet_singleton (w j)) measurable_const
  have hf := hm.comp_aemeasurable (hP (additiveObjective w) π).aemeasurable
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun seed => by dsimp only [Function.comp_def]; split <;> norm_num)


/-- Probability of selecting a specified maximum, in exactly the original
independent-seed, uniform-permutation model. -/
noncomputable def maximumProbability {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin n), ∫ seed,
      if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0 ∂law

/-- The rigorous reward-to-maximum-selection bridge for a multiscale family.
It applies to arbitrary admissible policies, without a rank-only assumption. -/
theorem separated_expectedValue_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (hP : Admissible law P 1) (w : Fin n → ℝ) (j : Fin n)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hwj : 0 < w j)
    (hsep : ∀ i, i ≠ j → w i ≤ δ * w j) :
    expectedValue law P 1 (additiveObjective w) ≤
      (maximumProbability law P w j + δ) * w j := by
  classical
  have hmax (i : Fin n) (hi : i ≠ j) : w i < w j := by
    have h := hsep i hi
    nlinarith
  have hi (π : Equiv.Perm (Fin n)) := maximum_indicator_integrable law P hP w j hwj hmax π
  have hb (π : Equiv.Perm (Fin n)) :
      (∫ seed, additiveObjective w (output P 1 (additiveObjective w) seed π) ∂law) ≤
        w j * ((∫ seed, if j ∈ output P 1 (additiveObjective w) seed π
          then (1 : ℝ) else 0 ∂law) + δ) := by
    calc
      _ ≤ ∫ seed, w j * ((if j ∈ output P 1 (additiveObjective w) seed π
          then (1 : ℝ) else 0) + δ) ∂law :=
        integral_mono (hP _ π) (((hi π).add (integrable_const δ)).const_mul (w j))
          (separated_payoff_bound P w j δ hδ hwj.le hsep · π)
      _ = _ := by rw [integral_const_mul, integral_add (hi π) (integrable_const δ)]; simp
  have hs := Finset.sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hb π)
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmul := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ by positivity)
  unfold expectedValue maximumProbability
  refine hmul.trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.Ramsey -/
section
/-! Infinite finite-color Ramsey theorem for subsets of the natural numbers.
This supplies the combinatorial homogenization needed for a value-to-rank
reduction; it does not by itself establish that reduction for policies. -/
namespace SubmodularSecretary.MonotoneSettled
open Finset

/-- Every k-element subset of H receives the same color. -/
def Homogeneous {C : Type} (c : Finset ℕ → C) (k : ℕ) (H : Set ℕ) (d : C) : Prop :=
  ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ H → F.card = k → c F = d

/-- Infinite Ramsey theorem, proved here because the policy reduction needs
homogeneity over arbitrary numerical weight sets, not only permutations of
a fixed publicly known list. No effectiveness assumption on the coloring. -/
theorem infinite_ramsey (k : ℕ) {C : Type} [Finite C] (c : Finset ℕ → C)
    (S : Set ℕ) (hS : S.Infinite) :
    ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧ ∃ d : C, Homogeneous c k H d := by
  classical
  induction k generalizing c S with
  | zero =>
    refine ⟨S, Set.Subset.rfl, hS, c ∅, ?_⟩
    intro F _ hF
    have : F = ∅ := Finset.card_eq_zero.mp hF
    simp [this]
  | succ k ih =>
    let Reservoir := {T : Set ℕ // T.Infinite}
    have step (T : Reservoir) : ∃ (x : ℕ) (U : Reservoir) (d : C),
        x ∈ T.val ∧ U.val ⊆ T.val ∧ (∀ y ∈ U.val, x < y) ∧
          Homogeneous (fun F => c (insert x F)) k U.val d := by
      obtain ⟨x, hx⟩ := T.property.nonempty
      have hinf : (T.val \ Set.Iic x).Infinite := T.property.sdiff (Set.finite_Iic x)
      obtain ⟨U, hUT, hUI, d, hd⟩ := ih (fun F => c (insert x F)) _ hinf
      refine ⟨x, ⟨U, hUI⟩, d, hx, fun y hy => (hUT hy).1, ?_, hd⟩
      intro y hy
      have := (hUT hy).2
      simpa using this
    choose x next d hx hsub hlt hhom using step
    let seq : ℕ → Reservoir := Nat.rec ⟨S, hS⟩ (fun _ T => next T)
    have seq_succ (i : ℕ) : seq (i+1) = next (seq i) := rfl
    have nested (a b : ℕ) (hab : a ≤ b) : (seq b).val ⊆ (seq a).val := by
      induction b, hab using Nat.le_induction with
      | base => exact Set.Subset.rfl
      | succ b hab ihb => exact (hsub (seq b)).trans ihb
    let v : ℕ → ℕ := fun i => x (seq i)
    have v_mem (i : ℕ) : v i ∈ (seq i).val := hx (seq i)
    have v_later (a b : ℕ) (hab : a < b) : v b ∈ (next (seq a)).val :=
      nested (a+1) b (by omega) (v_mem b)
    have hv : StrictMono v := fun a b hab => hlt (seq a) _ (v_later a b hab)
    obtain ⟨color, hcolor⟩ := Finite.exists_infinite_fiber (fun i : ℕ => d (seq i))
    let I : Set ℕ := {i | d (seq i) = color}
    have hI : I.Infinite := Set.infinite_coe_iff.mp hcolor
    refine ⟨v '' I, ?_, hI.image hv.injective.injOn, color, ?_⟩
    · rintro y ⟨i, _, rfl⟩
      exact nested 0 i (Nat.zero_le i) (v_mem i)
    · intro F hF hcard
      obtain ⟨J, hJI, hJF⟩ := Finset.subset_set_image_iff.mp hF
      have hJcard : J.card = k+1 := by
        rw [← hJF, Finset.card_image_of_injective _ hv.injective] at hcard
        exact hcard
      have hJ : J.Nonempty := Finset.card_pos.mp (by omega)
      let i := J.min' hJ
      have hi : i ∈ J := J.min'_mem hJ
      have hicol : d (seq i) = color := hJI hi
      have htail : (↑((J.erase i).image v) : Set ℕ) ⊆ (next (seq i)).val := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        have hij : i < j := by
          have hle := J.min'_le j (Finset.mem_erase.mp hj).2
          have hne := (Finset.mem_erase.mp hj).1
          omega
        exact v_later i j hij
      have htailcard : ((J.erase i).image v).card = k := by
        rw [Finset.card_image_of_injective _ hv.injective, Finset.card_erase_of_mem hi]
        omega
      have hvalue := hhom (seq i) _ htail htailcard
      have heq : insert (v i) ((J.erase i).image v) = F := by
        rw [← Finset.image_insert, Finset.insert_erase hi, hJF]
      change c (insert (v i) ((J.erase i).image v)) = d (seq i) at hvalue
      simpa only [heq, hicol] using hvalue

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.ApproximateRamsey -/
section
namespace SubmodularSecretary.MonotoneSettled

/-- Approximate homogeneity for finitely many bounded real-valued statistics.
The coloring is allowed to depend arbitrarily on exact numerical values. -/
theorem approximate_ramsey (k : ℕ) {α : Type} [Finite α]
    (F : Finset ℕ → α → ℝ) (hF : ∀ S a, 0 ≤ F S a ∧ F S a ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (S : Set ℕ) (hS : S.Infinite) :
    ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧
      ∀ T U : Finset ℕ, (↑T : Set ℕ) ⊆ H → (↑U : Set ℕ) ⊆ H →
        T.card = k → U.card = k → ∀ a, |F T a - F U a| < ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let M := N+1
  have hM : (0 : ℝ) < M := by dsimp [M]; positivity
  let c : Finset ℕ → (α → Fin (M+1)) := fun T a =>
    ⟨⌊(M : ℝ) * F T a⌋₊, by
      have hle : ⌊(M : ℝ) * F T a⌋₊ ≤ M :=
        Nat.floor_le_of_le (by nlinarith [(hF T a).2])
      omega⟩
  obtain ⟨H, hHS, hHI, d, hd⟩ := infinite_ramsey k c S hS
  refine ⟨H, hHS, hHI, ?_⟩
  intro T U hT hU hTk hUk a
  have he := congrFun ((hd T hT hTk).trans (hd U hU hUk).symm) a
  have he' : ⌊(M : ℝ) * F T a⌋₊ = ⌊(M : ℝ) * F U a⌋₊ := congrArg Fin.val he
  have hTl := Nat.floor_le (show 0 ≤ (M : ℝ) * F T a from mul_nonneg hM.le (hF T a).1)
  have hUl := Nat.floor_le (show 0 ≤ (M : ℝ) * F U a from mul_nonneg hM.le (hF U a).1)
  have hTu := Nat.lt_floor_add_one ((M : ℝ) * F T a)
  have hUu := Nat.lt_floor_add_one ((M : ℝ) * F U a)
  rw [he'] at hTl hTu
  have hεM : 1 < (M : ℝ) * ε := by
    have hsmall : 1 / (M : ℝ) < ε := by simpa [M, Nat.cast_add, Nat.cast_one] using hN
    exact (div_lt_iff₀ hM).mp hsmall |>.trans_eq (mul_comm ε _)
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- A single infinite set simultaneously homogenizes all finitely many
statistics and all requested cardinalities. This is the finite-prefix version
needed for a policy with a fixed finite input size. -/
theorem simultaneous_approximate_ramsey {I : Type} (s : Finset I)
    (arity : I → ℕ) (α : I → Type) [∀ i, Finite (α i)]
    (F : (i : I) → Finset ℕ → α i → ℝ)
    (hF : ∀ i S a, 0 ≤ F i S a ∧ F i S a ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (S : Set ℕ) (hS : S.Infinite) :
    ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧ ∀ i ∈ s,
      ∀ T U : Finset ℕ, (↑T : Set ℕ) ⊆ H → (↑U : Set ℕ) ⊆ H →
        T.card = arity i → U.card = arity i → ∀ a, |F i T a - F i U a| < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S, Set.Subset.rfl, hS, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨H, hHS, hHI, hH⟩ := ih
    obtain ⟨J, hJH, hJI, hJ⟩ := approximate_ramsey (arity i) (F i) (hF i) ε hε H hHI
    refine ⟨J, hJH.trans hHS, hJI, ?_⟩
    intro j hj T U hT hU hTk hUk a
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hJ T U hT hU hTk hUk a
    · exact hH j hj T U (hT.trans hJH) (hU.trans hJH) hTk hUk a

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.PolicyHomogenization -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- An individual acceptance probability, with the model's original private law. -/
noncomputable def stopProbability {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (w : Fin n → ℝ)
    (j : Fin n) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∫ seed, if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0 ∂law

/-- The totalized integral is in [0,1] even before integrability is proved.
Applications to probabilities also establish integrability separately. -/
theorem stopProbability_bounds {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (w : Fin n → ℝ) (j : Fin n) (π : Equiv.Perm (Fin n)) :
    0 ≤ stopProbability law P w j π ∧ stopProbability law P w j π ≤ 1 := by
  classical
  constructor
  · apply integral_nonneg
    intro seed
    dsimp only
    split <;> norm_num
  · by_cases hi : Integrable (fun seed =>
        if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) law
    · calc
        _ ≤ ∫ _ : Ω, (1 : ℝ) ∂law := integral_mono hi (integrable_const 1)
          (fun seed => by split <;> norm_num)
        _ = 1 := by simp
    · simp [stopProbability, integral_undef hi]

/-- Exact prefix locality for numerical acceptance probabilities. This reuses
`output_prefix_congr`, so future oracle queries are not being assumed away. -/
theorem stopProbability_prefix_congr {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (w v : Fin n → ℝ)
    (j : Fin n) (π : Equiv.Perm (Fin n))
    (h : ∀ i, (π.symm i).val ≤ (π.symm j).val → w i = v i) :
    stopProbability law P w j π = stopProbability law P v j π := by
  classical
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro seed
  have he := output_prefix_congr P 1 seed π (additiveObjective w) (additiveObjective v) j
    (fun S hS => Finset.sum_congr rfl (fun i hi => h i (hS i hi)))
  simp only [he]

/-- Assign increasing powers to a finite observed value set, in the specified
relative arrival order. All labels outside the observed prefix have weight zero
in this auxiliary completion; prefix locality makes that completion irrelevant. -/
noncomputable def partialWeights {n t : ℕ} (B : ℝ) (T : Finset ℕ)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) : Fin n → ℝ := fun i =>
  if hT : T.card = t then
    if hi : (π.symm i).val < t then B ^ (T.orderEmbOfFin hT (σ ⟨(π.symm i).val, hi⟩))
    else 0
  else 0

/-- Acceptance of the last item of a numerical prefix, with all label and rank
orders retained as parameters of the Ramsey coloring. -/
noncomputable def partialStopProbability {Ω : Type} [MeasurableSpace Ω] {n t : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (B : ℝ) (T : Finset ℕ)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) : ℝ :=
  if ht : 0 < t ∧ t ≤ n then
    stopProbability law P (partialWeights B T π σ) (π ⟨t-1, by omega⟩) π
  else 0

theorem partialStopProbability_bounds {Ω : Type} [MeasurableSpace Ω] {n t : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (B : ℝ)
    (T : Finset ℕ) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) :
    0 ≤ partialStopProbability law P B T π σ ∧ partialStopProbability law P B T π σ ≤ 1 := by
  unfold partialStopProbability
  split
  · exact stopProbability_bounds law P _ _ _
  · norm_num

/-- Actual Policy acceptance probabilities become approximately independent of
the numerical values on an infinite multiscale family, simultaneously for every
prefix length, every label order, and every relative rank order. This is the
Ramsey part of the classical reduction, not the subsequent stopping bound. -/
theorem policy_prefix_homogenization {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (B ε : ℝ)
    (hε : 0 < ε) (S : Set ℕ) (hS : S.Infinite) :
    ∃ H : Set ℕ, H ⊆ S ∧ H.Infinite ∧ ∀ t, t ≤ n →
      ∀ T U : Finset ℕ, (↑T : Set ℕ) ⊆ H → (↑U : Set ℕ) ⊆ H →
        T.card = t → U.card = t →
          ∀ (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)),
            |partialStopProbability law P B T π σ - partialStopProbability law P B U π σ| < ε := by
  classical
  let α := fun t : ℕ => Equiv.Perm (Fin n) × Equiv.Perm (Fin t)
  let F := fun (t : ℕ) (T : Finset ℕ) (a : α t) => partialStopProbability law P B T a.1 a.2
  have hF : ∀ t T a, 0 ≤ F t T a ∧ F t T a ≤ 1 :=
    fun t T a => partialStopProbability_bounds law P B T a.1 a.2
  obtain ⟨H, hHS, hHI, hH⟩ := simultaneous_approximate_ramsey (range (n+1))
    id α F hF ε hε S hS
  refine ⟨H, hHS, hHI, ?_⟩
  intro t ht T U hT hU hTc hUc π σ
  exact hH t (by simp; omega) T U hT hU hTc hUc (π, σ)

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.SelectionMass -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- At cap one, a unique nonzero singleton weight identifies the selected label
from the payoff, even if the label is not the maximum. -/
theorem selected_indicator_eq {Ω : Type} {n : ℕ} (P : Policy Ω n)
    (w : Fin n → ℝ) (j : Fin n) (hwj : w j ≠ 0)
    (hunique : ∀ i, i ≠ j → w i ≠ w j) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    (if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) =
      if additiveObjective w (output P 1 (additiveObjective w) seed π) = w j then 1 else 0 := by
  classical
  rcases one_set_cases _ (output_cap P 1 (additiveObjective w) seed π) with h | ⟨i, h⟩
  · simp [h, additiveObjective, hwj.symm]
  · rw [h]
    simp only [additiveObjective, sum_singleton, mem_singleton]
    by_cases hij : i = j
    · simp [hij]
    · simp [Ne.symm hij, hunique i hij]

theorem selected_indicator_integrable {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (hP : Admissible law P 1) (w : Fin n → ℝ) (j : Fin n) (hwj : w j ≠ 0)
    (hunique : ∀ i, i ≠ j → w i ≠ w j) (π : Equiv.Perm (Fin n)) :
    Integrable (fun seed => if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) law := by
  classical
  simp_rw [selected_indicator_eq P w j hwj hunique]
  have hm : Measurable (fun x : ℝ => if x = w j then (1 : ℝ) else 0) :=
    measurable_const.ite (measurableSet_singleton (w j)) measurable_const
  have hf := hm.comp_aemeasurable (hP (additiveObjective w) π).aemeasurable
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun seed => by dsimp only [Function.comp_def]; split <;> norm_num)

/-- Acceptance masses of any observed label set sum to at most one, directly
from the real policy's pathwise cardinality cap. -/
theorem stopProbability_sum_le_one {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (hP : Admissible law P 1) (w : Fin n → ℝ) (S : Finset (Fin n))
    (hweights : ∀ j ∈ S, w j ≠ 0 ∧ ∀ i, i ≠ j → w i ≠ w j)
    (π : Equiv.Perm (Fin n)) :
    (∑ j ∈ S, stopProbability law P w j π) ≤ 1 := by
  classical
  have hint (j : Fin n) (hj : j ∈ S) := selected_indicator_integrable law P hP w j
    (hweights j hj).1 (hweights j hj).2 π
  have hpoint (seed : Ω) :
      (∑ j ∈ S, if j ∈ output P 1 (additiveObjective w) seed π then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_boole]
    have hsub : S.filter (fun j => j ∈ output P 1 (additiveObjective w) seed π) ⊆
        output P 1 (additiveObjective w) seed π := fun j hj => (mem_filter.mp hj).2
    exact_mod_cast (card_le_card hsub).trans (output_cap P 1 (additiveObjective w) seed π)
  unfold stopProbability
  rw [← integral_finset_sum _ hint]
  calc
    _ ≤ ∫ _ : Ω, (1 : ℝ) ∂law := integral_mono (integrable_finset_sum _ hint)
      (integrable_const 1) hpoint
    _ = 1 := by simp

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.RankAnalysis -/
section
/-! Numerical analysis of the classical record-rule envelope. This file does
not identify arbitrary revealed-value policies with comparison policies. -/
namespace SubmodularSecretary.MonotoneSettled
open Finset

/-- The reciprocal tail admits the usual logarithmic enclosure, with its
endpoint correction. This is an exact real inequality, not a numeric oracle. -/
theorem reciprocal_tail_bound (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ j ∈ Ico m n, (1 : ℝ) / j) ≤
      1 / (m : ℝ) + Real.log ((n : ℝ) / m) - 1 / (n : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  induction n, hmn using Nat.le_induction with
  | base => simp [ne_of_gt hmpos]
  | succ n hmn ih =>
    have hnpos : (0 : ℝ) < n := hmpos.trans_le (by exact_mod_cast hmn)
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hnp hnpos)
    have hinv : 1 - (((n : ℝ) + 1) / n)⁻¹ = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [hinv, Real.log_div (ne_of_gt hnp) (ne_of_gt hnpos)] at hlog
    rw [sum_Ico_succ_top hmn, Nat.cast_add, Nat.cast_one]
    rw [Real.log_div (ne_of_gt hnpos) (ne_of_gt hmpos)] at ih
    rw [Real.log_div (ne_of_gt hnp) (ne_of_gt hmpos)]
    linarith

/-- The calculus-free bound x log(1/x) ≤ 1/e, from log y ≤ y-1. -/
theorem entropy_term_le (x : ℝ) (hx : 0 < x) :
    x * Real.log (1 / x) ≤ Real.exp (-1) := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hlog := Real.log_le_sub_one_of_pos (div_pos he hx)
  rw [Real.log_div (ne_of_gt he) (ne_of_gt hx), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  rw [Real.log_div one_ne_zero (ne_of_gt hx), Real.log_one]
  have hcancel : x * (Real.exp (-1) / x) = Real.exp (-1) := by field_simp
  nlinarith


/-- Every finite classical cutoff formula is at most 1/e+1/n. -/
theorem cutoffSuccess_le (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n) :
    cutoffSuccess n m ≤ Real.exp (-1) + 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hm : m = 0
  · simp only [cutoffSuccess, hm, ↓reduceIte]
    linarith [Real.exp_pos (-1)]
  have hmnat : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hmnat
  have htail := reciprocal_tail_bound m n hmnat hmn
  have htail' : (∑ j ∈ Ico m n, (1 : ℝ) / j) ≤
      1 / (m : ℝ) + Real.log ((n : ℝ) / m) := by
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hentropy := entropy_term_le ((m : ℝ) / n) (div_pos hmpos hnpos)
  rw [one_div_div] at hentropy
  simp only [cutoffSuccess, hm, ↓reduceIte]
  calc
    _ ≤ (m : ℝ) / n * (1 / (m : ℝ) + Real.log ((n : ℝ) / m)) :=
      mul_le_mul_of_nonneg_left htail' (div_nonneg hmpos.le hnpos.le)
    _ = 1 / (n : ℝ) + (m : ℝ) / n * Real.log ((n : ℝ) / m) := by
      field_simp
      <;> ring
    _ ≤ _ := by linarith

/-- Exact finite analytic envelope; no policy reduction is assumed here. -/
theorem secretaryEnvelope_le (n : ℕ) (hn : 1 ≤ n) :
    secretaryEnvelope n ≤ Real.exp (-1) + 1 / (n : ℝ) := by
  apply Finset.sup'_le
  intro m hm
  exact cutoffSuccess_le n m hn (by simpa using Finset.mem_range.mp hm)

/-- The finite rank-envelope reduction is sufficient for target 1. The analytic
limit is proved here; SecretaryUpper.lean separately proves the reduction. -/
theorem classicalSecretaryUpper_of_rankEnvelope (hred : RankEnvelopeReduction) :
    ClassicalSecretaryUpper := by
  intro ε hε A
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
  obtain ⟨n, f, hn, hNn, hnorm, hnonneg, hsub, hmono, hopt, hval⟩ :=
    hred (ε/2) (by linarith) (N+1) A
  refine ⟨n, f, hn, hnorm, hnonneg, hsub, hmono, hopt, hval.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hopt.le
  have hcast : (N : ℝ)+1 ≤ n := by exact_mod_cast hNn
  have hrec : 1 / (n : ℝ) ≤ 1 / ((N : ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) hcast
  have henv := secretaryEnvelope_le n hn
  linarith

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.RankLinearProgram -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset

/-- The harmonic tail in the exact classical cutoff formula. -/
noncomputable def reciprocalTail (n m : ℕ) : ℝ := ∑ j ∈ Ico m n, (1 : ℝ) / j

theorem reciprocalTail_nonneg (n m : ℕ) : 0 ≤ reciprocalTail n m := by
  apply sum_nonneg
  intro j _
  positivity

theorem reciprocalTail_antitone (n : ℕ) : Antitone (reciprocalTail n) := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    simp only [mem_Ico] at hj ⊢
    omega
  · intro j _ _
    positivity

theorem reciprocalTail_step (n m : ℕ) (hmn : m < n) :
    reciprocalTail n m = 1 / (m : ℝ) + reciprocalTail n (m+1) := by
  exact Finset.sum_eq_sum_Ico_succ_bot hmn _

/-- Telescoping identity for the classical LP dual. -/
theorem rank_dual_tail_sum (n m : ℕ) (hmn : m ≤ n) (hm : 1 ≤ m) :
    (∑ i ∈ Ico (m+1) (n+1), (1 - reciprocalTail n i)) =
      (m : ℝ) * reciprocalTail n m := by
  revert hm
  induction hmn using Nat.decreasingInduction with
  | self => intro hm; simp [reciprocalTail]
  | of_succ m hmn ih =>
    intro hm
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m+1 < n+1)]
    rw [ih (by omega), reciprocalTail_step n m hmn, Nat.cast_add, Nat.cast_one]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    field_simp
    <;> ring

/-- Weak duality for the finite secretary stopping LP. The primal inequalities
are the standard record-arrival constraints; deriving them from arbitrary
revealed-value policies remains a separate obligation. -/
theorem rank_lp_weak_duality (s : Finset ℕ) (q y reward : ℕ → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hprimal : ∀ i ∈ s, (i : ℝ) * q i + (∑ j ∈ s, if j < i then q j else 0) ≤ 1)
    (hdual : ∀ j ∈ s, reward j ≤ (j : ℝ) * y j + (∑ i ∈ s, if j < i then y i else 0)) :
    (∑ j ∈ s, reward j * q j) ≤ ∑ i ∈ s, y i := by
  calc
    _ ≤ ∑ j ∈ s, ((j : ℝ) * y j + (∑ i ∈ s, if j < i then y i else 0)) * q j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hdual j hj) (hq j hj)
    _ = ∑ i ∈ s, y i * ((i : ℝ) * q i + (∑ j ∈ s, if j < i then q j else 0)) := by
      simp_rw [add_mul, mul_add, sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro i _
        ring
      · simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        split_ifs <;> ring
    _ ≤ ∑ i ∈ s, y i * 1 :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hprimal i hi) (hy i hi)
    _ = _ := by simp


/-- A cutoff where the harmonic tail crosses one exists for every n≥2. -/
theorem exists_rank_cutoff (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ 1 ≤ reciprocalTail n m ∧ reciprocalTail n (m+1) ≤ 1 := by
  classical
  let s : Finset ℕ := (range n).filter (fun m => 1 ≤ m ∧ 1 ≤ reciprocalTail n m)
  have htail : 1 ≤ reciprocalTail n 1 := by
    have h := single_le_sum (f := fun j : ℕ => (1 : ℝ)/j)
      (fun j (_ : j ∈ Ico 1 n) => by positivity) (show 1 ∈ Ico 1 n by simp; omega)
    simpa [reciprocalTail] using h
  have hmem : 1 ∈ s := by simp [s, htail]; omega
  let m := s.max' ⟨1, hmem⟩
  have hm : m ∈ s := s.max'_mem _
  have hfacts : m < n ∧ 1 ≤ m ∧ 1 ≤ reciprocalTail n m := by simpa [s] using hm
  refine ⟨m, hfacts.2.1, hfacts.1, hfacts.2.2, ?_⟩
  by_contra hnot
  have hgt : 1 < reciprocalTail n (m+1) := lt_of_not_ge hnot
  have hmn : m+1 < n := by
    by_contra h
    have hz : reciprocalTail n (m+1) = 0 := by
      simp [reciprocalTail, Finset.Ico_eq_empty_of_le (by omega : n ≤ m+1)]
    linarith
  have hmem' : m+1 ∈ s := by simp [s, hmn, hgt.le]
  have hle : m+1 ≤ m := s.le_max' _ hmem'
  omega

noncomputable def rankDual (n m i : ℕ) : ℝ :=
  if m < i then (1 - reciprocalTail n i) / n else 0

theorem sum_after (n j : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, if j < i then g i else 0) = ∑ i ∈ Ico (j+1) (n+1), g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_Icc, mem_Ico]
  omega

theorem rankDual_sum (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ i ∈ Icc 1 n, rankDual n m i) = (m : ℝ) / n * reciprocalTail n m := by
  simp only [rankDual]
  rw [sum_after, ← sum_div, rank_dual_tail_sum n m hmn hm]
  ring

theorem rankDual_nonneg (n m i : ℕ) (htail : reciprocalTail n (m+1) ≤ 1) :
    0 ≤ rankDual n m i := by
  unfold rankDual
  split
  · have h := (reciprocalTail_antitone n (by omega : m+1 ≤ i)).trans htail
    exact div_nonneg (by linarith) (Nat.cast_nonneg n)
  · rfl

theorem rankDual_feasible (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (htail : 1 ≤ reciprocalTail n m) (j : ℕ) (hj : j ∈ Icc 1 n) :
    (j : ℝ) / n ≤ (j : ℝ) * rankDual n m j +
      (∑ i ∈ Icc 1 n, if j < i then rankDual n m i else 0) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hm.trans hmn)
  by_cases hmj : m < j
  · have hjsum : (∑ i ∈ Icc 1 n, if j < i then rankDual n m i else 0) =
        (j : ℝ) / n * reciprocalTail n j := by
      rw [sum_after]
      have hreplace : (∑ i ∈ Ico (j+1) (n+1), rankDual n m i) =
          ∑ i ∈ Ico (j+1) (n+1), (1-reciprocalTail n i)/n := by
        apply sum_congr rfl
        intro i hi
        have hmi : m < i := by have := (mem_Ico.mp hi).1; omega
        simp [rankDual, hmi]
      rw [hreplace, ← sum_div, rank_dual_tail_sum n j (mem_Icc.mp hj).2 (mem_Icc.mp hj).1]
      ring
    rw [hjsum, rankDual, ite_eq_left hmj]
    apply le_of_eq
    ring
  · have hjm : j ≤ m := by omega
    have hjsum : (∑ i ∈ Icc 1 n, if j < i then rankDual n m i else 0) =
        ∑ i ∈ Icc 1 n, rankDual n m i := by
      apply sum_congr rfl
      intro i _
      by_cases hji : j < i
      · simp [hji]
      · have hmi : ¬m < i := by omega
        simp [hji, rankDual, hmi]
    rw [hjsum, rankDual_sum n m hm hmn, rankDual, ite_eq_right hmj, mul_zero, zero_add]
    have hjm' : (j : ℝ)/n ≤ (m : ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hjm) hn.le
    exact hjm'.trans (le_mul_of_one_le_right (by positivity) htail)

/-- The full finite numerical LP upper bound, with all feasibility premises
explicit. This is not yet a theorem about arbitrary policies. -/
theorem rank_lp_bound (n : ℕ) (hn : 1 ≤ n) (q : ℕ → ℝ)
    (hq : ∀ i ∈ Icc 1 n, 0 ≤ q i)
    (hfeas : ∀ i ∈ Icc 1 n,
      (i : ℝ) * q i + (∑ j ∈ Icc 1 n, if j < i then q j else 0) ≤ 1) :
    (∑ i ∈ Icc 1 n, ((i : ℝ) / n) * q i) ≤ secretaryEnvelope n := by
  by_cases hn1 : n = 1
  · subst n
    have hq1 := hfeas 1 (by simp)
    have henv : cutoffSuccess 1 0 ≤ secretaryEnvelope 1 :=
      Finset.le_sup' _ (by simp)
    norm_num [cutoffSuccess] at henv
    norm_num at hq1 ⊢
    exact hq1.trans henv
  obtain ⟨m, hm, hmn, htail, htail'⟩ := exists_rank_cutoff n (by omega)
  have hdual := rank_lp_weak_duality (Icc 1 n) q (rankDual n m) (fun i => (i : ℝ)/n)
    hq (fun i _ => rankDual_nonneg n m i htail') hfeas
    (rankDual_feasible n m hm hmn.le htail)
  rw [rankDual_sum n m hm hmn.le] at hdual
  have heq : (m : ℝ) / n * reciprocalTail n m = cutoffSuccess n m := by
    simp [cutoffSuccess, reciprocalTail, show m ≠ 0 by omega]
  rw [heq] at hdual
  exact hdual.trans (Finset.le_sup' _ (by simp; omega))

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.RankCodes -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset

/-- Independent successive insertion ranks, with rank t meaning a new record
at time t. This is a finite product, not a new probabilistic axiom. -/
@[reducible] def RankCode : ℕ → Type
  | 0 => Unit
  | n+1 => RankCode n × Fin (n+1)

noncomputable instance rankCodeFintype (n : ℕ) : Fintype (RankCode n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (RankCode n × Fin (n+1)))

theorem rankCode_card (n : ℕ) : Fintype.card (RankCode n) = n.factorial := by
  induction n with
  | zero =>
    change Fintype.card Unit = 1
    exact Fintype.card_unique
  | succ n ih =>
    change Fintype.card (RankCode n × Fin (n+1)) = (n+1).factorial
    rw [Fintype.card_prod, Fintype.card_fin, ih, Nat.factorial_succ]
    exact Nat.mul_comm _ _

/-- Insert a new final arrival at its relative rank, shifting all earlier ranks
by the unique increasing embedding that skips the new rank. -/
noncomputable def insertLastRank {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.lastCases r (fun i => r.succAbove (σ i))) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro i j h
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp_all only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.succAbove_ne,
        Fin.ne_succAbove, Fin.succAbove_right_inj, Equiv.apply_eq_iff_eq]
    all_goals subst_vars; rfl)

@[simp] theorem insertLastRank_last {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n+1)) :
    insertLastRank σ r (Fin.last n) = r := by simp [insertLastRank]

@[simp] theorem insertLastRank_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin (n+1))
    (i : Fin n) : insertLastRank σ r i.castSucc = r.succAbove (σ i) := by
  simp [insertLastRank]

noncomputable def codePermutation : (n : ℕ) → RankCode n → Equiv.Perm (Fin n)
  | 0, _ => Equiv.refl _
  | n+1, (c, r) => insertLastRank (codePermutation n c) r

theorem codePermutation_injective (n : ℕ) : Function.Injective (codePermutation n) := by
  induction n with
  | zero => intro a b _; cases a; cases b; rfl
  | succ n ih =>
    rintro ⟨c,r⟩ ⟨d,s⟩ he
    have hrs : r = s := by
      have := DFunLike.congr_fun he (Fin.last n)
      simpa only [codePermutation, insertLastRank_last] using this
    subst s
    have hcd : codePermutation n c = codePermutation n d := by
      apply Equiv.ext
      intro i
      have := DFunLike.congr_fun he i.castSucc
      simp only [codePermutation, insertLastRank_castSucc, Fin.succAbove_right_inj] at this
      exact this
    exact congrArg (fun c => (c, r)) (ih hcd)

/-- Uniform independent insertion ranks give exactly a uniform permutation. -/
noncomputable def codePermutationEquiv (n : ℕ) : RankCode n ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (codePermutation n) (by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨codePermutation_injective n, ?_⟩
    simp [Nat.card_eq_fintype_card, rankCode_card, Fintype.card_perm])

/-- Finite uniform average on rank histories. -/
noncomputable def codeAverage (n : ℕ) (f : RankCode n → ℝ) : ℝ :=
  (Fintype.card (RankCode n) : ℝ)⁻¹ * ∑ c, f c

theorem codeAverage_eq_permutationAverage (n : ℕ) (f : Equiv.Perm (Fin n) → ℝ) :
    codeAverage n (fun c => f (codePermutation n c)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, f σ := by
  unfold codeAverage
  have h := Equiv.sum_comp (codePermutationEquiv n) f
  change (∑ c, f (codePermutation n c)) = ∑ σ, f σ at h
  rw [h, Fintype.card_congr (codePermutationEquiv n)]

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.SortedDeletion -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset

theorem erase_orderEmb_card {t : ℕ} (T : Finset ℕ) (hT : T.card = t+1)
    (r : Fin (t+1)) : (T.erase (T.orderEmbOfFin hT r)).card = t := by
  rw [card_erase_of_mem (T.orderEmbOfFin_mem hT r), hT]
  omega

/-- Deleting the new arrival removes its rank and leaves the increasing order
of every earlier value unchanged. -/
theorem orderEmb_erase {t : ℕ} (T : Finset ℕ) (hT : T.card = t+1)
    (r : Fin (t+1)) (i : Fin t) :
    (T.erase (T.orderEmbOfFin hT r)).orderEmbOfFin (erase_orderEmb_card T hT r) i =
      T.orderEmbOfFin hT (r.succAbove i) := by
  have hu := Finset.orderEmbOfFin_unique (erase_orderEmb_card T hT r)
    (f := fun i : Fin t => T.orderEmbOfFin hT (r.succAbove i))
    (fun i => mem_erase.mpr ⟨fun h => Fin.succAbove_ne r i ((T.orderEmbOfFin hT).injective h),
      T.orderEmbOfFin_mem hT _⟩)
    ((T.orderEmbOfFin hT).strictMono.comp (Fin.succAboveOrderEmb r).strictMono)
  exact (congrFun hu i).symm

/-- The partial completion at t+1 agrees with the deleted completion on all
first t labels. This is the deterministic coupling used in the rank reduction. -/
theorem partialWeights_delete {n t : ℕ} (B : ℝ) (T : Finset ℕ) (hT : T.card = t+1)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) (r : Fin (t+1))
    (i : Fin n) (hi : (π.symm i).val < t) :
    partialWeights B T π (insertLastRank σ r) i =
      partialWeights B (T.erase (T.orderEmbOfFin hT r)) π σ i := by
  have hdel := erase_orderEmb_card T hT r
  have hi' : (π.symm i).val < t+1 := by omega
  dsimp only [partialWeights]
  rw [dif_pos hT, dif_pos hi', dif_pos hdel, dif_pos hi]
  change B ^ (T.orderEmbOfFin hT (insertLastRank σ r (⟨(π.symm i).val, hi⟩ : Fin t).castSucc)) = _
  rw [insertLastRank_castSucc, orderEmb_erase]

theorem partialWeights_at {n t : ℕ} (B : ℝ) (T : Finset ℕ) (hT : T.card = t)
    (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t)) (htn : t ≤ n) (i : Fin t) :
    partialWeights B T π σ (π ⟨i.val, i.isLt.trans_le htn⟩) = B ^ (T.orderEmbOfFin hT (σ i)) := by
  simp [partialWeights, hT]

/-- The numerical singleton weights of the observed prefix are positive and
pairwise distinct; all unseen labels in the auxiliary completion have weight 0. -/
theorem partialWeights_unique {n t : ℕ} (B : ℝ) (hB : 1 < B)
    (T : Finset ℕ) (hT : T.card = t) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin t))
    (j : Fin n) (hj : (π.symm j).val < t) :
    partialWeights B T π σ j ≠ 0 ∧
      ∀ i, i ≠ j → partialWeights B T π σ i ≠ partialWeights B T π σ j := by
  have hB0 : 0 < B := by linarith
  have hjval : partialWeights B T π σ j =
      B ^ (T.orderEmbOfFin hT (σ ⟨(π.symm j).val, hj⟩)) := by simp [partialWeights, hT, hj]
  refine ⟨by rw [hjval]; positivity, ?_⟩
  intro i hij he
  by_cases hi : (π.symm i).val < t
  · have hival : partialWeights B T π σ i =
        B ^ (T.orderEmbOfFin hT (σ ⟨(π.symm i).val, hi⟩)) := by simp [partialWeights, hT, hi]
    rw [hival, hjval] at he
    have hr := σ.injective ((T.orderEmbOfFin hT).injective ((pow_right_strictMono₀ hB).injective he))
    have hp : π.symm i = π.symm j := Fin.ext (congrArg (fun x : Fin t => x.val) hr)
    exact hij (π.symm.injective hp)
  · have hi0 : partialWeights B T π σ i = 0 := by simp [partialWeights, hT, hi]
    rw [hi0, hjval] at he
    exact (ne_of_gt (pow_pos hB0 _)) he.symm

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.RankAverages -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset

theorem codeAverage_const (n : ℕ) (a : ℝ) : codeAverage n (fun _ => a) = a := by
  have hc : (Fintype.card (RankCode n) : ℝ) ≠ 0 := by
    rw [rankCode_card]
    exact_mod_cast Nat.factorial_ne_zero n
  simp [codeAverage, hc]

theorem codeAverage_mono (n : ℕ) {f g : RankCode n → ℝ} (h : ∀ c, f c ≤ g c) :
    codeAverage n f ≤ codeAverage n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => h c) (by positivity)

theorem codeAverage_add (n : ℕ) (f g : RankCode n → ℝ) :
    codeAverage n (fun c => f c + g c) = codeAverage n f + codeAverage n g := by
  simp [codeAverage, sum_add_distrib, mul_add]

theorem codeAverage_sub (n : ℕ) (f g : RankCode n → ℝ) :
    codeAverage n (fun c => f c - g c) = codeAverage n f - codeAverage n g := by
  simp [codeAverage, sum_sub_distrib, mul_sub]

theorem codeAverage_mul (n : ℕ) (a : ℝ) (f : RankCode n → ℝ) :
    codeAverage n (fun c => a * f c) = a * codeAverage n f := by
  simp only [codeAverage, ← mul_sum]
  ring

/-- The new insertion rank is independent and uniform. -/
theorem codeAverage_succ (n : ℕ) (f : RankCode (n+1) → ℝ) :
    codeAverage (n+1) f = 1 / ((n : ℝ)+1) *
      ∑ r : Fin (n+1), codeAverage n (fun c => f (c,r)) := by
  change RankCode n × Fin (n+1) → ℝ at f
  unfold codeAverage
  change (Fintype.card (RankCode n × Fin (n+1)) : ℝ)⁻¹ * ∑ c : RankCode n × Fin (n+1), f c = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type, sum_comm]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_sum]
  field_simp
  <;> ring

theorem codeAverage_fst (n : ℕ) (f : RankCode n → ℝ) :
    codeAverage (n+1) (fun c => f c.1) = codeAverage n f := by
  rw [codeAverage_succ]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

/-- Expected record-only stopping probability at time n+1 is the probability
on the record branch divided by n+1. -/
theorem codeAverage_record (n : ℕ) (f : RankCode (n+1) → ℝ)
    (hf : ∀ c r, r ≠ Fin.last n → f (c,r) = 0) :
    codeAverage (n+1) f = 1 / ((n : ℝ)+1) *
      codeAverage n (fun c => f (c, Fin.last n)) := by
  rw [codeAverage_succ]
  congr 1
  apply sum_eq_single (Fin.last n)
  · intro r _ hr
    simp_rw [hf _ r hr]
    exact codeAverage_const n 0
  · simp

noncomputable def cumulativeStop (q : (t : ℕ) → RankCode t → ℝ) :
    (t : ℕ) → RankCode t → ℝ
  | 0, _ => 0
  | t+1, c => cumulativeStop q t c.1 + q (t+1) c

theorem cumulativeStop_average (q : (t : ℕ) → RankCode t → ℝ) (n : ℕ) :
    codeAverage n (cumulativeStop q n) = ∑ i ∈ Icc 1 n, codeAverage i (q i) := by
  induction n with
  | zero => simp [cumulativeStop, codeAverage_const]
  | succ n ih =>
    change codeAverage (n+1) (fun c => cumulativeStop q n c.1 + q (n+1) c) = _
    rw [codeAverage_add, codeAverage_fst, ih, sum_Icc_succ_top (by omega)]

/-- Exact LP feasibility from record-only, prefix-dependent stopping masses
whose cumulative sum is at most one on every history. -/
theorem record_process_feasible (n : ℕ) (q : (t : ℕ) → RankCode t → ℝ)
    (hcap : ∀ t, t ≤ n → ∀ c, cumulativeStop q t c ≤ 1)
    (hrecord : ∀ t, t+1 ≤ n → ∀ c r, r ≠ Fin.last t → q (t+1) (c,r) = 0)
    (i : ℕ) (hi : i ∈ Icc 1 n) :
    (i : ℝ) * codeAverage i (q i) +
      (∑ j ∈ Icc 1 n, if j < i then codeAverage j (q j) else 0) ≤ 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by have := (mem_Icc.mp hi).1; omega)
  have htn : t+1 ≤ n := (mem_Icc.mp hi).2
  have hb := codeAverage_mono t (fun c => hcap (t+1) htn (c, Fin.last t))
  change codeAverage t (fun c => cumulativeStop q t c + q (t+1) (c,Fin.last t)) ≤
    codeAverage t (fun _ => 1) at hb
  rw [codeAverage_add, cumulativeStop_average, codeAverage_const] at hb
  have hmean := codeAverage_record t (q (t+1)) (hrecord t htn)
  have hsum : (∑ j ∈ Icc 1 n, if j < t+1 then codeAverage j (q j) else 0) =
      ∑ j ∈ Icc 1 t, codeAverage j (q j) := by
    rw [← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  rw [hsum, hmean]
  simp only [Nat.cast_succ]
  have hne : (t : ℝ)+1 ≠ 0 := by positivity
  field_simp at *
  nlinarith

/-- The last record is the overall maximum. The payoff attached to it is a
stopping mass that can depend on the entire relative-rank prefix. -/
noncomputable def lastRecordPayoff (q : (t : ℕ) → RankCode t → ℝ) :
    (t : ℕ) → RankCode t → ℝ
  | 0, _ => 0
  | t+1, c => if c.2 = Fin.last t then q (t+1) c else lastRecordPayoff q t c.1


theorem codeAverage_single_record (n : ℕ) (f : RankCode n → ℝ) :
    codeAverage (n+1) (fun c => if c.2 = Fin.last n then f c.1 else 0) =
      1 / ((n : ℝ)+1) * codeAverage n f := by
  rw [codeAverage_record n _ (by intro c r hr; simp [hr])]
  simp

theorem lastRecord_average_step (q : (t : ℕ) → RankCode t → ℝ) (n : ℕ)
    (hrecord : ∀ c r, r ≠ Fin.last n → q (n+1) (c,r) = 0) :
    codeAverage (n+1) (lastRecordPayoff q (n+1)) =
      codeAverage (n+1) (q (n+1)) + codeAverage n (lastRecordPayoff q n) -
        1 / ((n : ℝ)+1) * codeAverage n (lastRecordPayoff q n) := by
  have he : lastRecordPayoff q (n+1) = fun c => q (n+1) c + lastRecordPayoff q n c.1 -
      (if c.2 = Fin.last n then lastRecordPayoff q n c.1 else 0) := by
    funext c
    rcases c with ⟨c,r⟩
    by_cases hr : r = Fin.last n
    · simp [lastRecordPayoff, hr]
    · simp [lastRecordPayoff, hr, hrecord c r hr]
  rw [he, codeAverage_sub, codeAverage_add, codeAverage_fst, codeAverage_single_record]

theorem lastRecord_average_identity (q : (t : ℕ) → RankCode t → ℝ) (n : ℕ)
    (hrecord : ∀ t, t+1 ≤ n → ∀ c r, r ≠ Fin.last t → q (t+1) (c,r) = 0) :
    (n : ℝ) * codeAverage n (lastRecordPayoff q n) =
      ∑ i ∈ Icc 1 n, (i : ℝ) * codeAverage i (q i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun t ht => hrecord t (by omega))
    rw [lastRecord_average_step q n (hrecord n le_rfl), sum_Icc_succ_top (by omega), ← ih']
    push_cast
    field_simp
    <;> ring

/-- Every randomized comparison process, represented by its prefix-dependent
record stopping masses and a pathwise cap, is bounded by the classical cutoff
envelope. No assumption of a deterministic threshold rule is used. -/
theorem record_process_bound (n : ℕ) (hn : 1 ≤ n)
    (q : (t : ℕ) → RankCode t → ℝ)
    (hq : ∀ t, t ≤ n → ∀ c, 0 ≤ q t c)
    (hcap : ∀ t, t ≤ n → ∀ c, cumulativeStop q t c ≤ 1)
    (hrecord : ∀ t, t+1 ≤ n → ∀ c r, r ≠ Fin.last t → q (t+1) (c,r) = 0) :
    codeAverage n (lastRecordPayoff q n) ≤ secretaryEnvelope n := by
  have ha (i : ℕ) (hi : i ∈ Icc 1 n) : 0 ≤ codeAverage i (q i) := by
    have := codeAverage_mono i (hq i (mem_Icc.mp hi).2)
    simpa only [codeAverage_const] using this
  have hlp := rank_lp_bound n hn (fun i => codeAverage i (q i)) ha
    (record_process_feasible n q hcap hrecord)
  have he := lastRecord_average_identity q n hrecord
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsum : (∑ i ∈ Icc 1 n, ((i : ℝ)/n) * codeAverage i (q i)) =
      codeAverage n (lastRecordPayoff q n) := by
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    rw [← he]
    field_simp
  rwa [hsum] at hlp

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.HomogeneousProcess -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

noncomputable def prefixLabels {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => (π.symm i).val < t)

@[simp] theorem mem_prefixLabels {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (i : Fin n) :
    i ∈ prefixLabels π t ↔ (π.symm i).val < t := by simp [prefixLabels]

theorem prefixLabels_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t < n) :
    prefixLabels π (t+1) = insert (π ⟨t,ht⟩) (prefixLabels π t) := by
  ext i
  have he : i = π ⟨t,ht⟩ ↔ (π.symm i).val = t := by
    constructor
    · rintro rfl; simp
    · intro h
      exact π.symm.injective (by simp only [Equiv.symm_apply_apply]; exact Fin.ext h)
  simp only [mem_prefixLabels, mem_insert, he]
  omega

/-- Reduce each canonical record acceptance probability by ε and clip at zero.
Ramsey homogeneity then makes this mass no larger than the real policy's mass
on any corresponding numerical prefix in H. -/
noncomputable def homogeneousStop {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (B ε : ℝ) (U : ℕ → Finset ℕ)
    (π : Equiv.Perm (Fin n)) : (t : ℕ) → RankCode t → ℝ
  | 0, _ => 0
  | t+1, c => if c.2 = Fin.last t then
      max (partialStopProbability law P B (U (t+1)) π (codePermutation (t+1) c) - ε) 0 else 0

theorem homogeneousStop_nonneg {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (B ε : ℝ) (U : ℕ → Finset ℕ)
    (π : Equiv.Perm (Fin n)) (t : ℕ) (c : RankCode t) :
    0 ≤ homogeneousStop law P B ε U π t c := by
  cases t with
  | zero => rfl
  | succ t => unfold homogeneousStop; split <;> positivity

/-- Uniformity hypothesis furnished by `policy_prefix_homogenization`, at one
fixed label order. This is an internal interface, not an additional hardness axiom. -/
def PrefixHomogeneous {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (B ε : ℝ) (H : Set ℕ)
    (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ t, t ≤ n → ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → T.card = t →
    ∀ σ : Equiv.Perm (Fin t),
      |partialStopProbability law P B (U t) π σ - partialStopProbability law P B T π σ| < ε

theorem homogeneousStop_le_actual {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : PrefixHomogeneous law P B ε H U π) (t : ℕ) (ht : t+1 ≤ n)
    (T : Finset ℕ) (hTH : (↑T : Set ℕ) ⊆ H) (hT : T.card = t+1) (c : RankCode (t+1)) :
    homogeneousStop law P B ε U π (t+1) c ≤
      stopProbability law P (partialWeights B T π (codePermutation (t+1) c)) (π ⟨t,by omega⟩) π := by
  have h := (abs_lt.mp (hh (t+1) ht T hTH hT (codePermutation (t+1) c))).2
  have he : partialStopProbability law P B T π (codePermutation (t+1) c) =
      stopProbability law P (partialWeights B T π (codePermutation (t+1) c)) (π ⟨t,by omega⟩) π := by
    simp [partialStopProbability, ht]
  rw [he] at h
  have hb := (stopProbability_bounds law P (partialWeights B T π (codePermutation (t+1) c))
    (π ⟨t,by omega⟩) π).1
  change (if c.2 = Fin.last t then max (partialStopProbability law P B (U (t+1)) π
    (codePermutation (t+1) c) - ε) 0 else 0) ≤ _
  split
  · exact max_le (by linarith) hb
  · exact hb

/-- The rank process inherits the actual policy's cap, rather than assuming
LP feasibility or a comparison-only execution model. -/
theorem homogeneous_cumulative_le_actual {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : PrefixHomogeneous law P B ε H U π) :
    ∀ t, t ≤ n → ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → T.card = t → ∀ c : RankCode t,
      cumulativeStop (homogeneousStop law P B ε U π) t c ≤
        ∑ j ∈ prefixLabels π t, stopProbability law P (partialWeights B T π (codePermutation t c)) j π := by
  intro t
  induction t with
  | zero => intro ht T hTH hT c; simp [cumulativeStop, prefixLabels]
  | succ t ih =>
    intro ht T hTH hT c
    rcases c with ⟨c,r⟩
    let T' := T.erase (T.orderEmbOfFin hT r)
    have hT' : T'.card = t := erase_orderEmb_card T hT r
    have hT'H : (↑T' : Set ℕ) ⊆ H := fun i hi => hTH (mem_erase.mp hi).2
    have hprev := ih (by omega) T' hT'H hT' c
    have he : (∑ j ∈ prefixLabels π t, stopProbability law P (partialWeights B T' π (codePermutation t c)) j π) =
        ∑ j ∈ prefixLabels π t, stopProbability law P (partialWeights B T π (codePermutation (t+1) (c,r))) j π := by
      apply sum_congr rfl
      intro j hj
      apply stopProbability_prefix_congr
      intro i hi
      exact (partialWeights_delete B T hT π (codePermutation t c) r i
        (by have := (mem_prefixLabels π t j).mp hj; omega)).symm
    rw [he] at hprev
    have hnew := homogeneousStop_le_actual law P B ε H U π hh t ht T hTH hT (c,r)
    rw [prefixLabels_succ π t (by omega), sum_insert (by simp)]
    change cumulativeStop (homogeneousStop law P B ε U π) t c +
      homogeneousStop law P B ε U π (t+1) (c,r) ≤ _
    linarith

theorem homogeneous_cumulative_cap {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (hP : Admissible law P 1)
    (B ε : ℝ) (hB : 1 < B) (H : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ t, (↑(U t) : Set ℕ) ⊆ H ∧ (U t).card = t) (π : Equiv.Perm (Fin n))
    (hh : PrefixHomogeneous law P B ε H U π) (t : ℕ) (ht : t ≤ n) (c : RankCode t) :
    cumulativeStop (homogeneousStop law P B ε U π) t c ≤ 1 := by
  apply (homogeneous_cumulative_le_actual law P B ε H U π hh t ht (U t) (hU t).1 (hU t).2 c).trans
  apply stopProbability_sum_le_one law P hP
  intro j hj
  exact partialWeights_unique B hB (U t) (hU t).2 π (codePermutation t c) j ((mem_prefixLabels π t j).mp hj)

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.HomogeneousMaximum -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

/-- A numerical policy's probability of selecting the maximum differs by at
most 2ε from the payoff of the capped rank process. The proof deletes the last
arrival, using exact execution locality whenever it is not a new record. -/
theorem homogeneous_maximum_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (B ε : ℝ)
    (H : Set ℕ) (U : ℕ → Finset ℕ) (π : Equiv.Perm (Fin n))
    (hh : PrefixHomogeneous law P B ε H U π) :
    ∀ t, ∀ ht : t ≤ n, ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ H → ∀ hT : T.card = t,
      ∀ c : RankCode t, ∀ j : Fin t, (∀ i, codePermutation t c i ≤ codePermutation t c j) →
        stopProbability law P (partialWeights B T π (codePermutation t c))
          (π ⟨j.val,j.isLt.trans_le ht⟩) π ≤
            lastRecordPayoff (homogeneousStop law P B ε U π) t c + 2*ε := by
  intro t
  induction t with
  | zero => intro ht T hTH hT c j; exact Fin.elim0 j
  | succ t ih =>
    intro ht T hTH hT c j hmax
    rcases c with ⟨c,r⟩
    cases j using Fin.lastCases with
    | last =>
      have hr : r = Fin.last t := by
        apply le_antisymm (Fin.le_last r)
        have h := hmax ((insertLastRank (codePermutation t c) r).symm (Fin.last t))
        simpa only [codePermutation, Equiv.apply_symm_apply, insertLastRank_last] using h
      have habs := (abs_lt.mp (hh (t+1) ht T hTH hT (codePermutation (t+1) (c,r)))).1
      have hp : partialStopProbability law P B T π (codePermutation (t+1) (c,r)) =
          stopProbability law P (partialWeights B T π (codePermutation (t+1) (c,r)))
            (π ⟨t,by omega⟩) π := by simp [partialStopProbability, ht]
      rw [hp] at habs
      change _ ≤ (if r = Fin.last t then homogeneousStop law P B ε U π (t+1) (c,r)
        else lastRecordPayoff (homogeneousStop law P B ε U π) t c) + 2*ε
      rw [ite_eq_left hr]
      simp only [homogeneousStop, hr, ↓reduceIte]
      have hm := le_max_left (partialStopProbability law P B (U (t+1)) π
        (codePermutation (t+1) (c,r)) - ε) 0
      simp only [hr] at habs hm
      simp only [Fin.val_last]
      linarith
    | cast j =>
      have hr : r ≠ Fin.last t := by
        intro he
        have h := hmax (Fin.last t)
        simp only [codePermutation, insertLastRank_last, insertLastRank_castSucc, he,
          Fin.succAbove_last_apply] at h
        have hj := (codePermutation t c j).isLt
        change t ≤ (codePermutation t c j).val at h
        omega
      have hmax' : ∀ i, codePermutation t c i ≤ codePermutation t c j := by
        intro i
        have h := hmax i.castSucc
        simp only [codePermutation, insertLastRank_castSucc] at h
        exact (Fin.succAboveOrderEmb r).le_iff_le.mp h
      let T' := T.erase (T.orderEmbOfFin hT r)
      have hT' : T'.card = t := erase_orderEmb_card T hT r
      have hT'H : (↑T' : Set ℕ) ⊆ H := fun i hi => hTH (mem_erase.mp hi).2
      have hprev := ih (by omega) T' hT'H hT' c j hmax'
      have he : stopProbability law P (partialWeights B T π (codePermutation (t+1) (c,r)))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π =
          stopProbability law P (partialWeights B T' π (codePermutation t c))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π := by
        apply stopProbability_prefix_congr
        intro i hi
        simp only [Equiv.symm_apply_apply] at hi
        exact partialWeights_delete B T hT π (codePermutation t c) r i (by omega)
      change stopProbability law P (partialWeights B T π (codePermutation (t+1) (c,r)))
          (π ⟨j.val, j.isLt.trans_le (by omega : t ≤ n)⟩) π ≤ _
      rw [he]
      simpa only [lastRecordPayoff, hr, ↓reduceIte] using hprev

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.MultiscaleValue -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

theorem fullWeights_apply {n : ℕ} (B : ℝ) (T : Finset ℕ) (hT : T.card = n)
    (π σ : Equiv.Perm (Fin n)) (i : Fin n) :
    partialWeights B T π σ i = B ^ (T.orderEmbOfFin hT (σ (π.symm i))) := by
  simp [partialWeights, hT]

theorem multiscale_maximum (n : ℕ) (B : ℝ) (hB : 1 < B)
    (T : Finset ℕ) (hT : T.card = n+1) (π σ : Equiv.Perm (Fin (n+1))) :
    let w := partialWeights B T π σ
    let j := π (σ.symm (Fin.last n))
    let W := B ^ (T.orderEmbOfFin hT (Fin.last n))
    (∀ i, 0 ≤ w i) ∧ 0 < W ∧ w j = W ∧
      (∀ i, i ≠ j → w i ≤ (1/B)*W) ∧ optimum 1 (additiveObjective w) = W := by
  classical
  dsimp only
  have hB0 : 0 < B := by linarith
  have hnonneg (i : Fin (n+1)) : 0 ≤ partialWeights B T π σ i := by
    rw [fullWeights_apply B T hT]
    positivity
  have hW : 0 < B ^ (T.orderEmbOfFin hT (Fin.last n)) := pow_pos hB0 _
  have hj : partialWeights B T π σ (π (σ.symm (Fin.last n))) =
      B ^ (T.orderEmbOfFin hT (Fin.last n)) := by rw [fullWeights_apply B T hT]; simp
  have hsep (i : Fin (n+1)) (hi : i ≠ π (σ.symm (Fin.last n))) :
      partialWeights B T π σ i ≤ (1/B)*B ^ (T.orderEmbOfFin hT (Fin.last n)) := by
    have hr : σ (π.symm i) ≠ Fin.last n := by
      intro he
      have he' := congrArg (fun r => π (σ.symm r)) he
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at he'
      exact hi he'
    have hrlt : σ (π.symm i) < Fin.last n := lt_of_le_of_ne (Fin.le_last _) hr
    have hexp := (T.orderEmbOfFin hT).strictMono hrlt
    have hp := (pow_right_strictMono₀ hB).monotone (by omega :
      T.orderEmbOfFin hT (σ (π.symm i)) + 1 ≤ T.orderEmbOfFin hT (Fin.last n))
    rw [pow_succ] at hp
    rw [fullWeights_apply B T hT]
    apply (le_div_iff₀ hB0).mpr at hp
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hp
  refine ⟨hnonneg, hW, hj, hsep, ?_⟩
  rw [← hj]
  apply additive_optimum_one _ _ (by rw [hj]; exact hW.le)
  intro i
  rw [fullWeights_apply B T hT, hj]
  exact (pow_right_strictMono₀ hB).monotone ((T.orderEmbOfFin hT).monotone (Fin.le_last _))

/-- One fixed arrival permutation, before averaging over assignments. -/
theorem separated_integral_bound {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n)
    (hP : Admissible law P 1) (w : Fin n → ℝ) (j : Fin n)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hwj : 0 < w j)
    (hsep : ∀ i, i ≠ j → w i ≤ δ * w j) (π : Equiv.Perm (Fin n)) :
    (∫ seed, additiveObjective w (output P 1 (additiveObjective w) seed π) ∂law) ≤
      (stopProbability law P w j π + δ) * w j := by
  have hmax (i : Fin n) (hi : i ≠ j) : w i < w j := by have := hsep i hi; nlinarith
  have hi := maximum_indicator_integrable law P hP w j hwj hmax π
  calc
    _ ≤ ∫ seed, w j * ((if j ∈ output P 1 (additiveObjective w) seed π
        then (1 : ℝ) else 0) + δ) ∂law :=
      integral_mono (hP _ π) ((hi.add (integrable_const δ)).const_mul (w j))
        (separated_payoff_bound P w j δ hδ hwj.le hsep · π)
    _ = _ := by
      rw [integral_const_mul, integral_add hi (integrable_const δ)]
      simp [stopProbability, mul_comm]

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.FiniteAverages -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset

noncomputable def finiteAverage {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ a, f a

theorem finiteAverage_const {α : Type} [Fintype α] [Nonempty α] (r : ℝ) :
    finiteAverage (fun _ : α => r) = r := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [finiteAverage, hc]

theorem finiteAverage_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    finiteAverage f ≤ finiteAverage g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h a) (by positivity)

theorem finiteAverage_comm {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    finiteAverage (fun a => finiteAverage (f a)) =
      finiteAverage (fun b => finiteAverage (fun a => f a b)) := by
  simp only [finiteAverage, ← mul_sum]
  rw [sum_comm]
  ring

theorem exists_le_of_finiteAverage_le {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℝ) (b : ℝ) (h : finiteAverage f ≤ b) : ∃ a, f a ≤ b := by
  by_contra hnot
  push_neg at hnot
  have hs := sum_lt_sum_of_nonempty (s := (univ : Finset α)) univ_nonempty (fun a _ => hnot a)
  have hc : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := by
    have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  have hm := mul_lt_mul_of_pos_left hs hc
  change finiteAverage (fun _ : α => b) < finiteAverage f at hm
  rw [finiteAverage_const] at hm
  linarith

/-- For each fixed label order, a uniform insertion-rank history induces a
uniform numerical assignment to labels. -/
theorem codeAverage_assignment {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n) → ℝ) :
    codeAverage n (fun c => f (codePermutation n c * π.symm)) = finiteAverage f := by
  rw [codeAverage_eq_permutationAverage n (fun σ => f (σ * π.symm))]
  have he := Equiv.sum_comp (Equiv.mulRight π.symm) f
  unfold finiteAverage
  congr 1

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.NumericalFamily -/
section
namespace SubmodularSecretary.MonotoneSettled
open Finset MeasureTheory

theorem fullWeights_reindex {n : ℕ} (B : ℝ) (T : Finset ℕ) (hT : T.card = n)
    (π σ : Equiv.Perm (Fin n)) :
    partialWeights B T π σ = partialWeights B T (Equiv.refl _) (σ * π.symm) := by
  funext i
  simp only [fullWeights_apply B T hT, Equiv.Perm.mul_apply, Equiv.refl_symm, Equiv.refl_apply]

/-- At each fixed label order, average over every numerical assignment. -/
theorem numerical_order_bound {Ω : Type} [MeasurableSpace Ω] (n : ℕ)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω (n+1)) (hP : Admissible law P 1)
    (B ε : ℝ) (hB : 1 < B) (H : Set ℕ) (U : ℕ → Finset ℕ)
    (hU : ∀ t, (↑(U t) : Set ℕ) ⊆ H ∧ (U t).card = t)
    (π : Equiv.Perm (Fin (n+1))) (hh : PrefixHomogeneous law P B ε H U π)
    (T : Finset ℕ) (hTH : (↑T : Set ℕ) ⊆ H) (hT : T.card = n+1) :
    codeAverage (n+1) (fun c => ∫ seed,
      additiveObjective (partialWeights B T π (codePermutation (n+1) c))
        (output P 1 (additiveObjective (partialWeights B T π (codePermutation (n+1) c))) seed π) ∂law) ≤
      (secretaryEnvelope (n+1) + 2*ε + 1/B) * B ^ (T.orderEmbOfFin hT (Fin.last n)) := by
  let q := homogeneousStop law P B ε U π
  let W := B ^ (T.orderEmbOfFin hT (Fin.last n))
  have hB0 : 0 < B := by linarith
  have hW : 0 < W := pow_pos hB0 _
  have hrecord : ∀ t, t+1 ≤ n+1 → ∀ c r, r ≠ Fin.last t → q (t+1) (c,r) = 0 := by
    intro t ht c r hr
    simp [q, homogeneousStop, hr]
  have hrank := record_process_bound (n+1) (by omega) q
    (fun t _ c => homogeneousStop_nonneg law P B ε U π t c)
    (fun t ht c => homogeneous_cumulative_cap law P hP B ε hB H U hU π hh t ht c) hrecord
  have hpoint (c : RankCode (n+1)) :
      (∫ seed, additiveObjective (partialWeights B T π (codePermutation (n+1) c))
        (output P 1 (additiveObjective (partialWeights B T π (codePermutation (n+1) c))) seed π) ∂law) ≤
          (lastRecordPayoff q (n+1) c + 2*ε + 1/B) * W := by
    let σ := codePermutation (n+1) c
    let w := partialWeights B T π σ
    let j := π (σ.symm (Fin.last n))
    obtain ⟨hw, hwpos, hj, hsep, hopt⟩ := multiscale_maximum n B hB T hT π σ
    change w j = W at hj
    change (∀ i, i ≠ j → w i ≤ (1/B)*W) at hsep
    have hp := homogeneous_maximum_bound law P B ε H U π hh (n+1) le_rfl T hTH hT c
      (σ.symm (Fin.last n)) (by intro i; simpa [σ] using Fin.le_last (σ i))
    have hp' : stopProbability law P w j π ≤ lastRecordPayoff q (n+1) c + 2*ε := hp
    have hi := separated_integral_bound law P hP w j (1/B) (by positivity)
      ((div_lt_one hB0).mpr hB) (by rw [hj]; exact hwpos)
      (fun i hi => by simpa only [hj] using hsep i hi) π
    change _ ≤ (stopProbability law P w j π + 1/B) * _ at hi
    rw [hj] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) hW.le)
  calc
    _ ≤ codeAverage (n+1) (fun c => (lastRecordPayoff q (n+1) c + 2*ε + 1/B) * W) :=
      codeAverage_mono _ hpoint
    _ = (codeAverage (n+1) (lastRecordPayoff q (n+1)) + 2*ε + 1/B) * W := by
      have he : (fun c => (lastRecordPayoff q (n+1) c + 2*ε + 1/B) * W) =
          (fun c => W * ((lastRecordPayoff q (n+1) c + 2*ε) + 1/B)) := by funext c; ring
      rw [he, codeAverage_mul, codeAverage_add, codeAverage_add, codeAverage_const, codeAverage_const]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hW.le

/-- One fixed additive hard instance is extracted after averaging both label
orders and rank assignments. The numerical assignment is never disclosed. -/
theorem numerical_hard_instance {Ω : Type} [MeasurableSpace Ω] (n : ℕ)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω (n+1)) (hP : Admissible law P 1)
    (B ε : ℝ) (hB : 1 < B) (H : Set ℕ) (hH : H.Infinite) (U : ℕ → Finset ℕ)
    (hU : ∀ t, (↑(U t) : Set ℕ) ⊆ H ∧ (U t).card = t)
    (hh : ∀ π, PrefixHomogeneous law P B ε H U π) :
    ∃ f : Objective (n+1), Normalized f ∧ Nonnegative f ∧ Submodular f ∧ MonotoneObjective f ∧
      0 < optimum 1 f ∧ expectedValue law P 1 f ≤
        (secretaryEnvelope (n+1) + 2*ε + 1/B) * optimum 1 f := by
  classical
  obtain ⟨T, hTH, hT⟩ := hH.exists_subset_card_eq (n+1)
  let W := B ^ (T.orderEmbOfFin hT (Fin.last n))
  let F := fun (ρ π : Equiv.Perm (Fin (n+1))) => ∫ seed,
    additiveObjective (partialWeights B T (Equiv.refl _) ρ)
      (output P 1 (additiveObjective (partialWeights B T (Equiv.refl _) ρ)) seed π) ∂law
  have hπ (π : Equiv.Perm (Fin (n+1))) :
      finiteAverage (fun ρ => F ρ π) ≤ (secretaryEnvelope (n+1) + 2*ε + 1/B) * W := by
    have h := numerical_order_bound n law P hP B ε hB H U hU π (hh π) T hTH hT
    have he : (fun c : RankCode (n+1) => ∫ seed,
        additiveObjective (partialWeights B T π (codePermutation (n+1) c))
          (output P 1 (additiveObjective (partialWeights B T π (codePermutation (n+1) c))) seed π) ∂law) =
        (fun c => F (codePermutation (n+1) c * π.symm) π) := by
      funext c
      rw [fullWeights_reindex B T hT]
    rw [he, codeAverage_assignment π (fun ρ => F ρ π)] at h
    exact h
  have havg := finiteAverage_mono hπ
  rw [finiteAverage_const, ← finiteAverage_comm] at havg
  obtain ⟨ρ, hρ⟩ := exists_le_of_finiteAverage_le _ _ havg
  let w : Fin (n+1) → ℝ := partialWeights B T (Equiv.refl _) ρ
  obtain ⟨hw, hW, hj, hsep, hopt⟩ := multiscale_maximum n B hB T hT (Equiv.refl _) ρ
  have hprops := additive_properties w hw
  refine ⟨additiveObjective w, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_, ?_⟩
  · rw [hopt]
    exact hW
  · rw [hopt]
    exact hρ

end SubmodularSecretary.MonotoneSettled
end

/-! ## MonotoneSettled.SecretaryUpper -/
section
namespace SubmodularSecretary.MonotoneSettled
open MeasureTheory

/-- The complete revealed-value-to-rank reduction. Numerical magnitudes and
labels remain visible to the policy. Ramsey homogenization, exact prefix
locality, the actual cap, and uniform assignment extraction are all proved. -/
theorem rankEnvelopeReduction : RankEnvelopeReduction := by
  intro δ hδ N A
  let alg := A (N+1)
  letI : MeasurableSpace alg.Seed := alg.measurableSpace
  letI : IsProbabilityMeasure alg.law := alg.probability
  let B : ℝ := 2 + 2/δ
  have hdiv : 0 < (2 : ℝ)/δ := div_pos (by norm_num) hδ
  have hB : 1 < B := by dsimp [B]; linarith
  have hB0 : 0 < B := by linarith
  have hsmall : 1/B < δ/2 := by
    apply (div_lt_iff₀ hB0).mpr
    have hcancel : δ * (2/δ) = 2 := by field_simp
    dsimp [B]
    nlinarith
  obtain ⟨H, _, hH, hhom⟩ := policy_prefix_homogenization alg.law alg.policy B (δ/4)
    (by linarith) Set.univ Set.infinite_univ
  choose U hUH hUcard using (fun t : ℕ => hH.exists_subset_card_eq t)
  have hU (t : ℕ) : (↑(U t) : Set ℕ) ⊆ H ∧ (U t).card = t := ⟨hUH t, hUcard t⟩
  have hh (π : Equiv.Perm (Fin (N+1))) : PrefixHomogeneous alg.law alg.policy B (δ/4) H U π := by
    intro t ht T hTH hT σ
    exact hhom t ht (U t) T (hUH t) hTH (hUcard t) hT π σ
  obtain ⟨f, hnorm, hnonneg, hsub, hmono, hopt, hvalue⟩ := numerical_hard_instance N
    alg.law alg.policy alg.admissible B (δ/4) hB H hH U hU hh
  refine ⟨N+1, f, by omega, by omega, hnorm, hnonneg, hsub, hmono, hopt, ?_⟩
  change expectedValue alg.law alg.policy 1 f ≤ _
  exact hvalue.trans (mul_le_mul_of_nonneg_right (by linarith) hopt.le)

/-- Target 1, the classical 1/e upper bound in the audited Policy model, with
arbitrary private randomness, computation, and queries on revealed subsets.
The hard instance is normalized, nonnegative, monotone and submodular; the
construction in `numerical_hard_instance` is additive. No comparison-only
restriction or knowledge of the weight list is imposed on the algorithm. -/
theorem classicalSecretaryUpper : ClassicalSecretaryUpper :=
  classicalSecretaryUpper_of_rankEnvelope rankEnvelopeReduction

end SubmodularSecretary.MonotoneSettled
end

/-! ## ExactPrefix.Canonical -/
section
/-! The history-independent optimizer of `mon:sec:prefix`. The last tie-break
is a fixed enumeration of finite sets, independent of the objective and arrivals. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def setCode {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  (Fintype.equivFin (Finset (Fin n)) S).val

 theorem setCode_injective (n : ℕ) : Function.Injective (@setCode n) := by
  intro S T h
  exact (Fintype.equivFin _).injective (Fin.ext h)

noncomputable def key {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    ℝ ×ₗ (ℕ ×ₗ ℕ) := toLex (f S, toLex (S.card, setCode S))

 theorem key_injective {n : ℕ} (f : Objective n) : Function.Injective (key f) := by
  intro S T h
  apply setCode_injective n
  exact congrArg (fun x : ℝ ×ₗ (ℕ ×ₗ ℕ) => (ofLex (ofLex x).2).2) h

 def feasible {n : ℕ} (k : ℕ) (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  S.powerset.filter (fun T => T.card ≤ k)

@[simp] theorem mem_feasible {n : ℕ} (k : ℕ) (S T : Finset (Fin n)) :
    T ∈ feasible k S ↔ T ⊆ S ∧ T.card ≤ k := by simp [feasible]

 theorem feasible_nonempty {n : ℕ} (k : ℕ) (S : Finset (Fin n)) :
    (feasible k S).Nonempty := ⟨∅, by simp⟩

/-- Maximize value, then cardinality, then the fixed set code. -/
noncomputable def optimizer {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Classical.choose ((feasible k S).exists_max_image (key f) (feasible_nonempty k S))

 theorem optimizer_spec {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) :
    optimizer k f S ∈ feasible k S ∧
      ∀ T ∈ feasible k S, key f T ≤ key f (optimizer k f S) :=
  Classical.choose_spec ((feasible k S).exists_max_image (key f) (feasible_nonempty k S))

 theorem optimizer_subset {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) :
    optimizer k f S ⊆ S := (mem_feasible _ _ _).mp (optimizer_spec k f S).1 |>.1

 theorem optimizer_card_le {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) :
    (optimizer k f S).card ≤ k := (mem_feasible _ _ _).mp (optimizer_spec k f S).1 |>.2

 theorem le_optimizer_value {n : ℕ} (k : ℕ) (f : Objective n)
    (S T : Finset (Fin n)) (hTS : T ⊆ S) (hTk : T.card ≤ k) :
    f T ≤ f (optimizer k f S) :=
  Prod.Lex.monotone_fst _ _ ((optimizer_spec k f S).2 T (by simp [hTS, hTk]))

/-- The optimizer cannot change on an intermediate set retaining its winner. -/
 theorem optimizer_restrict {n : ℕ} (k : ℕ) (f : Objective n)
    (S T : Finset (Fin n)) (hTS : T ⊆ S) (hHT : optimizer k f S ⊆ T) :
    optimizer k f T = optimizer k f S := by
  apply key_injective f
  apply le_antisymm
  · exact (optimizer_spec k f S).2 _ (by
      simp only [mem_feasible]
      exact ⟨(optimizer_subset k f T).trans hTS, optimizer_card_le k f T⟩)
  · exact (optimizer_spec k f T).2 _ (by simp [hHT, optimizer_card_le])

/-- The outcast property in `mon:sec:prefix`, without any monotonicity premise. -/
 theorem optimizer_outcast {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) (he : e ∉ optimizer k f S) :
    optimizer k f (S.erase e) = optimizer k f S :=
  optimizer_restrict k f S (S.erase e) (erase_subset _ _)
    (subset_erase.mpr ⟨optimizer_subset k f S, he⟩)

 theorem optimizer_congr {n : ℕ} (k : ℕ) (f g : Objective n)
    (S : Finset (Fin n)) (hfg : ∀ T, T ⊆ S → f T = g T) :
    optimizer k f S = optimizer k g S := by
  have he (T : Finset (Fin n)) (hT : T ⊆ S) : key f T = key g T := by
    simp [key, hfg T hT]
  apply key_injective f
  apply le_antisymm
  · rw [he _ (optimizer_subset k f S), he _ (optimizer_subset k g S)]
    exact (optimizer_spec k g S).2 _ (optimizer_spec k f S).1
  · exact (optimizer_spec k f S).2 _ (optimizer_spec k g S).1

/-- The cardinality tie rule saturates the available budget for monotone f. -/
 theorem optimizer_card {n : ℕ} (k : ℕ) (f : Objective n) (hm : MonotoneObjective f)
    (S : Finset (Fin n)) : (optimizer k f S).card = min k S.card := by
  have hle : (optimizer k f S).card ≤ min k S.card :=
    le_min (optimizer_card_le k f S) (card_le_card (optimizer_subset k f S))
  obtain ⟨T, hHT, hTS, hcard⟩ := exists_subsuperset_card_eq
    (optimizer_subset k f S) hle (min_le_right k S.card)
  have hkey := (optimizer_spec k f S).2 T (by simp [hTS, hcard, min_le_left])
  have hv := hm _ _ hHT
  have hc : T.card ≤ (optimizer k f S).card := by
    rcases Prod.Lex.toLex_le_toLex.mp hkey with h | ⟨h, h'⟩
    · exact False.elim (not_lt_of_ge hv h)
    · exact Prod.Lex.monotone_fst _ _ h'
  omega

noncomputable def prefixValue {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) : ℝ :=
  f (optimizer k f S)

 theorem prefixValue_mono {n : ℕ} (k : ℕ) (f : Objective n)
    {S T : Finset (Fin n)} (hST : S ⊆ T) : prefixValue k f S ≤ prefixValue k f T :=
  le_optimizer_value k f T _ ((optimizer_subset k f S).trans hST) (optimizer_card_le k f S)

 theorem prefixValue_univ {n : ℕ} (k : ℕ) (f : Objective n) :
    prefixValue k f univ = optimum k f := by
  apply le_antisymm
  · exact le_optimum k f _ (optimizer_card_le k f univ)
  · unfold optimum
    apply Finset.sup'_le
    intro T hT
    exact le_optimizer_value k f univ T (subset_univ _) (by simpa using hT)

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Algorithm -/
section
/-! `ExactPrefix(k,p)` as a policy in the audited round-1 model. The private
seed is the sample size X ~ Bin(n,p); only observed-subset queries are available. -/
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

/-- Reject the first X arrivals, then accept prefix-optimizer candidates.
The round-1 runner enforces the hard cap k. The seed X never depends on f. -/
noncomputable def policy (n k : ℕ) : Policy ℕ n where
  State := ℕ
  initial X _ := X
  step X o := (X, decide (X < o.seen.card ∧
    o.current ∈ optimizer k o.value o.seen))

noncomputable def law (n : ℕ) (p : Set.Icc (0 : ℝ) 1) : Measure ℕ :=
  ProbabilityTheory.binomial n p

instance law_probability (n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (law n p) := by unfold law; infer_instance

 theorem admissible (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Admissible (law n p) (policy n k) k := by
  intro f π
  exact ProbabilityTheory.integrable_binomial _

 theorem feasible_output (n k : ℕ) (f : Objective n) (X : ℕ)
    (π : Equiv.Perm (Fin n)) : (output (policy n k) k f X π).card ≤ k :=
  output_cap _ _ _ _ _

/-- All optimizer queries are to the revealed prefix; clipping the oracle
therefore gives exactly the full-objective optimizer on that prefix. -/
 theorem observed_optimizer {n : ℕ} (k : ℕ) (f : Objective n)
    (S A : Finset (Fin n)) (e : Fin n) :
    optimizer k (Observation.value ⟨S, A, e, fun T => f T.val⟩) S =
      optimizer k f S := by
  apply optimizer_congr
  intro T hT
  simp [Observation.value, inter_eq_left.mpr hT]

 theorem advance_accepted {n : ℕ} (k : ℕ) (f : Objective n)
    (s : ExecutionState (policy n k)) (e : Fin n) :
    (advance (policy n k) k f s e).accepted =
      if (show ℕ from s.memory) < (insert e s.seen).card ∧ e ∈ optimizer k f (insert e s.seen) ∧
        s.accepted.card < k then insert e s.accepted else s.accepted := by
  simp only [advance, policy, observed_optimizer, decide_eq_true_eq]
  congr 1
  exact propext (and_assoc)

 theorem run_memory {n : ℕ} (k : ℕ) (f : Objective n) (X : ℕ) (l : List (Fin n)) :
    (runList (policy n k) k f X l).memory = X := by
  have h : ∀ (l : List (Fin n)) (s : ExecutionState (policy n k)),
      (l.foldl (advance (policy n k) k f) s).memory = s.memory := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons e l ih => intro s; exact ih _
  exact h l _

/-- The finite binomial formula for the actual round-1 expectation. -/
 theorem expectedValue_eq (n k : ℕ) (p : Set.Icc (0 : ℝ) 1) (f : Objective n) :
    expectedValue (law n p) (policy n k) k f =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), ∑ X ∈ Finset.Iic n,
          ((n.choose X : ℝ) * (p : ℝ)^X * (1-(p : ℝ))^(n-X)) *
            f (output (policy n k) k f X π) := by
  unfold expectedValue law
  simp only [ProbabilityTheory.integral_binomial, smul_eq_mul]

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Candidates -/
section
/-! The deterministic first-candidate characterization used by `mon:lem:master`. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def candidates {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | e :: l => if e ∈ optimizer k f (insert e S) then
      e :: candidates k f (insert e S) l else candidates k f (insert e S) l

 theorem candidates_sublist {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) : (candidates k f S l).Sublist l := by
  induction l generalizing S with
  | nil => exact List.Sublist.refl _
  | cons e l ih =>
    simp only [candidates]
    split_ifs
    · exact (ih (insert e S)).cons_cons e
    · exact (ih (insert e S)).cons e

 theorem candidates_nodup {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) :
    (candidates k f S l).Nodup := hl.sublist (candidates_sublist k f S l)

 theorem candidates_empty_optimizer {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) (h : candidates k f S l = []) :
    optimizer k f (S ∪ l.toFinset) = optimizer k f S := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih =>
    simp only [candidates] at h
    by_cases he : e ∈ optimizer k f (insert e S)
    · simp [he] at h
    · simp only [ite_eq_right he] at h
      have hstep : optimizer k f (insert e S) = optimizer k f S := by
        by_cases heS : e ∈ S
        · rw [insert_eq_of_mem heS]
        · have ho := optimizer_outcast k f (insert e S) e he
          rw [erase_insert heS] at ho
          exact ho.symm
      have ht := ih (insert e S) h
      simpa only [List.toFinset_cons, union_insert, insert_union, hstep] using ht

/-- If the final optimizer was already in the sample, every later arrival
is an outcast. This is the forward implication of the first-candidate event. -/
 theorem candidates_empty_of_optimizer_subset {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup)
    (hd : Disjoint S l.toFinset) (hH : optimizer k f (S ∪ l.toFinset) ⊆ S) :
    candidates k f S l = [] := by
  induction l generalizing S with
  | nil => rfl
  | cons e l ih =>
    have heS : e ∉ S := by
      intro he
      exact disjoint_left.mp hd he (by simp)
    have hel : e ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have hdt : Disjoint (insert e S) l.toFinset := by
      apply disjoint_left.mpr
      intro x hx hxl
      rcases mem_insert.mp hx with rfl | hx
      · exact hel hxl
      · exact disjoint_left.mp hd hx (by simp [hxl])
    have hunion : S ∪ (e::l).toFinset = insert e S ∪ l.toFinset := by simp
    have hsub : insert e S ⊆ S ∪ (e::l).toFinset := by
      simp only [hunion]
      exact subset_union_left
    have hopt := optimizer_restrict k f (S ∪ (e::l).toFinset) (insert e S)
      hsub (hH.trans (subset_insert _ _))
    have heH : e ∉ optimizer k f (insert e S) := by
      rw [hopt]
      intro he
      exact heS (hH he)
    rw [candidates, if_neg heH]
    apply ih (insert e S) (List.nodup_cons.mp hl).2 hdt
    rw [← hunion]
    exact hH.trans (subset_insert _ _)

/-- The exact no-candidate characterization in the first-candidate proof of
`mon:lem:master`; it holds for every distinct arrival list, without probability. -/
 theorem no_candidates_iff {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) (hl : l.Nodup) (hd : Disjoint S l.toFinset) :
    candidates k f S l = [] ↔ optimizer k f (S ∪ l.toFinset) ⊆ S := by
  constructor
  · intro h
    rw [candidates_empty_optimizer k f S l h]
    exact optimizer_subset k f S
  · exact candidates_empty_of_optimizer_subset k f S l hl hd

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Definitions -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

noncomputable def deletionLoss {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) : ℝ :=
  prefixValue k f S - prefixValue k f (S.erase e)

noncomputable def deletionMarginal {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) : ℝ :=
  f (insert e (optimizer k f (S.erase e))) - prefixValue k f (S.erase e)

noncomputable def totalLoss {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) : ℝ := ∑ e ∈ optimizer k f S, deletionLoss k f S e

noncomputable def totalMarginal {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) : ℝ := ∑ e ∈ optimizer k f S, deletionMarginal k f S e

/-- Expectation over an independent Bernoulli(t) subset of S. -/
noncomputable def bernoulliAverage {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ R ∈ S.powerset, t^R.card * (1-t)^(S.card-R.card) * ψ R

noncomputable def G {n : ℕ} (k : ℕ) (f : Objective n) (t : ℝ) : ℝ :=
  bernoulliAverage t univ (prefixValue k f)

noncomputable def D {n : ℕ} (k : ℕ) (f : Objective n) (t : ℝ) : ℝ :=
  bernoulliAverage t univ (totalMarginal k f)

/-- Uniform j-subset of O, independent of the Bernoulli outside set. -/
noncomputable def profileAverage {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ψ : Finset (Fin n) → ℝ) : ℝ :=
  ((O.powersetCard j).card : ℝ)⁻¹ * ∑ I ∈ O.powersetCard j,
    bernoulliAverage t (univ \ O) (fun R => ψ (R ∪ I))

noncomputable def gProfile {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (j : ℕ) (t : ℝ) : ℝ :=
  profileAverage O j t (prefixValue k f)

noncomputable def dProfile {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (j : ℕ) (t : ℝ) : ℝ :=
  profileAverage O j t (totalMarginal k f)

noncomputable def kernelPolynomial (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range k, (((k : ℝ)-1)*u)^j / (j.factorial : ℝ)

noncomputable def kernelG (k : ℕ) (p t : ℝ) : ℝ :=
  p^k / t^(k+1) * kernelPolynomial k (Real.log (t/p))

noncomputable def kernelD (k : ℕ) (p t : ℝ) : ℝ :=
  p^k / t^(k+1) * (kernelPolynomial k (Real.log (t/p))-1) / ((k : ℝ)-1)

noncomputable def beta (k j : ℕ) (t : ℝ) : ℝ :=
  (k.choose j : ℝ) * t^j * (1-t)^(k-j)

noncomputable def parameter (k : ℕ) : ℝ :=
  if k = 1 then Real.exp (-1) else if k ≤ 3 then 19/50 else if k ≤ 5 then 2/5 else 21/50

noncomputable def tableValue (k : ℕ) : ℝ :=
  match k with
  | 1 => Real.exp (-1)
  | 2 => 4264/10000 | 3 => 4001/10000 | 4 => 3874/10000 | 5 => 3816/10000
  | 6 => 3782/10000 | 7 => 3764/10000 | 8 => 3750/10000 | 9 => 3741/10000
  | 10 => 3734/10000 | 11 => 3728/10000 | 12 => 3723/10000 | 13 => 3719/10000
  | 14 => 3716/10000 | 15 => 3712/10000 | 16 => 3709/10000 | 17 => 3706/10000
  | 18 => 3703/10000 | 19 => 3701/10000 | 20 => 3698/10000 | 21 => 3696/10000
  | _ => 0

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Deletion -/
section
/-! Deterministic deletion estimates supporting `mon:lem:master` and
`mon:lem:profiles`. All objectives in the bounds are normalized as in the appendix. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

/-- Terminal marginals of a removed subset charge at most its total deletion loss. -/
 theorem sum_terminal_le {n : ℕ} (f : Objective n) (hf : Submodular f)
    (B T : Finset (Fin n)) (hTB : T ⊆ B) :
    (∑ e ∈ T, (f B - f (B.erase e))) ≤ f B - f (B \ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    have heB : e ∈ B := hTB (by simp)
    have hT : T ⊆ B := (subset_insert _ _).trans hTB
    have heBT : e ∈ B \ T := by simp [heB, he]
    have hsub : (B \ T).erase e ⊆ B.erase e := erase_subset_erase _ sdiff_subset
    have hdr := diminishing_returns hf hsub (notMem_erase e B)
    have heq : (B \ T).erase e = B \ insert e T := by ext x; simp; tauto
    rw [insert_erase heBT, insert_erase heB, heq] at hdr
    rw [sum_insert he]
    linarith [ih hT]

 theorem deletionLoss_nonneg {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) : 0 ≤ deletionLoss k f S e :=
  sub_nonneg.mpr (prefixValue_mono k f (erase_subset _ _))

 theorem deletionMarginal_nonneg {n : ℕ} (k : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (S : Finset (Fin n)) (e : Fin n) :
    0 ≤ deletionMarginal k f S e :=
  sub_nonneg.mpr (hm _ _ (subset_insert _ _))

 theorem deletionMarginal_le_singleton {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (S : Finset (Fin n)) (e : Fin n) :
    deletionMarginal k f S e ≤ f {e} := by
  have he : e ∉ optimizer k f (S.erase e) := by
    intro h
    exact (mem_erase.mp (optimizer_subset k f (S.erase e) h)).1 rfl
  have h := diminishing_returns hf (empty_subset (optimizer k f (S.erase e))) he
  simpa [deletionMarginal, prefixValue, show f ∅ = 0 from h0] using h

 theorem deletionLoss_le_terminal {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) :
    deletionLoss k f S e ≤ f (optimizer k f S) - f ((optimizer k f S).erase e) := by
  have h := le_optimizer_value k f (S.erase e) ((optimizer k f S).erase e)
    (erase_subset_erase e (optimizer_subset k f S))
    (card_erase_le.trans (optimizer_card_le k f S))
  unfold deletionLoss prefixValue
  linarith

 theorem totalLoss_bounds {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (S : Finset (Fin n)) :
    0 ≤ totalLoss k f S ∧ totalLoss k f S ≤ prefixValue k f S := by
  constructor
  · exact sum_nonneg (fun e _ => deletionLoss_nonneg k f S e)
  · have h := sum_le_sum (fun e (_ : e ∈ optimizer k f S) => deletionLoss_le_terminal k f S e)
    have ht := sum_terminal_le f hf (optimizer k f S) (optimizer k f S) Subset.rfl
    simp only [sdiff_self, show f ∅ = 0 from h0] at ht
    exact h.trans (by simpa [prefixValue, show f ∅ = 0 from h0] using ht)

 theorem singleton_sum_ge {n : ℕ} (f : Objective n) (hf : Submodular f)
    (h0 : Normalized f) (hm : MonotoneObjective f) (H : Finset (Fin n)) :
    f H ≤ ∑ e ∈ H, f {e} := by
  have h := monotone_residual hf hm ∅ H
  simpa [show f ∅ = 0 from h0] using h

/-- Keeping one element uncharged gives the strengthened terminal bound used
in the second half of `mon:lem:deletion`. -/
 theorem singleton_add_other_terminals {n : ℕ} (f : Objective n)
    (hf : Submodular f) (H : Finset (Fin n)) (e : Fin n) (he : e ∈ H) :
    f {e} + ∑ x ∈ H.erase e, (f H - f (H.erase x)) ≤ f H := by
  have h := sum_terminal_le f hf H (H.erase e) (erase_subset _ _)
  have hs : H \ H.erase e = {e} := by ext x; simp; grind
  rw [hs] at h
  linarith

/-- Pointwise exchange loss: ℓ_e - D_e ≤ k Δ_e. -/
 theorem exchange_loss {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (S : Finset (Fin n))
    (e : Fin n) (he : e ∈ optimizer k f S) :
    f (optimizer k f S) - f ((optimizer k f S).erase e) - deletionMarginal k f S e ≤
      (k : ℝ) * (prefixValue k f (S.erase e) - f ((optimizer k f S).erase e)) := by
  let H := optimizer k f S
  let A := H.erase e
  let K := optimizer k f (S.erase e)
  let Δ := f K - f A
  have hA : A ⊆ S.erase e := erase_subset_erase e (optimizer_subset k f S)
  have hAc : A.card < k := by
    dsimp [A, H]
    exact (card_erase_lt_of_mem he).trans_le (optimizer_card_le k f S)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (le_optimizer_value k f (S.erase e) A hA hAc.le)
  have hx (x : Fin n) (hx : x ∈ K) : f (insert x A) - f A ≤ Δ := by
    have hs : insert x A ⊆ S.erase e := insert_subset
      (optimizer_subset k f (S.erase e) hx) hA
    have hc : (insert x A).card ≤ k := (card_insert_le _ _).trans (by omega)
    have hv := le_optimizer_value k f (S.erase e) (insert x A) hs hc
    dsimp [Δ, K]
    linarith
  have hsum : (∑ x ∈ K, (f (insert x A) - f A)) ≤ (k : ℝ)*Δ := by
    calc
      _ ≤ ∑ _x ∈ K, Δ := sum_le_sum hx
      _ = (K.card : ℝ)*Δ := by simp
      _ ≤ (k : ℝ)*Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast optimizer_card_le k f (S.erase e)) hΔ
  have hgain := monotone_residual hf hm A (A ∪ K)
  have hgain' : f (A ∪ K)-f A ≤ ∑ x ∈ K, (f (insert x A)-f A) := by
    have h := union_gain_le_positive_marginals hf A K
    have hz (x : Fin n) : max (f (insert x A)-f A) 0 = f (insert x A)-f A :=
      max_eq_left (sub_nonneg.mpr (hm _ _ (subset_insert _ _)))
    simpa only [hz] using h
  have heK : e ∉ A ∪ K := by
    intro h
    rcases mem_union.mp h with h | h
    · exact notMem_erase e H h
    · exact (mem_erase.mp (optimizer_subset k f (S.erase e) h)).1 rfl
  have hder := diminishing_returns hf (subset_union_right : K ⊆ A ∪ K) heK
  have hH : H ⊆ insert e (A ∪ K) := by
    calc
      H = insert e A := (insert_erase he).symm
      _ ⊆ insert e (A ∪ K) := insert_subset_insert e subset_union_left
  have hmono := hm _ _ hH
  change f H - f A - (f (insert e K)-f K) ≤ (k : ℝ)*Δ
  linarith

/-- `mon:lem:deletion`, including d-D/k ≤ (1-1/k)g. -/
 theorem deletion_inequality {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (hm : MonotoneObjective f)
    (S : Finset (Fin n)) :
    totalLoss k f S - totalMarginal k f S / k ≤ (1-1/(k : ℝ))*prefixValue k f S := by
  let H := optimizer k f S
  let L : ℝ := ∑ e ∈ H, (f H - f (H.erase e))
  let sig : ℝ := ∑ e ∈ H, f {e}
  have hL : L ≤ f H := by simpa [L, show f ∅ = 0 from h0] using sum_terminal_le f hf H H Subset.rfl
  have hsig : f H ≤ sig := singleton_sum_ge f hf h0 hm H
  have hstrong : sig + ((H.card : ℝ)-1)*L ≤ (H.card : ℝ)*f H := by
    have hp (e : Fin n) (he : e ∈ H) : f {e} + L - (f H-f (H.erase e)) ≤ f H := by
      have h := singleton_add_other_terminals f hf H e he
      have heq := sum_erase_add H (fun x => f H-f (H.erase x)) he
      dsimp [L]
      linarith
    have h := sum_le_sum hp
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul] at h
    have hLexp : L = (H.card : ℝ)*f H - ∑ x ∈ H, f (H.erase x) := by
      simp [L, sum_sub_distrib]
    change sig + (H.card : ℝ)*L - ((H.card : ℝ)*f H - ∑ x ∈ H, f (H.erase x)) ≤ (H.card : ℝ)*f H at h
    linarith
  have hcard : (H.card : ℝ) ≤ k := by exact_mod_cast optimizer_card_le k f S
  have hstrong' : sig + ((k : ℝ)-1)*L ≤ (k : ℝ)*f H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hcard) (sub_nonneg.mpr hL)]
  have hex := sum_le_sum (fun e (he : e ∈ H) => exchange_loss k f hf hm S e he)
  have hid : (∑ e ∈ H, (prefixValue k f (S.erase e)-f (H.erase e))) =
      L-totalLoss k f S := by
    dsimp [L, totalLoss, deletionLoss, prefixValue, H]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [sum_sub_distrib, ← mul_sum] at hex
  change L-totalMarginal k f S ≤ (k : ℝ)*_ at hex
  rw [hid] at hex
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hfinal : (k : ℝ)*totalLoss k f S-totalMarginal k f S ≤
      ((k : ℝ)-1)*prefixValue k f S := by
    change (k : ℝ)*totalLoss k f S-totalMarginal k f S ≤ ((k : ℝ)-1)*f H
    nlinarith
  calc
    _ = ((k : ℝ)*totalLoss k f S-totalMarginal k f S)/(k : ℝ) := by field_simp <;> ring
    _ ≤ (((k : ℝ)-1)*prefixValue k f S)/(k : ℝ) := div_le_div_of_nonneg_right hfinal hk'.le
    _ = _ := by field_simp <;> ring

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.CandidateRecurrence -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def firstCandidates {n : ℕ} (k r : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) : Finset (Fin n) :=
  ((candidates k f S l).take r).toFinset

 theorem firstCandidates_mono {n : ℕ} (k r : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) :
    firstCandidates k r f S l ⊆ firstCandidates k (r+1) f S l := by
  intro e he
  exact List.mem_toFinset.mpr ((List.take_subset_take_left _ (Nat.le_succ r)) (List.mem_toFinset.mp he))

 theorem firstCandidates_move {n : ℕ} (k r : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) (he : e ∈ S) (l : List (Fin n)) :
    firstCandidates k (r+1) f (S.erase e) (e::l) =
      if e ∈ optimizer k f S then insert e (firstCandidates k r f S l)
      else firstCandidates k (r+1) f S l := by
  unfold firstCandidates
  rw [candidates, insert_erase he]
  split_ifs <;> simp

/-- The deterministic later-candidate inequality in `mon:lem:master`.
Averaging it over uniform prefixes is a separate stochastic step. -/
 theorem later_candidate_pathwise {n : ℕ} (k r : ℕ) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f)
    (S : Finset (Fin n)) (l : List (Fin n)) :
    f (optimizer k f S ∪ firstCandidates k r f S l)-f (firstCandidates k r f S l)+
      (k : ℝ)*(f (firstCandidates k r f S l)-f (firstCandidates k (r+1) f S l)) ≤
      ∑ e ∈ S, (f (firstCandidates k (r+1) f (S.erase e) (e::l))-
        f (firstCandidates k (r+1) f S l)) := by
  let H := optimizer k f S
  let B := firstCandidates k r f S l
  let C := firstCandidates k (r+1) f S l
  have hBC : f B ≤ f C := hm _ _ (firstCandidates_mono k r f S l)
  have hres : f (H ∪ B)-f B ≤ ∑ e ∈ H, (f (insert e B)-f B) := by
    have h := union_gain_le_positive_marginals hf B H
    have hz (e : Fin n) : max (f (insert e B)-f B) 0 = f (insert e B)-f B :=
      max_eq_left (sub_nonneg.mpr (hm _ _ (subset_insert _ _)))
    simpa only [hz, union_comm B H] using h
  have hc : (H.card : ℝ) ≤ k := by exact_mod_cast optimizer_card_le k f S
  have hcharge : (k : ℝ)*(f B-f C) ≤ (H.card : ℝ)*(f B-f C) :=
    mul_le_mul_of_nonpos_right hc (sub_nonpos.mpr hBC)
  have hsum : (∑ e ∈ S, (f (firstCandidates k (r+1) f (S.erase e) (e::l))-f C)) =
      ∑ e ∈ H, (f (insert e B)-f C) := by
    have hs : (∑ e ∈ S, (f (firstCandidates k (r+1) f (S.erase e) (e::l))-f C)) =
        ∑ e ∈ S, (if e ∈ H then f (insert e B)-f C else 0) := by
      apply sum_congr rfl
      intro e he
      rw [firstCandidates_move k r f S e he l]
      split_ifs <;> simp [B, C, H] at *
    rw [hs, ← sum_filter]
    have heq : S.filter (fun e => e ∈ H) = H := by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨optimizer_subset k f S h, h⟩⟩
    rw [heq]
  rw [hsum]
  have heq : (∑ e ∈ H, (f (insert e B)-f C)) =
      (∑ e ∈ H, (f (insert e B)-f B))+(H.card : ℝ)*(f B-f C) := by
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [heq]
  exact add_le_add hres hcharge

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.PolicyCandidates -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem advance_policy {n : ℕ} (k cap : ℕ) (f : Objective n)
    (s : ExecutionState (policy n k)) (e : Fin n) :
    advance (policy n k) cap f s e =
      ⟨s.memory, insert e s.seen,
        if (show ℕ from s.memory) < (insert e s.seen).card ∧
            e ∈ optimizer k f (insert e s.seen) ∧ s.accepted.card < cap then
          insert e s.accepted else s.accepted⟩ := by
  simp only [advance, policy, observed_optimizer, decide_eq_true_eq, and_assoc]

/-- After sampling, the actual restricted-oracle runner accepts exactly the
first remaining-cap candidates. The claim is pathwise for every distinct list. -/
 theorem run_after_sample {n : ℕ} (k cap : ℕ) (f : Objective n)
    (l : List (Fin n)) (s : ExecutionState (policy n k))
    (hl : l.Nodup) (hd : Disjoint s.seen l.toFinset) (hAS : s.accepted ⊆ s.seen)
    (hX : (show ℕ from s.memory) ≤ s.seen.card) :
    (l.foldl (advance (policy n k) cap f) s).accepted =
      s.accepted ∪ firstCandidates k (cap-s.accepted.card) f s.seen l := by
  induction l generalizing s with
  | nil => simp [firstCandidates, candidates]
  | cons e l ih =>
    have heS : e ∉ s.seen := fun he => disjoint_left.mp hd he (by simp)
    have heA : e ∉ s.accepted := fun he => heS (hAS he)
    have hel : e ∉ l.toFinset := by simpa using (List.nodup_cons.mp hl).1
    have hdl : Disjoint (insert e s.seen) l.toFinset := by
      apply disjoint_left.mpr
      intro x hx hxl
      rcases mem_insert.mp hx with rfl | hx
      · exact hel hxl
      · exact disjoint_left.mp hd hx (by simp [hxl])
    have hX' : (show ℕ from s.memory) < (insert e s.seen).card := by rw [card_insert_of_notMem heS]; omega
    rw [List.foldl_cons, advance_policy]
    by_cases hc : e ∈ optimizer k f (insert e s.seen)
    · by_cases hcap : s.accepted.card < cap
      · simp only [hX', hc, hcap, and_self, ↓reduceIte]
        rw [ih ⟨s.memory, insert e s.seen, insert e s.accepted⟩ (List.nodup_cons.mp hl).2 hdl (insert_subset_insert e hAS) hX'.le]
        have hrem : cap-s.accepted.card = (cap-(s.accepted.card+1))+1 := by omega
        simp only [firstCandidates, candidates, hc, ↓reduceIte, hrem,
          List.take_succ_cons, List.toFinset_cons, card_insert_of_notMem heA, insert_union, union_insert]
      · have hrem : cap-s.accepted.card = 0 := by omega
        simp only [hX', hc, hcap, and_false, ↓reduceIte]
        rw [ih ⟨s.memory, insert e s.seen, s.accepted⟩ (List.nodup_cons.mp hl).2 hdl (hAS.trans (subset_insert _ _)) hX'.le]
        simp [firstCandidates, hrem]
    · simp only [hc, and_false, false_and, ↓reduceIte]
      rw [ih ⟨s.memory, insert e s.seen, s.accepted⟩ (List.nodup_cons.mp hl).2 hdl (hAS.trans (subset_insert _ _)) hX'.le]
      simp only [firstCandidates, candidates, hc, ↓reduceIte]

/-- Every arrival in the sampling prefix is rejected by the actual runner. -/
 theorem fold_sample {n : ℕ} (k cap : ℕ) (f : Objective n)
    (l : List (Fin n)) (s : ExecutionState (policy n k))
    (hX : s.seen.card+l.length ≤ (show ℕ from s.memory)) :
    l.foldl (advance (policy n k) cap f) s =
      ⟨s.memory, s.seen ∪ l.toFinset, s.accepted⟩ := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    have hc := card_insert_le e s.seen
    have hnext : (insert e s.seen).card+l.length ≤ (show ℕ from s.memory) := by
      simp only [List.length_cons] at hX
      dsimp only at hX ⊢
      omega
    have hrej : ¬(show ℕ from s.memory) < (insert e s.seen).card := by omega
    rw [List.foldl_cons, advance_policy]
    simp only [hrej, false_and, ↓reduceIte]
    rw [ih ⟨s.memory, insert e s.seen, s.accepted⟩ hnext]
    simp only [List.toFinset_cons, union_insert, insert_union]

/-- Exact first-candidate-list refinement for every distinct full arrival list. -/
 theorem runList_candidates {n : ℕ} (k cap : ℕ) (f : Objective n)
    (l : List (Fin n)) (hl : l.Nodup) (X : ℕ) (hX : X ≤ l.length) :
    (runList (policy n k) cap f X l).accepted =
      firstCandidates k cap f (l.take X).toFinset (l.drop X) := by
  have hpre : (l.take X).toFinset.card = X := by
    rw [List.toFinset_card_of_nodup (hl.take), List.length_take, Nat.min_eq_left hX]
  have hdis : Disjoint (l.take X).toFinset (l.drop X).toFinset := by
    apply disjoint_left.mpr
    intro e he1 he2
    exact List.disjoint_take_drop hl (Nat.le_refl X) (List.mem_toFinset.mp he1) (List.mem_toFinset.mp he2)
  have heq : l = l.take X ++ l.drop X := (List.take_append_drop X l).symm
  unfold runList
  conv_lhs => rw [heq, List.foldl_append]
  rw [fold_sample k cap f (l.take X) _ (by simp [policy, List.length_take])]
  simp only [empty_union]
  change (List.foldl (advance (policy n k) cap f) ⟨X, (l.take X).toFinset, ∅⟩ (l.drop X)).accepted = _
  rw [run_after_sample k cap f (l.drop X) ⟨X, (l.take X).toFinset, ∅⟩
    (hl.drop) hdis (empty_subset _) (by simp only [hpre]; exact le_rfl)]
  simp

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.PermutationCutoff -/
section
/-! Exact uniform-permutation averaging at a moving cutoff. Unlike a forward
history, the argument retains the unordered inclusive prefix and the complete
ordered future; swapping two prefix positions leaves both unchanged. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def cutoffSet {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : Finset (Fin n) :=
  (univ.filter (fun i : Fin n => i.val < j)).image π

noncomputable def cutoffFuture {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) : List (Fin n) :=
  ((List.finRange n).filter (fun i => j ≤ i.val)).map π

 theorem mem_cutoffSet {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (e : Fin n) :
    e ∈ cutoffSet π j ↔ (π.symm e).val < j := by
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := mem_image.mp h
    rw [← he, Equiv.symm_apply_apply]
    exact (mem_filter.mp ha).2
  · intro h
    exact mem_image.mpr ⟨π.symm e, mem_filter.mpr ⟨mem_univ _, h⟩, π.apply_symm_apply e⟩

 theorem cutoffSet_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (q r : Fin n) (hr : r ≤ q) :
    cutoffSet (π * Equiv.swap q r) (q.val+1) = cutoffSet π (q.val+1) := by
  classical
  let A : Finset (Fin n) := univ.filter (fun i => i.val < q.val+1)
  have hs (i : Fin n) (hi : i ∈ A) : Equiv.swap q r i ∈ A := by
    by_cases hiq : i = q
    · subst i
      simp only [Equiv.swap_apply_left, A, mem_filter, mem_univ, true_and]
      omega
    · by_cases hir : i = r
      · subst i
        simp [A]
      · simpa only [Equiv.swap_apply_of_ne_of_ne hiq hir] using hi
  have he : A.image (Equiv.swap q r) = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      exact hs x hx
    · intro hi
      exact mem_image.mpr ⟨Equiv.swap q r i, hs i hi, Equiv.swap_apply_self q r i⟩
  change A.image (π * Equiv.swap q r) = A.image π
  calc
    _ = (A.image (Equiv.swap q r)).image π := by rw [image_image]; rfl
    _ = _ := by rw [he]

 theorem cutoffFuture_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (q r : Fin n) (hr : r ≤ q) :
    cutoffFuture (π * Equiv.swap q r) (q.val+1) = cutoffFuture π (q.val+1) := by
  unfold cutoffFuture
  apply List.map_congr_left
  intro i hi
  have hiq : q.val+1 ≤ i.val := of_decide_eq_true (List.mem_filter.mp hi).2
  have hne1 : i ≠ q := by intro h; subst i; omega
  have hne2 : i ≠ r := by intro h; subst i; omega
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- Exact backwards-exposure averaging: the last prefix element is uniform
in the inclusive prefix, even after fixing the ordered future. -/
 theorem permutation_cutoff_sum {n : ℕ} (q : Fin n)
    (F : Finset (Fin n) → List (Fin n) → Fin n → ℝ) :
    ((q.val : ℝ)+1)*(∑ π : Equiv.Perm (Fin n), F (cutoffSet π (q.val+1))
      (cutoffFuture π (q.val+1)) (π q)) =
    ∑ π : Equiv.Perm (Fin n), ∑ e ∈ cutoffSet π (q.val+1),
      F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) e := by
  classical
  have hswap (r : Fin n) (hr : r ∈ Iic q) :
      (∑ π : Equiv.Perm (Fin n), F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) (π r)) =
      ∑ π : Equiv.Perm (Fin n), F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) (π q) := by
    have h := Equiv.sum_comp (Equiv.mulRight (Equiv.swap q r))
      (fun π : Equiv.Perm (Fin n) => F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) (π q))
    change (∑ π : Equiv.Perm (Fin n), F (cutoffSet (π * Equiv.swap q r) (q.val+1))
      (cutoffFuture (π * Equiv.swap q r) (q.val+1)) ((π * Equiv.swap q r) q)) = _ at h
    simpa only [cutoffSet_swap _ _ _ (mem_Iic.mp hr), cutoffFuture_swap _ _ _ (mem_Iic.mp hr),
      Equiv.Perm.mul_apply, Equiv.swap_apply_left] using h
  have hinner (π : Equiv.Perm (Fin n)) :
      (∑ e ∈ cutoffSet π (q.val+1), F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) e) =
      ∑ r ∈ Iic q, F (cutoffSet π (q.val+1)) (cutoffFuture π (q.val+1)) (π r) := by
    symm
    apply sum_equiv π
    · intro r
      simp only [mem_Iic, mem_cutoffSet, Equiv.symm_apply_apply]
      omega
    · intro r _
      rfl
  simp_rw [hinner]
  rw [sum_comm]
  symm
  calc
    _ = ∑ _r ∈ Iic q, ∑ π : Equiv.Perm (Fin n), F (cutoffSet π (q.val+1))
        (cutoffFuture π (q.val+1)) (π q) := sum_congr rfl hswap
    _ = _ := by simp [Fin.card_Iic]

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.CutoffListBridge -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem cutoffSet_eq_prefix {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    cutoffSet π j = (arrivalPrefix π j).toFinset := by
  ext e
  simp only [mem_cutoffSet, List.mem_toFinset, mem_arrivalPrefix]

 theorem finRange_filter_ge (n j : ℕ) :
    (List.finRange n).filter (fun i => j ≤ i.val) = (List.finRange n).drop j := by
  have hpre : ((List.finRange n).take j).filter (fun i => j ≤ i.val) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    have hlt : i.val < j := by
      simpa only [List.idxOf_finRange] using (List.mem_take_iff_idxOf_lt (by simp)).mp hi
    simpa using hlt
  have hpost : ((List.finRange n).drop j).filter (fun i => j ≤ i.val) = (List.finRange n).drop j := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨a, ha, he⟩ := List.mem_drop_iff_getElem.mp hi
    have hval := congrArg Fin.val he
    simp at hval
    simp only [decide_eq_true_eq]
    omega
  calc
    _ = ((List.finRange n).take j ++ (List.finRange n).drop j).filter (fun i => j ≤ i.val) := by
      rw [List.take_append_drop]
    _ = _ := by rw [List.filter_append, hpre, hpost, List.nil_append]

 theorem cutoffFuture_eq_drop {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) :
    cutoffFuture π j = ((List.finRange n).map π).drop j := by
  simp only [cutoffFuture, finRange_filter_ge, List.map_drop]

 theorem cutoffSet_erase_last {n : ℕ} (π : Equiv.Perm (Fin n)) (q : Fin n) :
    (cutoffSet π (q.val+1)).erase (π q) = cutoffSet π q.val := by
  ext e
  have he : e = π q ↔ (π.symm e).val = q.val := by
    constructor
    · rintro rfl
      simp
    · intro h
      exact π.symm.injective (by simpa using Fin.ext h)
  simp only [mem_erase, mem_cutoffSet, ne_eq, he]
  omega

 theorem cutoffFuture_cons {n : ℕ} (π : Equiv.Perm (Fin n)) (q : Fin n) :
    π q :: cutoffFuture π (q.val+1) = cutoffFuture π q.val := by
  simp only [cutoffFuture_eq_drop]
  conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using q.isLt)]
  simp

/-- The candidate-set representation of the actual output, using the precise
prefix and ordered-future objects in backwards-exposure averaging. -/
 theorem output_firstCandidates {n : ℕ} (k cap : ℕ) (f : Objective n)
    (π : Equiv.Perm (Fin n)) (X : ℕ) (hX : X ≤ n) :
    output (policy n k) cap f X π = firstCandidates k cap f (cutoffSet π X) (cutoffFuture π X) := by
  have hl : ((List.finRange n).map π).Nodup := (List.nodup_finRange n).map π.injective
  have h := runList_candidates k cap f ((List.finRange n).map π) hl X (by simpa using hX)
  simpa only [output, cutoffSet_eq_prefix, cutoffFuture_eq_drop, arrivalPrefix, List.map_take] using h

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Bernoulli -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem bernoulliAverage_empty {n : ℕ} (t : ℝ) (ψ : Finset (Fin n) → ℝ) :
    bernoulliAverage t ∅ ψ = ψ ∅ := by simp [bernoulliAverage]

 theorem bernoulliAverage_insert {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (e : Fin n) (he : e ∉ S) (ψ : Finset (Fin n) → ℝ) :
    bernoulliAverage t (insert e S) ψ =
      (1-t)*bernoulliAverage t S ψ + t*bernoulliAverage t S (fun R => ψ (insert e R)) := by
  unfold bernoulliAverage
  rw [sum_powerset_insert he, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro R hR
    have hc := card_le_card (mem_powerset.mp hR)
    rw [card_insert_of_notMem he, show S.card+1-R.card = S.card-R.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro R hR
    have heR : e ∉ R := notMem_mono (mem_powerset.mp hR) he
    rw [card_insert_of_notMem he, card_insert_of_notMem heR, Nat.add_sub_add_right, pow_succ]
    ring

 theorem bernoulliAverage_const {n : ℕ} (t : ℝ) (S : Finset (Fin n)) (c : ℝ) :
    bernoulliAverage t S (fun _ => c) = c := by
  induction S using Finset.induction_on with
  | empty => exact bernoulliAverage_empty t _
  | @insert e S he ih => rw [bernoulliAverage_insert t S e he, ih]; ring

 theorem bernoulliAverage_add {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (ψ χ : Finset (Fin n) → ℝ) :
    bernoulliAverage t S (fun R => ψ R+χ R) = bernoulliAverage t S ψ+bernoulliAverage t S χ := by
  simp only [bernoulliAverage, mul_add, sum_add_distrib]

 theorem bernoulliAverage_sub {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (ψ χ : Finset (Fin n) → ℝ) :
    bernoulliAverage t S (fun R => ψ R-χ R) = bernoulliAverage t S ψ-bernoulliAverage t S χ := by
  simp only [bernoulliAverage, mul_sub, sum_sub_distrib]

 theorem bernoulliAverage_mul {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) (c : ℝ) :
    bernoulliAverage t S (fun R => c*ψ R) = c*bernoulliAverage t S ψ := by
  simp only [bernoulliAverage, mul_sum]
  apply sum_congr rfl
  intro R _
  ring

 theorem bernoulliAverage_congr {n : ℕ} (t : ℝ) (S : Finset (Fin n))
    (ψ χ : Finset (Fin n) → ℝ) (h : ∀ R, R ⊆ S → ψ R = χ R) :
    bernoulliAverage t S ψ = bernoulliAverage t S χ := by
  apply sum_congr rfl
  intro R hR
  rw [h R (mem_powerset.mp hR)]

 theorem bernoulliAverage_mono {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (ψ χ : Finset (Fin n) → ℝ)
    (h : ∀ R, R ⊆ S → ψ R ≤ χ R) :
    bernoulliAverage t S ψ ≤ bernoulliAverage t S χ := by
  apply sum_le_sum
  intro R hR
  exact mul_le_mul_of_nonneg_left (h R (mem_powerset.mp hR))
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _))

 theorem bernoulliAverage_bounds {n : ℕ} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (ψ : Finset (Fin n) → ℝ) (a b : ℝ)
    (h : ∀ R, R ⊆ S → a ≤ ψ R ∧ ψ R ≤ b) :
    a ≤ bernoulliAverage t S ψ ∧ bernoulliAverage t S ψ ≤ b := by
  constructor
  · simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono t ht S (fun _ => a) ψ (fun R hR => (h R hR).1)
  · simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono t ht S ψ (fun _ => b) (fun R hR => (h R hR).2)

 theorem differentiable_bernoulliAverage {n : ℕ} (S : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) : Differentiable ℝ (fun t => bernoulliAverage t S ψ) := by
  unfold bernoulliAverage
  fun_prop

noncomputable def setLoss {n : ℕ} (ψ : Finset (Fin n) → ℝ) (R : Finset (Fin n)) : ℝ :=
  ∑ e ∈ R, (ψ R - ψ (R.erase e))

 theorem setLoss_insert {n : ℕ} (ψ : Finset (Fin n) → ℝ)
    (R : Finset (Fin n)) (e : Fin n) (he : e ∉ R) :
    setLoss ψ (insert e R) = ψ (insert e R)-ψ R + setLoss (fun T => ψ (insert e T)) R := by
  unfold setLoss
  rw [sum_insert he, erase_insert he]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hxe : x ≠ e := by intro h; subst x; exact he hx
  rw [erase_insert_of_ne hxe.symm]

/-- The finite polynomial differentiation identity used in `mon:eq:Gprime`.
There are no probability regularity or limiting assumptions. -/
 theorem bernoulli_derivative {n : ℕ} (S : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) (t : ℝ) :
    t * deriv (fun u => bernoulliAverage u S ψ) t = bernoulliAverage t S (setLoss ψ) := by
  induction S using Finset.induction_on generalizing ψ with
  | empty => simp [bernoulliAverage_empty, setLoss]
  | @insert e S he ih =>
    have ha := (differentiable_bernoulliAverage S ψ t).hasDerivAt
    have hb := (differentiable_bernoulliAverage S (fun R => ψ (insert e R)) t).hasDerivAt
    have hd := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).mul ha).add
      ((hasDerivAt_id t).mul hb)
    have heq : (fun u => bernoulliAverage u (insert e S) ψ) =
        (fun u => (1-u)*bernoulliAverage u S ψ + u*bernoulliAverage u S (fun R => ψ (insert e R))) :=
      funext (fun u => bernoulliAverage_insert u S e he ψ)
    have hd' : deriv (fun u => (1-u)*bernoulliAverage u S ψ +
        u*bernoulliAverage u S (fun R => ψ (insert e R))) t =
        (0-1)*bernoulliAverage t S ψ+(1-t)*deriv (fun u => bernoulliAverage u S ψ) t +
          (1*bernoulliAverage t S (fun R => ψ (insert e R))+
            t*deriv (fun u => bernoulliAverage u S (fun R => ψ (insert e R))) t) := hd.deriv
    rw [heq, hd', bernoulliAverage_insert t S e he]
    have hl : bernoulliAverage t S (fun R => setLoss ψ (insert e R)) =
        bernoulliAverage t S (fun R => ψ (insert e R))-bernoulliAverage t S ψ +
          bernoulliAverage t S (setLoss (fun R => ψ (insert e R))) := by
      rw [← bernoulliAverage_sub, ← bernoulliAverage_add]
      apply bernoulliAverage_congr
      intro R hR
      exact setLoss_insert ψ R e (notMem_mono hR he)
    rw [hl, ← ih ψ, ← ih (fun R => ψ (insert e R))]
    ring

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.PrefixCurve -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem bernoulliAverage_indicator {n : ℕ} (t : ℝ) (S : Finset (Fin n)) (e : Fin n) :
    bernoulliAverage t S (fun R => if e ∈ R then (1 : ℝ) else 0) = if e ∈ S then t else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [bernoulliAverage_empty]
  | @insert a S ha ih =>
    rw [bernoulliAverage_insert t S a ha]
    by_cases hea : e = a
    · subst e
      have hz : bernoulliAverage t S (fun R => if a ∈ R then (1 : ℝ) else 0) = 0 := by
        rw [ih, if_neg ha]
      simp [hz, bernoulliAverage_const]
    · have heq : (fun R : Finset (Fin n) => if e ∈ insert a R then (1 : ℝ) else 0) =
          (fun R => if e ∈ R then 1 else 0) := by funext R; simp [hea]
      rw [heq, ih]
      simp only [mem_insert, hea, false_or]
      split_ifs <;> ring

 theorem bernoulliAverage_chain {n : ℕ} (t : ℝ) (f : Objective n)
    (A : Finset (Fin n)) (l : List (Fin n)) :
    bernoulliAverage t univ (chainCharge f A l) = chainMean f (fun _ => t) A l := by
  induction l generalizing A with
  | nil => simp [chainCharge, chainMean, bernoulliAverage_const]
  | cons e l ih =>
    simp only [chainCharge, bernoulliAverage_add, chainMean]
    rw [ih]
    congr 1
    have heq : (fun R : Finset (Fin n) => if e ∈ R then f (insert e A)-f A else 0) =
        (fun R => (f (insert e A)-f A)*(if e ∈ R then 1 else 0)) := by
      funext R
      split_ifs <;> ring
    rw [heq, bernoulliAverage_mul, bernoulliAverage_indicator, if_pos (mem_univ e)]
    ring

 theorem chainMean_const {n : ℕ} (f : Objective n) (t : ℝ)
    (A : Finset (Fin n)) (l : List (Fin n)) :
    chainMean f (fun _ => t) A l = t*(f (A ∪ l.toFinset)-f A) := by
  induction l generalizing A with
  | nil => simp [chainMean]
  | cons e l ih =>
    rw [chainMean, ih]
    simp only [List.toFinset_cons, union_insert, insert_union]
    ring

 theorem setLoss_prefixValue {n : ℕ} (k : ℕ) (f : Objective n) (S : Finset (Fin n)) :
    setLoss (prefixValue k f) S = totalLoss k f S := by
  symm
  apply sum_subset (optimizer_subset k f S)
  intro e heS heH
  simp only [deletionLoss, prefixValue, optimizer_outcast k f S e heH, sub_self]

/-- `mon:eq:Gprime`: t G'(t) = E d(P_t). -/
 theorem G_derivative {n : ℕ} (k : ℕ) (f : Objective n) (t : ℝ) :
    t*deriv (G k f) t = bernoulliAverage t univ (totalLoss k f) := by
  have h := bernoulli_derivative univ (prefixValue k f) t
  rw [show setLoss (prefixValue k f) = totalLoss k f from funext (setLoss_prefixValue k f)] at h
  exact h

/-- The two derivative inequalities in `mon:eq:Gprime`. -/
 theorem G_derivative_bounds {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ t*deriv (G k f) t ∧ t*deriv (G k f) t ≤ G k f t := by
  rw [G_derivative]
  constructor
  · simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono t ht univ (fun _ => 0) (totalLoss k f)
        (fun S _ => (totalLoss_bounds k f hf h0 S).1)
  · exact bernoulliAverage_mono t ht univ (totalLoss k f) (prefixValue k f)
      (fun S _ => (totalLoss_bounds k f hf h0 S).2)

/-- `mon:eq:Gprime` and deletion give the second averaged differential constraint. -/
 theorem G_deletion_inequality {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (hm : MonotoneObjective f)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t*deriv (G k f) t - D k f t / k ≤ (1-1/(k : ℝ))*G k f t := by
  have h := bernoulliAverage_mono t ht univ
    (fun S => totalLoss k f S-(1/(k : ℝ))*totalMarginal k f S)
    (fun S => (1-1/(k : ℝ))*prefixValue k f S)
    (fun S _ => by simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using deletion_inequality k hk f hf h0 hm S)
  rw [bernoulliAverage_sub, bernoulliAverage_mul, bernoulliAverage_mul] at h
  rw [G_derivative]
  simpa only [G, D, one_div, div_eq_mul_inv, mul_comm, mul_one] using h

/-- The lower bound G(t) ≥ t OPT in the paragraph before `mon:lem:master`.
It follows directly by averaging the audited chain minorant along an optimal set. -/
 theorem G_lower {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (h0 : Normalized f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t*optimum k f ≤ G k f t := by
  let O := optimizer k f univ
  have hpoint (R : Finset (Fin n)) : chainCharge f ∅ O.toList R ≤ prefixValue k f R := by
    have hc := chain_minorant hf O.toList O.nodup_toList ∅ ∅ R (empty_subset _) (by simp)
    have ho := le_optimizer_value k f R (R ∩ O) inter_subset_left
      ((card_le_card inter_subset_right).trans (optimizer_card_le k f univ))
    have hc' : chainCharge f ∅ O.toList R ≤ f (R ∩ O) := by
      simpa [show f ∅ = 0 from h0] using hc
    exact hc'.trans ho
  have h := bernoulliAverage_mono t ht univ (chainCharge f ∅ O.toList)
    (prefixValue k f) (fun R _ => hpoint R)
  rw [bernoulliAverage_chain, chainMean_const] at h
  have hval : f O = optimum k f := prefixValue_univ k f
  simpa [G, show f ∅ = 0 from h0, hval] using h

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.UniformSubsets -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def subsetAverage {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ : Finset (Fin n) → ℝ) : ℝ :=
  ((O.powersetCard j).card : ℝ)⁻¹ * ∑ I ∈ O.powersetCard j, ψ I

 theorem subsetAverage_const {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (hj : j ≤ O.card) (c : ℝ) :
    subsetAverage O j (fun _ => c) = c := by
  have hc : ((O.powersetCard j).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (powersetCard_nonempty.mpr hj)).ne'
  simp only [subsetAverage, sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

 theorem subsetAverage_mono {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ χ : Finset (Fin n) → ℝ) (h : ∀ I ∈ O.powersetCard j, ψ I ≤ χ I) :
    subsetAverage O j ψ ≤ subsetAverage O j χ :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

 theorem subsetAverage_add {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ χ : Finset (Fin n) → ℝ) :
    subsetAverage O j (fun I => ψ I+χ I) = subsetAverage O j ψ+subsetAverage O j χ := by
  simp [subsetAverage, sum_add_distrib, mul_add]

 theorem subsetAverage_mul {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ : Finset (Fin n) → ℝ) (c : ℝ) :
    subsetAverage O j (fun I => c*ψ I) = c*subsetAverage O j ψ := by
  simp only [subsetAverage, ← mul_sum]
  ring

/-- Every element has inclusion probability j/|O| in the uniform j-subset. -/
 theorem subsetAverage_indicator {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (hj : j ≤ O.card) (e : Fin n) (he : e ∈ O) :
    subsetAverage O j (fun I => if e ∈ I then (1 : ℝ) else 0) = (j : ℝ)/O.card := by
  by_cases hj0 : j = 0
  · subst j
    simp [subsetAverage]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
  have hO : 0 < O.card := card_pos.mpr ⟨e, he⟩
  have hc := card_filter_powersetCard_subset {e} O j (by simpa using he) (by simp only [card_singleton]; omega)
  simp only [singleton_subset_iff, card_singleton] at hc
  have hchoose : O.card * (O.card-1).choose (j-1) = O.card.choose j * j := by
    have h := Nat.add_one_mul_choose_eq (O.card-1) (j-1)
    simpa only [Nat.sub_add_cancel hO, Nat.sub_add_cancel hjpos] using h
  have hcn : (O.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hOn : (O.card : ℝ) ≠ 0 := by exact_mod_cast hO.ne'
  unfold subsetAverage
  rw [sum_boole, hc, card_powersetCard]
  apply (eq_div_iff hOn).mpr
  field_simp
  exact_mod_cast (by simpa only [Nat.mul_comm] using hchoose : (O.card-1).choose (j-1)*O.card = O.card.choose j*j)

 theorem subsetAverage_chain {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (hj : j ≤ O.card)
    (f : Objective n) (A : Finset (Fin n)) (l : List (Fin n)) (hl : l.toFinset ⊆ O) :
    subsetAverage O j (chainCharge f A l) = chainMean f (fun _ => (j : ℝ)/O.card) A l := by
  induction l generalizing A with
  | nil => simp [chainCharge, chainMean, subsetAverage_const O j hj]
  | cons e l ih =>
    have he : e ∈ O := hl (by simp)
    have htail : l.toFinset ⊆ O := (by simp : l.toFinset ⊆ (e::l).toFinset).trans hl
    simp only [chainCharge, subsetAverage_add, chainMean]
    rw [ih _ htail]
    congr 1
    have heq : (fun I : Finset (Fin n) => if e ∈ I then f (insert e A)-f A else 0) =
        (fun I => (f (insert e A)-f A)*(if e ∈ I then 1 else 0)) := by
      funext I
      split_ifs <;> ring
    rw [heq, subsetAverage_mul, subsetAverage_indicator O j hj e he]
    ring

/-- Submodular interpolation for a uniform fixed-size subset, with the
empty-set term retained. No normalization or nonnegativity is needed. -/
 theorem subsetAverage_submodular_lower {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (hj : j ≤ O.card) (f : Objective n) (hf : Submodular f) :
    f ∅ + (j : ℝ)/O.card*(f O-f ∅) ≤ subsetAverage O j f := by
  have h := subsetAverage_mono O j (fun I => f ∅+chainCharge f ∅ O.toList I) f (by
    intro I hI
    apply chain_lower_bound hf O.toList O.nodup_toList I
    simpa using (mem_powersetCard.mp hI).1)
  rw [subsetAverage_add, subsetAverage_const O j hj, subsetAverage_chain O j hj f ∅ O.toList (by simp),
    chainMean_const] at h
  simpa using h

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.UniformDeletion -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

/-- Double counting a uniform subset with one distinguished element. -/
 theorem subset_delete_sum {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (F : Finset (Fin n) → Fin n → ℝ) :
    (∑ I ∈ O.powersetCard (j+1), ∑ e ∈ I, F (I.erase e) e) =
      ∑ J ∈ O.powersetCard j, ∑ e ∈ O \ J, F J e := by
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun x _ => ⟨x.1.erase x.2, x.2⟩)
  · intro x hx
    obtain ⟨hI, he⟩ := mem_sigma.mp hx
    obtain ⟨hIO, hIc⟩ := mem_powersetCard.mp hI
    apply mem_sigma.mpr
    constructor
    · apply mem_powersetCard.mpr
      refine ⟨(erase_subset _ _).trans hIO, ?_⟩
      rw [card_erase_of_mem he, hIc]
      omega
    · exact mem_sdiff.mpr ⟨hIO he, notMem_erase _ _⟩
  · intro x hx y hy hxy
    obtain ⟨_, he⟩ := mem_sigma.mp hx
    obtain ⟨_, hf⟩ := mem_sigma.mp hy
    have hfirst : x.1 = y.1 := by
      have h := congrArg (fun z : Σ _ : Finset (Fin n), Fin n => insert z.2 z.1) hxy
      simpa only [insert_erase he, insert_erase hf] using h
    have hsecond := congrArg (fun z : Σ _ : Finset (Fin n), Fin n => z.2) hxy
    exact Sigma.ext hfirst (heq_of_eq hsecond)
  · intro y hy
    obtain ⟨hJ, he⟩ := mem_sigma.mp hy
    obtain ⟨hJO, hJc⟩ := mem_powersetCard.mp hJ
    obtain ⟨heO, heJ⟩ := mem_sdiff.mp he
    refine ⟨⟨insert y.2 y.1, y.2⟩, ?_, ?_⟩
    · apply mem_sigma.mpr
      constructor
      · exact mem_powersetCard.mpr ⟨insert_subset heO hJO, by rw [card_insert_of_notMem heJ, hJc]⟩
      · exact mem_insert_self _ _
    · simp only [erase_insert heJ]
  · intro x _
    rfl

 theorem subsetAverage_delete {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (hj : j < O.card)
    (ψ : Finset (Fin n) → ℝ) :
    subsetAverage O (j+1) (fun I => ∑ e ∈ I, ψ (I.erase e)) =
      ((j : ℝ)+1)*subsetAverage O j ψ := by
  unfold subsetAverage
  rw [subset_delete_sum O j (fun I _ => ψ I)]
  have hs : (∑ J ∈ O.powersetCard j, ∑ _e ∈ O \ J, ψ J) =
      ((O.card-j : ℕ) : ℝ) * ∑ J ∈ O.powersetCard j, ψ J := by
    rw [mul_sum]
    apply sum_congr rfl
    intro J hJ
    obtain ⟨hJO, hJc⟩ := mem_powersetCard.mp hJ
    simp [card_sdiff_of_subset hJO, hJc]
  rw [hs, card_powersetCard, card_powersetCard]
  have hcn : (O.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj.le).ne'
  have hcs : (O.card.choose (j+1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hch : (O.card.choose (j+1) : ℝ)*((j : ℝ)+1) =
      (O.card.choose j : ℝ)*(O.card-j : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq O.card j
  field_simp
  nlinarith [congrArg (fun a : ℝ => a * ∑ J ∈ O.powersetCard j, ψ J) hch]

/-- Uniform subset averages of a monotone set function increase with size. -/
 theorem subsetAverage_monotone_card {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (hj : j < O.card) (ψ : Finset (Fin n) → ℝ) (hm : MonotoneObjective ψ) :
    subsetAverage O j ψ ≤ subsetAverage O (j+1) ψ := by
  have h := subsetAverage_mono O (j+1)
    (fun I => ∑ e ∈ I, ψ (I.erase e)) (fun I => ((j : ℝ)+1)*ψ I) (by
      intro I hI
      calc
        _ ≤ ∑ _e ∈ I, ψ I := sum_le_sum (fun e _ => hm _ _ (erase_subset _ _))
        _ = _ := by simp [(mem_powersetCard.mp hI).2])
  rw [subsetAverage_delete O j hj, subsetAverage_mul] at h
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < (j : ℝ)+1 by positivity)).mp h

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.UniformPrefix -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def permutationAverage {n : ℕ} (a : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π, a π

 theorem permutationAverage_const {n : ℕ} (c : ℝ) :
    permutationAverage (n := n) (fun _ => c) = c := by
  have hn : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  simp [permutationAverage, hn]

 theorem permutationAverage_congr {n : ℕ} (a b : Equiv.Perm (Fin n) → ℝ)
    (h : ∀ π, a π = b π) : permutationAverage a = permutationAverage b := by
  unfold permutationAverage
  congr 1
  exact sum_congr rfl (fun π _ => h π)

 theorem permutationAverage_add {n : ℕ} (a b : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => a π+b π) = permutationAverage a+permutationAverage b := by
  simp only [permutationAverage, sum_add_distrib, mul_add]

 theorem permutationAverage_sub {n : ℕ} (a b : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => a π-b π) = permutationAverage a-permutationAverage b := by
  simp only [permutationAverage, sum_sub_distrib, mul_sub]

 theorem permutationAverage_mul {n : ℕ} (c : ℝ) (a : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => c*a π) = c*permutationAverage a := by
  simp only [permutationAverage, ← mul_sum]
  ring

 theorem permutationAverage_mono {n : ℕ} (a b : Equiv.Perm (Fin n) → ℝ)
    (h : ∀ π, a π ≤ b π) : permutationAverage a ≤ permutationAverage b :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => h π)) (by positivity)

 theorem cutoffSet_card {n : ℕ} (π : Equiv.Perm (Fin n)) (j : ℕ) (hj : j ≤ n) :
    (cutoffSet π j).card = j := by
  have ht : ((List.finRange n).take j).Nodup := (List.nodup_finRange n).take
  have hn : (arrivalPrefix π j).Nodup := ht.map π.injective
  rw [cutoffSet_eq_prefix, List.toFinset_card_of_nodup hn]
  simp [arrivalPrefix, Nat.min_eq_left hj]

 theorem cutoffSet_full {n : ℕ} (π : Equiv.Perm (Fin n)) : cutoffSet π n = univ := by
  ext e
  simp [mem_cutoffSet, (π.symm e).isLt]

 theorem cutoff_average_delete {n : ℕ} (q : Fin n)
    (F : Finset (Fin n) → List (Fin n) → ℝ) :
    permutationAverage (fun π => ∑ e ∈ cutoffSet π (q.val+1),
      F ((cutoffSet π (q.val+1)).erase e) (e::cutoffFuture π (q.val+1))) =
      ((q.val : ℝ)+1)*permutationAverage (fun π => F (cutoffSet π q.val) (cutoffFuture π q.val)) := by
  have h := permutation_cutoff_sum q (fun S l e => F (S.erase e) (e::l))
  simp only [cutoffSet_erase_last, cutoffFuture_cons] at h
  unfold permutationAverage
  rw [← h]
  ring

/-- The unordered prefix of a uniform permutation is exactly a uniform subset.
The proof descends from the full set by the exact deletion double count. -/
 theorem uniform_prefix_average {n : ℕ} (j : ℕ) (hj : j ≤ n)
    (ψ : Finset (Fin n) → ℝ) :
    permutationAverage (fun π => ψ (cutoffSet π j)) = subsetAverage univ j ψ := by
  induction hj using Nat.decreasingInduction generalizing ψ with
  | self =>
    simp only [cutoffSet_full, permutationAverage_const]
    have hu : (univ : Finset (Fin n)).powersetCard n = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin n))
    simp [subsetAverage, hu]
  | @of_succ j hj ih =>
    have h := cutoff_average_delete (⟨j,hj⟩ : Fin n) (fun S _ => ψ S)
    change permutationAverage (fun π => ∑ e ∈ cutoffSet π (j+1), ψ ((cutoffSet π (j+1)).erase e)) =
      ((j : ℝ)+1)*permutationAverage (fun π => ψ (cutoffSet π j)) at h
    rw [ih (fun S => ∑ e ∈ S, ψ (S.erase e)), subsetAverage_delete univ j (by simpa using hj)] at h
    exact (mul_left_cancel₀ (show (j : ℝ)+1 ≠ 0 by positivity) h).symm

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.PotentialRecurrence -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

/-- V₁-G, evaluated pathwise at a fixed prefix and ordered future. -/
noncomputable def oneCandidateGain {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (l : List (Fin n)) : ℝ :=
  f (optimizer k f S ∪ firstCandidates k 1 f S l)-prefixValue k f S

 theorem oneCandidateGain_nonneg {n : ℕ} (k : ℕ) (f : Objective n) (hm : MonotoneObjective f)
    (S : Finset (Fin n)) (l : List (Fin n)) : 0 ≤ oneCandidateGain k f S l :=
  sub_nonneg.mpr (hm _ _ subset_union_left)

 theorem oneCandidateGain_move {n : ℕ} (k : ℕ) (f : Objective n)
    (S : Finset (Fin n)) (e : Fin n) (he : e ∈ S) (l : List (Fin n)) :
    oneCandidateGain k f (S.erase e) (e::l) =
      if e ∈ optimizer k f S then deletionMarginal k f S e else oneCandidateGain k f S l := by
  unfold oneCandidateGain
  rw [firstCandidates_move k 0 f S e he l]
  split_ifs with hc
  · simp [firstCandidates, deletionMarginal, prefixValue]
  · simp only [prefixValue, optimizer_outcast k f S e hc]

/-- An alternative to the first-candidate survival calculation in
`mon:lem:master`: the nonnegative potential V₁-G has injection D and
loss rate at most k. Combined with backwards-exposure averaging, this yields
V₁ ≥ G + T_k D without a conditional-timestamp argument. -/
 theorem first_candidate_potential_pathwise {n : ℕ} (k : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (S : Finset (Fin n)) (l : List (Fin n)) :
    totalMarginal k f S-(k : ℝ)*oneCandidateGain k f S l ≤
      ∑ e ∈ S, (oneCandidateGain k f (S.erase e) (e::l)-oneCandidateGain k f S l) := by
  have heq : (∑ e ∈ S, (oneCandidateGain k f (S.erase e) (e::l)-oneCandidateGain k f S l)) =
      ∑ e ∈ optimizer k f S, (deletionMarginal k f S e-oneCandidateGain k f S l) := by
    have h : (∑ e ∈ S, (oneCandidateGain k f (S.erase e) (e::l)-oneCandidateGain k f S l)) =
        ∑ e ∈ S, (if e ∈ optimizer k f S then deletionMarginal k f S e-oneCandidateGain k f S l else 0) := by
      apply sum_congr rfl
      intro e he
      rw [oneCandidateGain_move k f S e he l]
      split_ifs <;> simp
    rw [h, ← sum_filter]
    congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨optimizer_subset k f S h, h⟩⟩
  rw [heq, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hc : ((optimizer k f S).card : ℝ) ≤ k := by exact_mod_cast optimizer_card_le k f S
  have h := mul_le_mul_of_nonneg_right hc (oneCandidateGain_nonneg k f hm S l)
  change totalMarginal k f S-(k : ℝ)*oneCandidateGain k f S l ≤
    totalMarginal k f S-((optimizer k f S).card : ℝ)*oneCandidateGain k f S l
  linarith

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.CutoffCurve -/
section
/-! Finite polynomial representation of the actual ExactPrefix policy value
as the Bernoulli cutoff varies. This supplies a derivative identity for the
master lemma without appealing to an informal continuous-time process. -/
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

noncomputable def cutoffValue (n k cap : ℕ) (f : Objective n) (X : ℕ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    f (output (policy n k) cap f X π)

noncomputable def cutoffCurve (n k cap : ℕ) (f : Objective n) (p : ℝ) : ℝ :=
  bernoulliAverage p (univ : Finset (Fin n)) (fun R => cutoffValue n k cap f R.card)

 theorem bernoulli_card_average {n : ℕ} (p : ℝ) (a : ℕ → ℝ) :
    bernoulliAverage p (univ : Finset (Fin n)) (fun R => a R.card) =
      ∑ X ∈ range (n+1), ((n.choose X : ℝ)*p^X*(1-p)^(n-X))*a X := by
  unfold bernoulliAverage
  simp only [card_univ, Fintype.card_fin]
  rw [sum_powerset_apply_card (fun X => p^X*(1-p)^(n-X)*a X)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply sum_congr rfl
  intro X _
  ring

/-- Exact bridge to the audited round-1 expectation, with independent optimizer
budget k and output cap. In particular cap=k is ExactPrefix(k,p). -/
 theorem cutoffCurve_eq_expected (n k cap : ℕ) (f : Objective n)
    (p : Set.Icc (0 : ℝ) 1) :
    cutoffCurve n k cap f p = expectedValue (law n p) (policy n k) cap f := by
  unfold cutoffCurve expectedValue law
  rw [bernoulli_card_average]
  simp only [ProbabilityTheory.integral_binomial, smul_eq_mul, cutoffValue]
  rw [← Nat.range_succ_eq_Iic]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro π _
  apply sum_congr rfl
  intro X _
  ring

 theorem cutoffCurve_differentiable (n k cap : ℕ) (f : Objective n) :
    Differentiable ℝ (cutoffCurve n k cap f) :=
  differentiable_bernoulliAverage univ _

/-- Exact finite derivative formula for the value of the implemented policy.
The missing master-bound step is a permutation-average inequality for these
successive-cutoff differences. -/
 theorem cutoffCurve_derivative (n k cap : ℕ) (f : Objective n) (p : ℝ) :
    p*deriv (cutoffCurve n k cap f) p = bernoulliAverage p (univ : Finset (Fin n))
      (fun R => (R.card : ℝ)*(cutoffValue n k cap f R.card-cutoffValue n k cap f (R.card-1))) := by
  have h := bernoulli_derivative (univ : Finset (Fin n)) (fun R => cutoffValue n k cap f R.card) p
  change p*deriv (cutoffCurve n k cap f) p = _ at h
  rw [h]
  apply bernoulliAverage_congr
  intro R _
  unfold setLoss
  have heq : (∑ e ∈ R, (cutoffValue n k cap f R.card-cutoffValue n k cap f (R.erase e).card)) =
      ∑ _e ∈ R, (cutoffValue n k cap f R.card-cutoffValue n k cap f (R.card-1)) := by
    exact sum_congr rfl (fun e he => by rw [card_erase_of_mem he])
  rw [heq]
  simp only [sum_const, nsmul_eq_mul]

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.CurveMonotonicity -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem G_ratio_antitone {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) :
    AntitoneOn (fun t => G k f t/t) (Set.Ioc (0 : ℝ) 1) := by
  have hd : Differentiable ℝ (G k f) := differentiable_bernoulliAverage univ (prefixValue k f)
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
  · intro t ht
    exact ((hd t).continuousAt.div continuousAt_id (ne_of_gt ht.1)).continuousWithinAt
  · intro t ht
    exact ((hd t).div differentiableAt_id (ne_of_gt (interior_subset ht).1)).differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
    have h := G_derivative_bounds k f hf h0 t ⟨ht'.1.le, ht'.2⟩
    have he : deriv (fun u => G k f u/u) t = (deriv (G k f) t*t-G k f t*1)/t^2 :=
      ((hd t).hasDerivAt.div (hasDerivAt_id t) (ne_of_gt ht'.1)).deriv
    rw [he]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [h.2]
    · positivity

/-- The cellwise G bound used in the linear relaxation. -/
 theorem G_cell_lower {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (t b : ℝ)
    (ht : 0 < t) (htb : t ≤ b) (hb : b ≤ 1) :
    t * G k f b / b ≤ G k f t := by
  have h := G_ratio_antitone k f hf h0 ⟨ht, htb.trans hb⟩ ⟨ht.trans_le htb, hb⟩ htb
  have h' := mul_le_mul_of_nonneg_left h ht.le
  have hn : t ≠ 0 := ne_of_gt ht
  have he : t * (G k f t / t) = G k f t := by field_simp
  rw [he] at h'
  simpa only [mul_div_assoc] using h'

/-- Monotonicity of Bernoulli expectations of any monotone set function. -/
 theorem bernoulliAverage_monotone_time {n : ℕ} (S : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) (hm : MonotoneObjective ψ) :
    MonotoneOn (fun t => bernoulliAverage t S ψ) (Set.Icc (0 : ℝ) 1) := by
  have hd := differentiable_bernoulliAverage S ψ
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
  intro t ht
  have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa using ht
  have h := bernoulliAverage_mono t ⟨ht'.1.le, ht'.2.le⟩ S (fun _ => 0) (setLoss ψ)
    (fun R _ => sum_nonneg (fun e _ => sub_nonneg.mpr (hm _ _ (erase_subset _ _))))
  rw [bernoulliAverage_const, ← bernoulli_derivative] at h
  exact nonneg_of_mul_nonneg_right h ht'.1

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.ProfileBounds -/
section
/-! Bounds and time monotonicity from `mon:lem:profiles`(i). The remaining
profile inequalities are separate obligations, not hypotheses of these results. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem profileAverage_eq {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ψ : Finset (Fin n) → ℝ) :
    profileAverage O j t ψ = subsetAverage O j (fun I =>
      bernoulliAverage t (univ \ O) (fun R => ψ (R ∪ I))) := rfl

 theorem profileAverage_const {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (hj : j ≤ O.card)
    (t c : ℝ) : profileAverage O j t (fun _ => c) = c := by
  simp only [profileAverage_eq, bernoulliAverage_const, subsetAverage_const O j hj]

 theorem profileAverage_mono {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ψ χ : Finset (Fin n) → ℝ)
    (h : ∀ S, ψ S ≤ χ S) : profileAverage O j t ψ ≤ profileAverage O j t χ := by
  apply subsetAverage_mono
  intro I _
  exact bernoulliAverage_mono t ht _ _ _ (fun R _ => h _)

 theorem gProfile_lower {n : ℕ} (k : ℕ) (f : Objective n) (hf : Submodular f)
    (h0 : Normalized f) (O : Finset (Fin n)) (hO : O.card = k) (hval : f O = 1)
    (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (j : ℝ)/k ≤ gProfile k f O j t := by
  have hjO : j ≤ O.card := by omega
  have h := subsetAverage_submodular_lower O j hjO f hf
  have hg : subsetAverage O j f ≤ gProfile k f O j t := by
    apply subsetAverage_mono
    intro I hI
    have hIc : I.card ≤ k := by rw [(mem_powersetCard.mp hI).2]; exact hj
    have hpoint (R : Finset (Fin n)) : f I ≤ prefixValue k f (R ∪ I) :=
      le_optimizer_value k f (R ∪ I) I subset_union_right hIc
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono t ht (univ \ O) (fun _ => f I)
        (fun R => prefixValue k f (R ∪ I)) (fun R _ => hpoint R)
  have h' : (j : ℝ)/k ≤ subsetAverage O j f := by
    simpa [hO, hval, show f ∅ = 0 from h0] using h
  exact h'.trans hg

 theorem gProfile_upper {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hcard : O.card = k) (hval : f O = 1)
    (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    gProfile k f O j t ≤ 1 := by
  have h := profileAverage_mono O j t ht (prefixValue k f) (fun _ => 1)
    (fun S => (hO.2 _ (optimizer_card_le k f S)).trans_eq hval)
  simpa only [gProfile, dProfile, profileAverage_const O j (by omega)] using h

 theorem gProfile_top {n : ℕ} (k : ℕ) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (hk : 0 < k)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hcard : O.card = k) (hval : f O = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : gProfile k f O k t = 1 := by
  have hlow := gProfile_lower k f hf h0 O hcard hval k le_rfl t ht
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_self hk'] at hlow
  exact le_antisymm (gProfile_upper k f O hO hcard hval k le_rfl t ht) hlow

 theorem totalMarginal_bounds {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (hm : MonotoneObjective f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hval : f O = 1)
    (S : Finset (Fin n)) : 0 ≤ totalMarginal k f S ∧ totalMarginal k f S ≤ k := by
  constructor
  · exact sum_nonneg (fun e _ => deletionMarginal_nonneg k f hm S e)
  · calc
      _ ≤ ∑ _e ∈ optimizer k f S, (1 : ℝ) := by
        apply sum_le_sum
        intro e _
        exact (deletionMarginal_le_singleton k f hf h0 S e).trans
          ((hO.2 {e} (by simp; omega)).trans_eq hval)
      _ = ((optimizer k f S).card : ℝ) := by simp
      _ ≤ k := by exact_mod_cast optimizer_card_le k f S

 theorem dProfile_bounds {n : ℕ} (k : ℕ) (hk : 0 < k) (f : Objective n)
    (hf : Submodular f) (h0 : Normalized f) (hm : MonotoneObjective f)
    (O : Finset (Fin n)) (hO : IsOptimum k f O) (hcard : O.card = k) (hval : f O = 1)
    (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ dProfile k f O j t ∧ dProfile k f O j t ≤ k := by
  have hjO : j ≤ O.card := by omega
  constructor
  · have h := profileAverage_mono O j t ht (fun _ => 0) (totalMarginal k f)
      (fun S => (totalMarginal_bounds k hk f hf h0 hm O hO hval S).1)
    simpa only [gProfile, dProfile, profileAverage_const O j hjO] using h
  · have h := profileAverage_mono O j t ht (totalMarginal k f) (fun _ => (k : ℝ))
      (fun S => (totalMarginal_bounds k hk f hf h0 hm O hO hval S).2)
    simpa only [gProfile, dProfile, profileAverage_const O j hjO] using h

 theorem gProfile_monotone_time {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (j : ℕ) :
    MonotoneOn (gProfile k f O j) (Set.Icc (0 : ℝ) 1) := by
  intro t ht u hu htu
  apply subsetAverage_mono
  intro I _
  exact bernoulliAverage_monotone_time (univ \ O) (fun R => prefixValue k f (R ∪ I))
    (fun A B hAB => prefixValue_mono k f (union_subset_union hAB Subset.rfl)) ht hu htu

 theorem differentiable_gProfile {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (j : ℕ) : Differentiable ℝ (gProfile k f O j) := by
  unfold gProfile profileAverage bernoulliAverage
  fun_prop

 theorem differentiable_dProfile {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (j : ℕ) : Differentiable ℝ (dProfile k f O j) := by
  unfold dProfile profileAverage bernoulliAverage
  fun_prop

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.ProfileIdentities -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem subsetAverage_sub {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ χ : Finset (Fin n) → ℝ) :
    subsetAverage O j (fun I => ψ I-χ I) = subsetAverage O j ψ-subsetAverage O j χ := by
  simp [subsetAverage, sum_sub_distrib, mul_sub]

 theorem profileAverage_swap {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ψ : Finset (Fin n) → ℝ) :
    profileAverage O j t ψ = bernoulliAverage t (univ \ O)
      (fun R => subsetAverage O j (fun I => ψ (R ∪ I))) := by
  simp only [profileAverage, bernoulliAverage, subsetAverage, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  apply sum_congr rfl
  intro I _
  ring

 theorem gProfile_monotone_card {n : ℕ} (k : ℕ) (f : Objective n)
    (O : Finset (Fin n)) (hO : O.card = k) (j : ℕ) (hj : j < k)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    gProfile k f O j t ≤ gProfile k f O (j+1) t := by
  simp only [gProfile, profileAverage_swap]
  apply bernoulliAverage_mono t ht
  intro R _
  apply subsetAverage_monotone_card O j (by omega)
  intro I J hIJ
  exact prefixValue_mono k f (union_subset_union Subset.rfl hIJ)

 theorem profileAverage_sub {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ψ χ : Finset (Fin n) → ℝ) :
    profileAverage O j t (fun S => ψ S-χ S) = profileAverage O j t ψ-profileAverage O j t χ := by
  simp only [profileAverage, bernoulliAverage_sub, sum_sub_distrib, mul_sub]

 theorem profileAverage_mul {n : ℕ} (O : Finset (Fin n)) (j : ℕ) (t : ℝ)
    (ψ : Finset (Fin n) → ℝ) (c : ℝ) :
    profileAverage O j t (fun S => c*ψ S) = c*profileAverage O j t ψ := by
  simp only [profileAverage, bernoulliAverage_mul, ← mul_sum]
  ring

 theorem profileAverage_derivative {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (ψ : Finset (Fin n) → ℝ) (t : ℝ) :
    t * deriv (fun u => profileAverage O j u ψ) t =
      subsetAverage O j (fun I => bernoulliAverage t (univ \ O)
        (setLoss (fun R => ψ (R ∪ I)))) := by
  unfold profileAverage
  have hd : deriv (fun u => ∑ I ∈ O.powersetCard j,
      bernoulliAverage u (univ \ O) (fun R => ψ (R ∪ I))) t =
      ∑ I ∈ O.powersetCard j, deriv (fun u => bernoulliAverage u (univ \ O)
        (fun R => ψ (R ∪ I))) t := by
    exact (deriv_fun_sum (u := O.powersetCard j)
      (fun I _ => differentiable_bernoulliAverage (univ \ O) (fun R => ψ (R ∪ I)) t))
  rw [deriv_const_mul_field, hd]
  unfold subsetAverage
  rw [show t * (((O.powersetCard j).card : ℝ)⁻¹ *
      ∑ I ∈ O.powersetCard j, deriv (fun u => bernoulliAverage u (univ \ O) (fun R => ψ (R ∪ I))) t) =
      ((O.powersetCard j).card : ℝ)⁻¹ *
      ∑ I ∈ O.powersetCard j, t*deriv (fun u => bernoulliAverage u (univ \ O) (fun R => ψ (R ∪ I))) t by
        rw [← mul_sum]; ring]
  simp only [bernoulli_derivative]

 theorem setLoss_union {n : ℕ} (ψ : Finset (Fin n) → ℝ)
    (R I : Finset (Fin n)) (hd : Disjoint R I) :
    setLoss ψ (R ∪ I) = setLoss (fun A => ψ (A ∪ I)) R +
      ∑ e ∈ I, (ψ (R ∪ I)-ψ (R ∪ I.erase e)) := by
  unfold setLoss
  rw [sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro e he
    have heI : e ∉ I := fun h => disjoint_left.mp hd he h
    rw [erase_union_distrib, erase_eq_of_notMem heI]
  · apply sum_congr rfl
    intro e he
    have heR : e ∉ R := fun h => disjoint_left.mp hd h he
    rw [erase_union_distrib, erase_eq_of_notMem heR]

 theorem subsetAverage_inside_loss {n : ℕ} (O : Finset (Fin n)) (j : ℕ)
    (hj : j < O.card) (ψ : Finset (Fin n) → ℝ) (R : Finset (Fin n)) :
    subsetAverage O (j+1) (fun I => ∑ e ∈ I, (ψ (R ∪ I)-ψ (R ∪ I.erase e))) =
      ((j : ℝ)+1)*(subsetAverage O (j+1) (fun I => ψ (R ∪ I))-
        subsetAverage O j (fun I => ψ (R ∪ I))) := by
  have heq : subsetAverage O (j+1) (fun I => ∑ e ∈ I, (ψ (R ∪ I)-ψ (R ∪ I.erase e))) =
      subsetAverage O (j+1) (fun I => ((j : ℝ)+1)*ψ (R ∪ I)-∑ e ∈ I, ψ (R ∪ I.erase e)) := by
    unfold subsetAverage
    congr 1
    apply sum_congr rfl
    intro I hI
    simp [sum_sub_distrib, (mem_powersetCard.mp hI).2]
  rw [heq, subsetAverage_sub, subsetAverage_mul, subsetAverage_delete O j hj (fun I => ψ (R ∪ I))]
  ring

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.LPModel -/
section
/-! Exact rational constraint matrix and real objective of `mon:prop:lp`.
Row order matches source/certificates/prefix_lp_core.py. This is a definition
layer only; no certificate or analytic enclosure is assumed to be valid. -/
namespace SubmodularSecretary.ExactPrefix
open Finset

 def rationalParameter (k : ℕ) : ℚ := if k ≤ 3 then 19/50 else if k ≤ 5 then 2/5 else 21/50
 def variableCount (k m : ℕ) : ℕ := (3*m+1)*(k+1)
 def vIndex (k : ℕ) (i j : ℕ) : ℕ := i*(k+1)+j
 def zIndex (k m : ℕ) (i j : ℕ) : ℕ := (m+1)*(k+1)+i*(k+1)+j
 def wIndex (k m : ℕ) (i j : ℕ) : ℕ := (2*m+1)*(k+1)+i*(k+1)+j

abbrev SparseRow := List (ℕ × ℚ) × ℚ

 def cellRows (k m : ℕ) (p : ℚ) (i j : ℕ) : List SparseRow :=
  let δ := (1-p)/(m : ℚ)
  let a := p+(i : ℚ)*δ
  let b := a+δ
  let v0 := vIndex k i j
  let v1 := vIndex k (i+1) j
  let z := zIndex k m i j
  let w := wIndex k m i j
  let η := ((j : ℚ)+1)/((k : ℚ)-j)
  [ ([(v0,1),(z,-1)],0), ([(z,1),(v1,-1)],0) ] ++
  (if j < k then [ ([(z,1),(zIndex k m i (j+1),-1)],0),
    ([(v0,1),(vIndex k i (j+1),-1)],0) ] else []) ++
  (if 0 < j then [ ([(z,-1),(zIndex k m i 0,(1-(j : ℚ)/k)^2)],-(j : ℚ)/k) ] else []) ++
  [ ([(v1,b/δ),(v0,-a/δ),(z,(j : ℚ)-2)] ++
      (if 0 < j then [(zIndex k m i (j-1),-(j : ℚ))] else []),0),
    ([(v1,b/δ),(v0,-a/δ),(z,(j : ℚ)-2+1/k),(w,-1/(k : ℚ))] ++
      (if 0 < j then [(zIndex k m i (j-1),-(j : ℚ))] else []),0) ] ++
  (if j < k then
    [ ([(wIndex k m i (j+1),-1),(z,-2*η)],-η),
      ([(wIndex k m i (j+1),-1),(z,-η*k)],-η*(1+(j : ℚ)*((k : ℚ)-1)/k)) ] ++
    (if 0 < j then
      [ ([(wIndex k m i (j+1),-1),(z,-η*k/((k : ℚ)-j)),(zIndex k m i 0,-η)],
          -η*(1+(j : ℚ)^2/((k : ℚ)*((k : ℚ)-j)))) ] else [])
    else [])

 def rows (k m : ℕ) (p : ℚ) : List SparseRow :=
  (List.range m).flatMap (fun i => (List.range (k+1)).flatMap (cellRows k m p i))

 def lowerBound (k m s : ℕ) : ℚ :=
  if s < (2*m+1)*(k+1) then ((s % (k+1) : ℕ) : ℚ)/k else 0
 def upperBound (k m s : ℕ) : ℚ := if s < (2*m+1)*(k+1) then 1 else k

noncomputable def rowValue (r : SparseRow) (x : ℕ → ℝ) : ℝ :=
  (r.1.map (fun a => (a.2 : ℝ)*x a.1)).sum

 def LPFeasible (k m : ℕ) (p : ℚ) (x : ℕ → ℝ) : Prop :=
  (∀ s < variableCount k m, (lowerBound k m s : ℝ) ≤ x s ∧ x s ≤ (upperBound k m s : ℝ)) ∧
  (∀ r ∈ rows k m p, rowValue r x ≤ (r.2 : ℝ))

noncomputable def cellLeft (p : ℝ) (m i : ℕ) : ℝ := p+(i : ℝ)*(1-p)/m
noncomputable def gCost (k m : ℕ) (p : ℝ) (i j : ℕ) : ℝ :=
  let a := cellLeft p m i
  let b := cellLeft p m (i+1)
  beta k j b / b * ∫ t in a..b, t*kernelG k p t
noncomputable def dCost (k m : ℕ) (p : ℝ) (i j : ℕ) : ℝ :=
  let a := cellLeft p m i
  let b := cellLeft p m (i+1)
  (1-p)/m * min (kernelD k p a * beta k j a) (kernelD k p b * beta k j b)

noncomputable def lpObjective (k m : ℕ) (p : ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range (k+1),
    (gCost k m p i j * x (vIndex k (i+1) j) + dCost k m p i j * x (wIndex k m i j))

noncomputable def trueCost (k m : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  lpObjective k m p (fun a => if a = s then 1 else 0)

 def rowCoefficient (r : SparseRow) (s : ℕ) : ℚ :=
  (r.1.map (fun a => if a.1 = s then a.2 else 0)).sum

 def residual (k m : ℕ) (p : ℚ) (c : Fin (variableCount k m) → ℚ)
    (y : Fin (rows k m p).length → ℚ) (s : Fin (variableCount k m)) : ℚ :=
  c s + ∑ r, y r * rowCoefficient ((rows k m p).get r) s

 def dualBound (k m : ℕ) (p : ℚ) (c : Fin (variableCount k m) → ℚ)
    (y : Fin (rows k m p).length → ℚ) : ℚ :=
  -(∑ r, y r * ((rows k m p).get r).2) + ∑ s : Fin (variableCount k m),
    min (residual k m p c y s * lowerBound k m s) (residual k m p c y s * upperBound k m s)

noncomputable def profileVector {n : ℕ} (k m : ℕ) (p : ℝ) (f : Objective n)
    (O : Finset (Fin n)) (s : ℕ) : ℝ :=
  let j := s % (k+1)
  if s < (m+1)*(k+1) then gProfile k f O j (cellLeft p m (s/(k+1)))
  else if s < (2*m+1)*(k+1) then
    let i := (s-(m+1)*(k+1))/(k+1)
    (∫ t in cellLeft p m i..cellLeft p m (i+1), gProfile k f O j t)/((1-p)/m)
  else
    let i := (s-(2*m+1)*(k+1))/(k+1)
    (∫ t in cellLeft p m i..cellLeft p m (i+1), dProfile k f O j t)/((1-p)/m)

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Statements -/
section
/-! Statement layer for W7. Definitions of propositions do not assert their
truth. The appendix normalizes f(∅)=0 in the master/profile arguments; the final
uniform guarantee below is for the original unnormalized objectives. -/
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

/-- `mon:sec:prefix`: “Draw X ~ Bin(n,p) and reject the first X arrivals.
Afterwards, accept each candidate while fewer than k elements have been accepted.”
The implementation is `policy` with seed law `law`; locality is enforced by Policy. -/
def OnlineAlgorithm : Prop :=
  ∀ (n k : ℕ) (p : Set.Icc (0 : ℝ) 1),
    Admissible (law n p) (policy n k) k ∧
      ∀ (f : Objective n) (X : ℕ) (π : Equiv.Perm (Fin n)),
        (output (policy n k) k f X π).card ≤ k

/-- `mon:lem:master`, k=1: “E f(A) ≥ p ln(1/p) OPT.” -/
def SingleChoiceMaster : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (p : Set.Icc (0 : ℝ) 1), 0 < (p : ℝ) → (p : ℝ) < 1 →
    ∀ f : Objective n, Normalized f → Nonnegative f → MonotoneObjective f → Submodular f →
      (p : ℝ) * Real.log (1/(p : ℝ)) * optimum 1 f ≤
        expectedValue (law n p) (policy n 1) 1 f

/-- `mon:lem:master`, k≥2: “E f(A) ≥ ∫[p,1] (K_G G + K_D D).” -/
def MasterBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k ≤ n → ∀ (p : Set.Icc (0 : ℝ) 1),
    0 < (p : ℝ) → (p : ℝ) < 1 →
    ∀ f : Objective n, Normalized f → Nonnegative f → MonotoneObjective f → Submodular f →
      (∫ t in (p : ℝ)..1, (kernelG k p t * G k f t + kernelD k p t * D k f t)) ≤
        expectedValue (law n p) (policy n k) k f

/-- The four profile inequalities of `mon:lem:profiles`, with the j=-1 term
omitted by an explicit conditional. Monotonicity in t and j is included. -/
def ProfileConditions (k : ℕ) (g d : ℕ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ k,
    (j : ℝ)/k ≤ g j t ∧ g j t ≤ 1 ∧ 0 ≤ d j t ∧ d j t ≤ k) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, g k t = 1) ∧
  (∀ j ≤ k, MonotoneOn (g j) (Set.Icc (0 : ℝ) 1)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j < k, g j t ≤ g (j+1) t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ k, ∀ q α : ℝ,
    ((q = 0 ∧ α = 1) ∨ (q = 1/k ∧ α = 1-1/k)) →
    t * deriv (g j) t + ((j : ℝ)-α)*g j t -
      (if j = 0 then 0 else (j : ℝ)*g (j-1) t) - q*d j t ≤ 0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ k,
    (j : ℝ)/k + (1-(j : ℝ)/k)^2*g 0 t ≤ g j t) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j < k,
    let η := ((j : ℝ)+1)/((k : ℝ)-j)
    η*(1-2*g j t) ≤ d (j+1) t ∧
    η*(1+(j : ℝ)*((k : ℝ)-1)/k-(k : ℝ)*g j t) ≤ d (j+1) t ∧
    η*(1+(j : ℝ)^2/((k : ℝ)*((k : ℝ)-j))-
      (k : ℝ)/((k : ℝ)-j)*g j t-g 0 t) ≤ d (j+1) t)

/-- `mon:lem:profiles`: all four stated profile bounds for the actual finite
Bernoulli/uniform-subset expectations, with OPT=1 as in the paper. -/
def ProfilesBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ k → k ≤ n → ∀ (f : Objective n) (O : Finset (Fin n)),
    Normalized f → Nonnegative f → MonotoneObjective f → Submodular f →
    IsOptimum k f O → O.card = k → f O = 1 →
    ProfileConditions k (gProfile k f O) (dProfile k f O)

/-- The conditioning identities immediately before `mon:lem:profiles`:
“G = ∑ β_j g_j and D = ∑ β_j D_j.” -/
def ProfileMixtures : Prop :=
  ∀ (n k : ℕ) (f : Objective n) (O : Finset (Fin n)), O.card = k →
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G k f t = ∑ j ∈ range (k+1), beta k j t * gProfile k f O j t ∧
      D k f t = ∑ j ∈ range (k+1), beta k j t * dProfile k f O j t

/-- `mon:thm`, k=1: “ρ₁=1/e”, uniformly in n≥1 and unnormalized f. -/
def SingleChoiceGuarantee : Prop :=
  ∃ hp : parameter 1 ∈ Set.Icc (0 : ℝ) 1,
    ∀ n : ℕ, 1 ≤ n → ∀ f : Objective n,
      Nonnegative f → MonotoneObjective f → Submodular f →
      Real.exp (-1) * optimum 1 f ≤
        expectedValue (law n ⟨parameter 1, hp⟩) (policy n 1) 1 f

/-- `mon:thm` and `mon:prop:lp`: “ExactPrefix(k,p_k) has ratio greater than
that value.” A uniform coefficient ρ above the table is chosen BEFORE n and f.
This avoids incorrectly asserting strict value inequality for f=0. -/
def FiniteBudgetGuarantee : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 21 →
    ∃ (hp : parameter k ∈ Set.Icc (0 : ℝ) 1) (ρ : ℝ), tableValue k < ρ ∧
      ∀ n : ℕ, k ≤ n → ∀ f : Objective n,
        Nonnegative f → MonotoneObjective f → Submodular f →
        ρ * optimum k f ≤
          expectedValue (law n ⟨parameter k, hp⟩) (policy n k) k f

/-- The linear relaxation preceding `mon:prop:lp`: the actual profile cell
values satisfy the rational constraints and its objective is bounded by the
master integral. This is the normalized OPT=1 statement of the paper. -/
def LinearRelaxation : Prop :=
  ∀ (n k m : ℕ), 2 ≤ k → k ≤ n → 0 < m → ∀ (p : ℚ), 0 < p → p < 1 →
    ∀ (f : Objective n) (O : Finset (Fin n)),
      Normalized f → Nonnegative f → MonotoneObjective f → Submodular f →
      IsOptimum k f O → O.card = k → f O = 1 →
      LPFeasible k m p (profileVector k m p f O) ∧
      lpObjective k m p (profileVector k m p f O) ≤
        ∫ t in (p : ℝ)..1, (kernelG k p t * G k f t + kernelD k p t * D k f t)

/-- `mon:prop:lp`: “For each 2≤k≤21, with m=100 cells, there is a vector y≥0
with entries in 10⁻¹⁸ Z whose lower bound exceeds ... ρ_k.” Rational c must be
proved below the TRUE integral/endpoint objective, so numeric verification
alone cannot silently stand in for the logarithm and kernel enclosure proofs. -/
def LPCertificates : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 21 →
    ∃ (c : Fin (variableCount k 100) → ℚ)
      (y : Fin (rows k 100 (rationalParameter k)).length → ℚ),
      (∀ r, 0 ≤ y r ∧ ∃ z : ℤ, y r = (z : ℚ)/(10^18 : ℚ)) ∧
      (∀ s, (c s : ℝ) ≤ trueCost k 100 (rationalParameter k) s) ∧
      tableValue k < (dualBound k 100 (rationalParameter k) c y : ℝ)

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.ProfileMixture -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem bernoulliAverage_union {n : ℕ} (t : ℝ) (A B : Finset (Fin n)) (hd : Disjoint A B)
    (ψ : Finset (Fin n) → ℝ) :
    bernoulliAverage t (A ∪ B) ψ = bernoulliAverage t A (fun R =>
      bernoulliAverage t B (fun I => ψ (R ∪ I))) := by
  induction A using Finset.induction_on generalizing ψ with
  | empty => simp [bernoulliAverage_empty]
  | @insert e A he ih =>
    have heB : e ∉ B := fun h => disjoint_left.mp hd (mem_insert_self _ _) h
    have hAB : Disjoint A B := hd.mono_left (subset_insert _ _)
    have heAB : e ∉ A ∪ B := by simp [he, heB]
    rw [insert_union, bernoulliAverage_insert t (A ∪ B) e heAB,
      bernoulliAverage_insert t A e he, ih hAB ψ, ih hAB (fun R => ψ (insert e R))]
    simp only [insert_union]

 theorem bernoulliAverage_card {n : ℕ} (t : ℝ) (O : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) :
    bernoulliAverage t O ψ = ∑ j ∈ range (O.card+1), beta O.card j t * subsetAverage O j ψ := by
  unfold bernoulliAverage
  rw [sum_powerset]
  apply sum_congr rfl
  intro j hj
  have hjO : j ≤ O.card := Nat.le_of_lt_succ (mem_range.mp hj)
  have hc : (O.card.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjO).ne'
  have heq : (∑ I ∈ O.powersetCard j, t^I.card*(1-t)^(O.card-I.card)*ψ I) =
      t^j*(1-t)^(O.card-j)*∑ I ∈ O.powersetCard j, ψ I := by
    rw [mul_sum]
    exact sum_congr rfl (fun I hI => by rw [(mem_powersetCard.mp hI).2])
  rw [heq]
  simp only [beta, subsetAverage, card_powersetCard]
  field_simp

 theorem bernoulliAverage_sum {n : ℕ} {ι : Type*} (t : ℝ) (S : Finset (Fin n))
    (J : Finset ι) (F : ι → Finset (Fin n) → ℝ) :
    bernoulliAverage t S (fun R => ∑ j ∈ J, F j R) = ∑ j ∈ J, bernoulliAverage t S (F j) := by
  simp only [bernoulliAverage, mul_sum]
  rw [sum_comm]

 theorem bernoulli_profile_mixture {n : ℕ} (O : Finset (Fin n))
    (ψ : Finset (Fin n) → ℝ) (t : ℝ) :
    bernoulliAverage t univ ψ = ∑ j ∈ range (O.card+1), beta O.card j t * profileAverage O j t ψ := by
  have hu : (univ \ O) ∪ O = univ := sdiff_union_of_subset (subset_univ O)
  rw [← hu, bernoulliAverage_union t (univ \ O) O disjoint_sdiff_self_left]
  have hin : (fun R : Finset (Fin n) => bernoulliAverage t O (fun I => ψ (R ∪ I))) =
      (fun R => ∑ j ∈ range (O.card+1), beta O.card j t * subsetAverage O j (fun I => ψ (R ∪ I))) := by
    funext R
    exact bernoulliAverage_card t O (fun I => ψ (R ∪ I))
  rw [hin, bernoulliAverage_sum]
  apply sum_congr rfl
  intro j _
  rw [bernoulliAverage_mul, ← profileAverage_swap]

/-- Exact G and D profile mixtures stated immediately before `mon:lem:profiles`. -/
 theorem profileMixtures : ProfileMixtures := by
  intro n k f O hcard t _
  constructor
  · simpa only [G, gProfile, hcard] using bernoulli_profile_mixture O (prefixValue k f) t
  · simpa only [D, dProfile, hcard] using bernoulli_profile_mixture O (totalMarginal k f) t

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.DiscreteRecurrence -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def candidateMean (n k r : ℕ) (f : Objective n) (j : ℕ) : ℝ :=
  permutationAverage (fun π => f (firstCandidates k r f (cutoffSet π j) (cutoffFuture π j)))

noncomputable def unionMean (n k r : ℕ) (f : Objective n) (j : ℕ) : ℝ :=
  permutationAverage (fun π => f (optimizer k f (cutoffSet π j) ∪
    firstCandidates k r f (cutoffSet π j) (cutoffFuture π j)))

noncomputable def potentialMean (n k : ℕ) (f : Objective n) (j : ℕ) : ℝ :=
  permutationAverage (fun π => oneCandidateGain k f (cutoffSet π j) (cutoffFuture π j))

 theorem candidateMean_eq_cutoffValue (n k r : ℕ) (f : Objective n) (j : ℕ) (hj : j ≤ n) :
    candidateMean n k r f j = cutoffValue n k r f j := by
  unfold candidateMean cutoffValue permutationAverage
  congr 1
  apply sum_congr rfl
  intro π _
  rw [output_firstCandidates k r f π j hj]

 theorem cutoffSet_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : cutoffSet π 0 = ∅ := by
  ext e
  simp [mem_cutoffSet]

 theorem cutoff_average_difference {n : ℕ} (j : ℕ) (hj : j ≤ n)
    (F : Finset (Fin n) → List (Fin n) → ℝ) :
    permutationAverage (fun π => ∑ e ∈ cutoffSet π j,
      (F ((cutoffSet π j).erase e) (e::cutoffFuture π j)-F (cutoffSet π j) (cutoffFuture π j))) =
      (j : ℝ)*(permutationAverage (fun π => F (cutoffSet π (j-1)) (cutoffFuture π (j-1)))-
        permutationAverage (fun π => F (cutoffSet π j) (cutoffFuture π j))) := by
  cases j with
  | zero => simp [cutoffSet_zero, permutationAverage_const]
  | succ q =>
    have hq : q < n := hj
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, cutoffSet_card _ _ hj,
      permutationAverage_sub, permutationAverage_mul]
    rw [cutoff_average_delete (⟨q,hq⟩ : Fin n) F]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

 theorem candidateMean_recurrence (n k r : ℕ) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (j : ℕ) (hj : j ≤ n) :
    unionMean n k r f j-candidateMean n k r f j+
      (k : ℝ)*(candidateMean n k r f j-candidateMean n k (r+1) f j) ≤
      (j : ℝ)*(candidateMean n k (r+1) f (j-1)-candidateMean n k (r+1) f j) := by
  have h := permutationAverage_mono _ _ (fun π =>
    later_candidate_pathwise k r f hf hm (cutoffSet π j) (cutoffFuture π j))
  rw [cutoff_average_difference j hj (fun S l => f (firstCandidates k (r+1) f S l))] at h
  simpa only [permutationAverage_add, permutationAverage_sub, permutationAverage_mul,
    candidateMean, unionMean] using h

 theorem potentialMean_recurrence (n k : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (j : ℕ) (hj : j ≤ n) :
    subsetAverage univ j (totalMarginal k f)-(k : ℝ)*potentialMean n k f j ≤
      (j : ℝ)*(potentialMean n k f (j-1)-potentialMean n k f j) := by
  have h := permutationAverage_mono _ _ (fun π =>
    first_candidate_potential_pathwise k f hm (cutoffSet π j) (cutoffFuture π j))
  rw [cutoff_average_difference j hj, permutationAverage_sub, permutationAverage_mul,
    uniform_prefix_average j hj] at h
  exact h

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.MixedCurves -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

noncomputable def mixedCutoff (n : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  bernoulliAverage t (univ : Finset (Fin n)) (fun R => a R.card)

noncomputable def unionCurve (n k r : ℕ) (f : Objective n) : ℝ → ℝ :=
  mixedCutoff n (unionMean n k r f)

noncomputable def potentialCurve (n k : ℕ) (f : Objective n) : ℝ → ℝ :=
  mixedCutoff n (potentialMean n k f)

 theorem mixedCutoff_differentiable (n : ℕ) (a : ℕ → ℝ) :
    Differentiable ℝ (mixedCutoff n a) := differentiable_bernoulliAverage univ _

 theorem mixedCutoff_derivative (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    t*deriv (mixedCutoff n a) t = bernoulliAverage t (univ : Finset (Fin n))
      (fun R => (R.card : ℝ)*(a R.card-a (R.card-1))) := by
  unfold mixedCutoff
  rw [bernoulli_derivative]
  apply bernoulliAverage_congr
  intro R _
  unfold setLoss
  calc
    _ = ∑ _e ∈ R, (a R.card-a (R.card-1)) :=
      sum_congr rfl (fun e he => by dsimp only; rw [card_erase_of_mem he])
    _ = _ := by simp only [sum_const, nsmul_eq_mul]

 theorem mixedCutoff_negative_derivative (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    bernoulliAverage t (univ : Finset (Fin n))
      (fun R => (R.card : ℝ)*(a (R.card-1)-a R.card)) = -t*deriv (mixedCutoff n a) t := by
  rw [neg_mul, mixedCutoff_derivative]
  have h := bernoulliAverage_sub t (univ : Finset (Fin n)) (fun _ => 0)
    (fun R => (R.card : ℝ)*(a R.card-a (R.card-1)))
  simp only [bernoulliAverage_const, zero_sub] at h
  rw [← h]
  apply bernoulliAverage_congr
  intro R _
  ring

 theorem mixed_candidateMean (n k r : ℕ) (f : Objective n) :
    mixedCutoff n (candidateMean n k r f) = cutoffCurve n k r f := by
  funext t
  apply bernoulliAverage_congr
  intro R _
  exact candidateMean_eq_cutoffValue n k r f R.card (by simpa using card_le_card (subset_univ R))

 theorem mixed_subsetAverage (n : ℕ) (ψ : Finset (Fin n) → ℝ) (t : ℝ) :
    mixedCutoff n (fun j => subsetAverage univ j ψ) t = bernoulliAverage t univ ψ := by
  rw [mixedCutoff, bernoulli_card_average (n := n) t (fun j => subsetAverage univ j ψ), bernoulliAverage_card]
  simp only [card_univ, Fintype.card_fin, beta]

 theorem unionCurve_zero (n k : ℕ) (f : Objective n) (t : ℝ) :
    unionCurve n k 0 f t = G k f t := by
  unfold unionCurve mixedCutoff
  have he (R : Finset (Fin n)) : unionMean n k 0 f R.card = subsetAverage univ R.card (prefixValue k f) := by
    simp only [unionMean, firstCandidates, List.take_zero, List.toFinset_nil, union_empty]
    exact uniform_prefix_average R.card (by simpa using card_le_card (subset_univ R)) (prefixValue k f)
  simp_rw [he]
  exact mixed_subsetAverage n (prefixValue k f) t

 theorem candidateMean_zero (n k : ℕ) (f : Objective n) (j : ℕ) :
    candidateMean n k 0 f j = f ∅ := by
  simp [candidateMean, firstCandidates, permutationAverage_const]

 theorem cutoffCurve_zero (n k : ℕ) (f : Objective n) (t : ℝ) :
    cutoffCurve n k 0 f t = f ∅ := by
  rw [← mixed_candidateMean]
  simp [mixedCutoff, candidateMean_zero, bernoulliAverage_const]

 theorem cutoffCurve_differential (n k r : ℕ) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    unionCurve n k r f t-cutoffCurve n k r f t+
      (k : ℝ)*(cutoffCurve n k r f t-cutoffCurve n k (r+1) f t) ≤
      -t*deriv (cutoffCurve n k (r+1) f) t := by
  have h := bernoulliAverage_mono t ht (univ : Finset (Fin n)) _ _ (fun R _ =>
    candidateMean_recurrence n k r f hf hm R.card (by simpa using card_le_card (subset_univ R)))
  rw [mixedCutoff_negative_derivative] at h
  simp only [bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_mul] at h
  change unionCurve n k r f t-mixedCutoff n (candidateMean n k r f) t+
    (k : ℝ)*(mixedCutoff n (candidateMean n k r f) t-mixedCutoff n (candidateMean n k (r+1) f) t) ≤ _ at h
  simpa only [mixed_candidateMean] using h

 theorem potentialCurve_differential (n k : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    D k f t-(k : ℝ)*potentialCurve n k f t ≤ -t*deriv (potentialCurve n k f) t := by
  have h := bernoulliAverage_mono t ht (univ : Finset (Fin n)) _ _ (fun R _ =>
    potentialMean_recurrence n k f hm R.card (by simpa using card_le_card (subset_univ R)))
  rw [mixedCutoff_negative_derivative, bernoulliAverage_sub, bernoulliAverage_mul] at h
  change mixedCutoff n (fun j => subsetAverage univ j (totalMarginal k f)) t-
    (k : ℝ)*potentialCurve n k f t ≤ _ at h
  rw [mixed_subsetAverage] at h
  exact h

 theorem bernoulliAverage_one {n : ℕ} (S : Finset (Fin n)) (ψ : Finset (Fin n) → ℝ) :
    bernoulliAverage 1 S ψ = ψ S := by
  induction S using Finset.induction_on generalizing ψ with
  | empty => exact bernoulliAverage_empty 1 ψ
  | @insert e S he ih => simp [bernoulliAverage_insert, he, ih]

 theorem cutoffFuture_full {n : ℕ} (π : Equiv.Perm (Fin n)) : cutoffFuture π n = [] := by
  simp [cutoffFuture_eq_drop]

 theorem cutoffCurve_one (n k r : ℕ) (f : Objective n) : cutoffCurve n k r f 1 = f ∅ := by
  rw [← mixed_candidateMean]
  simp [mixedCutoff, bernoulliAverage_one, candidateMean, cutoffFuture_full,
    firstCandidates, candidates, permutationAverage_const]

 theorem unionMean_mono (n k r s : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (hrs : r ≤ s) (j : ℕ) :
    unionMean n k r f j ≤ unionMean n k s f j := by
  apply permutationAverage_mono
  intro π
  apply hm _ _ (union_subset_union (Subset.refl _) ?_)
  intro e he
  exact List.mem_toFinset.mpr ((List.take_subset_take_left _ hrs) (List.mem_toFinset.mp he))

 theorem unionMean_one (n k : ℕ) (f : Objective n) (j : ℕ) (hj : j ≤ n) :
    unionMean n k 1 f j = subsetAverage univ j (prefixValue k f)+potentialMean n k f j := by
  rw [← uniform_prefix_average j hj]
  unfold unionMean potentialMean
  rw [← permutationAverage_add]
  apply permutationAverage_congr
  intro π
  unfold oneCandidateGain
  ring

 theorem unionCurve_lower (n k r : ℕ) (f : Objective n)
    (hm : MonotoneObjective f) (hr : 1 ≤ r) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G k f t+potentialCurve n k f t ≤ unionCurve n k r f t := by
  have h := bernoulliAverage_mono t ht (univ : Finset (Fin n)) _ _
    (fun R _ => unionMean_mono n k 1 r f hm hr R.card)
  have he (R : Finset (Fin n)) := unionMean_one n k f R.card
    (by simpa using card_le_card (subset_univ R))
  simp_rw [he] at h
  rw [bernoulliAverage_add] at h
  change mixedCutoff n (fun j => subsetAverage univ j (prefixValue k f)) t+
    potentialCurve n k f t ≤ unionCurve n k r f t at h
  rw [mixed_subsetAverage] at h
  exact h

 theorem potentialCurve_one (n k : ℕ) (f : Objective n) : potentialCurve n k f 1 = 0 := by
  simp [potentialCurve, mixedCutoff, bernoulliAverage_one, potentialMean,
    oneCandidateGain, cutoffFuture_full, firstCandidates, candidates, prefixValue,
    permutationAverage_const]

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Online -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

 theorem onlineAlgorithm : OnlineAlgorithm := by
  intro n k p
  exact ⟨admissible n k p, feasible_output n k⟩

/-- The k=1 coefficient in `mon:lem:master` at the stated p=1/e. This is
coefficient arithmetic only; it does not assert the unproved master inequality. -/
 theorem singleChoiceCoefficient :
    Real.exp (-1) * Real.log (1 / Real.exp (-1)) = Real.exp (-1) := by
  rw [one_div, Real.log_inv, Real.log_exp]
  ring

 theorem parameter_mem (k : ℕ) : parameter k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold parameter
  split_ifs
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
  all_goals norm_num

 theorem parameter_pos (k : ℕ) : 0 < parameter k := by
  unfold parameter
  split_ifs
  · exact Real.exp_pos _
  all_goals norm_num

 theorem parameter_lt_one (k : ℕ) : parameter k < 1 := by
  unfold parameter
  split_ifs
  · exact Real.exp_lt_one_iff.mpr (by norm_num)
  all_goals norm_num

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.Normalization -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset MeasureTheory

 theorem key_shift_le {n : ℕ} (f : Objective n) (c : ℝ) (S T : Finset (Fin n)) :
    key (fun U => f U-c) S ≤ key (fun U => f U-c) T ↔ key f S ≤ key f T := by
  simp [key, Prod.Lex.toLex_le_toLex]

 theorem optimizer_shift {n : ℕ} (k : ℕ) (f : Objective n) (c : ℝ) (S : Finset (Fin n)) :
    optimizer k (fun U => f U-c) S = optimizer k f S := by
  apply key_injective f
  apply le_antisymm
  · exact (optimizer_spec k f S).2 _ (optimizer_spec k (fun U => f U-c) S).1
  · exact (key_shift_le f c _ _).mp ((optimizer_spec k (fun U => f U-c) S).2 _
      (optimizer_spec k f S).1)

 theorem output_shift {n : ℕ} (k : ℕ) (f : Objective n) (c : ℝ) (X : ℕ)
    (π : Equiv.Perm (Fin n)) :
    output (policy n k) k (fun U => f U-c) X π = output (policy n k) k f X π := by
  have ha : advance (policy n k) k (fun U => f U-c) = advance (policy n k) k f := by
    funext s e
    simp only [advance, policy]
    simp only [observed_optimizer k (fun U => f U-c), observed_optimizer k f, optimizer_shift]
  unfold output runList
  rw [ha]
  rfl

 theorem optimum_shift {n : ℕ} (k : ℕ) (f : Objective n) (c : ℝ) :
    optimum k (fun U => f U-c) = optimum k f-c := by
  rw [← prefixValue_univ, ← prefixValue_univ]
  simp only [prefixValue, optimizer_shift]

 theorem expectedValue_shift {n : ℕ} (k : ℕ) (f : Objective n) (c : ℝ)
    (p : Set.Icc (0 : ℝ) 1) :
    expectedValue (law n p) (policy n k) k (fun U => f U-c) =
      expectedValue (law n p) (policy n k) k f-c := by
  unfold expectedValue
  simp only [output_shift]
  have hi (π : Equiv.Perm (Fin n)) := admissible n k p f π
  simp_rw [integral_sub (hi _) (integrable_const c), integral_const,
    probReal_univ, one_smul]
  rw [sum_sub_distrib, mul_sub, sum_const, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  rw [card_univ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

 theorem normalized_objective {n : ℕ} (f : Objective n) (hm : MonotoneObjective f)
    (hf : Submodular f) :
    Normalized (fun U => f U-f ∅) ∧ Nonnegative (fun U => f U-f ∅) ∧
      MonotoneObjective (fun U => f U-f ∅) ∧ Submodular (fun U => f U-f ∅) := by
  refine ⟨sub_self _, fun U => sub_nonneg.mpr (hm _ _ (empty_subset _)), ?_, ?_⟩
  · intro A B hAB
    exact sub_le_sub_right (hm A B hAB) _
  · intro A B
    have h := hf A B
    linarith

/-- Conditional assembly only: the master inequality remains a named premise. -/
 theorem singleChoice_of_master (hmaster : SingleChoiceMaster) : SingleChoiceGuarantee := by
  refine ⟨parameter_mem 1, ?_⟩
  intro n hn f hnn hm hf
  let p : Set.Icc (0 : ℝ) 1 := ⟨parameter 1, parameter_mem 1⟩
  have hnorm := normalized_objective f hm hf
  have h := hmaster n hn p (parameter_pos 1) (parameter_lt_one 1)
    (fun U => f U-f ∅) hnorm.1 hnorm.2.1 hnorm.2.2.1 hnorm.2.2.2
  rw [optimum_shift, expectedValue_shift] at h
  have hp : (p : ℝ) = Real.exp (-1) := by simp [p, parameter]
  rw [hp, singleChoiceCoefficient] at h
  have hcoef : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hzero := hnn ∅
  change Real.exp (-1)*optimum 1 f ≤ expectedValue (law n p) (policy n 1) 1 f
  nlinarith

end SubmodularSecretary.ExactPrefix
end

/-! ## ExactPrefix.SingleChoice -/
section
namespace SubmodularSecretary.ExactPrefix
open Finset

 theorem singleChoice_differential (n : ℕ) (f : Objective n)
    (hf : Submodular f) (hm : MonotoneObjective f) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t*deriv (cutoffCurve n 1 1 f) t-cutoffCurve n 1 1 f t ≤ -G 1 f t := by
  have h := cutoffCurve_differential n 1 0 f hf hm t ht
  rw [unionCurve_zero] at h
  norm_num only [Nat.cast_one, one_mul, Nat.zero_add] at h
  linarith

/-- `mon:lem:master`, the k=1 bound for the actual online Policy. -/
 theorem singleChoiceMaster : SingleChoiceMaster := by
  intro n hn p hp hp1 f h0 hnn hm hf
  let F := cutoffCurve n 1 1 f
  let C := optimum 1 f
  have hd : Differentiable ℝ F := cutoffCurve_differentiable n 1 1 f
  have hanti : AntitoneOn (fun t => F t/t+C*Real.log t) (Set.Ioc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    · intro t ht
      exact (((hd t).continuousAt.div continuousAt_id (ne_of_gt ht.1)).add
        ((Real.continuousAt_log (ne_of_gt ht.1)).const_mul C)).continuousWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
      exact (((hd t).div differentiableAt_id (ne_of_gt ht'.1)).add
        ((Real.differentiableAt_log (ne_of_gt ht'.1)).const_mul C)).differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := interior_subset ht
      have ht0 := ne_of_gt ht'.1
      have hdiff := singleChoice_differential n f hf hm t ⟨ht'.1.le, ht'.2⟩
      have hG := G_lower 1 f hf h0 t ⟨ht'.1.le, ht'.2⟩
      have hder : deriv (fun u => F u/u+C*Real.log u) t =
          (t*deriv F t-F t+t*C)/t^2 := by
        have he : deriv (fun u => F u/u+C*Real.log u) t =
            (deriv F t*t-F t*1)/t^2+C*t⁻¹ :=
          (((hd t).hasDerivAt.div (hasDerivAt_id t) ht0).add
            ((Real.hasDerivAt_log ht0).const_mul C)).deriv
        rw [he]
        field_simp <;> ring
      rw [hder]
      apply div_nonpos_of_nonpos_of_nonneg
      · change t*deriv F t-F t ≤ -G 1 f t at hdiff
        change t*C ≤ G 1 f t at hG
        linarith
      · positivity
  have hbound := hanti ⟨hp, hp1.le⟩ ⟨by norm_num, le_rfl⟩ hp1.le
  have hF1 : F 1 = 0 := by simpa [F, cutoffCurve_one] using (show f ∅ = 0 from h0)
  simp only [hF1, zero_div, Real.log_one, mul_zero, add_zero] at hbound
  have hquot : -C*Real.log (p : ℝ) ≤ F p/(p : ℝ) := by linarith
  have hmul := (le_div_iff₀ hp).mp hquot
  rw [← cutoffCurve_eq_expected]
  change (p : ℝ)*Real.log (1/(p : ℝ))*C ≤ F p
  calc
    _ = (-C*Real.log (p : ℝ))*(p : ℝ) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hp), Real.log_one]
      ring
    _ ≤ _ := hmul

/-- `mon:thm`, k=1, including unnormalized nonnegative monotone objectives. -/
 theorem singleChoiceGuarantee : SingleChoiceGuarantee :=
  singleChoice_of_master singleChoiceMaster

end SubmodularSecretary.ExactPrefix
end

/-! ## Paper.ExactPrefix -/
section
namespace SubmodularSecretary.Paper
open MeasureTheory

noncomputable def prefixStrategy (k n : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    MonotoneSettled.Strategy k n where
  Seed := ℕ
  measurableSpace := inferInstance
  law := ExactPrefix.law n p
  probability := inferInstance
  policy := ExactPrefix.policy n k
  admissible := ExactPrefix.admissible n k p

/-- The k=1 lower bound uses only standard axioms; no finite LP certificate. -/
theorem singleChoiceAchievable : MonotoneSettled.Achievable 1 (Real.exp (-1)) := by
  obtain ⟨hp, h⟩ := ExactPrefix.singleChoiceGuarantee
  refine ⟨fun n => prefixStrategy 1 n ⟨_, hp⟩, ?_⟩
  intro n hn f hf hs hm
  exact h n hn f hf hm hs

end SubmodularSecretary.Paper
end
