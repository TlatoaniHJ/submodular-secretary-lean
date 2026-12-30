import SubmodularSecretary.Block
import SubmodularSecretary.Cardinality
import SubmodularSecretary.FanModel
import SubmodularSecretary.Pricing
import SubmodularSecretary.Shared

/-! ## Transfer.PredictableSampling -/
section
/-! Predictable sampling without replacement. This isolates the finite
probability estimate in `lem:invisible`. The link from the actual restricted
oracle to these prefix-based decisions remains a separate proof obligation. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Conditional centering against a decision depending only on the revealed
prefix. The next hidden label is not available to the decision. -/
theorem predictable_centered_step {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) (j : Fin n) (D : List (Fin n) → ℝ)
    (hD : ∀ l, 0 ≤ D l ∧ D l ≤ 1) :
    permutationAverage (fun π => z (π j) * D (arrivalPrefix π j.val)) ≤
      Real.sqrt (((n-j.val : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2)) / (n-j.val : ℕ) := by
  have h := permutation_next_average j (fun l i => z i * D l)
  have he (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ arrivalRemaining π j.val, z i * D (arrivalPrefix π j.val)) =
        remainingSum z π j.val * D (arrivalPrefix π j.val) := by
    rw [← sum_mul]; rfl
  simp_rw [he] at h
  have hb : permutationAverage (fun π => remainingSum z π j.val * D (arrivalPrefix π j.val)) ≤
      permutationAverage (fun π => |remainingSum z π j.val|) := by
    apply permutationAverage_mono
    intro π
    obtain ⟨h0,h1⟩ := hD (arrivalPrefix π j.val)
    by_cases hp : 0 ≤ remainingSum z π j.val
    · rw [abs_of_nonneg hp]
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hp)]
      nlinarith
  have hmoment := remaining_absolute_moment hn z hz j.val j.isLt
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < n-j.val by omega))).mpr
  rw [mul_comm, h]
  exact hb.trans hmoment

/-- Summed fluctuation is at most twice the square root of population energy. -/
theorem predictable_centered_sum {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) (D : Fin n → List (Fin n) → ℝ)
    (hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) :
    permutationAverage (fun π => ∑ j : Fin n, z (π j) * D j (arrivalPrefix π j.val)) ≤
      2 * Real.sqrt (∑ i, (z i)^2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hV : 0 ≤ ∑ i, (z i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hfactor (j : Fin n) :
      Real.sqrt (((n-j.val : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2)) / (n-j.val : ℕ) =
        Real.sqrt ((∑ i, (z i)^2)/(n : ℝ)) / Real.sqrt (n-j.val : ℕ) := by
    have hr : (0 : ℝ) < (n-j.val : ℕ) := by exact_mod_cast (show 0 < n-j.val by omega)
    have hsr : 0 < Real.sqrt (n-j.val : ℕ) := Real.sqrt_pos.mpr hr
    rw [show ((n-j.val : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2) =
      ((n-j.val : ℕ) : ℝ)*((∑ i, (z i)^2)/(n : ℝ)) by ring]
    rw [Real.sqrt_mul hr.le]
    apply (div_eq_div_iff (ne_of_gt hr) hsr.ne').mpr
    calc
      _ = Real.sqrt ((∑ i, (z i)^2)/(n : ℝ)) * (Real.sqrt (n-j.val : ℕ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]
  rw [permutationAverage_sum]
  calc
    _ ≤ ∑ j : Fin n, Real.sqrt ((∑ i, (z i)^2)/(n : ℝ)) / Real.sqrt (n-j.val : ℕ) := by
      apply sum_le_sum
      intro j _
      exact (predictable_centered_step hn z hz j (D j) (hD j)).trans_eq (hfactor j)
    _ = Real.sqrt ((∑ i, (z i)^2)/(n : ℝ)) *
        ∑ j : Fin n, 1 / Real.sqrt (n-j.val : ℕ) := by
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ Real.sqrt ((∑ i, (z i)^2)/(n : ℝ)) * (2*Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverse_sqrt_remaining_sum n) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (∑ i, (z i)^2) := by
      rw [Real.sqrt_div hV]
      have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      field_simp

noncomputable def centeredIndicator {n : ℕ} (W : Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ W then 1 else 0) - (W.card : ℝ)/n

theorem centeredIndicator_sum {n : ℕ} (hn : 0 < n) (W : Finset (Fin n)) :
    (∑ i, centeredIndicator W i) = 0 := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [centeredIndicator, sum_sub_distrib]
  field_simp
  ring

theorem centeredIndicator_energy {n : ℕ} (hn : 0 < n) (W : Finset (Fin n)) :
    (∑ i, (centeredIndicator W i)^2) ≤ (W.card : ℝ) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he (i : Fin n) : (centeredIndicator W i)^2 =
      (if i ∈ W then (1 : ℝ) else 0) * (1-2*(W.card : ℝ)/n) + ((W.card : ℝ)/n)^2 := by
    by_cases hi : i ∈ W <;> simp [centeredIndicator, hi] <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = (W.card : ℝ) - (W.card : ℝ)^2 / n := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- An explicit finite form of the invisible-role estimate. X counts invisible
rejected target atoms. D is the deletion decision, made from the strict prefix;
Z is the actual number of rejected carriers. The only remaining execution
premises are the pointwise domination and at most s changed decisions. -/
theorem invisible_sampling_bound {n : ℕ} (hn : 0 < n) (W : Finset (Fin n))
    (D : Fin n → List (Fin n) → ℝ) (hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1)
    (X Z : Equiv.Perm (Fin n) → ℝ) (s : ℝ)
    (hX : ∀ π, X π ≤ ∑ j : Fin n, (if π j ∈ W then (1 : ℝ) else 0) *
      D j (arrivalPrefix π j.val))
    (hchange : ∀ π, (∑ j : Fin n, D j (arrivalPrefix π j.val)) ≤ Z π + s) :
    permutationAverage X ≤ (W.card : ℝ)/n * permutationAverage Z +
      (W.card : ℝ)/n*s + 2*Real.sqrt (W.card : ℝ) := by
  classical
  have hsplit (π : Equiv.Perm (Fin n)) :
      (∑ j : Fin n, (if π j ∈ W then (1 : ℝ) else 0) * D j (arrivalPrefix π j.val)) =
        (W.card : ℝ)/n * (∑ j : Fin n, D j (arrivalPrefix π j.val)) +
          ∑ j : Fin n, centeredIndicator W (π j) * D j (arrivalPrefix π j.val) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [centeredIndicator]
    ring
  have hb := predictable_centered_sum hn (centeredIndicator W) (centeredIndicator_sum hn W) D hD
  have hroot := Real.sqrt_le_sqrt (centeredIndicator_energy hn W)
  have hc := permutationAverage_mono hchange
  rw [permutationAverage_add, permutationAverage_const] at hc
  have hx := permutationAverage_mono hX
  simp_rw [hsplit] at hx
  rw [permutationAverage_add, permutationAverage_mul] at hx
  have hp : 0 ≤ (W.card : ℝ)/n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc hp]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PairSampling -/
section
/-! An expected absolute-deviation alternative to the simultaneous Hoeffding
union bound in the pair argument. A subsequent selection may depend on the
entire sample. The set whose sampling density is measured must be fixed before
sampling; the construction-to-conditioning bridge is not asserted here. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def remainingFraction {n : ℕ} (W : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) (j : ℕ) : ℝ :=
  ((arrivalRemaining π j ∩ W).card : ℝ) / (n-j : ℕ)

theorem remainingFraction_centered {n : ℕ} (W : Finset (Fin n))
    (π : Equiv.Perm (Fin n)) (j : ℕ) (hj : j < n) :
    remainingFraction W π j - (W.card : ℝ)/n =
      remainingSum (centeredIndicator W) π j / (n-j : ℕ) := by
  classical
  have hr : ((n-j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-j ≠ 0 by omega)
  unfold remainingFraction remainingSum centeredIndicator
  rw [sum_sub_distrib]
  simp only [sum_boole, filter_mem_eq_inter, sum_const, arrivalRemaining_card, nsmul_eq_mul]
  field_simp

theorem permutationAverage_div {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) (c : ℝ) :
    permutationAverage (fun π => X π/c) = permutationAverage X / c := by
  unfold permutationAverage
  rw [← sum_div]
  ring

/-- Uniform absolute sampling error, with replacement explicitly excluded by
the permutation model. The bound is dimension-free in the population size. -/
theorem remainingFraction_absolute_error {n : ℕ} (W : Finset (Fin n))
    (j : ℕ) (hj : j < n) :
    permutationAverage (fun π => |remainingFraction W π j - (W.card : ℝ)/n|) ≤
      1 / Real.sqrt (n-j : ℕ) := by
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < (n-j : ℕ) := by exact_mod_cast (show 0 < n-j by omega)
  have hsr : 0 < Real.sqrt (n-j : ℕ) := Real.sqrt_pos.mpr hr
  have hmoment := remaining_absolute_moment hn (centeredIndicator W) (centeredIndicator_sum hn W) j hj
  have henergy : (∑ i, (centeredIndicator W i)^2) ≤ (n : ℝ) :=
    (centeredIndicator_energy hn W).trans (by exact_mod_cast (show W.card ≤ n by simpa using card_le_univ W))
  have hscale : ((n-j : ℕ) : ℝ)/(n : ℝ) * (∑ i, (centeredIndicator W i)^2) ≤ (n-j : ℕ) := by
    have h := mul_le_mul_of_nonneg_left henergy (show 0 ≤ ((n-j : ℕ) : ℝ)/(n : ℝ) by positivity)
    simpa [div_mul_cancel₀ _ hnR.ne'] using h
  simp_rw [remainingFraction_centered W _ j hj, abs_div, abs_of_pos hr]
  rw [permutationAverage_div]
  calc
    _ ≤ Real.sqrt (n-j : ℕ) / (n-j : ℕ) :=
      div_le_div_of_nonneg_right (hmoment.trans (Real.sqrt_le_sqrt hscale)) hr.le
    _ = 1 / Real.sqrt (n-j : ℕ) := by
      apply (div_eq_div_iff hr.ne' hsr.ne').mpr
      nlinarith [Real.sq_sqrt hr.le]

/-- The pair owner can make its decision after observing the sample, and the
same expected loss bound still holds. This avoids a union bound over owners. -/
theorem selected_pair_sampling_loss {n : ℕ} (W : Finset (Fin n))
    (j : ℕ) (hj : j < n) (accept : Equiv.Perm (Fin n) → ℝ)
    (ha : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1) :
    permutationAverage (fun π => accept π * ((W.card : ℝ)/n - remainingFraction W π j)) ≤
      1 / Real.sqrt (n-j : ℕ) := by
  apply (permutationAverage_mono ?_).trans (remainingFraction_absolute_error W j hj)
  intro π
  obtain ⟨h0,h1⟩ := ha π
  by_cases h : 0 ≤ (W.card : ℝ)/n - remainingFraction W π j
  · rw [abs_sub_comm, abs_of_nonneg h]
    nlinarith
  · have hh : 0 ≤ remainingFraction W π j - (W.card : ℝ)/n := by linarith
    rw [abs_of_nonneg hh]
    nlinarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ExcludedSampling -/
section
/-! The deterministic correction when other bad roles have already occupied
some carriers. The pair sample is uniform in the remaining carrier pool. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Removing d population positions changes the relevant one-sided fraction
by at most d/(p+d). Here c are accepted remaining positions and b are
accepted removed positions. -/
theorem removed_fraction_loss {p d c b : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hb : b ≤ d) : (c+b)/(p+d)-c/p ≤ d/(p+d) := by
  have hpd : 0 < p+d := by linarith
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hpd).mpr
  have hcp : 0 ≤ c/p := div_nonneg hc hp.le
  have hcd := mul_nonneg hcp hd
  have he : (d/(p+d)+c/p)*(p+d) = c+(c/p)*d+d := by field_simp <;> ring
  rw [he]
  linarith

/-- Pair sampling error with excluded carriers and an owner decision allowed
to depend on the entire sample. `a` is the total number accepted before the
owner, and `b` is the number among excluded positions. -/
theorem selected_pair_sampling_with_exclusions {p ν : ℕ} (hp : 0 < p) (hpν : p ≤ ν)
    (W : Finset (Fin p)) (a b j : ℕ) (hj : j < p) (ha : a = W.card+b) (hb : b ≤ ν-p)
    (accept : Equiv.Perm (Fin p) → ℝ) (haccept : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1) :
    permutationAverage (fun π => accept π * ((a : ℝ)/ν - remainingFraction W π j)) ≤
      ((ν-p : ℕ) : ℝ)/ν + 1/Real.sqrt (p-j : ℕ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hp.trans_le hpν
  have hsum : (p : ℝ)+((ν-p : ℕ) : ℝ) = ν := by exact_mod_cast Nat.add_sub_of_le hpν
  have hcount : (a : ℝ) = (W.card : ℝ)+b := by exact_mod_cast ha
  have hbase : (a : ℝ)/ν-(W.card : ℝ)/p ≤ ((ν-p : ℕ) : ℝ)/ν := by
    have h := removed_fraction_loss hpR (Nat.cast_nonneg (ν-p))
      (Nat.cast_nonneg W.card) (by exact_mod_cast hb : (b : ℝ) ≤ (ν-p : ℕ))
    rwa [hsum, ← hcount] at h
  have hpoint (π : Equiv.Perm (Fin p)) :
      accept π*((a : ℝ)/ν-remainingFraction W π j) ≤ ((ν-p : ℕ) : ℝ)/ν +
        accept π*((W.card : ℝ)/p-remainingFraction W π j) := by
    have h₁ := mul_le_mul_of_nonneg_left hbase (haccept π).1
    have h₂ := mul_le_mul_of_nonneg_right (haccept π).2
      (show 0 ≤ ((ν-p : ℕ) : ℝ)/ν by positivity)
    nlinarith
  have havg := permutationAverage_mono hpoint
  rw [permutationAverage_add, permutationAverage_const] at havg
  have herr := selected_pair_sampling_loss W j hj accept haccept
  linarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.FinitePrior -/
section
/-! Finite product priors and permutation symmetrization. These identities
permit sampling arguments to condition on all other finite coordinates without
introducing a regular conditional probability construction. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def uniformAverage {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

 theorem uniformAverage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) : uniformAverage (fun x => f (e x)) = uniformAverage f := by
  unfold uniformAverage
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ _ (fun _ => rfl)]

 theorem uniformAverage_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAverage (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformAverage, hc]

 theorem uniformAverage_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformAverage f ≤ uniformAverage g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => h x)) (by positivity)

 theorem uniformAverage_prod {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ℝ) :
    uniformAverage f = uniformAverage (fun x => uniformAverage (fun y => f (x,y))) := by
  unfold uniformAverage
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
  rw [← mul_sum]
  ring

 theorem uniformAverage_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    uniformAverage (fun x => uniformAverage (f x)) =
      uniformAverage (fun y => uniformAverage (fun x => f x y)) := by
  unfold uniformAverage
  rw [← mul_sum, ← mul_sum, sum_comm]
  ring

/-- Holding all other coordinates fixed leaves a uniform permutation at i. -/
theorem uniformAverage_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] (i : ι) (f : (∀ j, β j) → ℝ) :
    uniformAverage f = uniformAverage (fun rest : ∀ j : {j // j ≠ i}, β j =>
      uniformAverage (fun x : β i => f ((Equiv.piSplitAt i β).symm (x,rest)))) := by
  rw [← uniformAverage_equiv (Equiv.piSplitAt i β).symm f, uniformAverage_prod]
  exact uniformAverage_comm _

 theorem uniformAverage_perm_right {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    uniformAverage (fun σ => f (σ*τ)) = uniformAverage f :=
  uniformAverage_equiv (Equiv.mulRight τ) f

/-- Averaging an additional internal role permutation does not change the
outer uniform prior. No freeness or injectivity of the internal map is needed. -/
theorem uniformAverage_symmetrize {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [Nonempty γ]
    (internal : γ → Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    uniformAverage (fun σ => uniformAverage (fun ρ => f (σ*internal ρ))) = uniformAverage f := by
  rw [uniformAverage_comm]
  simp only [uniformAverage_perm_right, uniformAverage_const]

 theorem uniformAverage_eq_permutationAverage {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    uniformAverage f = permutationAverage f := rfl

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PoolSampling -/
section
/-! Uniform pair sampling inside an explicitly enumerated role pool. The
internal permutation fixes every role outside that pool. The owner decision
may depend on the entire permutation. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def poolTwist {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (ρ : Equiv.Perm (Fin p)) : Equiv.Perm (Fin ν) :=
  Equiv.Perm.extendDomain ρ.symm E

 theorem poolTwist_fixed {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (ρ : Equiv.Perm (Fin p)) (r : Fin ν) (hr : r ∉ R) :
    poolTwist E ρ r = r := Equiv.Perm.extendDomain_apply_not_subtype _ _ hr

 theorem poolTwist_inverse_slot {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (ρ : Equiv.Perm (Fin p)) (i : Fin p) :
    (poolTwist E ρ).symm (E i).val = (E (ρ i)).val := by
  unfold poolTwist
  rw [Equiv.Perm.extendDomain_symm]
  exact Equiv.Perm.extendDomain_apply_image _ _ _

noncomputable def poolSampleRoles {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (j : ℕ) : Finset (Fin ν) :=
  (arrivalRemaining (Equiv.refl _) j).image (fun i => (E i).val)

 theorem arrivalRemaining_image {p : ℕ} (ρ : Equiv.Perm (Fin p)) (j : ℕ) :
    (arrivalRemaining (Equiv.refl _) j).image ρ = arrivalRemaining ρ j := by
  ext r
  simp only [mem_image, mem_arrivalRemaining, Equiv.refl_symm, Equiv.refl_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa only [Equiv.symm_apply_apply] using hi
  · intro h
    exact ⟨ρ.symm r,h,ρ.apply_symm_apply r⟩

/-- Actual carrier set of the chosen role group after the internal twist. -/
theorem pool_sample_carriers {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (π : Equiv.Perm (Fin ν))
    (ρ : Equiv.Perm (Fin p)) (j : ℕ) :
    (poolSampleRoles E j).image (poolTwist E ρ*π).symm =
      (arrivalRemaining ρ j).image (fun i => π.symm (E i).val) := by
  rw [poolSampleRoles, image_image]
  conv_rhs => rw [← arrivalRemaining_image ρ j, image_image]
  apply image_congr
  intro i _
  change π.symm ((poolTwist E ρ).symm (E i).val) = π.symm (E (ρ i)).val
  rw [poolTwist_inverse_slot]

 theorem image_inter_card {p ν : ℕ} (g : Fin p → Fin ν) (hg : Function.Injective g)
    (U : Finset (Fin p)) (S : Finset (Fin ν)) :
    (U.image g ∩ S).card = (U ∩ univ.filter (fun i => g i ∈ S)).card := by
  have he : U.image g ∩ S = (U ∩ univ.filter (fun i => g i ∈ S)).image g := by
    ext r
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hs⟩
      exact ⟨i,⟨hi,hs⟩,rfl⟩
    · rintro ⟨i,⟨hi,hs⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hs⟩
  rw [he, card_image_of_injective _ hg]

/-- The excluded-carrier correction and sampling error for the actual
internally permuted role group. S is fixed before the internal permutation. -/
theorem selected_pool_sampling_loss {p ν : ℕ} {R : Finset (Fin ν)}
    (E : Fin p ≃ {r // r ∈ R}) (π : Equiv.Perm (Fin ν))
    (S : Finset (Fin ν)) (j : ℕ) (hj : j < p)
    (accept : Equiv.Perm (Fin p) → ℝ) (ha : ∀ ρ, 0 ≤ accept ρ ∧ accept ρ ≤ 1) :
    permutationAverage (fun ρ => accept ρ*((S.card : ℝ)/ν -
      (((poolSampleRoles E j).image (poolTwist E ρ*π).symm ∩ S).card : ℝ)/(p-j : ℕ))) ≤
      ((ν-p : ℕ) : ℝ)/ν + 1/Real.sqrt (p-j : ℕ) := by
  classical
  let g : Fin p → Fin ν := fun i => π.symm (E i).val
  have hg : Function.Injective g := π.symm.injective.comp (Subtype.val_injective.comp E.injective)
  let W : Finset (Fin p) := univ.filter (fun i => g i ∈ S)
  let B : Finset (Fin ν) := univ.image g
  have hB : B.card = p := by simp [B, card_image_of_injective _ hg]
  have hpν : p ≤ ν := by simpa [hB] using (card_le_univ B)
  have hc : (B ∩ S).card = W.card := by
    simpa only [B, univ_inter] using image_inter_card g hg univ S
  have hcount : S.card = W.card + (S \ B).card := by
    have h := card_sdiff_add_card_inter S B
    rw [inter_comm S B, hc] at h
    omega
  have hb : (S \ B).card ≤ ν-p := by
    have h := card_le_card (sdiff_subset_sdiff (subset_univ S) (Subset.refl B))
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hB] at h
    exact h
  have h := selected_pair_sampling_with_exclusions (by omega) hpν W S.card (S \ B).card j hj hcount hb accept ha
  have hcnt (ρ : Equiv.Perm (Fin p)) :
      ((poolSampleRoles E j).image (poolTwist E ρ*π).symm ∩ S).card =
        (arrivalRemaining ρ j ∩ W).card := by
    rw [pool_sample_carriers]
    exact image_inter_card g hg (arrivalRemaining ρ j) S
  simpa only [hcnt, remainingFraction] using h

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PoolEnumeration -/
section
/-! Enumerate a role pool with a designated hidden group in the final slots,
so the uniform-suffix sampling theorem applies to an arbitrary fixed group. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def splitPoolEquiv {ν : ℕ} (R Q : Finset (Fin ν)) (hQ : Q ⊆ R) :
    ({r // r ∈ R \ Q} ⊕ {r // r ∈ Q}) ≃ {r // r ∈ R} where
  toFun := Sum.elim (fun r => ⟨r.val,(mem_sdiff.mp r.property).1⟩)
    (fun r => ⟨r.val,hQ r.property⟩)
  invFun r := if h : r.val ∈ Q then Sum.inr ⟨r.val,h⟩
    else Sum.inl ⟨r.val,mem_sdiff.mpr ⟨r.property,h⟩⟩
  left_inv := by
    rintro (⟨r,hr⟩ | ⟨r,hr⟩)
    · dsimp only [Sum.elim_inl]
      rw [dif_neg (mem_sdiff.mp hr).2]
    · dsimp only [Sum.elim_inr]
      rw [dif_pos hr]
  right_inv r := by
    dsimp only
    split_ifs <;> rfl

noncomputable def splitPoolEnumeration {ν : ℕ} (R Q : Finset (Fin ν)) (hQ : Q ⊆ R) :
    Fin ((R \ Q).card+Q.card) ≃ {r // r ∈ R} :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe (R \ Q))).symm
      (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm).trans (splitPoolEquiv R Q hQ))

 theorem splitPoolEnumeration_right {ν : ℕ} (R Q : Finset (Fin ν)) (hQ : Q ⊆ R)
    (i : Fin Q.card) :
    (splitPoolEnumeration R Q hQ (Fin.natAdd (R \ Q).card i)).val =
      ((Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm i).val := by
  simp [splitPoolEnumeration, splitPoolEquiv]

/-- The designated group, of any shape, is precisely the suffix sample. -/
theorem splitPool_sample_eq {ν : ℕ} (R Q : Finset (Fin ν)) (hQ : Q ⊆ R) :
    poolSampleRoles (splitPoolEnumeration R Q hQ) (R \ Q).card = Q := by
  ext r
  simp only [poolSampleRoles, mem_image, mem_arrivalRemaining, Equiv.refl_symm, Equiv.refl_apply]
  constructor
  · rintro ⟨i,hi,he⟩
    revert hi he
    refine Fin.addCases ?_ ?_ i
    · intro i hi _
      have hil := i.isLt
      simp only [Fin.val_castAdd] at hi
      omega
    · intro i _ he
      rw [splitPoolEnumeration_right] at he
      exact he ▸ ((Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm i).property
  · intro hr
    let i := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)) ⟨r,hr⟩
    refine ⟨Fin.natAdd (R \ Q).card i,?_,?_⟩
    · simp only [Fin.val_natAdd]
      omega
    · rw [splitPoolEnumeration_right]
      exact congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm_apply_apply ⟨r,hr⟩)

 theorem splitPool_size {ν : ℕ} (R Q : Finset (Fin ν)) (hQ : Q ⊆ R) :
    (R \ Q).card+Q.card = R.card := card_sdiff_add_card_eq_card hQ

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PairPoolLaw -/
section
/-! A finite internal-permutation law for any designated nonempty pair group,
fixing every other bad role and allowing arbitrary sample-dependent owner
acceptance. This replaces the source's conditional Hoeffding argument. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- The internal sample law for arbitrary Q, with all B\\Q roles fixed.
The target set S must be fixed under this internal permutation; the policy
history symmetry theorem supplies that premise before the good owner arrives. -/
theorem exists_pair_pool_sampling {ν : ℕ} (B Q : Finset (Fin ν)) (hQ : Q.Nonempty) :
    ∃ p : ℕ, ∃ twist : Equiv.Perm (Fin p) → Equiv.Perm (Fin ν),
      (∀ ρ r, r ∈ B \ Q → twist ρ r = r) ∧
      ∀ (π : Equiv.Perm (Fin ν)) (S : Finset (Fin ν)) (accept : Equiv.Perm (Fin p) → ℝ),
        (∀ ρ, 0 ≤ accept ρ ∧ accept ρ ≤ 1) →
        permutationAverage (fun ρ => accept ρ*((S.card : ℝ)/ν -
          ((Q.image (twist ρ*π).symm ∩ S).card : ℝ)/Q.card)) ≤
          (B.card : ℝ)/ν + 1/Real.sqrt (Q.card : ℝ) := by
  classical
  let R := univ \ (B \ Q)
  have hQR : Q ⊆ R := by
    intro r hr
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp h).2 hr⟩
  let p := (R \ Q).card+Q.card
  let E : Fin p ≃ {r // r ∈ R} := splitPoolEnumeration R Q hQR
  refine ⟨p,poolTwist E,?_,?_⟩
  · intro ρ r hr
    apply poolTwist_fixed
    intro h
    exact (mem_sdiff.mp h).2 hr
  · intro π S accept ha
    have hqpos : 0 < Q.card := card_pos.mpr hQ
    have hj : (R \ Q).card < p := by dsimp [p]; omega
    have hsize : p = R.card := splitPool_size R Q hQR
    have hexcluded : ν-p = (B \ Q).card := by
      have hR : R.card = ν-(B \ Q).card := by
        rw [show R = univ \ (B \ Q) from rfl, card_sdiff_of_subset (subset_univ _)]
        simp
      have hc : (B \ Q).card ≤ ν := by simpa using card_le_univ (B \ Q)
      omega
    have hsuffix : p-(R \ Q).card = Q.card := by dsimp [p]; omega
    have h := selected_pool_sampling_loss E π S (R \ Q).card hj accept ha
    have hsample : poolSampleRoles E (R \ Q).card = Q := splitPool_sample_eq R Q hQR
    rw [hsample, hsuffix, hexcluded] at h
    apply h.trans
    have hf : ((B \ Q).card : ℝ)/ν ≤ (B.card : ℝ)/ν :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (sdiff_subset : B \ Q ⊆ B))
        (Nat.cast_nonneg ν)
    linarith

end SubmodularSecretary.Transfer
end

/-! ## FanBound.FanLocal -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma fanGraph_mono {R : ℕ} {S T : Finset (FanEdge R)} (h : S ⊆ T) : fanGraph S ≤ fanGraph T := by
  intro v w hvw
  rcases hvw with ⟨hne,hvw|hwv⟩
  · rcases hvw with ⟨e,he,hl,hr⟩
    exact ⟨hne,Or.inl ⟨e,h he,hl,hr⟩⟩
  · rcases hwv with ⟨e,he,hl,hr⟩
    exact ⟨hne,Or.inr ⟨e,h he,hl,hr⟩⟩

lemma graphBefore_mono {R : ℕ} (times : FanEdge R → ℝ) : Monotone (graphBefore times) := by
  intro s t hst
  apply fanGraph_mono
  intro e he
  simp only [arrivedEdges, mem_filter, mem_univ, true_and] at he ⊢
  exact he.trans_le hst

/-- Deterministic monotonicity used in `bh:inventory`, for the actual
endpoint-connectivity inventory. -/
theorem inventory_antitone : InventoryAntitone := by
  classical
  intro R times B s t hst
  apply card_le_card
  intro i hi
  simp only [mem_filter] at hi ⊢
  refine ⟨hi.1,hst.trans hi.2.1,?_⟩
  intro hr
  exact hi.2.2 (SimpleGraph.Reachable.mono (graphBefore_mono times hst) hr)

lemma spoke_reachable {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R) (t : ℝ)
    (hi : times (.inl i) < t) : (graphBefore times t).Reachable 0 i.succ := by
  apply SimpleGraph.Adj.reachable
  refine ⟨?_,Or.inl ⟨.inl i,?_,rfl,rfl⟩⟩
  · intro h
    have hh := congrArg Fin.val h
    simp at hh
  · simp [arrivedEdges,hi]

lemma both_spokes_exclude {R : ℕ} (times : FanEdge R → ℝ) (i a b : Fin R)
    (ha : a.succ = i.castSucc) (hb : b.succ = i.succ)
    (hta : times (.inl a) < times (.inr i)) (htb : times (.inl b) < times (.inr i)) :
    i ∉ retainedBad times := by
  have h1 := spoke_reachable times a (times (.inr i)) hta
  have h2 := spoke_reachable times b (times (.inr i)) htb
  rw [ha] at h1
  rw [hb] at h2
  have hr := h1.symm.trans h2
  simp only [retainedBad,mem_filter,mem_univ,true_and,not_not]
  exact hr

/-- `bu3:local`(a), for any grouped internal edge, with explicit no-tie premise. -/
theorem internal_before_owner : InternalBeforeOwner := by
  intro R times i a b t ha hb hta htb hne hi
  by_contra hn
  have ht : t < times (.inr i) := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne)
  exact both_spokes_exclude times i a b ha hb (by simpa [hta] using ht) (by simpa [htb] using ht) hi

/-- Necessary boundary eligibility in `bu3:local`(b). -/
theorem boundary_eligibility : BoundaryEligibility := by
  intro R times i a b ha hb hna hnb hi
  by_contra hn
  push Not at hn
  have hta : times (.inl a) < times (.inr i) := lt_of_le_of_ne hn.1 (Ne.symm hna)
  have htb : times (.inl b) < times (.inr i) := lt_of_le_of_ne hn.2 (Ne.symm hnb)
  exact both_spokes_exclude times i a b ha hb hta htb hi

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanRank -/
section
namespace SubmodularSecretary.FanBound
open Finset SimpleGraph

lemma edge_endpoints_ne {R : ℕ} (e : FanEdge R) : edgeLeft e ≠ edgeRight e := by
  intro h
  have hv := congrArg Fin.val h
  cases e <;> simp [edgeLeft,edgeRight] at hv

lemma inserted_edge_adj {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R) :
    (fanGraph (insert e S)).Adj (edgeLeft e) (edgeRight e) :=
  ⟨edge_endpoints_ne e,Or.inl ⟨e,mem_insert_self _ _,rfl,rfl⟩⟩

lemma reachable_of_adj_reachable {V : Type*} {G H : SimpleGraph V}
    (h : ∀ u v, H.Adj u v → G.Reachable u v) {u v : V} (huv : H.Reachable u v) :
    G.Reachable u v := by
  rcases huv with ⟨p⟩
  induction p with
  | nil => exact Reachable.rfl
  | cons hstep p ih => exact (h _ _ hstep).trans ih

lemma connected_insert_no_change {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R)
    (he : (fanGraph S).Reachable (edgeLeft e) (edgeRight e)) :
    ∀ u v, (fanGraph (insert e S)).Reachable u v → (fanGraph S).Reachable u v := by
  apply fun u v => reachable_of_adj_reachable ?_
  intro u v huv
  rcases huv with ⟨hne,hor|hor⟩
  · rcases hor with ⟨d,hd,hl,hr⟩
    rcases mem_insert.mp hd with rfl | hd
    · simpa [hl,hr] using he
    · exact Adj.reachable ⟨hne,Or.inl ⟨d,hd,hl,hr⟩⟩
  · rcases hor with ⟨d,hd,hl,hr⟩
    rcases mem_insert.mp hd with rfl | hd
    · simpa [hl,hr] using he.symm
    · exact Adj.reachable ⟨hne,Or.inr ⟨d,hd,hl,hr⟩⟩

lemma connected_insert_rank_eq {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R)
    (he : (fanGraph S).Reachable (edgeLeft e) (edgeRight e)) :
    fanRank (insert e S) = fanRank S := by
  let hle := fanGraph_mono (subset_insert e S)
  let F := ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hs : Function.Surjective F := ConnectedComponent.surjective_map_ofLE hle
  have hi : Function.Injective F := by
    intro a b
    induction a using ConnectedComponent.ind with
    | h u =>
      induction b using ConnectedComponent.ind with
      | h v =>
        intro hab
        apply ConnectedComponent.sound
        apply connected_insert_no_change S e he u v
        exact ConnectedComponent.exact hab
  have hc := Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  unfold fanRank
  rw [hc]

lemma disconnected_insert_rank_lt {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R)
    (he : ¬(fanGraph S).Reachable (edgeLeft e) (edgeRight e)) :
    fanRank S < fanRank (insert e S) := by
  let hle := fanGraph_mono (subset_insert e S)
  let F := ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hs : Function.Surjective F := ConnectedComponent.surjective_map_ofLE hle
  have hcard : Nat.card (fanGraph (insert e S)).ConnectedComponent < Nat.card (fanGraph S).ConnectedComponent := by
    by_contra hn
    have hi := (hs.bijective_of_nat_card_le (Nat.le_of_not_gt hn)).1
    apply he
    apply ConnectedComponent.exact
    apply hi
    exact ConnectedComponent.sound (inserted_edge_adj S e).reachable
  have hmax : Nat.card (fanGraph S).ConnectedComponent ≤ R+1 := by
    have h := Nat.card_le_card_of_surjective (fanGraph S).connectedComponentMk Quot.mk_surjective
    simpa only [Nat.card_fin] using h
  unfold fanRank
  omega

/-- Endpoint connectivity is exactly the graphic-rank increment criterion,
including the distinct parallel spoke/bad copies of 01. -/
theorem retainedBad_iff_rank_increases {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R) :
    i ∈ retainedBad times ↔
      fanRank (arrivedEdges times (times (.inr i))) <
        fanRank (insert (.inr i) (arrivedEdges times (times (.inr i)))) := by
  classical
  simp only [retainedBad,mem_filter,mem_univ,true_and]
  constructor
  · exact disconnected_insert_rank_lt _ (.inr i)
  · intro hi hc
    have he := connected_insert_rank_eq (arrivedEdges times (times (.inr i))) (.inr i) hc
    omega

lemma fanRank_mono {R : ℕ} {S T : Finset (FanEdge R)} (h : S ⊆ T) : fanRank S ≤ fanRank T := by
  have hc := ConnectedComponent.card_le_card_of_le (fanGraph_mono h)
  unfold fanRank
  omega
lemma fanRank_le {R : ℕ} (S : Finset (FanEdge R)) : fanRank S ≤ R := by
  have hc : 0 < Nat.card (fanGraph S).ConnectedComponent := Nat.card_pos
  unfold fanRank
  omega

/-- Deterministic rank accounting in the paragraph “The fan part” of `bh:sec`. -/
theorem fan_contribution_bound {R : ℕ} (G T A : Finset (FanEdge R)) (hA : A ⊆ T) :
    (fanRank (G ∪ A) : ℝ)-A.card ≤
      (R : ℝ)-T.card+(T\A).card-((R : ℝ)-fanRank (G ∪ T)) := by
  have hm : (fanRank (G ∪ A) : ℝ) ≤ fanRank (G ∪ T) := by
    exact_mod_cast fanRank_mono (union_subset_union_right hA)
  have hc : ((T\A).card : ℝ)+A.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hA
  linarith

noncomputable def allSpokes (R : ℕ) : Finset (FanEdge R) := univ.image Sum.inl
noncomputable def allBad (R : ℕ) : Finset (FanEdge R) := univ.image Sum.inr

lemma allSpokes_connected (R : ℕ) : (fanGraph (allSpokes R)).Connected := by
  have hroot : ∀ v : FanVertex R, (fanGraph (allSpokes R)).Reachable 0 v := by
    intro v
    refine Fin.cases Reachable.rfl (fun i => ?_) v
    apply Adj.reachable
    refine ⟨edge_endpoints_ne (.inl i),Or.inl ⟨.inl i,?_,rfl,rfl⟩⟩
    simp [allSpokes]
  exact { preconnected := fun u v => (hroot u).symm.trans (hroot v) }

lemma allBad_connected (R : ℕ) : (fanGraph (allBad R)).Connected := by
  have hroot : ∀ v : FanVertex R, (fanGraph (allBad R)).Reachable 0 v := by
    intro v
    induction v using Fin.induction with
    | zero => exact Reachable.rfl
    | succ i ih =>
      apply ih.trans
      apply Adj.reachable
      refine ⟨edge_endpoints_ne (.inr i),Or.inl ⟨.inr i,?_,rfl,rfl⟩⟩
      simp [allBad]
  exact { preconnected := fun u v => (hroot u).symm.trans (hroot v) }

/-- Each of the two distinguished edge sets has full graphic rank. This does
not replace the separate proof of the graphic rank's matroid axioms. -/
theorem distinguished_ranks (R : ℕ) : fanRank (allSpokes R) = R ∧ fanRank (allBad R) = R := by
  constructor
  · let : Subsingleton (fanGraph (allSpokes R)).ConnectedComponent :=
      (allSpokes_connected R).preconnected.subsingleton_connectedComponent
    unfold fanRank
    rw [Nat.card_unique]
    omega
  · let : Subsingleton (fanGraph (allBad R)).ConnectedComponent :=
      (allBad_connected R).preconnected.subsingleton_connectedComponent
    unfold fanRank
    rw [Nat.card_unique]
    omega

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPaths -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

lemma bad_reachable {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R) (t : ℝ)
    (hi : times (.inr i) < t) : (graphBefore times t).Reachable i.castSucc i.succ := by
  apply Adj.reachable
  refine ⟨edge_endpoints_ne (.inr i),Or.inl ⟨.inr i,?_,rfl,rfl⟩⟩
  simp [arrivedEdges,hi]

lemma early_path_reachable {R : ℕ} (times : FanEdge R → ℝ) (u v : FanVertex R) (t : ℝ)
    (huv : u ≤ v) (hpath : ∀ i : Fin R, u.val ≤ i.val → i.val < v.val → times (.inr i) < t) :
    (graphBefore times t).Reachable u v := by
  induction v using Fin.induction with
  | zero =>
    have he : u = 0 := by
      apply Fin.ext
      change u.val = 0
      change u.val ≤ 0 at huv
      omega
    rw [he]
  | succ i ih =>
    by_cases he : u = i.succ
    · rw [he]
    · have hul : u ≤ i.castSucc := by
        have hne : u.val ≠ i.val+1 := by
          intro h; apply he; exact Fin.ext h
        change u.val ≤ i.val
        change u.val ≤ i.val+1 at huv
        omega
      have hbefore := ih hul (fun j huj hj => hpath j huj (by
        change j.val < i.val at hj
        change j.val < i.val+1
        omega))
      apply hbefore.trans
      exact bad_reachable times i t (hpath i hul (by simp))

/-- The actual early-edge witnesses connect their endpoint to the hub. -/
theorem witness_connectivity : WitnessConnectivity := by
  intro R times L p t h
  rcases h with ⟨k,hkp,hlen,hkt,hpath⟩ | ⟨k,hpk,hlen,hkt,hpath⟩
  · have hroot := spoke_reachable times k t hkt
    apply hroot.trans
    apply early_path_reachable times k.succ p.succ t
    · simpa using hkp
    · intro i hki hip
      apply hpath i <;> simp only [Fin.val_succ] at * <;> omega
  · have hroot := spoke_reachable times k t hkt
    apply hroot.trans
    apply Reachable.symm
    apply early_path_reachable times p.succ k.succ t
    · simpa using hpk
    · intro i hpi hik
      apply hpath i <;> simp only [Fin.val_succ] at * <;> omega

/-- Two early hub paths exclude a bad edge at its arrival, as used in
`bh:credit`, `bh:inventory`, and the W1/W2 reasoning in `bu3:local`. -/
lemma two_hub_paths_exclude {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hl : (graphBefore times (times (.inr i))).Reachable 0 i.castSucc)
    (hr : (graphBefore times (times (.inr i))).Reachable 0 i.succ) :
    i ∉ retainedBad times := by
  simp only [retainedBad,mem_filter,mem_univ,true_and,not_not]
  exact hl.symm.trans hr

end SubmodularSecretary.FanBound
end

/-! ## FanBound.LocalIsolation -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

lemma no_early_incident_edge {R : ℕ} (times : FanEdge R → ℝ) (p : Fin R) (t : ℝ)
    (hg : t ≤ times (.inl p)) (hl : t ≤ times (.inr p))
    (hr : ∀ j : Fin R, j.castSucc = p.succ → t ≤ times (.inr j))
    (e : FanEdge R) (he : edgeLeft e = p.succ ∨ edgeRight e = p.succ) :
    t ≤ times e := by
  cases e with
  | inl j =>
    rcases he with he | he
    · have hn := edge_endpoints_ne (.inl p)
      exact False.elim (hn he)
    · have hj : j = p := Fin.succ_injective R he
      simpa [hj] using hg
  | inr j =>
    rcases he with he | he
    · exact hr j he
    · have hj : j = p := Fin.succ_injective R he
      simpa [hj] using hl

lemma vertex_isolated {R : ℕ} (times : FanEdge R → ℝ) (p : Fin R) (t : ℝ)
    (hg : t ≤ times (.inl p)) (hl : t ≤ times (.inr p))
    (hr : ∀ j : Fin R, j.castSucc = p.succ → t ≤ times (.inr j)) :
    ∀ v, ¬(graphBefore times t).Adj p.succ v := by
  intro v hv
  rcases hv with ⟨hne,⟨e,he,hl',hr'⟩|⟨e,he,hl',hr'⟩⟩
  · have htime : times e < t := by simpa [arrivedEdges] using he
    exact (not_lt_of_ge (no_early_incident_edge times p t hg hl hr e (Or.inl hl'))) htime
  · have htime : times e < t := by simpa [arrivedEdges] using he
    exact (not_lt_of_ge (no_early_incident_edge times p t hg hl hr e (Or.inr hr'))) htime

lemma isolated_not_reachable {V : Type*} {G : SimpleGraph V} {u v : V}
    (hi : ∀ w, ¬G.Adj u w) (hne : u ≠ v) : ¬G.Reachable u v := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | cons h p => exact hi _ h

/-- The left-endpoint sufficient event in `bu3:local`(c). Non-strict clock
bounds suffice because the process uses edges arriving strictly earlier. -/
theorem boundary_retained_left {R : ℕ} (times : FanEdge R → ℝ) (i p : Fin R)
    (hp : p.succ = i.castSucc)
    (hg : times (.inr i) ≤ times (.inl p))
    (hl : times (.inr i) ≤ times (.inr p)) : i ∈ retainedBad times := by
  have hr : ∀ j : Fin R, j.castSucc = p.succ → times (.inr i) ≤ times (.inr j) := by
    intro j hj
    have he : j = i := Fin.castSucc_injective R (hj.trans hp)
    simp [he]
  have hno := isolated_not_reachable (vertex_isolated times p (times (.inr i)) hg hl hr)
    (show p.succ ≠ i.succ by rw [hp]; exact edge_endpoints_ne (.inr i))
  rw [hp] at hno
  simpa [retainedBad] using hno

/-- The right-endpoint sufficient event in `bu3:local`(c), in a form stronger
than required: it does not need the left owner's arrival-time condition. -/
theorem boundary_retained_right {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hg : times (.inr i) ≤ times (.inl i))
    (hr : ∀ j : Fin R, j.castSucc = i.succ → times (.inr i) ≤ times (.inr j)) :
    i ∈ retainedBad times := by
  have hno := isolated_not_reachable (vertex_isolated times i (times (.inr i)) hg le_rfl hr)
    (Ne.symm (edge_endpoints_ne (.inr i)))
  have hno' : ¬(graphBefore times (times (.inr i))).Reachable i.castSucc i.succ :=
    fun h => hno h.symm
  simpa [retainedBad] using hno'

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockCuts -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

lemma reachable_preserves_cut {V : Type*} {G : SimpleGraph V} (C : V → Prop)
    (hc : ∀ u v, G.Adj u v → (C u ↔ C v)) {u v : V}
    (h : G.Reachable u v) : C u ↔ C v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | cons he p ih => exact (hc _ _ he).trans ih

lemma fan_cut_closed {R : ℕ} (S : Finset (FanEdge R)) (C : FanVertex R → Prop)
    (hc : ∀ e ∈ S, C (edgeLeft e) ↔ C (edgeRight e)) :
    ∀ u v, (fanGraph S).Adj u v → (C u ↔ C v) := by
  intro u v huv
  rcases huv with ⟨_,⟨e,he,rfl,rfl⟩|⟨e,he,rfl,rfl⟩⟩
  · exact hc e he
  · exact (hc e he).symm

/-- First assertion of `bu3:local`(d), strengthened to require only the left
boundary and the spokes between that boundary and the edge. If this prefix
has no arrived spoke or left boundary, an internal edge arriving before the
owner is retained. The right boundary of the whole block is unnecessary. -/
theorem internal_retained_before_owner {R : ℕ} (times : FanEdge R → ℝ)
    (a i : Fin R) (t : ℝ) (hai : a.val < i.val)
    (hboundary : t ≤ times (.inr a))
    (hspokes : ∀ p : Fin R, a.val ≤ p.val → p.val < i.val → t ≤ times (.inl p))
    (hi : times (.inr i) < t) : i ∈ retainedBad times := by
  let C : FanVertex R → Prop := fun v => a.val < v.val ∧ v.val ≤ i.val
  have hc : ∀ e ∈ arrivedEdges times (times (.inr i)),
      C (edgeLeft e) ↔ C (edgeRight e) := by
    intro e he
    have htime : times e < times (.inr i) := by simpa [arrivedEdges] using he
    cases e with
    | inl p =>
      have hn : ¬(a.val < p.val+1 ∧ p.val+1 ≤ i.val) := by
        intro hp
        have hh := hspokes p (by omega) (by omega)
        linarith
      simpa [C,edgeLeft,edgeRight] using hn
    | inr p =>
      have hpa : p.val ≠ a.val := by
        intro hp
        have heq : p = a := Fin.ext hp
        subst p
        linarith
      have hpi : p.val ≠ i.val := by
        intro hp
        have heq : p = i := Fin.ext hp
        subst p
        exact (lt_irrefl _ htime)
      simp only [C,edgeLeft,edgeRight,Fin.val_castSucc,Fin.val_succ]
      omega
  have hno : ¬(graphBefore times (times (.inr i))).Reachable i.castSucc i.succ := by
    intro h
    have hh := reachable_preserves_cut C (fan_cut_closed _ C hc) h
    simp only [C,Fin.val_castSucc,Fin.val_succ] at hh
    omega
  simpa [retainedBad] using hno

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RankStep -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

lemma reachable_preserves_function {V W : Type*} {G : SimpleGraph V} (f : V → W)
    (hf : ∀ u v, G.Adj u v → f u = f v) {u v : V}
    (h : G.Reachable u v) : f u = f v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | cons he p ih => exact (hf _ _ he).trans ih

/-- Inserting an edge with disconnected endpoints merges exactly two
components, so the graphic rank increases by exactly one. -/
theorem disconnected_insert_rank_eq {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R)
    (he : ¬(fanGraph S).Reachable (edgeLeft e) (edgeRight e)) :
    fanRank (insert e S) = fanRank S + 1 := by
  classical
  let G := fanGraph S
  let H := fanGraph (insert e S)
  let A := G.connectedComponentMk (edgeLeft e)
  let B := G.connectedComponentMk (edgeRight e)
  have hab : A ≠ B := fun h => he (ConnectedComponent.exact h)
  let merge : G.ConnectedComponent → G.ConnectedComponent := fun c => if c = B then A else c
  let f : FanVertex R → G.ConnectedComponent := fun v => merge (G.connectedComponentMk v)
  have hf : ∀ u v, H.Adj u v → f u = f v := by
    intro u v huv
    rcases huv with ⟨hne,⟨d,hd,rfl,rfl⟩|⟨d,hd,rfl,rfl⟩⟩
    · rcases mem_insert.mp hd with rfl | hd
      · simp [f,merge,A,B]
      · have hm : G.connectedComponentMk (edgeLeft d) = G.connectedComponentMk (edgeRight d) :=
          ConnectedComponent.sound (Adj.reachable ⟨hne,Or.inl ⟨d,hd,rfl,rfl⟩⟩)
        exact congrArg merge hm
    · rcases mem_insert.mp hd with rfl | hd
      · simp [f,merge,A,B]
      · have hm : G.connectedComponentMk (edgeRight d) = G.connectedComponentMk (edgeLeft d) :=
          ConnectedComponent.sound (Adj.reachable ⟨hne,Or.inr ⟨d,hd,rfl,rfl⟩⟩)
        exact congrArg merge hm
  let hle : G ≤ H := fanGraph_mono (subset_insert e S)
  let F : {c : G.ConnectedComponent // c ≠ B} → H.ConnectedComponent :=
    fun c => ConnectedComponent.map (Hom.ofLE hle) c.val
  have hi : Function.Injective F := by
    rintro ⟨c,hc⟩ ⟨d,hd⟩ hcd
    apply Subtype.ext
    induction c using ConnectedComponent.ind with
    | h u =>
      induction d using ConnectedComponent.ind with
      | h v =>
        have hr : H.Reachable u v := ConnectedComponent.exact hcd
        have hm := reachable_preserves_function f hf hr
        simpa [f,merge,hc,hd] using hm
  have hs : Function.Surjective F := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v =>
      by_cases hv : G.connectedComponentMk v = B
      · refine ⟨⟨A,hab⟩,?_⟩
        apply ConnectedComponent.sound
        exact (inserted_edge_adj S e).reachable.trans
          ((ConnectedComponent.exact hv).symm.mono hle)
      · exact ⟨⟨G.connectedComponentMk v,hv⟩,rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hsub : Nat.card {c : G.ConnectedComponent // c ≠ B} = Nat.card G.ConnectedComponent - 1 := by
    simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  have hmax : Nat.card G.ConnectedComponent ≤ R+1 := by
    have h := Nat.card_le_card_of_surjective G.connectedComponentMk Quot.mk_surjective
    simpa only [Nat.card_fin] using h
  have hpos : 0 < Nat.card G.ConnectedComponent := Nat.card_pos
  change R+1-Nat.card H.ConnectedComponent = R+1-Nat.card G.ConnectedComponent+1
  omega

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockForest -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

/-- The fan component objective, with the two parallel 01 edges kept distinct. -/
noncomputable def fanValue {R : ℕ} (S : Finset (FanEdge R)) : ℝ :=
  fanRank S - (S ∩ allBad R).card

lemma prefix_cut_disconnected {R : ℕ} (S : Finset (FanEdge R))
    (a i : Fin R) (hai : a.val < i.val)
    (ha : Sum.inr a ∉ S) (hi : Sum.inr i ∉ S)
    (hsp : ∀ p : Fin R, a.val ≤ p.val → p.val < i.val → Sum.inl p ∉ S) :
    ¬(fanGraph S).Reachable i.castSucc i.succ := by
  let C : FanVertex R → Prop := fun v => a.val < v.val ∧ v.val ≤ i.val
  have hc : ∀ e ∈ S, C (edgeLeft e) ↔ C (edgeRight e) := by
    intro e he
    cases e with
    | inl p =>
      have hn : ¬(a.val < p.val+1 ∧ p.val+1 ≤ i.val) := by
        intro hp
        exact hsp p (by omega) (by omega) he
      simpa [C,edgeLeft,edgeRight] using hn
    | inr p =>
      have hpa : p.val ≠ a.val := by
        intro hp
        exact ha (Fin.ext hp ▸ he)
      have hpi : p.val ≠ i.val := by
        intro hp
        exact hi (Fin.ext hp ▸ he)
      simp only [C,edgeLeft,edgeRight,Fin.val_castSucc,Fin.val_succ]
      omega
  intro h
  have hh := reachable_preserves_cut C (fan_cut_closed S C hc) h
  simp only [C,Fin.val_castSucc,Fin.val_succ] at hh
  omega

lemma fanValue_insert_bad_of_disconnected {R : ℕ} (S : Finset (FanEdge R)) (i : Fin R)
    (hi : Sum.inr i ∉ S)
    (hd : ¬(fanGraph S).Reachable i.castSucc i.succ) :
    fanValue (insert (.inr i) S) = fanValue S := by
  classical
  have hr := disconnected_insert_rank_eq S (.inr i) hd
  have hb : Sum.inr i ∈ allBad R := by simp [allBad]
  have hcard : ((insert (Sum.inr i) S) ∩ allBad R).card = (S ∩ allBad R).card+1 := by
    rw [insert_inter_of_mem hb,card_insert_of_notMem]
    exact fun h => hi (mem_inter.mp h).1
  simp only [fanValue,hr,hcard,Nat.cast_add,Nat.cast_one]
  ring

/-- Deleting any collection of internal edges of an isolated block preserves
its fan objective. Only the left boundary is needed for this deterministic
statement; the paper assumes both boundaries are absent. -/
theorem isolated_block_deletion {R : ℕ} (S : Finset (FanEdge R)) (a b : Fin R)
    (ha : Sum.inr a ∉ S)
    (hsp : ∀ p : Fin R, a.val ≤ p.val → p.val ≤ b.val → Sum.inl p ∉ S)
    (B : Finset (Fin R)) (hB : ∀ i ∈ B, a.val < i.val ∧ i.val ≤ b.val) :
    fanValue (S \ B.image Sum.inr) = fanValue S := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    have hBi : a.val < i.val ∧ i.val ≤ b.val := hB i (mem_insert_self _ _)
    have hBB : ∀ j ∈ B, a.val < j.val ∧ j.val ≤ b.val :=
      fun j hj => hB j (mem_insert_of_mem hj)
    have ih' := ih hBB
    let T := S \ B.image Sum.inr
    have hTa : Sum.inr a ∉ T := fun h => ha (mem_sdiff.mp h).1
    have hTs : ∀ p : Fin R, a.val ≤ p.val → p.val < i.val → Sum.inl p ∉ T := by
      intro p hp hpi hmem
      exact hsp p hp (by omega) (mem_sdiff.mp hmem).1
    have heq : S \ (insert i B).image Sum.inr = T.erase (Sum.inr i) := by
      ext e
      simp [T]
      tauto
    rw [heq]
    by_cases him : Sum.inr i ∈ T
    · have hd := prefix_cut_disconnected (T.erase (.inr i)) a i hBi.1
        (fun h => hTa (mem_of_mem_erase h)) (notMem_erase _ _)
        (fun p hp hpi h => hTs p hp hpi (mem_of_mem_erase h))
      have hv := fanValue_insert_bad_of_disconnected (T.erase (.inr i)) i (notMem_erase _ _) hd
      rw [insert_erase him] at hv
      exact hv.symm.trans ih'
    · simpa [erase_eq_of_notMem him] using ih'

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RetainedFanOracle -/
section
namespace SubmodularSecretary.FanBound
open Finset SimpleGraph

/-- A retained bad edge is invisible to the fan value on every earlier
query, not only on the full prefix. Its rank increment and bad-edge charge
cancel exactly. This is the fan premise of the transfer invisible-role
oracle argument in `bh:hazard` and `bu3:hazard`. -/
theorem retained_fan_query_insert {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hi : i ∈ retainedBad times) (H : Finset (FanEdge R))
    (hH : H ⊆ arrivedEdges times (times (.inr i))) :
    fanValue (insert (.inr i) H) = fanValue H := by
  classical
  have hnot : Sum.inr i ∉ H := by
    intro h
    have hh : times (.inr i) < times (.inr i) := (mem_filter.mp (hH h)).2
    exact lt_irrefl _ hh
  have hret : ¬(graphBefore times (times (.inr i))).Reachable i.castSucc i.succ :=
    (mem_filter.mp hi).2
  apply fanValue_insert_bad_of_disconnected H i hnot
  intro h
  exact hret (h.mono (fanGraph_mono hH))

/-- Query deletion form at the retained edge's arrival, allowing the query
to include that edge. This is an exact oracle-answer equality. -/
theorem retained_fan_query_delete {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hi : i ∈ retainedBad times) (H : Finset (FanEdge R))
    (hH : H ⊆ insert (.inr i) (arrivedEdges times (times (.inr i)))) :
    fanValue H = fanValue (H.erase (.inr i)) := by
  classical
  by_cases hm : Sum.inr i ∈ H
  · have hsub : H.erase (.inr i) ⊆ arrivedEdges times (times (.inr i)) := by
      intro e he
      have hh := hH (mem_of_mem_erase he)
      exact (mem_insert.mp hh).resolve_left (ne_of_mem_erase he)
    have hh := retained_fan_query_insert times i hi (H.erase (.inr i)) hsub
    rwa [insert_erase hm] at hh
  · rw [erase_eq_of_notMem hm]

/-- A retained-edge reference oracle can suppress the edge in every
arrived query while preserving the current decision's complete oracle view. -/
theorem retained_fan_query_restriction {R : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hi : i ∈ retainedBad times) (H : Finset (FanEdge R))
    (hH : H ⊆ insert (.inr i) (arrivedEdges times (times (.inr i)))) :
    fanValue H = fanValue (H\{Sum.inr i}) := by
  simpa only [sdiff_singleton_eq_erase] using retained_fan_query_delete times i hi H hH

end SubmodularSecretary.FanBound
end

/-! ## FanBound.LeftExploration -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Missing a finite witness forces the long unrooted tail. The proof uses
the last late bad edge as a cut; no probability assumption is made. -/
theorem left_exploration_alternative : LeftExplorationAlternative := by
  classical
  intro R times L i p hL hi hp hnot
  let t := times (.inr i)
  have hpi : p.val+1 = i.val := congrArg Fin.val hp
  by_cases hw : LeftWitness times L p t
  · exact Or.inl hw
  right
  have hsp (k : Fin R) (hk0 : i.val-L ≤ k.val) (hki : k.val < i.val)
      (hpath : ∀ d : Fin R, k.val < d.val → d.val ≤ p.val → times (.inr d) < t) :
      t ≤ times (.inl k) := by
    by_contra hn
    apply hw
    refine ⟨k,?_,?_,lt_of_not_ge hn,hpath⟩
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · omega
  have hbad : ∀ k : Fin R, i.val-L ≤ k.val → k.val < i.val → times (.inr k) < t := by
    by_contra hn
    push Not at hn
    rcases hn with ⟨k,hk0,hki,hkt⟩
    let B := univ.filter (fun d : Fin R => i.val-L ≤ d.val ∧ d.val < i.val ∧ t ≤ times (.inr d))
    have hB : B.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ k,hk0,hki,hkt⟩⟩
    let a := B.max' hB
    have ham : a ∈ B := B.max'_mem hB
    have ha := (mem_filter.mp ham).2
    have hearly (d : Fin R) (had : a.val < d.val) (hdi : d.val < i.val) : times (.inr d) < t := by
      by_contra hd
      have hdm : d ∈ B := by
        simp only [B,mem_filter,mem_univ,true_and]
        exact ⟨by omega,hdi,le_of_not_gt hd⟩
      have hle : d ≤ a := B.le_max' d hdm
      have hlev : d.val ≤ a.val := hle
      omega
    have hnsp : ∀ d : Fin R, a.val ≤ d.val → d.val < i.val → t ≤ times (.inl d) := by
      intro d had hdi
      apply hsp d (by omega) hdi
      intro e hde hep
      exact hearly e (by omega) (by omega)
    have hna : Sum.inr a ∉ arrivedEdges times t := by
      simpa [arrivedEdges] using not_lt_of_ge ha.2.2
    have hni : Sum.inr i ∉ arrivedEdges times t := by simp [arrivedEdges,t]
    have hns : ∀ d : Fin R, a.val ≤ d.val → d.val < i.val → Sum.inl d ∉ arrivedEdges times t := by
      intro d had hdi
      simpa [arrivedEdges] using not_lt_of_ge (hnsp d had hdi)
    have hd := prefix_cut_disconnected (arrivedEdges times t) a i ha.2.1 hna hni hns
    apply hnot
    exact mem_filter.mpr ⟨mem_univ i,hd⟩
  intro k hk0 hki
  refine ⟨?_,hbad k hk0 hki⟩
  apply hsp k hk0 hki
  intro d hkd hdp
  exact hbad d (by omega) (by omega)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RightExploration -/
section
namespace SubmodularSecretary.FanBound
open Finset SimpleGraph

lemma interval_cut_disconnects_left {R : ℕ} (S : Finset (FanEdge R))
    (a b : Fin R) (hab : a.val < b.val)
    (ha : Sum.inr a ∉ S) (hb : Sum.inr b ∉ S)
    (hsp : ∀ p : Fin R, a.val ≤ p.val → p.val < b.val → Sum.inl p ∉ S) :
    ¬(fanGraph S).Reachable a.castSucc a.succ := by
  let C : FanVertex R → Prop := fun v => a.val < v.val ∧ v.val ≤ b.val
  have hc : ∀ e ∈ S, C (edgeLeft e) ↔ C (edgeRight e) := by
    intro e he
    cases e with
    | inl p =>
      have hn : ¬(a.val < p.val+1 ∧ p.val+1 ≤ b.val) := by
        intro hp
        exact hsp p (by omega) (by omega) he
      simpa [C,edgeLeft,edgeRight] using hn
    | inr p =>
      have hpa : p.val ≠ a.val := fun hp => ha (Fin.ext hp ▸ he)
      have hpb : p.val ≠ b.val := fun hp => hb (Fin.ext hp ▸ he)
      simp only [C,edgeLeft,edgeRight,Fin.val_castSucc,Fin.val_succ]
      omega
  intro h
  have hh := reachable_preserves_cut C (fan_cut_closed S C hc) h
  simp only [C,Fin.val_castSucc,Fin.val_succ] at hh
  omega

/-- The right finite-exploration alternative, via the first late bad edge. -/
theorem right_exploration_alternative : RightExplorationAlternative := by
  classical
  intro R times L i hL hi hnot
  let t := times (.inr i)
  by_cases hw : RightWitness times L i t
  · exact Or.inl hw
  right
  have hsp (k : Fin R) (hik : i.val ≤ k.val) (hkL : k.val < i.val+L)
      (hpath : ∀ d : Fin R, i.val < d.val → d.val ≤ k.val → times (.inr d) < t) :
      t ≤ times (.inl k) := by
    by_contra hn
    apply hw
    exact ⟨k,hik,by omega,lt_of_not_ge hn,hpath⟩
  have hbad : ∀ d : Fin R, i.val < d.val → d.val ≤ i.val+L → times (.inr d) < t := by
    by_contra hn
    push Not at hn
    rcases hn with ⟨d,hid,hdL,hdt⟩
    let B := univ.filter (fun d : Fin R => i.val < d.val ∧ d.val ≤ i.val+L ∧ t ≤ times (.inr d))
    have hB : B.Nonempty := ⟨d,mem_filter.mpr ⟨mem_univ d,hid,hdL,hdt⟩⟩
    let a := B.min' hB
    have ha := (mem_filter.mp (B.min'_mem hB)).2
    have hearly (d : Fin R) (hid : i.val < d.val) (hda : d.val < a.val) : times (.inr d) < t := by
      by_contra hd
      have hdm : d ∈ B := mem_filter.mpr ⟨mem_univ d,hid,by omega,le_of_not_gt hd⟩
      have hle : a ≤ d := B.min'_le d hdm
      have hlev : a.val ≤ d.val := hle
      omega
    have hnsp : ∀ d : Fin R, i.val ≤ d.val → d.val < a.val → t ≤ times (.inl d) := by
      intro d hid hda
      apply hsp d hid (by omega)
      intro e hie hed
      exact hearly e hie (by omega)
    have hni : Sum.inr i ∉ arrivedEdges times t := by simp [arrivedEdges,t]
    have hna : Sum.inr a ∉ arrivedEdges times t := by
      simpa [arrivedEdges] using not_lt_of_ge ha.2.2
    have hns : ∀ d : Fin R, i.val ≤ d.val → d.val < a.val → Sum.inl d ∉ arrivedEdges times t := by
      intro d hid hda
      simpa [arrivedEdges] using not_lt_of_ge (hnsp d hid hda)
    have hd := interval_cut_disconnects_left (arrivedEdges times t) i a ha.1 hni hna hns
    exact hnot (mem_filter.mpr ⟨mem_univ i,hd⟩)
  refine ⟨?_,hbad⟩
  intro k hik hkL
  apply hsp k hik hkL
  intro d hid hdk
  exact hbad d hid (by omega)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.UniformProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

instance : IsProbabilityMeasure clockLaw := by
  constructor
  simp [clockLaw,Real.volume_Icc]

lemma clockLaw_Iio {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clockLaw.real (Iio t) = t := by
  have he : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x; simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
  simp [Measure.real,clockLaw,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico,
    ENNReal.toReal_ofReal ht.1]

lemma clockLaw_Ioi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clockLaw.real (Ioi t) = 1-t := by
  have he : Ioi t ∩ Icc (0 : ℝ) 1 = Ioc t 1 := by
    ext x; simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1.le,h.2⟩⟩
  simp [Measure.real,clockLaw,Measure.restrict_apply measurableSet_Ioi,he,Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

lemma clockLaw_Ici {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clockLaw.real (Ici t) = 1-t := by
  have he : Ici t ∩ Icc (0 : ℝ) 1 = Icc t 1 := by
    ext x; simp only [mem_inter_iff,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩
  simp [Measure.real,clockLaw,Measure.restrict_apply measurableSet_Ici,he,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

/-- Real-valued Fubini formula for event probabilities under a product law. -/
lemma probability_fibers {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (E : Set (α × β)) (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ a, ν.real {b | (a,b) ∈ E} ∂μ := by
  rw [← integral_indicator_one hE]
  have hf : Integrable (E.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  change (∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂(μ.prod ν)) = _
  rw [integral_prod _ hf]
  congr 1
  funext a
  exact integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))

lemma clockLaw_integral (f : ℝ → ℝ) :
    (∫ t, f t ∂clockLaw) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc

/-- Two independent uniform boundary clocks are later than a fixed owner
time t with probability (1-t)^2, as in `bu3:local`(d). -/
theorem isolated_block_probability {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod clockLaw).real {z : ℝ × ℝ | t < z.1 ∧ t < z.2} = (1-t)^2 := by
  have he : {z : ℝ × ℝ | t < z.1 ∧ t < z.2} = Ioi t ×ˢ Ioi t := rfl
  rw [he,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
  change clockLaw.real (Ioi t)*clockLaw.real (Ioi t) = _
  rw [clockLaw_Ioi ht]
  ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.LocalProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma clockIntegral_Iio {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ s, (Iio t).indicator f s ∂clockLaw) = ∫ s in (0 : ℝ)..t, f s := by
  rw [integral_indicator measurableSet_Iio]
  change (∫ s, f s ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Iio t)) = _
  rw [Measure.restrict_restrict measurableSet_Iio]
  have he : Iio t ∩ Icc (0 : ℝ) 1 = Ico 0 t := by
    ext x; simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
  rw [he,integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le ht.1]

lemma clockIntegral_Ici {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ s, (Ici t).indicator f s ∂clockLaw) = ∫ s in t..1, f s := by
  rw [integral_indicator measurableSet_Ici]
  change (∫ s, f s ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Ici t)) = _
  rw [Measure.restrict_restrict measurableSet_Ici]
  have he : Ici t ∩ Icc (0 : ℝ) 1 = Icc t 1 := by
    ext x; simp only [mem_inter_iff,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1,h.2⟩⟩
  rw [he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ht.2]

/-- The first conditional probability in `bu3:local`(b), for independent
uniform carrier V and neighbouring owner U: Pr[V<t or U>V]=(1+t²)/2. -/
theorem boundary_eligible_probability {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod clockLaw).real {z : ℝ × ℝ | z.1 < t ∨ z.1 < z.2} = (1+t^2)/2 := by
  have hE : MeasurableSet {z : ℝ × ℝ | z.1 < t ∨ z.1 < z.2} :=
    (measurableSet_lt measurable_fst measurable_const).union
      (measurableSet_lt measurable_fst measurable_snd)
  rw [probability_fibers clockLaw clockLaw _ hE]
  change (∫ s, clockLaw.real {u | s < t ∨ s < u} ∂clockLaw) = _
  have hfiber (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      clockLaw.real {u | s < t ∨ s < u} =
        (Iio t).indicator (fun _ => (1 : ℝ)) s + (Ici t).indicator (fun s => 1-s) s := by
    by_cases hst : s < t
    · simp [hst,not_le.mpr hst,Measure.real]
    · have he : {u : ℝ | s < t ∨ s < u} = Ioi s := by ext u; simp [hst]
      rw [he,clockLaw_Ioi hs]
      simp [hst,le_of_not_gt hst]
  have he : (∫ s, clockLaw.real {u | s < t ∨ s < u} ∂clockLaw) =
      ∫ s, (Iio t).indicator (fun _ => (1 : ℝ)) s + (Ici t).indicator (fun s => 1-s) s ∂clockLaw := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hfiber s hs
  rw [he]
  have h1 : Integrable ((Iio t).indicator (fun _ => (1 : ℝ))) clockLaw :=
    (integrable_const _).indicator measurableSet_Iio
  have h2 : Integrable ((Ici t).indicator (fun s : ℝ => 1-s)) clockLaw :=
    (show Continuous (fun s : ℝ => 1-s) by fun_prop).integrableOn_Icc.indicator measurableSet_Ici
  rw [integral_add h1 h2,clockIntegral_Iio ht,clockIntegral_Ici ht]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => s) (continuous_const.intervalIntegrable t 1) (continuous_id.intervalIntegrable t 1)]
  simp only [intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CubeProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

instance (L : ℕ) : IsProbabilityMeasure (clockCube L) := by unfold clockCube; infer_instance

theorem clockCube_all_early (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (clockCube L).real {z | ∀ i, z i < s} = s^L := by
  have he : {z : Fin L → ℝ | ∀ i, z i < s} = Set.univ.pi (fun _ => Iio s) := by
    ext z; simp
  rw [he,Measure.real,clockCube,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ i : Fin L, clockLaw.real (Iio s)) = _
  simp [clockLaw_Iio hs]

lemma clockIntegral_Ioi {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (f : ℝ → ℝ) :
    (∫ s, (Ioi t).indicator f s ∂clockLaw) = ∫ s in t..1, f s := by
  rw [integral_indicator measurableSet_Ioi]
  change (∫ s, f s ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Ioi t)) = _
  rw [Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi t ∩ Icc (0 : ℝ) 1 = Ioc t 1 := by
    ext x; simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ht.1.trans h.1.le,h.2⟩⟩
  rw [he,intervalIntegral.integral_of_le ht.2]

lemma localExclusion_measurable (t : ℝ) : MeasurableSet (localExclusion t) := by
  have h1 : MeasurableSet {z : ℝ × (ℝ × (Fin 13 → ℝ)) | z.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  have h2 : MeasurableSet {z : ℝ × (ℝ × (Fin 13 → ℝ)) | z.2.1 < z.1} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst
  have h3 : MeasurableSet {z : ℝ × (ℝ × (Fin 13 → ℝ)) | t < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h4 : MeasurableSet {z : ℝ × (ℝ × (Fin 13 → ℝ)) | z.1 < z.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  have h5 : MeasurableSet {z : ℝ × (ℝ × (Fin 13 → ℝ)) | ∀ i, z.2.2 i < z.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)) measurable_fst)
  exact ((h1.inter h2).union (h3.inter h4)).inter h5

lemma localExclusion_fiber {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod (clockCube 13)).real {z | (s,z) ∈ localExclusion t} =
      (Iio t).indicator (fun s : ℝ => s^14) s +
        (Ioi t).indicator (fun s : ℝ => (1-s)*s^13) s := by
  by_cases hst : s < t
  · have he : {z | (s,z) ∈ localExclusion t} = Iio s ×ˢ {z : Fin 13 → ℝ | ∀ i, z i < s} := by
      ext z; simp [localExclusion,hst,not_lt.mpr hst.le]
    rw [he,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
    change clockLaw.real (Iio s)*(clockCube 13).real {z | ∀ i, z i < s} = _
    rw [clockLaw_Iio hs,clockCube_all_early 13 hs]
    simp [hst,not_lt.mpr hst.le]
    ring
  · by_cases hts : t < s
    · have he : {z | (s,z) ∈ localExclusion t} = Ioi s ×ˢ {z : Fin 13 → ℝ | ∀ i, z i < s} := by
        ext z; simp [localExclusion,hst,hts]
      rw [he,Measure.real,Measure.prod_prod,ENNReal.toReal_mul]
      change clockLaw.real (Ioi s)*(clockCube 13).real {z | ∀ i, z i < s} = _
      rw [clockLaw_Ioi hs,clockCube_all_early 13 hs]
      simp [hst,hts]
    · have he : {z | (s,z) ∈ localExclusion t} = ∅ := by ext z; simp [localExclusion,hst,hts]
      simp [he,hst,hts]

/-- Exact θ(t) exclusion probability for the canonical independent-clock
patterns, including the endpoints t=0 and t=1. -/
theorem local_exclusion_probability {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod (clockLaw.prod (clockCube 13))).real (localExclusion t) = theta t := by
  rw [probability_fibers clockLaw _ _ (localExclusion_measurable t)]
  have he : (∫ s, (clockLaw.prod (clockCube 13)).real {z | (s,z) ∈ localExclusion t} ∂clockLaw) =
      ∫ s, (Iio t).indicator (fun s : ℝ => s^14) s +
        (Ioi t).indicator (fun s : ℝ => (1-s)*s^13) s ∂clockLaw := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact localExclusion_fiber hs
  rw [he]
  have h1 : Integrable ((Iio t).indicator (fun s : ℝ => s^14)) clockLaw :=
    (show Continuous (fun s : ℝ => s^14) by fun_prop).integrableOn_Icc.indicator measurableSet_Iio
  have h2 : Integrable ((Ioi t).indicator (fun s : ℝ => (1-s)*s^13)) clockLaw :=
    (show Continuous (fun s : ℝ => (1-s)*s^13) by fun_prop).integrableOn_Icc.indicator measurableSet_Ioi
  rw [integral_add h1 h2,clockIntegral_Iio ht,clockIntegral_Ioi ht]
  unfold theta
  congr 1
  norm_num [integral_pow]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.KappaBounds -/
section
namespace SubmodularSecretary.FanBound

lemma sqrt_three_bounds : (173205080756887729352 : ℝ)/10^20 < Real.sqrt 3 ∧
    Real.sqrt 3 < (173205080756887729353 : ℝ)/10^20 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  constructor <;> nlinarith

/-- Rigorous enclosure of the actual integral κ in `bh:remark`. -/
theorem kappa_enclosure : 4727997174/10^10 < kappa ∧ kappa < 4727997175/10^10 := by
  have hlo := mul_lt_mul sqrt_three_bounds.1 Real.pi_gt_d20.le
    (by norm_num : (0 : ℝ) < 3.14159265358979323846) (Real.sqrt_nonneg (3 : ℝ))
  have hhi := mul_lt_mul sqrt_three_bounds.2 Real.pi_lt_d20.le Real.pi_pos
    (by norm_num : (0 : ℝ) ≤ 173205080756887729353/10^20)
  have he : kappa = 4*Real.sqrt 3*Real.pi/27-1/3 := kappa_identity
  constructor <;> nlinarith

lemma kappa_fine_enclosure : 472799717437430/10^15 < kappa ∧
    kappa < 472799717437431/10^15 := by
  have hlo := mul_lt_mul sqrt_three_bounds.1 Real.pi_gt_d20.le
    (by norm_num : (0 : ℝ) < 3.14159265358979323846) (Real.sqrt_nonneg (3 : ℝ))
  have hhi := mul_lt_mul sqrt_three_bounds.2 Real.pi_lt_d20.le Real.pi_pos
    (by norm_num : (0 : ℝ) ≤ 173205080756887729353/10^20)
  have he : kappa = 4*Real.sqrt 3*Real.pi/27-1/3 := kappa_identity
  constructor <;> nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Psi -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma rho_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ rho t ∧ rho t ≤ 1 := by
  unfold rho
  exact ⟨div_nonneg ht.1 (denom_pos t).le,
    (div_le_one (denom_pos t)).2 (by nlinarith [sq_nonneg (t-1)])⟩

lemma psi_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ psi t ∧ psi t ≤ 1-t := by
  unfold psi
  constructor
  · exact intervalIntegral.integral_nonneg ht.2 (fun s hs => (rho_bounds ⟨ht.1.trans hs.1,hs.2⟩).1)
  · have h := intervalIntegral.integral_mono_on (μ := volume) ht.2
      (rho_continuous.intervalIntegrable t 1) intervalIntegrable_const
      (fun s hs => (rho_bounds ⟨ht.1.trans hs.1,hs.2⟩).2)
    simpa using h

lemma psi_continuous : Continuous psi := by
  have hc : Continuous (fun t : ℝ => ∫ s in (1 : ℝ)..t, rho s) :=
    continuous_iff_continuousAt.mpr (fun t => (rho_continuous.integral_hasStrictDerivAt 1 t).hasDerivAt.continuousAt)
  have he : psi = fun t => -(∫ s in (1 : ℝ)..t, rho s) := by
    funext t; exact intervalIntegral.integral_symm _ _
  rw [he]
  exact hc.neg

private noncomputable def J (t : ℝ) : ℝ :=
  Real.log (1-t+t^2)/2 + Real.arctan ((2*t-1)/Real.sqrt 3)/Real.sqrt 3

lemma j_deriv (t : ℝ) : HasDerivAt J (rho t) t := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq := ne_of_gt (denom_pos t)
  have h := (((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      ((hasDerivAt_id t).pow 2)).log hq).div_const 2).add
    (((((hasDerivAt_id t).const_mul 2).sub_const 1).div_const (Real.sqrt 3)).arctan.div_const
      (Real.sqrt 3))
  convert h using 1
  · rfl
  dsimp [rho]
  have hd : 1 + ((2*t-1)/Real.sqrt 3)^2 = 4*(1-t+t^2)/3 := by
    rw [div_pow, hs2]; ring
  simp only [mul_one, hd, pow_one]
  field_simp [hs,hq]
  ring_nf
  rw [hs2]
  ring

lemma psi_zero : psi 0 = Real.sqrt 3*Real.pi/9 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => j_deriv t) (rho_continuous.intervalIntegrable 0 1)
  change psi 0 = _ at h
  dsimp [J] at h
  norm_num [Real.arctan_inv_sqrt_three] at h
  have ha : Real.arctan (-1 / Real.sqrt 3) = -(Real.pi / 6) := by
    rw [neg_div, one_div, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  rw [ha] at h
  rw [h]
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs2]
  ring

lemma psi_zero_enclosure : 604599788078072/10^15 < psi 0 ∧ psi 0 < 604599788078073/10^15 := by
  have hlo := mul_lt_mul sqrt_three_bounds.1 Real.pi_gt_d20.le
    (by norm_num : (0 : ℝ) < 3.14159265358979323846) (Real.sqrt_nonneg (3 : ℝ))
  have hhi := mul_lt_mul sqrt_three_bounds.2 Real.pi_lt_d20.le Real.pi_pos
    (by norm_num : (0 : ℝ) ≤ 173205080756887729353/10^20)
  rw [psi_zero]
  constructor <;> nlinarith

lemma psi_split (t : ℝ) : psi t = psi 0 - ∫ s in (0 : ℝ)..t, rho s := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (rho_continuous.intervalIntegrable 0 t) (rho_continuous.intervalIntegrable t 1)
  change _ + psi t = psi 0 at h
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FiniteWitness -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exact finite geometric witness calculation in the one-fan discussion. -/
theorem finite_witness_formula : FiniteWitnessFormula := by
  intro L t ht
  have hfix : t+rho t*(t*(1-t)) = rho t := by
    unfold rho
    field_simp [ne_of_gt (denom_pos t)]
    ring
  have hid : rhoFinite L t+rho t*(t*(1-t))^L = rho t := by
    induction L with
    | zero => simp [rhoFinite]
    | succ L ih =>
      simp only [rhoFinite, sum_range_succ, pow_succ] at *
      nlinarith [congrArg (fun z : ℝ => z*(t*(1-t))^L) hfix]
  have hr := rho_bounds ht
  have hu0 : 0 ≤ t*(1-t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hu1 : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have hpow := pow_le_pow_left₀ hu0 hu1 L
  have hnonneg := mul_nonneg hr.1 (pow_nonneg hu0 L)
  have hupper := mul_le_mul hr.2 hpow (pow_nonneg hu0 L) (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨by linarith, by linarith, by linarith⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ChainProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

noncomputable def pairClockCube (L : ℕ) : Measure (Fin L → ℝ × ℝ) :=
  Measure.pi (fun _ => clockLaw.prod clockLaw)
instance (L : ℕ) : IsProbabilityMeasure (pairClockCube L) := by unfold pairClockCube; infer_instance

/-- Independent finite one-sided exploration: each pair records the spoke
clock and the bad edge leading to the next position. -/
def ChainWitness : (L : ℕ) → (Fin L → ℝ × ℝ) → ℝ → Prop
  | 0, _, _ => False
  | L+1, z, t => (z 0).1 < t ∨
      (t ≤ (z 0).1 ∧ (z 0).2 < t ∧ ChainWitness L (fun i => z i.succ) t)

lemma chainWitness_measurable (L : ℕ) (t : ℝ) : MeasurableSet {z | ChainWitness L z t} := by
  induction L with
  | zero => simp [ChainWitness]
  | succ L ih =>
    have h1 : MeasurableSet {z : Fin (L+1) → ℝ × ℝ | (z 0).1 < t} :=
      measurableSet_lt (measurable_fst.comp (measurable_pi_apply 0)) measurable_const
    have h2 : MeasurableSet {z : Fin (L+1) → ℝ × ℝ | t ≤ (z 0).1} :=
      measurableSet_le measurable_const (measurable_fst.comp (measurable_pi_apply 0))
    have h3 : MeasurableSet {z : Fin (L+1) → ℝ × ℝ | (z 0).2 < t} :=
      measurableSet_lt (measurable_snd.comp (measurable_pi_apply 0)) measurable_const
    exact h1.union (h2.inter (h3.inter (ih.preimage (by fun_prop))))

lemma witness_pair_extension_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : Set α) (hE : MeasurableSet E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((clockLaw.prod clockLaw).prod μ).real
      {z : (ℝ × ℝ) × α | z.1.1 < t ∨ (t ≤ z.1.1 ∧ z.1.2 < t ∧ z.2 ∈ E)} =
        t+t*(1-t)*μ.real E := by
  have he : {z : (ℝ × ℝ) × α | z.1.1 < t ∨ (t ≤ z.1.1 ∧ z.1.2 < t ∧ z.2 ∈ E)} =
      ((Iio t ×ˢ Set.univ) ×ˢ Set.univ) ∪ ((Ici t ×ˢ Iio t) ×ˢ E) := by ext z; simp [and_assoc]
  have hd : Disjoint ((Iio t ×ˢ (Set.univ : Set ℝ)) ×ˢ (Set.univ : Set α))
      ((Ici t ×ˢ Iio t) ×ˢ E) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge (show t ≤ z.1.1 from hz'.1.1)) (show z.1.1 < t from hz.1.1)
  rw [he,measureReal_union hd ((measurableSet_Ici.prod measurableSet_Iio).prod hE)]
  simp only [measureReal_prod_prod,probReal_univ,mul_one,clockLaw_Iio ht,clockLaw_Ici ht]
  ring

lemma rhoFinite_succ (L : ℕ) (t : ℝ) :
    rhoFinite (L+1) t = t+t*(1-t)*rhoFinite L t := by
  have hs : (∑ i ∈ range L, (t*(1-t))^(i+1)) =
      (t*(1-t))*∑ i ∈ range L, (t*(1-t))^i := by
    simp_rw [pow_succ']
    rw [mul_sum]
  unfold rhoFinite
  rw [sum_range_succ',hs]
  simp only [pow_zero]
  ring

/-- Actual probability of the independent finite one-sided exploration is
rho_L. This is stronger than merely checking its geometric sum, but still
does not supply the random finite fan's owner-collision coupling. -/
theorem chain_witness_probability (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pairClockCube L).real {z | ChainWitness L z t} = rhoFinite L t := by
  induction L with
  | zero => simp [ChainWitness,rhoFinite]
  | succ L ih =>
    let E : Set ((ℝ × ℝ) × (Fin L → ℝ × ℝ)) :=
      {z | z.1.1 < t ∨ (t ≤ z.1.1 ∧ z.1.2 < t ∧ ChainWitness L z.2 t)}
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (L+1) => clockLaw.prod clockLaw) 0).measure_preimage_equiv E
    have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L+1) => ℝ × ℝ) 0) ⁻¹' E =
        {z | ChainWitness (L+1) z t} := by
      ext z
      simp only [E,ChainWitness,MeasurableEquiv.piFinSuccAbove_apply,Set.mem_preimage,Set.mem_ofPred_eq]
      rfl
    rw [he] at hp
    have hr : (pairClockCube (L+1)).real {z | ChainWitness (L+1) z t} =
        ((clockLaw.prod clockLaw).prod (pairClockCube L)).real E :=
      congrArg ENNReal.toReal hp
    rw [hr]
    change ((clockLaw.prod clockLaw).prod (pairClockCube L)).real
      {z | z.1.1 < t ∨ (t ≤ z.1.1 ∧ z.1.2 < t ∧ z.2 ∈ {z | ChainWitness L z t})} = _
    rw [witness_pair_extension_probability (pairClockCube L) _ (chainWitness_measurable L t) ht,
      ih,rhoFinite_succ]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ChainEvents -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

/-- The recursive exploration event equals the usual finite early-spoke
witness: some spoke is early and every preceding bad edge is early. -/
theorem chain_witness_iff (L : ℕ) (z : Fin L → ℝ × ℝ) (t : ℝ) :
    ChainWitness L z t ↔ ∃ k : Fin L, (z k).1 < t ∧ ∀ j : Fin L, j < k → (z j).2 < t := by
  induction L with
  | zero => simp [ChainWitness]
  | succ L ih =>
    rw [ChainWitness,ih]
    constructor
    · rintro (h|⟨h0,hbad,k,hk,hpath⟩)
      · exact ⟨0,h,fun j hj => False.elim (by change j.val < 0 at hj; omega)⟩
      · refine ⟨k.succ,hk,?_⟩
        intro j hj
        revert hj
        refine Fin.cases (fun _ => hbad) (fun j hj => ?_) j
        exact hpath j (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨k,hk,hpath⟩
      by_cases h0 : (z 0).1 < t
      · exact Or.inl h0
      right
      refine ⟨le_of_not_gt h0,?_,?_⟩
      · apply hpath 0
        have hk0 : k ≠ 0 := by intro h; exact h0 (h ▸ hk)
        have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        change 0 < k.val
        omega
      · revert hk hpath
        refine Fin.cases ?_ (fun k hk hpath => ?_) k
        · intro hk _
          exact False.elim (h0 hk)
        · refine ⟨k,hk,?_⟩
          intro j hj
          exact hpath j.succ (Fin.succ_lt_succ_iff.mpr hj)

/-- Exact probability of a depth-L unrooted early chain: all spokes are
late and all intervening bad edges early, under the independent product law. -/
theorem chain_long_tail_probability (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pairClockCube L).real {z | ∀ i, t ≤ (z i).1 ∧ (z i).2 < t} = (t*(1-t))^L := by
  have he : {z : Fin L → ℝ × ℝ | ∀ i, t ≤ (z i).1 ∧ (z i).2 < t} =
      Set.univ.pi (fun _ => Ici t ×ˢ Iio t) := by ext z; simp
  rw [he,Measure.real,pairClockCube,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ _i : Fin L, (clockLaw.prod clockLaw).real (Ici t ×ˢ Iio t)) = _
  simp only [measureReal_prod_prod,clockLaw_Ici ht,clockLaw_Iio ht,
    prod_const,card_univ,Fintype.card_fin]
  rw [mul_comm]

/-- The uniform 4^(-L) exploration-tail estimate used in `bh:baseline`. -/
theorem chain_long_tail_probability_le (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (pairClockCube L).real {z | ∀ i, t ≤ (z i).1 ∧ (z i).2 < t} ≤ (1/4 : ℝ)^L := by
  rw [chain_long_tail_probability L ht]
  apply pow_le_pow_left₀ (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
  nlinarith [sq_nonneg (t-1/2)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WindowProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Independent two-sided finite exploration, conditional on the carrier clock. -/
def ChainWindow (L : ℕ) (z : (Fin L → ℝ × ℝ) × (Fin L → ℝ × ℝ)) (t : ℝ) : Prop :=
  (ChainWitness L z.1 t ∨ ∀ i, t ≤ (z.1 i).1 ∧ (z.1 i).2 < t) ∧
  (ChainWitness L z.2 t ∨ ∀ i, t ≤ (z.2 i).1 ∧ (z.2 i).2 < t)

lemma chainWitness_joint_measurable (L : ℕ) :
    MeasurableSet {z : ℝ × (Fin L → ℝ × ℝ) | ChainWitness L z.2 z.1} := by
  induction L with
  | zero => simp [ChainWitness]
  | succ L ih =>
    have h1 : MeasurableSet {z : ℝ × (Fin (L+1) → ℝ × ℝ) | (z.2 0).1 < z.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {z : ℝ × (Fin (L+1) → ℝ × ℝ) | z.1 ≤ (z.2 0).1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h3 : MeasurableSet {z : ℝ × (Fin (L+1) → ℝ × ℝ) | (z.2 0).2 < z.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.union (h2.inter (h3.inter (ih.preimage (f := fun z : ℝ × (Fin (L+1) → ℝ × ℝ) => (z.1,fun i : Fin L => z.2 i.succ)) (by fun_prop))))

lemma chainWindow_measurable (L : ℕ) :
    MeasurableSet {z : ℝ × ((Fin L → ℝ × ℝ) × (Fin L → ℝ × ℝ)) |
      ChainWindow L z.2 z.1} := by
  have ht : MeasurableSet {z : ℝ × (Fin L → ℝ × ℝ) |
      ∀ i, z.1 ≤ (z.2 i).1 ∧ (z.2 i).2 < z.1} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_le (f := fun z : ℝ × (Fin L → ℝ × ℝ) => z.1)
      (g := fun z => (z.2 i).1) (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (f := fun z : ℝ × (Fin L → ℝ × ℝ) => (z.2 i).2) (g := fun z : ℝ × (Fin L → ℝ × ℝ) => z.1) (by fun_prop) (by fun_prop))
  exact (((chainWitness_joint_measurable L).union ht).preimage
    (f := fun z : ℝ × ((Fin L → ℝ × ℝ) × (Fin L → ℝ × ℝ)) => (z.1,z.2.1)) (by fun_prop)).inter
    (((chainWitness_joint_measurable L).union ht).preimage
      (f := fun z : ℝ × ((Fin L → ℝ × ℝ) × (Fin L → ℝ × ℝ)) => (z.1,z.2.2)) (by fun_prop))

/-- The two-sided independent window bound in the proof of `bh:baseline`.
This theorem concerns independent coordinates; the finite fan coupling is separate. -/
theorem chain_window_probability_le (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((pairClockCube L).prod (pairClockCube L)).real {z | ChainWindow L z t} ≤
      rho t ^ 2 + 2*(1/4 : ℝ)^L := by
  let W : Set (Fin L → ℝ × ℝ) := {z | ChainWitness L z t}
  let T : Set (Fin L → ℝ × ℝ) := {z | ∀ i, t ≤ (z i).1 ∧ (z i).2 < t}
  have hs : {z | ChainWindow L z t} ⊆ ((W ×ˢ W) ∪ (T ×ˢ univ)) ∪ (univ ×ˢ T) := by
    rintro z ⟨hl,hr⟩
    rcases hl with hl|hl
    · rcases hr with hr|hr
      · exact Or.inl (Or.inl ⟨hl,hr⟩)
      · exact Or.inr ⟨mem_univ _,hr⟩
    · exact Or.inl (Or.inr ⟨hl,mem_univ _⟩)
  have hb := measureReal_mono (μ := (pairClockCube L).prod (pairClockCube L)) hs
  have hu := measureReal_union_le (μ := (pairClockCube L).prod (pairClockCube L))
    ((W ×ˢ W) ∪ (T ×ˢ univ)) (univ ×ˢ T)
  have hu' := measureReal_union_le (μ := (pairClockCube L).prod (pairClockCube L))
    (W ×ˢ W) (T ×ˢ univ)
  simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul] at hu hu'
  have hw : (pairClockCube L).real W = rhoFinite L t := chain_witness_probability L ht
  have htail : (pairClockCube L).real T ≤ (1/4 : ℝ)^L := chain_long_tail_probability_le L ht
  have hnonneg : 0 ≤ rhoFinite L t := hw ▸ measureReal_nonneg
  have happrox := (finite_witness_formula L t ht).2.1
  have hr := (rho_bounds ht).1
  have hsquare : rhoFinite L t * rhoFinite L t ≤ rho t ^ 2 := by nlinarith
  rw [hw] at hu'
  linarith

/-- Integrating the independent window over its independent uniform carrier
clock gives the κ+2·4^(-L) term of the baseline estimate. -/
theorem chain_window_integrated_bound (L : ℕ) :
    (clockLaw.prod ((pairClockCube L).prod (pairClockCube L))).real
      {z | ChainWindow L z.2 z.1} ≤ kappa + 2*(1/4 : ℝ)^L := by
  rw [probability_fibers _ _ _ (chainWindow_measurable L)]
  have hi : Integrable (fun t => ((pairClockCube L).prod (pairClockCube L)).real
      {z | ChainWindow L z t}) clockLaw := by
    have h := (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ))
      (clockLaw.prod ((pairClockCube L).prod (pairClockCube L)))).indicator (chainWindow_measurable L)
    have hf := h.integral_prod_left
    convert hf using 1
    funext t
    exact (integral_indicator_one ((chainWindow_measurable L).preimage
      (measurable_const.prodMk measurable_id))).symm
  have hj : Integrable (fun t => rho t ^ 2 + 2*(1/4 : ℝ)^L) clockLaw :=
    ((rho_continuous.pow 2).add continuous_const).integrableOn_Icc
  have hb := integral_mono_ae hi hj (show ∀ᵐ t ∂clockLaw,
      ((pairClockCube L).prod (pairClockCube L)).real {z | ChainWindow L z t} ≤
        rho t ^ 2 + 2*(1/4 : ℝ)^L from
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => chain_window_probability_le L ht)
  calc
    _ ≤ ∫ t, rho t ^ 2 + 2*(1/4 : ℝ)^L ∂clockLaw := hb
    _ = kappa + 2*(1/4 : ℝ)^L := by
      have hρ : Integrable (fun t => rho t ^ 2) clockLaw := (rho_continuous.pow 2).integrableOn_Icc
      rw [integral_add hρ (integrable_const _),
        integral_const,probReal_univ,one_smul,clockLaw_integral]
      rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanWindows -/
section
namespace SubmodularSecretary.FanBound

/-- The L positions immediately to the left of bad edge i, in exploration order. -/
def leftPosition {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (m : Fin L) : Fin R :=
  ⟨i.val-1-m.val,by omega⟩
/-- The L spoke positions starting at the right endpoint of bad edge i. -/
def rightPosition {R L : ℕ} (i : Fin R) (hR : i.val+L < R) (m : Fin L) : Fin R :=
  ⟨i.val+m.val,by omega⟩
/-- The bad edges that continue the right exploration. -/
def rightBadPosition {R L : ℕ} (i : Fin R) (hR : i.val+L < R) (m : Fin L) : Fin R :=
  ⟨i.val+m.val+1,by omega⟩

def leftChain {R L : ℕ} (times : FanEdge R → ℝ) (i : Fin R) (hL : L ≤ i.val) : Fin L → ℝ × ℝ :=
  fun m => (times (.inl (leftPosition i hL m)),times (.inr (leftPosition i hL m)))
def rightChain {R L : ℕ} (times : FanEdge R → ℝ) (i : Fin R) (hR : i.val+L < R) : Fin L → ℝ × ℝ :=
  fun m => (times (.inl (rightPosition i hR m)),times (.inr (rightBadPosition i hR m)))

lemma left_witness_chain {R L : ℕ} (times : FanEdge R → ℝ) (i p : Fin R)
    (hL : L ≤ i.val) (hp : p.succ = i.castSucc) (t : ℝ)
    (h : LeftWitness times L p t) : ChainWitness L (leftChain times i hL) t := by
  obtain ⟨k,hkp,hkL,hk,hpath⟩ := h
  have hpv : p.val+1=i.val := congrArg Fin.val hp
  have hkp' : k.val ≤ p.val := hkp
  let m : Fin L := ⟨p.val-k.val,hkL⟩
  have hm : leftPosition i hL m = k := by apply Fin.ext; simp only [leftPosition,m]; omega
  rw [chain_witness_iff]
  refine ⟨m,?_,?_⟩
  · simpa only [leftChain,hm] using hk
  · intro j hj
    change times (.inr (leftPosition i hL j)) < t
    apply hpath
    · change k.val < i.val-1-j.val
      have hj' : j.val < m.val := hj
      dsimp [m] at hj'
      omega
    · change i.val-1-j.val ≤ p.val
      omega

lemma right_witness_chain {R L : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hR : i.val+L < R) (t : ℝ) (h : RightWitness times L i t) :
    ChainWitness L (rightChain times i hR) t := by
  obtain ⟨k,hik,hkL,hk,hpath⟩ := h
  have hik' : i.val ≤ k.val := hik
  let m : Fin L := ⟨k.val-i.val,hkL⟩
  have hm : rightPosition i hR m = k := by apply Fin.ext; simp only [rightPosition,m]; omega
  rw [chain_witness_iff]
  refine ⟨m,?_,?_⟩
  · simpa only [rightChain,hm] using hk
  · intro j hj
    change times (.inr (rightBadPosition i hR j)) < t
    apply hpath
    · change i.val < i.val+j.val+1
      omega
    · change i.val+j.val+1 ≤ k.val
      have hj' : j.val < m.val := hj
      dsimp [m] at hj'
      omega

/-- Deterministic bridge from exclusion of an interior bad edge to the
canonical two-sided finite window event, with no probabilistic assumptions. -/
theorem excluded_edge_window {R L : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hLpos : 1 ≤ L) (hL : L ≤ i.val) (hR : i.val+L < R)
    (hi : i ∉ retainedBad times) :
    ChainWindow L (leftChain times i hL,rightChain times i hR) (times (.inr i)) := by
  let p : Fin R := ⟨i.val-1,by omega⟩
  have hp : p.succ = i.castSucc := by apply Fin.ext; simp only [Fin.val_succ,Fin.val_castSucc,p]; omega
  constructor
  · rcases left_exploration_alternative R times L i p hLpos hL hp hi with h|h
    · exact Or.inl (left_witness_chain times i p hL hp _ h)
    · right
      intro m
      exact h (leftPosition i hL m) (by change i.val-L ≤ i.val-1-m.val; omega)
        (by change i.val-1-m.val < i.val; omega)
  · rcases right_exploration_alternative R times L i hLpos hR hi with h|h
    · exact Or.inl (right_witness_chain times i hR _ h)
    · right
      intro m
      exact ⟨h.1 (rightPosition i hR m) (by change i.val ≤ i.val+m.val; omega)
          (by change i.val+m.val < i.val+L; omega),
        h.2 (rightBadPosition i hR m) (by change i.val < i.val+m.val+1; omega)
          (by change i.val+m.val+1 ≤ i.val+L; omega)⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedAnalytic -/
section
namespace SubmodularSecretary.FanBound
open Finset Set

lemma blockV_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ blockV s ∧ blockV s ≤ 1 := by
  have hz := z_bounds hs
  have hd : 0 < 1-(1-s)*s^12 := by linarith [hz.2]
  have hp : s^12 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hm := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.2)
  unfold blockV
  exact ⟨div_nonneg hs.1 hd.le,(div_le_one hd).mpr (by nlinarith)⟩

/-- Rigorous grouped exploration truncation bound from `bu3:baseline`. -/
theorem grouped_witness_formula : GroupedWitnessFormula := by
  intro L s hs
  have hz := z_bounds hs
  have hd : 0 < 1-(1-s)*s^12 := by linarith [hz.2]
  have hfix : s+blockV s*((1-s)*s^12) = blockV s := by
    have hm : blockV s*(1-(1-s)*s^12) = s := div_mul_cancel₀ s (ne_of_gt hd)
    nlinarith [hm]
  have hid : blockVFinite L s+blockV s*((1-s)*s^12)^L = blockV s := by
    induction L with
    | zero => simp [blockVFinite]
    | succ L ih =>
      simp only [blockVFinite,sum_range_succ] at *
      rw [pow_succ ((1-s)*s^12) L]
      linear_combination ih + ((1-s)*s^12)^L*hfix
  have hv := blockV_bounds hs
  have hp := pow_le_pow_left₀ hz.1 hz.2 L
  have hn := mul_nonneg hv.1 (pow_nonneg hz.1 L)
  have hu := mul_le_mul hv.2 hp (pow_nonneg hz.1 L) (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨by linarith,by linarith,by linarith⟩

lemma theta_deriv (t : ℝ) : HasDerivAt theta (t^13*(2*t-1)) t := by
  convert ((((hasDerivAt_id t).pow 14).div_const 14).const_sub (1/210)).add
    ((((hasDerivAt_id t).pow 15).const_mul 2).div_const 15) using 1
  · funext s
    rw [theta_polynomial]
    dsimp
  · dsimp
    ring

lemma theta_continuous : Continuous theta :=
  continuous_iff_continuousAt.mpr (fun t => (theta_deriv t).continuousAt)

lemma theta_monotone : MonotoneOn theta (Icc (1/2 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) theta_continuous.continuousOn
    (fun t _ => (theta_deriv t).hasDerivWithinAt)
  intro t ht
  have ht' := interior_subset ht
  exact mul_nonneg (pow_nonneg (by linarith [ht'.1] : 0 ≤ t) 13) (by linarith [ht'.1])

lemma theta_antitone : AntitoneOn theta (Icc (0 : ℝ) (1/2)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) theta_continuous.continuousOn
    (fun t _ => (theta_deriv t).hasDerivWithinAt)
  intro t ht
  have ht' := interior_subset ht
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht'.1 13) (by linarith [ht'.2])

lemma theta_minimum {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : theta (1/2) ≤ theta t := by
  by_cases h : t ≤ 1/2
  · exact theta_antitone ⟨ht.1,h⟩ (by norm_num) h
  · exact theta_monotone (by norm_num) ⟨le_of_not_ge h,ht.2⟩ (le_of_not_ge h)

lemma sigma_deriv (t : ℝ) : HasDerivAt sigma (2*t^2-t^3) t := by
  convert ((((hasDerivAt_id t).pow 3).const_mul 2).div_const 3).sub
    (((hasDerivAt_id t).pow 4).div_const 4) using 1
  · rfl
  · dsimp
    ring

lemma sigma_second (t : ℝ) : HasDerivAt (fun t : ℝ => 2*t^2-t^3) (4*t-3*t^2) t := by
  convert (((hasDerivAt_id t).pow 2).const_mul 2).sub ((hasDerivAt_id t).pow 3) using 1
  · funext s
    dsimp
  · dsimp
    ring

lemma sigma_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) sigma := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (show Continuous sigma by unfold sigma; fun_prop).continuousOn
    (fun t _ => (sigma_deriv t).hasDerivWithinAt)
    (fun t _ => (sigma_second t).hasDerivWithinAt)
  intro t ht
  have ht' := interior_subset ht
  nlinarith [mul_nonneg ht'.1 (show 0 ≤ 4-3*t by linarith [ht'.2])]

/-- Scalar facts used in the grouped-spoke aggregation, without numerical
certificate dependencies. -/
theorem grouped_scalar : GroupedScalar := by
  refine ⟨theta_monotone,sigma_convex,?_⟩
  intro t ht
  have hmin := theta_minimum ht
  have hp := pow_le_one₀ ht.1 ht.2 (n := 15)
  have ht0 : 0 ≤ t^14 := pow_nonneg ht.1 14
  have htheta : theta t ≤ 1/2 := by rw [theta_polynomial]; nlinarith
  have hchi : 0 ≤ chiBlock t := by
    unfold chiBlock
    have h := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 12+t by linarith [ht.1])
    nlinarith
  refine ⟨hmin,hchi,?_,?_,?_⟩
  · unfold chiBlock
    nlinarith [sq_nonneg t,ht.1]
  · unfold gammaBlock
    nlinarith [sq_nonneg t,ht.1]
  · unfold chiBlock gammaBlock cb
    linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockChainProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

abbrev BlockClock := ℝ × (Fin 12 → ℝ)
noncomputable def blockChainLaw (L : ℕ) : Measure (Fin L → BlockClock) :=
  Measure.pi (fun _ => clockLaw.prod (clockCube 12))
instance (L : ℕ) : IsProbabilityMeasure (blockChainLaw L) := by unfold blockChainLaw; infer_instance

/-- A grouped exploration step roots the current block, or traverses all
12 bad edges to the next block when its owner is late. -/
def BlockChainWitness : (L : ℕ) → (Fin L → BlockClock) → ℝ → Prop
  | 0, _, _ => False
  | L+1, z, t => (z 0).1 < t ∨
      (t ≤ (z 0).1 ∧ (∀ j, (z 0).2 j < t) ∧ BlockChainWitness L (fun i => z i.succ) t)

lemma blockChainWitness_measurable (L : ℕ) (t : ℝ) :
    MeasurableSet {z | BlockChainWitness L z t} := by
  induction L with
  | zero => simp [BlockChainWitness]
  | succ L ih =>
    have h1 : MeasurableSet {z : Fin (L+1) → BlockClock | (z 0).1 < t} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h2 : MeasurableSet {z : Fin (L+1) → BlockClock | t ≤ (z 0).1} :=
      measurableSet_le measurable_const (by fun_prop)
    have h3 : MeasurableSet {z : Fin (L+1) → BlockClock | ∀ j, (z 0).2 j < t} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) measurable_const
    exact h1.union (h2.inter (h3.inter (ih.preimage (by fun_prop))))

lemma block_extension_probability {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : Set α) (hE : MeasurableSet E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((clockLaw.prod (clockCube 12)).prod μ).real
      {z : BlockClock × α | z.1.1 < t ∨ (t ≤ z.1.1 ∧ (∀ j, z.1.2 j < t) ∧ z.2 ∈ E)} =
        t+(1-t)*t^12*μ.real E := by
  let A : Set (Fin 12 → ℝ) := {z | ∀ j, z j < t}
  have hA : MeasurableSet A := by
    simp only [A,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (measurable_pi_apply j) measurable_const
  have he : {z : BlockClock × α | z.1.1 < t ∨ (t ≤ z.1.1 ∧ (∀ j, z.1.2 j < t) ∧ z.2 ∈ E)} =
      ((Iio t ×ˢ univ) ×ˢ univ) ∪ ((Ici t ×ˢ A) ×ˢ E) := by ext z; simp [A,and_assoc]
  have hd : Disjoint ((Iio t ×ˢ (univ : Set (Fin 12 → ℝ))) ×ˢ (univ : Set α))
      ((Ici t ×ˢ A) ×ˢ E) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact (not_lt_of_ge (show t ≤ z.1.1 from hz'.1.1)) (show z.1.1 < t from hz.1.1)
  rw [he,measureReal_union hd ((measurableSet_Ici.prod hA).prod hE)]
  simp only [measureReal_prod_prod,probReal_univ,mul_one,clockLaw_Iio ht,clockLaw_Ici ht]
  rw [show (clockCube 12).real A = t^12 from clockCube_all_early 12 ht]

lemma blockVFinite_succ (L : ℕ) (t : ℝ) :
    blockVFinite (L+1) t = t+(1-t)*t^12*blockVFinite L t := by
  have hs : (∑ i ∈ range L, ((1-t)*t^12)^(i+1)) =
      ((1-t)*t^12)*∑ i ∈ range L, ((1-t)*t^12)^i := by
    simp_rw [pow_succ']
    rw [mul_sum]
  unfold blockVFinite
  rw [sum_range_succ',hs]
  simp only [pow_zero]
  ring

/-- Exact finite grouped-exploration probability in the independent block
model from `bu3:baseline`, for h=12. -/
theorem block_chain_probability (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (blockChainLaw L).real {z | BlockChainWitness L z t} = blockVFinite L t := by
  induction L with
  | zero => simp [BlockChainWitness,blockVFinite]
  | succ L ih =>
    let E : Set (BlockClock × (Fin L → BlockClock)) :=
      {z | z.1.1 < t ∨ (t ≤ z.1.1 ∧ (∀ j, z.1.2 j < t) ∧ BlockChainWitness L z.2 t)}
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (L+1) => clockLaw.prod (clockCube 12)) 0).measure_preimage_equiv E
    have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L+1) => BlockClock) 0) ⁻¹' E =
        {z | BlockChainWitness (L+1) z t} := by
      ext z
      simp only [E,BlockChainWitness,MeasurableEquiv.piFinSuccAbove_apply,Set.mem_preimage,Set.mem_ofPred_eq]
      rfl
    rw [he] at hp
    have hr : (blockChainLaw (L+1)).real {z | BlockChainWitness (L+1) z t} =
        ((clockLaw.prod (clockCube 12)).prod (blockChainLaw L)).real E := congrArg ENNReal.toReal hp
    rw [hr]
    change ((clockLaw.prod (clockCube 12)).prod (blockChainLaw L)).real
      {z | z.1.1 < t ∨ (t ≤ z.1.1 ∧ (∀ j, z.1.2 j < t) ∧ z.2 ∈ {z | BlockChainWitness L z t})} = _
    rw [block_extension_probability _ _ (blockChainWitness_measurable L t) ht,ih,blockVFinite_succ]

/-- The probability of an unrooted depth-L grouped tail is exactly
((1-t)t^12)^L and hence at most 13^(-L). -/
theorem block_chain_tail_probability (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (blockChainLaw L).real {z | ∀ i, t ≤ (z i).1 ∧ ∀ j, (z i).2 j < t} = ((1-t)*t^12)^L := by
  have he : {z : Fin L → BlockClock | ∀ i, t ≤ (z i).1 ∧ ∀ j, (z i).2 j < t} =
      Set.univ.pi (fun _ => Ici t ×ˢ {v : Fin 12 → ℝ | ∀ j, v j < t}) := by ext z; simp
  rw [he,Measure.real,blockChainLaw,Measure.pi_pi,ENNReal.toReal_prod]
  change (∏ _i : Fin L, (clockLaw.prod (clockCube 12)).real
    (Ici t ×ˢ {v : Fin 12 → ℝ | ∀ j, v j < t})) = _
  simp only [measureReal_prod_prod,clockLaw_Ici ht,clockCube_all_early 12 ht,
    prod_const,card_univ,Fintype.card_fin]

theorem block_chain_tail_probability_le (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (blockChainLaw L).real {z | ∀ i, t ≤ (z i).1 ∧ ∀ j, (z i).2 j < t} ≤ (1/13 : ℝ)^L := by
  rw [block_chain_tail_probability L ht]
  exact pow_le_pow_left₀ (z_bounds ht).1 (z_bounds ht).2 L

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockChainEvents -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

/-- The recursive exploration event equals the usual finite early-spoke
witness: some spoke is early and every preceding bad edge is early. -/
theorem block_chain_witness_iff (L : ℕ) (z : Fin L → BlockClock) (t : ℝ) :
    BlockChainWitness L z t ↔ ∃ k : Fin L, (z k).1 < t ∧ ∀ j : Fin L, j < k → ∀ r, (z j).2 r < t := by
  induction L with
  | zero => simp [BlockChainWitness]
  | succ L ih =>
    rw [BlockChainWitness,ih]
    constructor
    · rintro (h|⟨h0,hbad,k,hk,hpath⟩)
      · exact ⟨0,h,fun j hj => False.elim (by change j.val < 0 at hj; omega)⟩
      · refine ⟨k.succ,hk,?_⟩
        intro j hj
        revert hj
        refine Fin.cases (fun _ => hbad) (fun j hj => ?_) j
        exact hpath j (Fin.succ_lt_succ_iff.mp hj)
    · rintro ⟨k,hk,hpath⟩
      by_cases h0 : (z 0).1 < t
      · exact Or.inl h0
      right
      refine ⟨le_of_not_gt h0,?_,?_⟩
      · apply hpath 0
        have hk0 : k ≠ 0 := by intro h; exact h0 (h ▸ hk)
        have hkv : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        change 0 < k.val
        omega
      · revert hk hpath
        refine Fin.cases ?_ (fun k hk hpath => ?_) k
        · intro hk _
          exact False.elim (h0 hk)
        · refine ⟨k,hk,?_⟩
          intro j hj
          exact hpath j.succ (Fin.succ_lt_succ_iff.mpr hj)


/-- Upper exploration event: a finite witness or a completely unrooted tail. -/
def ChainCap (L : ℕ) (z : Fin L → ℝ × ℝ) (t : ℝ) : Prop :=
  ChainWitness L z t ∨ ∀ i, t ≤ (z i).1 ∧ (z i).2 < t

def BlockChainCap (L : ℕ) (z : Fin L → BlockClock) (t : ℝ) : Prop :=
  BlockChainWitness L z t ∨ ∀ i, t ≤ (z i).1 ∧ ∀ r, (z i).2 r < t

/-- Expand each block into twelve consecutive vertices with one owner clock. -/
def flattenBlockChain {L : ℕ} (z : Fin L → BlockClock) : Fin (12*L) → ℝ × ℝ :=
  fun i => ((z ⟨i.val/12,by omega⟩).1, (z ⟨i.val/12,by omega⟩).2 ⟨i.val%12,by omega⟩)

/-- Deterministic compression of a vertex exploration to a block exploration.
Repeated owner times within a block are treated exactly, not as independent. -/
theorem chain_cap_flatten {L : ℕ} (z : Fin L → BlockClock) (t : ℝ) :
    ChainCap (12*L) (flattenBlockChain z) t → BlockChainCap L z t := by
  rintro (hw|ht)
  · left
    rw [chain_witness_iff] at hw
    rw [block_chain_witness_iff]
    obtain ⟨k,hk,hpath⟩ := hw
    refine ⟨⟨k.val/12,by omega⟩,hk,?_⟩
    intro j hj r
    change j.val < k.val/12 at hj
    let a : Fin (12*L) := ⟨12*j.val+r.val,by omega⟩
    have ha : a < k := by change a.val < k.val; dsimp [a]; omega
    have hb := hpath a ha
    have he : flattenBlockChain z a = ((z j).1,(z j).2 r) := by
      have h1 : (⟨a.val/12,by omega⟩ : Fin L) = j := by apply Fin.ext; dsimp [a]; omega
      have h2 : (⟨a.val%12,by omega⟩ : Fin 12) = r := by apply Fin.ext; dsimp [a]; omega
      simp only [flattenBlockChain,h1,h2]
    simpa only [he] using hb
  · right
    intro j
    have hsp := (ht ⟨12*j.val,by omega⟩).1
    have h1 : (⟨(12*j.val)/12,by omega⟩ : Fin L) = j := by apply Fin.ext; dsimp only; omega
    refine ⟨by simpa only [flattenBlockChain,h1] using hsp,?_⟩
    intro r
    have hb := (ht ⟨12*j.val+r.val,by omega⟩).2
    have h2 : (⟨(12*j.val+r.val)/12,by omega⟩ : Fin L) = j := by apply Fin.ext; dsimp only; omega
    have h3 : (⟨(12*j.val+r.val)%12,by omega⟩ : Fin 12) = r := by apply Fin.ext; dsimp only; omega
    simpa only [flattenBlockChain,h2,h3] using hb

/-- If the initial vertices have one late owner, a capped exploration must
cross every intervening bad edge before it continues into the remaining chain. -/
theorem chain_cap_drop_prefix {K L : ℕ} (z : Fin (K+L) → ℝ × ℝ) (u t : ℝ)
    (howner : ∀ j : Fin K, (z (j.castAdd L)).1 = u) (hu : t ≤ u)
    (hz : ChainCap (K+L) z t) :
    (∀ j : Fin K, (z (j.castAdd L)).2 < t) ∧
      ChainCap L (fun i => z (i.natAdd K)) t := by
  rcases hz with hw|ht
  · rw [chain_witness_iff] at hw
    obtain ⟨k,hk,hpath⟩ := hw
    have hkK : K ≤ k.val := by
      by_contra hn
      let j : Fin K := ⟨k.val,by omega⟩
      have he : j.castAdd L = k := by apply Fin.ext; rfl
      have ho := howner j
      rw [he] at ho
      linarith
    constructor
    · intro j
      exact hpath (j.castAdd L) (by change j.val < k.val; omega)
    · left
      rw [chain_witness_iff]
      let a : Fin L := ⟨k.val-K,by omega⟩
      have he : a.natAdd K = k := by apply Fin.ext; dsimp [a]; omega
      refine ⟨a,by simpa only [he] using hk,?_⟩
      intro j hj
      exact hpath (j.natAdd K) (by change K+j.val < k.val; change j.val < a.val at hj; dsimp [a] at hj; omega)
  · exact ⟨fun j => (ht (j.castAdd L)).2,Or.inr (fun i => ht (i.natAdd K))⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockWindowProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Capped grouped explorations on both sides of a boundary edge. An
unrooted depth-L tail is charged as if it connects to the hub. -/
def BlockChainWindow (L : ℕ) (z : (Fin L → BlockClock) × (Fin L → BlockClock)) (t : ℝ) : Prop :=
  (BlockChainWitness L z.1 t ∨ ∀ i, t ≤ (z.1 i).1 ∧ ∀ j, (z.1 i).2 j < t) ∧
  (BlockChainWitness L z.2 t ∨ ∀ i, t ≤ (z.2 i).1 ∧ ∀ j, (z.2 i).2 j < t)

lemma blockChainWitness_joint_measurable (L : ℕ) :
    MeasurableSet {z : ℝ × (Fin L → BlockClock) | BlockChainWitness L z.2 z.1} := by
  induction L with
  | zero => simp [BlockChainWitness]
  | succ L ih =>
    have h1 : MeasurableSet {z : ℝ × (Fin (L+1) → BlockClock) | (z.2 0).1 < z.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {z : ℝ × (Fin (L+1) → BlockClock) | z.1 ≤ (z.2 0).1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h3 : MeasurableSet {z : ℝ × (Fin (L+1) → BlockClock) | ∀ j, (z.2 0).2 j < z.1} :=
      by
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.union (h2.inter (h3.inter (ih.preimage (f := fun z : ℝ × (Fin (L+1) → BlockClock) => (z.1,fun i : Fin L => z.2 i.succ)) (by fun_prop))))

lemma blockChainWindow_measurable (L : ℕ) :
    MeasurableSet {z : ℝ × ((Fin L → BlockClock) × (Fin L → BlockClock)) |
      BlockChainWindow L z.2 z.1} := by
  have ht : MeasurableSet {z : ℝ × (Fin L → BlockClock) |
      ∀ i, z.1 ≤ (z.2 i).1 ∧ (∀ j, (z.2 i).2 j < z.1)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_le (f := fun z : ℝ × (Fin L → BlockClock) => z.1)
      (g := fun z => (z.2 i).1) (by fun_prop) (by fun_prop)).inter
      (by
        change MeasurableSet {z : ℝ × (Fin L → BlockClock) | ∀ j, (z.2 i).2 j < z.1}
        simp only [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j => measurableSet_lt
          (f := fun z : ℝ × (Fin L → BlockClock) => (z.2 i).2 j)
          (g := fun z => z.1) (by fun_prop) (by fun_prop))
  exact (((blockChainWitness_joint_measurable L).union ht).preimage
    (f := fun z : ℝ × ((Fin L → BlockClock) × (Fin L → BlockClock)) => (z.1,z.2.1)) (by fun_prop)).inter
    (((blockChainWitness_joint_measurable L).union ht).preimage
      (f := fun z : ℝ × ((Fin L → BlockClock) × (Fin L → BlockClock)) => (z.1,z.2.2)) (by fun_prop))

/-- The two-sided independent window bound in the proof of `bu3:baseline`.
This theorem concerns independent coordinates; the finite fan coupling is separate. -/
theorem block_chain_window_probability_le (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((blockChainLaw L).prod (blockChainLaw L)).real {z | BlockChainWindow L z t} ≤
      blockV t ^ 2 + 2*(1/13 : ℝ)^L := by
  let W : Set (Fin L → BlockClock) := {z | BlockChainWitness L z t}
  let T : Set (Fin L → BlockClock) := {z | ∀ i, t ≤ (z i).1 ∧ (∀ j, (z i).2 j < t)}
  have hs : {z | BlockChainWindow L z t} ⊆ ((W ×ˢ W) ∪ (T ×ˢ univ)) ∪ (univ ×ˢ T) := by
    rintro z ⟨hl,hr⟩
    rcases hl with hl|hl
    · rcases hr with hr|hr
      · exact Or.inl (Or.inl ⟨hl,hr⟩)
      · exact Or.inr ⟨mem_univ _,hr⟩
    · exact Or.inl (Or.inr ⟨hl,mem_univ _⟩)
  have hb := measureReal_mono (μ := (blockChainLaw L).prod (blockChainLaw L)) hs
  have hu := measureReal_union_le (μ := (blockChainLaw L).prod (blockChainLaw L))
    ((W ×ˢ W) ∪ (T ×ˢ univ)) (univ ×ˢ T)
  have hu' := measureReal_union_le (μ := (blockChainLaw L).prod (blockChainLaw L))
    (W ×ˢ W) (T ×ˢ univ)
  simp only [measureReal_prod_prod,probReal_univ,mul_one,one_mul] at hu hu'
  have hw : (blockChainLaw L).real W = blockVFinite L t := block_chain_probability L ht
  have htail : (blockChainLaw L).real T ≤ (1/13 : ℝ)^L := block_chain_tail_probability_le L ht
  have hnonneg : 0 ≤ blockVFinite L t := hw ▸ measureReal_nonneg
  have happrox := (grouped_witness_formula L t ht).2.1
  have hr := (blockV_bounds ht).1
  have hsquare : blockVFinite L t * blockVFinite L t ≤ blockV t ^ 2 := by nlinarith
  rw [hw] at hu'
  linarith


end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedWindows -/
section
namespace SubmodularSecretary.FanBound

/-- Clocks on a grouped fan, before specifying the random owner assignment. -/
def blockClocks {M : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ) : FanEdge (12*M) → ℝ :=
  Sum.elim (fun i => u (groupOf i)) z

def blockBoundary {M : ℕ} (p : Fin M) : Fin (12*M) := ⟨12*p.val,by omega⟩

def leftBlockChain {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hL : L ≤ p.val) : Fin L → BlockClock :=
  fun k => (u (leftPosition p hL k), fun r => z ⟨12*(p.val-k.val)-1-r.val,by omega⟩)

def rightBlockChain {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hR : p.val+L < M) : Fin L → BlockClock :=
  fun k => (u (rightPosition p hR k), fun r => z ⟨12*(p.val+k.val)+r.val+1,by omega⟩)

lemma left_block_chain_flatten {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hL : L ≤ p.val) :
    leftChain (blockClocks u z) (blockBoundary p) (show 12*L ≤ (blockBoundary p).val by
      dsimp [blockBoundary]; omega) = flattenBlockChain (leftBlockChain u z p hL) := by
  funext k
  apply Prod.ext
  · change u (groupOf (leftPosition (blockBoundary p) _ k)) =
      u (leftPosition p hL ⟨k.val/12,by omega⟩)
    congr 1
    apply Fin.ext
    dsimp [groupOf,leftPosition,blockBoundary]
    omega
  · change z (leftPosition (blockBoundary p) _ k) =
      z ⟨12*(p.val-k.val/12)-1-k.val%12,by omega⟩
    congr 1
    apply Fin.ext
    dsimp [leftPosition,blockBoundary]
    omega

lemma right_block_chain_flatten {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hR : p.val+L < M) :
    rightChain (blockClocks u z) (blockBoundary p) (show (blockBoundary p).val+12*L < 12*M by
      dsimp [blockBoundary]; omega) = flattenBlockChain (rightBlockChain u z p hR) := by
  funext k
  apply Prod.ext
  · change u (groupOf (rightPosition (blockBoundary p) _ k)) =
      u (rightPosition p hR ⟨k.val/12,by omega⟩)
    congr 1
    apply Fin.ext
    dsimp [groupOf,rightPosition,blockBoundary]
    omega
  · change z (rightBadPosition (blockBoundary p) _ k) =
      z ⟨12*(p.val+k.val/12)+k.val%12+1,by omega⟩
    congr 1
    apply Fin.ext
    dsimp [rightBadPosition,blockBoundary]
    omega

/-- Deterministic finite-fan bridge for boundary edges in `bu3:baseline`.
The only repeated clocks are the common owner clocks within each block. -/
theorem excluded_boundary_block_window {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hLpos : 1 ≤ L) (hL : L ≤ p.val) (hR : p.val+L < M)
    (hex : blockBoundary p ∉ retainedBad (blockClocks u z)) :
    BlockChainWindow L (leftBlockChain u z p hL,rightBlockChain u z p hR)
      (z (blockBoundary p)) := by
  have h := excluded_edge_window (blockClocks u z) (blockBoundary p)
    (L := 12*L) (by omega) (by dsimp [blockBoundary]; omega)
    (by dsimp [blockBoundary]; omega) hex
  change ChainCap (12*L) (leftChain (blockClocks u z) (blockBoundary p) _) (z (blockBoundary p)) ∧
    ChainCap (12*L) (rightChain (blockClocks u z) (blockBoundary p) _) (z (blockBoundary p)) at h
  rw [left_block_chain_flatten u z p hL,right_block_chain_flatten u z p hR] at h
  exact ⟨chain_cap_flatten _ _ h.1,chain_cap_flatten _ _ h.2⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma localRetention_measurable (t u : ℝ) : MeasurableSet (localRetention t u) := by
  have h1 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.1 < t} :=
    measurableSet_lt measurable_fst measurable_const
  have h2 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.1 < z.2.1} :=
    measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {z : ℝ × (ℝ × ℝ) | t < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h4 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.1 < u} :=
    measurableSet_lt measurable_fst measurable_const
  have h5 : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.1 < z.2.2} :=
    measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)
  exact (h1.inter h2).union (h3.inter (h4.inter h5))

lemma localRetention_fiber {t u s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hne : s ≠ t) :
    (clockLaw.prod clockLaw).real {z | (s,z) ∈ localRetention t u} =
      (Iio (max t u)).indicator (fun s : ℝ => 1-s) s := by
  by_cases hst : s < t
  · have he : {z | (s,z) ∈ localRetention t u} = Ioi s ×ˢ (Set.univ : Set ℝ) := by
      ext z; simp [localRetention,hst,not_lt.mpr hst.le]
    rw [he,measureReal_prod_prod,clockLaw_Ioi hs,probReal_univ,mul_one]
    simp [lt_max_of_lt_left hst]
  · have hts : t < s := lt_of_le_of_ne (le_of_not_gt hst) (Ne.symm hne)
    by_cases hsu : s < u
    · have he : {z | (s,z) ∈ localRetention t u} = (Set.univ : Set ℝ) ×ˢ Ioi s := by
        ext z; simp [localRetention,hst,hts,hsu]
      rw [he,measureReal_prod_prod,clockLaw_Ioi hs,probReal_univ,one_mul]
      simp [lt_max_of_lt_right hsu]
    · have he : {z | (s,z) ∈ localRetention t u} = ∅ := by
        ext z; simp [localRetention,hst,hsu]
      have hm : ¬s < max t u := not_lt.mpr (max_le (le_of_not_gt hst) (le_of_not_gt hsu))
      simp [he,hm]

/-- Exact conditional probability in `bu3:local`(c): w-w²/2 with
w=max(t,u), under the independent uniform law of the three carrier clocks. -/
theorem boundary_retention_probability {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod (clockLaw.prod clockLaw)).real (localRetention t u) =
      max t u-(max t u)^2/2 := by
  rw [probability_fibers clockLaw _ _ (localRetention_measurable t u)]
  have hne : ∀ᵐ s ∂clockLaw, s ≠ t := by
    let : NullSingletonClass clockLaw := by unfold clockLaw; infer_instance
    exact clockLaw.ae_ne t
  have he : (∫ s, (clockLaw.prod clockLaw).real {z | (s,z) ∈ localRetention t u} ∂clockLaw) =
      ∫ s, (Iio (max t u)).indicator (fun s : ℝ => 1-s) s ∂clockLaw := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc,hne] with s hs hst
    exact localRetention_fiber hs hst
  rw [he,clockIntegral_Iio ⟨le_max_of_le_left ht.1,max_le ht.2 hu.2⟩]
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s : ℝ => s)
    (continuous_const.intervalIntegrable 0 (max t u)) (continuous_id.intervalIntegrable 0 (max t u))]
  simp [intervalIntegral.integral_const,integral_id]

/-- Combined exact local clock calculations, with the explicit scope in
`LocalClockProbabilities`. -/
theorem local_clock_probabilities : LocalClockProbabilities :=
  ⟨fun _ ht => boundary_eligible_probability ht,
   fun _ ht => local_exclusion_probability ht,
   fun _ ht _ hu => boundary_retention_probability ht hu,
   fun _ ht => isolated_block_probability ht⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedLocal -/
section
namespace SubmodularSecretary.FanBound
open Finset Set MeasureTheory

def previousBlock {M : ℕ} (p : Fin M) : Fin M := ⟨p.val-1,by omega⟩
def boundaryLeftInternal {M : ℕ} (p : Fin M) : Fin (12*M) := ⟨12*p.val-1,by omega⟩
def boundaryRightInternal {M : ℕ} (p : Fin M) : Fin (12*M) := ⟨12*p.val+1,by omega⟩

def sharedCarrierClocks {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M) : ℝ × (ℝ × ℝ) :=
  (z (blockBoundary p),(z (boundaryLeftInternal p),z (boundaryRightInternal p)))

/-- The local event of `bu3:local`(c), with both adjacent blocks rejected.
The first boundary meets the hub and is excluded from this count. -/
def SharedBoundaryAt {M : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (S : Finset (Fin M)) (p : Fin M) : Prop :=
  0 < p.val ∧ p ∈ S ∧ previousBlock p ∈ S ∧
    sharedCarrierClocks z p ∈ localRetention (u (previousBlock p)) (u p)

noncomputable def sharedLocalCount {M : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (S : Finset (Fin M)) : ℕ := by
  classical
  exact (Finset.univ.filter (SharedBoundaryAt u z S)).card

lemma previous_vertex_group {M : ℕ} (p : Fin M) (hp : 0 < p.val) :
    groupOf (boundaryLeftInternal p) = previousBlock p := by
  apply Fin.ext
  dsimp [groupOf,boundaryLeftInternal,previousBlock]
  omega

lemma boundary_vertex_group {M : ℕ} (p : Fin M) : groupOf (blockBoundary p) = p := by
  apply Fin.ext
  dsimp [groupOf,blockBoundary]
  omega

/-- The canonical shared-boundary event implies actual retention in the
finite grouped fan. Both cases use an isolated endpoint before its carrier. -/
theorem shared_boundary_retained {M : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 0 < p.val)
    (he : sharedCarrierClocks z p ∈ localRetention (u (previousBlock p)) (u p)) :
    blockBoundary p ∈ retainedBad (blockClocks u z) := by
  change (z (blockBoundary p) < u (previousBlock p) ∧
      z (blockBoundary p) < z (boundaryLeftInternal p)) ∨
    (u (previousBlock p) < z (blockBoundary p) ∧ z (blockBoundary p) < u p ∧
      z (blockBoundary p) < z (boundaryRightInternal p)) at he
  rcases he with h|h
  · apply boundary_retained_left (blockClocks u z) (blockBoundary p) (boundaryLeftInternal p)
    · apply Fin.ext
      dsimp [blockBoundary,boundaryLeftInternal]
      omega
    · change z (blockBoundary p) ≤ u (groupOf (boundaryLeftInternal p))
      rw [previous_vertex_group p hp]
      exact h.1.le
    · exact h.2.le
  · apply boundary_retained_right (blockClocks u z) (blockBoundary p)
    · change z (blockBoundary p) ≤ u (groupOf (blockBoundary p))
      rw [boundary_vertex_group]
      exact h.2.1.le
    · intro j hj
      have hv := congrArg Fin.val hj
      have hj' : j = boundaryRightInternal p := by
        apply Fin.ext
        dsimp [blockBoundary,boundaryRightInternal] at *
        omega
      subst j
      exact h.2.2.le

/-- Every counted local event is a retained boundary between two rejected
blocks, so it contributes to the actual E_Z in `bu3:forest`. -/
theorem shared_local_count_le {M : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (S : Finset (Fin M)) :
    sharedLocalCount u z S ≤
      (rightBoundary (retainedBad (blockClocks u z)) S ∩
        leftBoundary (retainedBad (blockClocks u z)) S).card := by
  classical
  let B := univ.filter (SharedBoundaryAt u z S)
  have hinj : Function.Injective (blockBoundary (M := M)) := by
    intro a b hab
    have h := congrArg Fin.val hab
    apply Fin.ext
    dsimp [blockBoundary] at h
    omega
  have hsub : B.image blockBoundary ⊆
      rightBoundary (retainedBad (blockClocks u z)) S ∩
        leftBoundary (retainedBad (blockClocks u z)) S := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    have hh := (Finset.mem_filter.mp hp).2
    have hp0 : 0 < p.val := hh.1
    have hret := shared_boundary_retained u z p hh.1 hh.2.2.2
    have hmod : (blockBoundary p).val % 12 = 0 := by dsimp [blockBoundary]; omega
    apply Finset.mem_inter.mpr
    constructor
    · exact Finset.mem_filter.mpr ⟨hret,hmod,by simpa only [boundary_vertex_group] using hh.2.1⟩
    · apply Finset.mem_filter.mpr
      refine ⟨hret,hmod,boundaryLeftInternal p,?_,?_⟩
      · change boundaryLeftInternal p ∈ univ.filter (fun i => groupOf i ∈ S)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [previous_vertex_group p hh.1]; exact hh.2.2.1⟩
      · apply Fin.ext
        dsimp [boundaryLeftInternal,blockBoundary]
        omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact hc

theorem shared_count_le_actual {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → FanTime)
    (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) :
    sharedLocalCount (fun p => (t (spokeOwner τ p) : ℝ)) z (rejectedBlocks τ Z) ≤
      groupedSharedCount τ t z Z :=
  shared_local_count_le _ _ _

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedExclusion -/
section
namespace SubmodularSecretary.FanBound
open Finset SimpleGraph

/-- A boundary is excluded when its left block is rooted and its right
endpoint has an early path through the right block to the next rooted block.
This is W1 for the owner on the right and W2 for the owner on the left. -/
theorem grouped_boundary_excluded_right_path {M : ℕ}
    (U : Fin M → ℝ) (z : Fin (12*M) → ℝ) (p : Fin M)
    (hp : 0 < p.val) (hn : p.val+1 < M)
    (hl : U (previousBlock p) < z (blockBoundary p))
    (hr : U ⟨p.val+1,hn⟩ < z (blockBoundary p))
    (hpath : ∀ i : Fin (12*M), 12*p.val < i.val → i.val ≤ 12*(p.val+1) →
      z i < z (blockBoundary p)) :
    blockBoundary p ∉ retainedBad (blockClocks U z) := by
  let k : Fin (12*M) := ⟨12*(p.val+1),by omega⟩
  have hk : groupOf k = ⟨p.val+1,hn⟩ := by
    apply Fin.ext
    dsimp [groupOf,k]
    omega
  have hleft : (graphBefore (blockClocks U z) (z (blockBoundary p))).Reachable
      0 (blockBoundary p).castSucc := by
    have hh := spoke_reachable (blockClocks U z) (boundaryLeftInternal p)
      (z (blockBoundary p)) (by
        change U (groupOf (boundaryLeftInternal p)) < _
        rw [previous_vertex_group p hp]
        exact hl)
    have he : (boundaryLeftInternal p).succ = (blockBoundary p).castSucc := by
      apply Fin.ext
      dsimp [boundaryLeftInternal,blockBoundary]
      omega
    rwa [he] at hh
  have hright : (graphBefore (blockClocks U z) (z (blockBoundary p))).Reachable
      0 (blockBoundary p).succ := by
    have hh := spoke_reachable (blockClocks U z) k (z (blockBoundary p)) (by
      change U (groupOf k) < _
      rw [hk]
      exact hr)
    apply hh.trans
    apply Reachable.symm
    apply early_path_reachable (blockClocks U z) (blockBoundary p).succ k.succ _
    · change 12*p.val+1 ≤ 12*(p.val+1)+1
      omega
    · intro i hpi hik
      change z i < _
      apply hpath i <;> dsimp [blockBoundary,k] at hpi hik <;> omega
  exact two_hub_paths_exclude (blockClocks U z) (blockBoundary p) hleft hright

/-- The mirror early path excludes a boundary. This is W2 for the owner
on the right and W1 for the owner on the left. The far endpoint is in the
block two positions to the left of the boundary's right block. -/
theorem grouped_boundary_excluded_left_path {M : ℕ}
    (U : Fin M → ℝ) (z : Fin (12*M) → ℝ) (p : Fin M) (hp : 2 ≤ p.val)
    (hl : U ⟨p.val-2,by omega⟩ < z (blockBoundary p))
    (hr : U p < z (blockBoundary p))
    (hpath : ∀ i : Fin (12*M), 12*(p.val-1) ≤ i.val → i.val < 12*p.val →
      z i < z (blockBoundary p)) :
    blockBoundary p ∉ retainedBad (blockClocks U z) := by
  let k : Fin (12*M) := ⟨12*(p.val-1)-1,by omega⟩
  have hk : groupOf k = ⟨p.val-2,by omega⟩ := by
    apply Fin.ext
    dsimp [groupOf,k]
    omega
  have hleft : (graphBefore (blockClocks U z) (z (blockBoundary p))).Reachable
      0 (blockBoundary p).castSucc := by
    have hh := spoke_reachable (blockClocks U z) k (z (blockBoundary p)) (by
      change U (groupOf k) < _
      rw [hk]
      exact hl)
    apply hh.trans
    apply early_path_reachable (blockClocks U z) k.succ (blockBoundary p).castSucc _
    · change 12*(p.val-1)-1+1 ≤ 12*p.val
      omega
    · intro i hki hip
      change z i < _
      apply hpath i <;> dsimp [blockBoundary,k] at hki hip <;> omega
  have hright : (graphBefore (blockClocks U z) (z (blockBoundary p))).Reachable
      0 (blockBoundary p).succ := by
    apply spoke_reachable
    change U (groupOf (blockBoundary p)) < _
    rw [boundary_vertex_group]
    exact hr
  exact two_hub_paths_exclude (blockClocks U z) (blockBoundary p) hleft hright

/-- All four oriented W1/W2 cases of the paper's local exclusion lemma. -/
theorem grouped_local_exclusion : GroupedLocalExclusion := by
  intro M U z p hp hn
  dsimp only
  intro h
  rcases h with ⟨_,hl,hr,hpath⟩ | ⟨hr,_,hl,hpath⟩ | ⟨_,hl,hr,hpath⟩ | ⟨hl,_,hr,hpath⟩
  · exact grouped_boundary_excluded_right_path U z p (by omega) hn hl hr hpath
  · exact grouped_boundary_excluded_left_path U z p hp hl hr hpath
  · exact grouped_boundary_excluded_left_path U z p hp hl hr hpath
  · exact grouped_boundary_excluded_right_path U z p (by omega) hn hl hr hpath

end SubmodularSecretary.FanBound
end

/-! ## FanBound.UniformFinite -/
section
open scoped ENNReal

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def finiteUniform (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] : Measure α :=
  (PMF.uniformOfFintype α).toMeasure
instance {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (finiteUniform α) := by unfold finiteUniform; infer_instance

lemma finiteUniform_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    finiteUniform α {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [finiteUniform,PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),PMF.uniformOfFintype_apply]

lemma finiteUniform_integral {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ a, f a ∂finiteUniform α) = (Fintype.card α : ℝ)⁻¹*∑ a, f a := by
  rw [finiteUniform,PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
  rw [mul_sum]

lemma finiteUniform_equiv {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (e : α ≃ β) : MeasurePreserving e (finiteUniform α) (finiteUniform β) := by
  refine ⟨measurable_of_finite e,?_⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite e) (MeasurableSet.singleton b)]
  have he : e ⁻¹' {b} = {e.symm b} := by
    ext a
    exact e.eq_symm_apply.symm
  rw [he,finiteUniform_singleton,finiteUniform_singleton,Fintype.card_congr e]

lemma finiteUniform_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    finiteUniform (α × β) = (finiteUniform α).prod (finiteUniform β) := by
  apply Measure.ext_of_singleton
  rintro ⟨a,b⟩
  rw [finiteUniform_singleton,← Set.singleton_prod_singleton,Measure.prod_prod,
    finiteUniform_singleton,finiteUniform_singleton,Fintype.card_prod,Nat.cast_mul,ENNReal.mul_inv] <;> simp

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FiniteSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma finiteUniform_pi (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    finiteUniform (ι → α) = Measure.pi (fun _ : ι => finiteUniform α) := by
  apply Measure.ext_of_singleton
  intro f
  rw [finiteUniform_singleton,Measure.pi_singleton]
  simp [finiteUniform_singleton,ENNReal.inv_pow]

lemma finiteUniform_selection {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : κ → ι) (hf : Function.Injective f) :
    (finiteUniform (ι → α)).map (fun z i => z (f i)) = finiteUniform (κ → α) := by
  rw [finiteUniform_pi,finiteUniform_pi]
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => finiteUniform α) hf
  simpa only [Measure.infinitePi_eq_pi] using h

lemma finiteUniform_pair_selection {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (i j : ι) (hij : i ≠ j) :
    (finiteUniform (ι → α)).map (fun z => (z i,z j)) =
      (finiteUniform α).prod (finiteUniform α) := by
  let f : Fin 2 → ι := ![i,j]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f,Ne.symm hij]
  have h := (measurePreserving_piFinTwo (fun _ : Fin 2 => finiteUniform α)).map_eq
  rw [← finiteUniform_pi,← finiteUniform_selection f hf,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

/-- Two independent uniform draws from a finite population coincide with
probability exactly the reciprocal population size. -/
theorem finiteUniform_pair_collision {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (i j : ι) (hij : i ≠ j) :
    (finiteUniform (ι → α)).real {z | z i=z j} = 1/(Fintype.card α : ℝ) := by
  have hd : MeasurableSet {z : α × α | z.1=z.2} := (Set.toFinite _).measurableSet
  have hm : Measurable (fun z : ι → α => (z i,z j)) := by fun_prop
  have he : {z : ι → α | z i=z j} = (fun z => (z i,z j)) ⁻¹' {z : α × α | z.1=z.2} := rfl
  rw [he,← map_measureReal_apply hm hd,finiteUniform_pair_selection i j hij,
    probability_fibers _ _ _ hd]
  have hf (a : α) : (finiteUniform α).real {b | a=b} = 1/(Fintype.card α : ℝ) := by
    have he : {b | a=b} = {a} := by ext b; simp [eq_comm]
    rw [he,Measure.real,finiteUniform_singleton]
    simp
  simp only [Set.mem_ofPred_eq,hf,integral_const,probReal_univ,one_smul]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalCDF -/
section
namespace SubmodularSecretary.FanBound
open Finset Set MeasureTheory

noncomputable def ownerCDF {n : ℕ} (t : Fin n → FanTime) (s : ℝ) : ℝ := by
  classical
  exact ((univ.filter (fun a => (t a : ℝ) ≤ s)).card : ℝ)/n
noncomputable def ownerEarly {n : ℕ} (t : Fin n → FanTime) (s : ℝ) : ℝ := by
  classical
  exact ((univ.filter (fun a => (t a : ℝ) < s)).card : ℝ)/n

lemma ownerCDF_bounds {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime) (s : ℝ) :
    0 ≤ ownerCDF t s ∧ ownerCDF t s ≤ 1 := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · unfold ownerCDF; positivity
  · unfold ownerCDF
    apply (div_le_one hnr).mpr
    exact_mod_cast (show (univ.filter (fun a => (t a : ℝ) ≤ s)).card ≤ n by
      simpa using card_filter_le (univ : Finset (Fin n)) (fun a => (t a : ℝ) ≤ s))

lemma empirical_error_cdf {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime) :
    0 ≤ empiricalError t ∧ empiricalError t ≤ 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |ownerCDF t s-s| ≤ empiricalError t := by
  let S : Set ℝ := {v | ∃ s ∈ Icc (0 : ℝ) 1, v=|ownerCDF t s-s|}
  have hne : S.Nonempty := ⟨|ownerCDF t 0-0|,0,by norm_num,rfl⟩
  have hbound : ∀ v ∈ S, v ≤ 1 := by
    rintro v ⟨s,hs,rfl⟩
    have hb := ownerCDF_bounds hn t s
    rw [abs_le]
    exact ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hB : BddAbove S := ⟨1,hbound⟩
  have he : empiricalError t = sSup S := rfl
  rw [he]
  refine ⟨?_,csSup_le hne hbound,?_⟩
  · exact (abs_nonneg _).trans (le_csSup hB (show |ownerCDF t 0-0| ∈ S from ⟨0,by norm_num,rfl⟩))
  · intro s hs
    exact le_csSup hB ⟨s,hs,rfl⟩

/-- The Kolmogorov discrepancy also controls strict-before owner times,
including tied clocks and atoms at zero and one. -/
theorem empirical_error_strict {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : |ownerEarly t s-s| ≤ empiricalError t := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have herr := empirical_error_cdf hn t
  have hnonneg : 0 ≤ ownerEarly t s := by unfold ownerEarly; positivity
  have hupper : ownerEarly t s ≤ ownerCDF t s := by
    apply div_le_div_of_nonneg_right _ hnr.le
    exact_mod_cast Finset.card_le_card (show
      univ.filter (fun a => (t a : ℝ) < s) ⊆ univ.filter (fun a => (t a : ℝ) ≤ s) from
      fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.le⟩)
  have hlower : s ≤ ownerEarly t s+empiricalError t := by
    by_cases hs0 : s=0
    · rw [hs0]; exact add_nonneg (by unfold ownerEarly; positivity) herr.1
    have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    apply le_of_forall_pos_le_add
    intro δ hδ
    let r := max 0 (s-δ)
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _,max_le (by norm_num) (by linarith [hs.2])⟩
    have hrs : r < s := max_lt hsp (by linarith)
    have hsub : ownerCDF t r ≤ ownerEarly t s := by
      apply div_le_div_of_nonneg_right _ hnr.le
      exact_mod_cast Finset.card_le_card (show
        univ.filter (fun a => (t a : ℝ) ≤ r) ⊆ univ.filter (fun a => (t a : ℝ) < s) from
        fun a ha => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp ha).2 hrs⟩)
    have he := (abs_le.mp (herr.2.2 r hr)).1
    have hrlo : s-δ ≤ r := le_max_right _ _
    linarith
  rw [abs_le]
  exact ⟨by linarith,by linarith [(abs_le.mp (herr.2.2 s hs)).2]⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalBoundary -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

/-- Conditional probability of boundary eligibility after subtracting the
local W1/W2 exclusion. x and y are strict and non-strict owner CDF values.
The value at s=t is immaterial when the boundary carrier is uniform. -/
noncomputable def boundarySection (t s x y : ℝ) : ℝ :=
  if s < t then 1-x^2*s^12 else (1-y)*(1-x*s^12)

lemma unit_product_distance {a b c d : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  have he : a*b-c*d = (a-c)*b+c*(b-d) := by ring
  rw [he]
  have hh := abs_add_le ((a-c)*b) (c*(b-d))
  simp only [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg hc.1] at hh
  have h₁ := mul_le_of_le_one_right (abs_nonneg (a-c)) hb.2
  have h₂ := mul_le_of_le_one_left (abs_nonneg (b-d)) hc.2
  linarith

lemma boundarySection_bounds (t : ℝ) {s x y : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    boundarySection t s x y ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ s^12 := pow_nonneg hs.1 _
  have hp1 : s^12 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hx2 : x^2 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have hxp := mul_le_mul hx.2 hp1 hp (by norm_num : (0 : ℝ) ≤ 1)
  have hxp0 := mul_nonneg hx.1 hp
  unfold boundarySection
  split_ifs
  · have hsq := mul_nonneg (sq_nonneg x) hp
    have hsq1 := mul_le_mul hx2 hp1 hp (by norm_num : (0 : ℝ) ≤ 1)
    constructor <;> nlinarith
  · constructor
    · exact mul_nonneg (by linarith [hy.2]) (by nlinarith)
    · nlinarith [mul_nonneg hy.1 (show 0 ≤ 1-x*s^12 by nlinarith)]

/-- Uniform error at most 2ε when the independent neighbouring owner law
has CDF discrepancy at most ε. Both strict and non-strict CDFs are allowed,
so tied owner timestamps cause no hidden continuity assumption. -/
theorem boundary_section_error (t : ℝ) {s x y ε : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxerr : |x-s| ≤ ε) (hyerr : |y-s| ≤ ε) :
    |boundarySection t s x y-boundarySection t s s s| ≤ 2*ε := by
  have hp : 0 ≤ s^12 := pow_nonneg hs.1 _
  have hp1 : s^12 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hmul : |(s-x)*s^12| ≤ |x-s| := by
    rw [abs_mul,abs_of_nonneg hp,abs_sub_comm s x]
    exact mul_le_of_le_one_right (abs_nonneg _) hp1
  unfold boundarySection
  split_ifs
  · have hh := unit_product_distance (a := x) (b := x) (c := s) (d := s) hx hs
    simp only [← pow_two] at hh
    have hsquare : |x^2-s^2| ≤ 2*ε := by nlinarith
    have he : 1-x^2*s^12-(1-s^2*s^12) = -(x^2-s^2)*s^12 := by ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp1).trans hsquare
  · have hxb : 1-x*s^12 ∈ Icc (0 : ℝ) 1 := by
      have hprod := mul_le_mul hx.2 hp1 hp (by norm_num : (0 : ℝ) ≤ 1)
      constructor <;> nlinarith [mul_nonneg hx.1 hp]
    have hh := unit_product_distance (a := 1-y) (b := 1-x*s^12)
      (c := 1-s) (d := 1-s*s^12) hxb ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have he₁ : |1-y-(1-s)| = |y-s| := by rw [show 1-y-(1-s)=-(y-s) by ring,abs_neg]
    have he₂ : |1-x*s^12-(1-s*s^12)| ≤ |x-s| := by
      convert hmul using 1 <;> congr 1 <;> ring
    rw [he₁] at hh
    linarith

lemma ownerEarly_bounds {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime) (s : ℝ) :
    ownerEarly t s ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · unfold ownerEarly; positivity
  · unfold ownerEarly
    apply (div_le_one hn').mpr
    exact_mod_cast (show (univ.filter (fun a => (t a : ℝ) < s)).card ≤ n by
      simpa using Finset.card_filter_le (univ : Finset (Fin n)) (fun a => (t a : ℝ) < s))

/-- Pointwise empirical-boundary comparison used for rejected-block credit. -/
theorem empirical_boundary_section_error {n : ℕ} (hn : 0 < n)
    (t : Fin n → FanTime) (u : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |boundarySection u s (ownerEarly t s) (ownerCDF t s)-boundarySection u s s s| ≤
      2*empiricalError t :=
  boundary_section_error u hs (ownerEarly_bounds hn t s) (ownerCDF_bounds hn t s)
    (empirical_error_strict hn t hs) ((empirical_error_cdf hn t).2.2 s hs)

lemma block_credit_center (t ε : ℝ) :
    11*t+2*((1+t^2)/2-theta t+2*ε) = 12*(1-gammaBlock t)+4*ε := by
  unfold gammaBlock
  ring

end SubmodularSecretary.FanBound
end


/-! ## FanBound.EmpiricalBoundaryIntegral -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

lemma ownerEarly_measurable {n : ℕ} (t : Fin n → FanTime) : Measurable (ownerEarly t) := by
  classical
  have hm : Measurable (fun s : ℝ => univ.filter (fun a => (t a : ℝ) < s)) := by
    apply measurable_finset_iff.mpr
    intro a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const measurable_id)
  exact ((measurable_of_finite (fun B : Finset (Fin n) => (B.card : ℝ))).comp hm).div_const n

lemma ownerCDF_measurable {n : ℕ} (t : Fin n → FanTime) : Measurable (ownerCDF t) := by
  classical
  have hm : Measurable (fun s : ℝ => univ.filter (fun a => (t a : ℝ) ≤ s)) := by
    apply measurable_finset_iff.mpr
    intro a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_id)
  exact ((measurable_of_finite (fun B : Finset (Fin n) => (B.card : ℝ))).comp hm).div_const n

lemma boundarySection_measurable (u : ℝ) (x y : ℝ → ℝ) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun s => boundarySection u s (x s) (y s)) := by
  unfold boundarySection
  exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)

lemma boundarySection_integrable (u : ℝ) (x y : ℝ → ℝ) (hx : Measurable x) (hy : Measurable y)
    (hxb : ∀ s ∈ Icc (0 : ℝ) 1, x s ∈ Icc (0 : ℝ) 1)
    (hyb : ∀ s ∈ Icc (0 : ℝ) 1, y s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun s => boundarySection u s (x s) (y s)) clockLaw := by
  apply Integrable.of_mem_Icc 0 1 (boundarySection_measurable u x y hx hy).aemeasurable
  exact (ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    boundarySection_bounds u hs (hxb s hs) (hyb s hs)

/-- The uniform-owner boundary allowance equals eligibility minus theta. -/
theorem uniform_boundary_section_integral {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ s, boundarySection u s s s ∂clockLaw) = (1+u^2)/2-theta u := by
  have he : (fun s => boundarySection u s s s) =
      fun s => (Iio u).indicator (fun s : ℝ => 1-s^14) s+
        (Ici u).indicator (fun s : ℝ => (1-s)*(1-s^13)) s := by
    funext s
    by_cases hs : s < u
    · rw [boundarySection,if_pos hs,
        indicator_of_mem (show s ∈ Iio u from hs),
        indicator_of_notMem (show s ∉ Ici u from not_le.mpr hs),add_zero]
      ring
    · rw [boundarySection,if_neg hs,
        indicator_of_notMem (show s ∉ Iio u from hs),
        indicator_of_mem (show s ∈ Ici u from le_of_not_gt hs),zero_add]
      ring
  have h1 : Integrable ((Iio u).indicator (fun s : ℝ => 1-s^14)) clockLaw :=
    (show Continuous (fun s : ℝ => 1-s^14) by fun_prop).integrableOn_Icc.indicator measurableSet_Iio
  have h2 : Integrable ((Ici u).indicator (fun s : ℝ => (1-s)*(1-s^13))) clockLaw :=
    (show Continuous (fun s : ℝ => (1-s)*(1-s^13)) by fun_prop).integrableOn_Icc.indicator measurableSet_Ici
  rw [he,integral_add h1 h2,clockIntegral_Iio hu,clockIntegral_Ici hu]
  have hleft : (∫ s in (0 : ℝ)..u, 1-s^14) = u-u^15/15 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => s^14)
      (continuous_const.intervalIntegrable 0 u) ((continuous_id.pow 14).intervalIntegrable 0 u)]
    norm_num [intervalIntegral.integral_const,integral_pow]
  have hright : (∫ s in u..1, (1-s)*(1-s^13)) =
      (1-u)-(1-u^2)/2-(∫ s in u..1, (1-s)*s^13) := by
    have hf : (fun s : ℝ => (1-s)*(1-s^13)) = fun s => (1-s)-(1-s)*s^13 := by funext s; ring
    rw [hf,intervalIntegral.integral_sub (f := fun s : ℝ => 1-s) (g := fun s => (1-s)*s^13)
      ((show Continuous (fun s : ℝ => 1-s) by fun_prop).intervalIntegrable u 1)
      ((show Continuous (fun s : ℝ => (1-s)*s^13) by fun_prop).intervalIntegrable u 1)]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun s => s)
      (continuous_const.intervalIntegrable u 1) (continuous_id.intervalIntegrable u 1)]
    simp [intervalIntegral.integral_const,integral_id]
  rw [hleft,hright]
  unfold theta
  ring

/-- Conditional independent-neighbour boundary mean, within 2ε of the
uniform calculation. Its actual finite-fan interpretation is separate. -/
theorem empirical_boundary_integral_bound {n : ℕ} (hn : 0 < n)
    (t : Fin n → FanTime) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ s, boundarySection u s (ownerEarly t s) (ownerCDF t s) ∂clockLaw) ≤
      (1+u^2)/2-theta u+2*empiricalError t := by
  have hf := boundarySection_integrable u (ownerEarly t) (ownerCDF t)
    (ownerEarly_measurable t) (ownerCDF_measurable t)
    (fun s _ => ownerEarly_bounds hn t s) (fun s _ => ownerCDF_bounds hn t s)
  have hg := boundarySection_integrable u id id measurable_id measurable_id (fun _ h => h) (fun _ h => h)
  have hh := integral_mono_ae (f := fun s => boundarySection u s (ownerEarly t s) (ownerCDF t s))
    (g := fun s => boundarySection u s s s+2*empiricalError t) hf (hg.add (integrable_const _))
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs => by
      have he := (abs_le.mp (empirical_boundary_section_error hn t u hs)).2
      linarith)
  rw [integral_add (f := fun s => boundarySection u s s s) (g := fun _ => 2*empiricalError t)
    hg (integrable_const _),uniform_boundary_section_integral hu,integral_const,probReal_univ,one_smul] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalChain -/
section
namespace SubmodularSecretary.FanBound

/-- Exploration success with spoke-early probability a and bad-edge-early
probability t; a may be an empirical owner-time fraction. -/
def empiricalChain : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | L+1, a, t => a+(1-a)*t*empiricalChain L a t

lemma empiricalChain_bounds (L : ℕ) {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ empiricalChain L a t ∧ empiricalChain L a t ≤ 1 := by
  induction L with
  | zero => simp [empiricalChain]
  | succ L ih =>
    rw [empiricalChain]
    have hm : 0 ≤ (1-a)*t := mul_nonneg (by linarith [ha.2]) ht.1
    have hm1 : (1-a)*t ≤ 1-a := by nlinarith [mul_nonneg (by linarith [ha.2] : 0 ≤ 1-a) (by linarith [ht.2] : 0 ≤ 1-t)]
    constructor
    · exact add_nonneg ha.1 (mul_nonneg hm ih.1)
    · nlinarith [mul_le_mul_of_nonneg_left ih.2 hm]

/-- Replacing a uniform spoke probability by an empirical probability
changes a depth-L witness probability by at most L times the discrepancy. -/
theorem empirical_chain_lipschitz (L : ℕ) {a b t : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |empiricalChain L a t-empiricalChain L b t| ≤ L*|a-b| := by
  induction L with
  | zero => simp [empiricalChain]
  | succ L ih =>
    have hqa := empiricalChain_bounds L ha ht
    have hqb := empiricalChain_bounds L hb ht
    have hcoef : 0 ≤ 1-t*empiricalChain L b t ∧ 1-t*empiricalChain L b t ≤ 1 := by
      constructor <;> nlinarith [mul_le_mul ht.2 hqb.2 hqb.1 (by norm_num : (0 : ℝ) ≤ 1),mul_nonneg ht.1 hqb.1]
    have hcoef' : 0 ≤ (1-a)*t ∧ (1-a)*t ≤ 1 := by
      constructor
      · exact mul_nonneg (by linarith [ha.2]) ht.1
      · nlinarith [ht.2,mul_nonneg ha.1 ht.1]
    have he : empiricalChain (L+1) a t-empiricalChain (L+1) b t =
        (a-b)*(1-t*empiricalChain L b t)+
          (1-a)*t*(empiricalChain L a t-empiricalChain L b t) := by
      simp only [empiricalChain]
      ring
    rw [he]
    have htriangle := abs_add_le ((a-b)*(1-t*empiricalChain L b t))
      ((1-a)*t*(empiricalChain L a t-empiricalChain L b t))
    simp only [abs_mul,abs_of_nonneg hcoef.1,abs_of_nonneg hcoef'.1] at htriangle
    have hfirst := mul_le_mul_of_nonneg_left hcoef.2 (abs_nonneg (a-b))
    have hsecond := mul_le_mul_of_nonneg_right hcoef'.2
      (abs_nonneg (empiricalChain L a t-empiricalChain L b t))
    simp only [mul_one,one_mul] at hfirst hsecond
    push_cast
    nlinarith

lemma empiricalChain_uniform (L : ℕ) (t : ℝ) : empiricalChain L t t = rhoFinite L t := by
  induction L with
  | zero => simp [empiricalChain,rhoFinite]
  | succ L ih => rw [empiricalChain,ih,rhoFinite_succ]; ring

/-- Lower bound used for conditional finite-fan witnesses in `bh:credit`
and `bh:inventory`. -/
theorem empirical_chain_lower (L : ℕ) {a t e : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (he : |a-t| ≤ e) :
    max (rhoFinite L t-L*e) 0 ≤ empiricalChain L a t := by
  have h := empirical_chain_lipschitz L ha ht ht
  rw [empiricalChain_uniform] at h
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hm := mul_le_mul_of_nonneg_left he hL
  apply max_le
  · linarith [(abs_le.mp h).1]
  · exact (empiricalChain_bounds L ha ht).1

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PredicateChain -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Finite exploration with arbitrary measurable early-spoke and early-edge
predicates. This permits empirical owner clocks without continuity assumptions. -/
def PredicateChain {α β : Type*} (P : α → Prop) (Q : β → Prop) :
    (L : ℕ) → (Fin L → α × β) → Prop
  | 0, _ => False
  | L+1, z => P (z 0).1 ∨ (¬P (z 0).1 ∧ Q (z 0).2 ∧ PredicateChain P Q L (fun i => z i.succ))

lemma predicateChain_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : α → Prop) (Q : β → Prop) (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {b | Q b})
    (L : ℕ) : MeasurableSet {z | PredicateChain P Q L z} := by
  induction L with
  | zero => simp [PredicateChain]
  | succ L ih =>
    have hp : MeasurableSet {z : Fin (L+1) → α × β | P (z 0).1} :=
      hP.preimage (by fun_prop)
    have hq : MeasurableSet {z : Fin (L+1) → α × β | Q (z 0).2} :=
      hQ.preimage (by fun_prop)
    exact hp.union (hp.compl.inter (hq.inter (ih.preimage (by fun_prop))))

lemma predicate_extension_probability {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (P : Set α) (Q : Set β) (E : Set γ) (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hE : MeasurableSet E) :
    ((μ.prod ν).prod ξ).real {z : (α × β) × γ |
      z.1.1 ∈ P ∨ (z.1.1 ∉ P ∧ z.1.2 ∈ Q ∧ z.2 ∈ E)} =
      μ.real P+(1-μ.real P)*ν.real Q*ξ.real E := by
  have he : {z : (α × β) × γ | z.1.1 ∈ P ∨ (z.1.1 ∉ P ∧ z.1.2 ∈ Q ∧ z.2 ∈ E)} =
      ((P ×ˢ univ) ×ˢ univ) ∪ ((Pᶜ ×ˢ Q) ×ˢ E) := by ext z; simp [and_assoc]
  have hd : Disjoint ((P ×ˢ (univ : Set β)) ×ˢ (univ : Set γ)) ((Pᶜ ×ˢ Q) ×ˢ E) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact hz'.1.1 hz.1.1
  rw [he,measureReal_union hd ((hP.compl.prod hQ).prod hE)]
  simp only [measureReal_prod_prod,probReal_univ,mul_one,probReal_compl_eq_one_sub hP]

/-- Exact exploration probability for an arbitrary independent early-spoke
law and independent early-edge law. -/
theorem predicate_chain_probability {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : α → Prop) (Q : β → Prop) (hP : MeasurableSet {a | P a}) (hQ : MeasurableSet {b | Q b})
    (L : ℕ) :
    (Measure.pi (fun _ : Fin L => μ.prod ν)).real {z | PredicateChain P Q L z} =
      empiricalChain L (μ.real {a | P a}) (ν.real {b | Q b}) := by
  induction L with
  | zero => simp [PredicateChain,empiricalChain]
  | succ L ih =>
    let E : Set ((α × β) × (Fin L → α × β)) :=
      {z | P z.1.1 ∨ (¬P z.1.1 ∧ Q z.1.2 ∧ PredicateChain P Q L z.2)}
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (L+1) => μ.prod ν) 0).measure_preimage_equiv E
    have he : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L+1) => α × β) 0) ⁻¹' E =
        {z | PredicateChain P Q (L+1) z} := by
      ext z
      simp only [E,PredicateChain,MeasurableEquiv.piFinSuccAbove_apply,Set.mem_preimage,Set.mem_ofPred_eq]
      rfl
    rw [he] at hp
    have hr := congrArg ENNReal.toReal hp
    change (Measure.pi (fun _ : Fin (L+1) => μ.prod ν)).real {z | PredicateChain P Q (L+1) z} =
      ((μ.prod ν).prod (Measure.pi (fun _ : Fin L => μ.prod ν))).real E at hr
    rw [hr]
    change ((μ.prod ν).prod (Measure.pi (fun _ : Fin L => μ.prod ν))).real
      {z | z.1.1 ∈ {a | P a} ∨ (z.1.1 ∉ {a | P a} ∧ z.1.2 ∈ {b | Q b} ∧ z.2 ∈ {z | PredicateChain P Q L z})} = _
    rw [predicate_extension_probability _ _ _ _ _ _ hP hQ (predicateChain_measurable P Q hP hQ L),ih,empiricalChain]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BirthdayBound -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
attribute [local instance] Classical.propDecidable

noncomputable def tokenCollisionIndicator {ι α : Type*} (f : ι → α) : ℝ :=
  {g : ι → α | ¬Function.Injective g}.indicator (fun _ => 1) f

noncomputable def tokenPairIndicator {ι α : Type*} (f : ι → α) (i j : ι) : ℝ :=
  {g : ι → α | g i=g j}.indicator (fun _ => 1) f

lemma collision_indicator_le_ordered_pairs {ι α : Type*} [Fintype ι] (f : ι → α) :
    2*tokenCollisionIndicator f ≤
      ∑ p ∈ (univ : Finset ι).offDiag, tokenPairIndicator f p.1 p.2 := by
  classical
  unfold tokenCollisionIndicator
  simp only [Set.indicator_apply,Set.mem_ofPred_eq]
  by_cases hi : Function.Injective f
  · simp only [hi,not_true_eq_false,ite_false,mul_zero]
    apply sum_nonneg
    intro p _
    simp only [tokenPairIndicator,Set.indicator_apply,Set.mem_ofPred_eq]
    split_ifs <;> norm_num
  · have hn := hi
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,hij,hne⟩ := hn
    let C := (univ : Finset ι).offDiag.filter (fun p => f p.1=f p.2)
    have hip : (i,j) ∈ C := by simp [C,mem_offDiag,hne,hij]
    have hjp : (j,i) ∈ C := by simp [C,mem_offDiag,Ne.symm hne,hij.symm]
    have hpair : (i,j) ≠ (j,i) := fun h => hne (congrArg Prod.fst h)
    have hcard : 2 ≤ C.card := by
      have hs : ({(i,j),(j,i)} : Finset _) ⊆ C :=
        insert_subset_iff.mpr ⟨hip,singleton_subset_iff.mpr hjp⟩
      simpa [hpair] using card_le_card hs
    have he : (∑ p ∈ (univ : Finset ι).offDiag, tokenPairIndicator f p.1 p.2) = (C.card : ℝ) := by
      simp [C,tokenPairIndicator,Set.indicator_apply]
    rw [he]
    simp only [hi,not_false_eq_true,ite_true,mul_one]
    exact_mod_cast hcard

lemma finiteUniform_indicator_probability {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : α → Prop) [DecidablePred P] :
    (∫ x, if P x then (1 : ℝ) else 0 ∂finiteUniform α) = (finiteUniform α).real {x | P x} := by
  simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
    integral_indicator_one (μ := finiteUniform α) (Set.toFinite {x | P x}).measurableSet

/-- Birthday union bound for K independent uniform draws from R tokens.
It controls sampling without replacement uniformly over every bounded test. -/
theorem independent_token_collision_bound (R K : ℕ) [NeZero R] :
    (finiteUniform (Fin K → Fin R)).real {x | ¬Function.Injective x} ≤ (K : ℝ)^2/(2*R) := by
  classical
  let ν := finiteUniform (Fin K → Fin R)
  let D := (univ : Finset (Fin K)).offDiag
  have hb := integral_mono (μ := ν)
    (f := fun x => 2*tokenCollisionIndicator x)
    (g := fun x => ∑ p ∈ D, tokenPairIndicator x p.1 p.2)
    Integrable.of_finite Integrable.of_finite (fun x => by simpa only [D] using collision_indicator_le_ordered_pairs x)
  rw [integral_const_mul,integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hb
  have hic : (∫ x, tokenCollisionIndicator x ∂ν) = ν.real {x | ¬Function.Injective x} :=
    integral_indicator_one (Set.toFinite {x : Fin K → Fin R | ¬Function.Injective x}).measurableSet
  have hip (i j : Fin K) : (∫ x, tokenPairIndicator x i j ∂ν) = ν.real {x | x i=x j} :=
    integral_indicator_one (Set.toFinite {x : Fin K → Fin R | x i=x j}).measurableSet
  rw [hic] at hb
  simp_rw [hip] at hb
  have he : (∑ p ∈ D, (finiteUniform (Fin K → Fin R)).real {x | x p.1=x p.2}) =
      (D.card : ℝ)/R := by
    calc
      _ = ∑ _p ∈ D, (1 : ℝ)/R := by
        apply sum_congr rfl
        intro p hp
        have hne : p.1 ≠ p.2 := (mem_offDiag.mp hp).2.2
        simpa only [Fintype.card_fin] using finiteUniform_pair_collision (α := Fin R) p.1 p.2 hne
      _ = _ := by simp; ring
  rw [he] at hb
  have hcard : D.card ≤ K*K := by simp only [D,offDiag_card,card_univ,Fintype.card_fin]; omega
  have hc : (D.card : ℝ) ≤ (K : ℝ)^2 := by rw [pow_two]; exact_mod_cast hcard
  have hh := hb.trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg R))
  have heq : (K : ℝ)^2/(2*R) = ((K : ℝ)^2/R)/2 := by ring
  rw [heq]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalWitness -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

lemma owner_early_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime) (s : ℝ) :
    (finiteUniform (Fin n)).real {a | (t a : ℝ) < s} = ownerEarly t s := by
  classical
  rw [← finiteUniform_indicator_probability,finiteUniform_integral]
  simp only [sum_boole,Fintype.card_fin]
  unfold ownerEarly
  ring

/-- Exact probability of a finite witness under independent uniform owner
labels and independent carrier clocks, conditional on arbitrary owner times. -/
theorem empirical_witness_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin L => (finiteUniform (Fin n)).prod clockLaw)).real
      {z | PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z} =
      empiricalChain L (ownerEarly t s) s := by
  rw [predicate_chain_probability _ _ _ _ (Set.toFinite _).measurableSet measurableSet_Iio,
    owner_early_probability]
  rw [show clockLaw.real {b | b < s} = s from clockLaw_Iio hs]

/-- Conditional witness lower bound with the paper's L ε_j error. -/
theorem empirical_witness_lower {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    max (rhoFinite L s-L*empiricalError t) 0 ≤
      (Measure.pi (fun _ : Fin L => (finiteUniform (Fin n)).prod clockLaw)).real
        {z | PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z} := by
  rw [empirical_witness_probability t L hs]
  have ha : ownerEarly t s ∈ Icc (0 : ℝ) 1 := by
    rw [← owner_early_probability]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  exact empirical_chain_lower L ha hs (empirical_error_strict (Nat.pos_of_ne_zero (NeZero.ne n)) t hs)

/-- The analytic error estimate for the independent comparison event in
`bh:inventory`, before adding token-collision and boundary errors. -/
theorem empirical_inventory_envelope {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-s)*(1-(empiricalChain L (ownerEarly t s) s)^2) ≤
      (1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L := by
  have ha : ownerEarly t s ∈ Icc (0 : ℝ) 1 := by
    rw [← owner_early_probability]
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have hprob := empiricalChain_bounds L ha hs
  have hrho := rho_bounds hs
  have he := empirical_error_cdf (Nat.pos_of_ne_zero (NeZero.ne n)) t
  have hdiff := empirical_chain_lipschitz L ha hs hs
  rw [empiricalChain_uniform] at hdiff
  have hearly := empirical_error_strict (Nat.pos_of_ne_zero (NeZero.ne n)) t hs
  have hm := mul_le_mul_of_nonneg_left hearly (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  have htail := finite_witness_formula L s hs
  let e : ℝ := L*empiricalError t+(1/4 : ℝ)^L
  have he0 : 0 ≤ e := add_nonneg (mul_nonneg (Nat.cast_nonneg L) he.1) (by positivity)
  have hdelta : rho s-empiricalChain L (ownerEarly t s) s ≤ e := by
    dsimp [e]
    linarith [(abs_le.mp hdiff).1,htail.2.2]
  have hsquare : rho s^2-(empiricalChain L (ownerEarly t s) s)^2 ≤ 2*e := by
    by_cases hp : empiricalChain L (ownerEarly t s) s ≤ rho s
    · have hx := mul_le_mul_of_nonneg_left (show rho s+empiricalChain L (ownerEarly t s) s ≤ 2 by linarith)
        (sub_nonneg.mpr hp)
      nlinarith
    · nlinarith
  have hcoef : 0 ≤ 1-s ∧ 1-s ≤ 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hx := mul_le_mul_of_nonneg_left hsquare hcoef.1
  have hy := mul_le_mul_of_nonneg_right hcoef.2 (show 0 ≤ 2*e by positivity)
  dsimp [e] at hx hy
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalBoundaryProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

/-- Independent comparison allowance at a boundary. The adjacent owner and
the far owner are sampled independently from the empirical law, and all twelve
path carriers are independent uniform. The s=u section can be assigned either
value when comparing with the actual fan, since its carrier law has no atoms. -/
def boundaryAllowance {n : ℕ} (t : Fin n → FanTime) (u : ℝ) :
    Set (ℝ × (Fin n × (Fin n × (Fin 12 → ℝ)))) :=
  {z | if z.1 < u then
    ¬((t z.2.1 : ℝ) < z.1 ∧ (t z.2.2.1 : ℝ) < z.1 ∧ ∀ i, z.2.2.2 i < z.1)
    else z.1 < (t z.2.1 : ℝ) ∧ ¬((t z.2.2.1 : ℝ) < z.1 ∧ ∀ i, z.2.2.2 i < z.1)}

lemma owner_cdf_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime) (s : ℝ) :
    (finiteUniform (Fin n)).real {a | (t a : ℝ) ≤ s} = ownerCDF t s := by
  classical
  rw [← finiteUniform_indicator_probability,finiteUniform_integral]
  simp only [sum_boole,Fintype.card_fin]
  unfold ownerCDF
  ring

lemma owner_late_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime) (s : ℝ) :
    (finiteUniform (Fin n)).real {a | s < (t a : ℝ)} = 1-ownerCDF t s := by
  have he : {a | s < (t a : ℝ)} = {a | (t a : ℝ) ≤ s}ᶜ := by ext a; simp
  rw [he,probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,owner_cdf_probability]

lemma boundaryAllowance_measurable {n : ℕ} (t : Fin n → FanTime) (u : ℝ) :
    MeasurableSet (boundaryAllowance t u) := by
  classical
  have hA : Measurable (fun z : ℝ × (Fin n × (Fin n × (Fin 12 → ℝ))) => (t z.2.1 : ℝ)) :=
    (measurable_of_finite (fun a => (t a : ℝ))).comp (measurable_fst.comp measurable_snd)
  have hB : Measurable (fun z : ℝ × (Fin n × (Fin n × (Fin 12 → ℝ))) => (t z.2.2.1 : ℝ)) :=
    (measurable_of_finite (fun a => (t a : ℝ))).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hP : MeasurableSet {z : ℝ × (Fin n × (Fin n × (Fin 12 → ℝ))) | ∀ i, z.2.2.2 i < z.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (by fun_prop) measurable_fst)
  apply measurableSet_setOfPred.mpr
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    (measurableSet_setOfPred.mp
      ((measurableSet_lt hA measurable_fst).inter ((measurableSet_lt hB measurable_fst).inter hP)).compl)
    (measurableSet_setOfPred.mp
      ((measurableSet_lt measurable_fst hA).inter ((measurableSet_lt hB measurable_fst).inter hP).compl))

/-- Exact conditional carrier section for the independent allowance. -/
theorem boundary_allowance_fiber {n : ℕ} [NeZero n] (t : Fin n → FanTime) (u : ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((finiteUniform (Fin n)).prod ((finiteUniform (Fin n)).prod (clockCube 12))).real
      {z | (s,z) ∈ boundaryAllowance t u} =
    boundarySection u s (ownerEarly t s) (ownerCDF t s) := by
  have hbad : MeasurableSet {z : Fin 12 → ℝ | ∀ i, z i < s} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)
  have hfar : MeasurableSet ({a : Fin n | (t a : ℝ) < s} ×ˢ {z : Fin 12 → ℝ | ∀ i, z i < s}) :=
    (Set.toFinite _).measurableSet.prod hbad
  by_cases hsu : s < u
  · have he : {z | (s,z) ∈ boundaryAllowance t u} =
        ({a : Fin n | (t a : ℝ) < s} ×ˢ
          ({a : Fin n | (t a : ℝ) < s} ×ˢ {z : Fin 12 → ℝ | ∀ i, z i < s}))ᶜ := by
      ext z
      simp [boundaryAllowance,hsu]
    rw [he,probReal_compl_eq_one_sub ((Set.toFinite _).measurableSet.prod hfar),
      measureReal_prod_prod,measureReal_prod_prod,owner_early_probability,clockCube_all_early 12 hs]
    simp only [boundarySection,hsu,ite_true]
    ring
  · have he : {z | (s,z) ∈ boundaryAllowance t u} =
        {a : Fin n | s < (t a : ℝ)} ×ˢ
          ({a : Fin n | (t a : ℝ) < s} ×ˢ {z : Fin 12 → ℝ | ∀ i, z i < s})ᶜ := by
      ext z
      simp [boundaryAllowance,hsu]
    rw [he,measureReal_prod_prod,owner_late_probability,
      probReal_compl_eq_one_sub hfar,measureReal_prod_prod,
      owner_early_probability,clockCube_all_early 12 hs]
    simp only [boundarySection,hsu,ite_false]

/-- Exact probability integral and its uniform empirical-error upper bound.
No independence between a later rejected set and this event is assumed here;
the mean will be combined with simultaneous concentration in the finite fan. -/
theorem boundary_allowance_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod ((finiteUniform (Fin n)).prod ((finiteUniform (Fin n)).prod (clockCube 12)))).real
      (boundaryAllowance t u) ≤ (1+u^2)/2-theta u+2*empiricalError t := by
  rw [probability_fibers _ _ _ (boundaryAllowance_measurable t u)]
  have he : (∫ s, ((finiteUniform (Fin n)).prod ((finiteUniform (Fin n)).prod (clockCube 12))).real
      {z | (s,z) ∈ boundaryAllowance t u} ∂clockLaw) =
      ∫ s, boundarySection u s (ownerEarly t s) (ownerCDF t s) ∂clockLaw := by
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Icc).mono (fun s hs => boundary_allowance_fiber t u hs)
  rw [he]
  exact empirical_boundary_integral_bound (NeZero.pos n) t hu

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SwitchingLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Select one of two identically distributed independent coordinates using
only the first coordinate. Used to choose the left or right boundary path. -/
noncomputable def conditionalSwitch {A B C : Type*} (S : Set A)
    (v : A × (B × (C × C))) : A × (B × C) := by
  classical
  exact (v.1,(v.2.1,if v.1 ∈ S then v.2.2.1 else v.2.2.2))

lemma conditionalSwitch_measurable {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (S : Set A) (hS : MeasurableSet S) : Measurable (conditionalSwitch (B := B) (C := C) S) := by
  classical
  have hsel : Measurable (fun v : A × (B × (C × C)) => if v.1 ∈ S then v.2.2.1 else v.2.2.2) :=
    Measurable.ite (hS.preimage measurable_fst) (by fun_prop) (by fun_prop)
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hsel)

/-- Selecting either independent copy preserves the event probability, even
when the choice depends on the first coordinate and the event depends on all
three output coordinates. -/
theorem probability_conditional_switch {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ξ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (S : Set A) (hS : MeasurableSet S) (E : Set (A × (B × C))) (hE : MeasurableSet E) :
    (μ.prod (ν.prod (ξ.prod ξ))).real (conditionalSwitch S ⁻¹' E) =
      (μ.prod (ν.prod ξ)).real E := by
  classical
  rw [probability_fibers _ _ _ (hE.preimage (conditionalSwitch_measurable S hS)),
    probability_fibers _ _ _ hE]
  apply integral_congr_ae
  filter_upwards [] with a
  have hs : MeasurePreserving (fun z : C × C => if a ∈ S then z.1 else z.2) (ξ.prod ξ) ξ := by
    by_cases ha : a ∈ S
    · simpa only [ha,ite_true] using (measurePreserving_fst (μ := ξ) (ν := ξ))
    · simpa only [ha,ite_false] using (measurePreserving_snd (μ := ξ) (ν := ξ))
  have hp := (MeasurePreserving.id ν).prod hs
  have hsection : MeasurableSet {v : B × C | (a,v) ∈ E} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  exact congrArg ENNReal.toReal (hp.measure_preimage hsection.nullMeasurableSet)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SwitchedBoundaryProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- The independent four-owner comparison used for a finite boundary: one
owner time u is fixed, the adjacent owner is sampled, and the two alternative
far owners/path-carrier vectors are independent. Select the right path when
its boundary carrier is before u, and the left path after u. -/
theorem switched_boundary_allowance_probability {n : ℕ} [NeZero n]
    (t : Fin n → FanTime) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod ((finiteUniform (Fin n)).prod
      (((finiteUniform (Fin n)).prod (clockCube 12)).prod
        ((finiteUniform (Fin n)).prod (clockCube 12))))).real
      (conditionalSwitch (Iio u) ⁻¹' boundaryAllowance t u) ≤
    (1+u^2)/2-theta u+2*empiricalError t := by
  rw [probability_conditional_switch _ _ _ _ measurableSet_Iio _ (boundaryAllowance_measurable t u)]
  exact boundary_allowance_probability t hu

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryAllowanceWindow -/
section
namespace SubmodularSecretary.FanBound
open Set Finset

def boundaryRightPath {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M) (hn : p.val+1 < M) :
    Fin 12 → ℝ := fun r => z ⟨12*p.val+r.val+1,by omega⟩

def boundaryLeftPath {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M) (hp : 2 ≤ p.val) :
    Fin 12 → ℝ := fun r => z ⟨12*p.val-1-r.val,by omega⟩

/-- The adjacent owner, both far owners, and the two alternative twelve-edge
paths used for an interior boundary. The selected owner is block p. -/
def boundaryOwnerWindow {M n : ℕ} (o : Fin M → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))) :=
  (z (blockBoundary p),(o (previousBlock p),
    ((o ⟨p.val+1,hn⟩,boundaryRightPath z p hn),
      (o ⟨p.val-2,by omega⟩,boundaryLeftPath z p hp))))

lemma boundary_right_path_early {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M) (hn : p.val+1 < M)
    (h : ∀ r, boundaryRightPath z p hn r < z (blockBoundary p)) :
    ∀ i : Fin (12*M), 12*p.val < i.val → i.val ≤ 12*(p.val+1) → z i < z (blockBoundary p) := by
  intro i hi hi'
  let r : Fin 12 := ⟨i.val-12*p.val-1,by omega⟩
  have hh := h r
  have he : (⟨12*p.val+r.val+1,by omega⟩ : Fin (12*M)) = i := by
    apply Fin.ext
    dsimp [r]
    omega
  simpa only [boundaryRightPath,he] using hh

lemma boundary_left_path_early {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M) (hp : 2 ≤ p.val)
    (h : ∀ r, boundaryLeftPath z p hp r < z (blockBoundary p)) :
    ∀ i : Fin (12*M), 12*(p.val-1) ≤ i.val → i.val < 12*p.val → z i < z (blockBoundary p) := by
  intro i hi hi'
  let r : Fin 12 := ⟨12*p.val-1-i.val,by omega⟩
  have hh := h r
  have he : (⟨12*p.val-1-r.val,by omega⟩ : Fin (12*M)) = i := by
    apply Fin.ext
    dsimp [r]
    omega
  simpa only [boundaryLeftPath,he] using hh

/-- A retained boundary lies in the comparison allowance after deleting its
W1/W2 events. Only its two endpoint-owner/carrier ties are excluded. All other
owner times may coincide, and all carrier/owner assignments are arbitrary. -/
theorem retained_boundary_allowance {M n : ℕ} (t : Fin n → FanTime)
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M)
    (hp : 2 ≤ p.val) (hn : p.val+1 < M)
    (hself : z (blockBoundary p) ≠ (t (o p) : ℝ))
    (hadj : z (blockBoundary p) ≠ (t (o (previousBlock p)) : ℝ))
    (hret : blockBoundary p ∈ retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)) :
    conditionalSwitch (Iio (t (o p) : ℝ)) (boundaryOwnerWindow o z p hp hn) ∈
      boundaryAllowance t (t (o p)) := by
  classical
  let U := fun k => (t (o k) : ℝ)
  have hret' : blockBoundary p ∈ retainedBad (blockClocks U z) := hret
  by_cases hbefore : z (blockBoundary p) < U p
  · change (if z (blockBoundary p) < U p then
      ¬(U (previousBlock p) < z (blockBoundary p) ∧
        (t (if z (blockBoundary p) < U p then (boundaryOwnerWindow o z p hp hn).2.2.1
          else (boundaryOwnerWindow o z p hp hn).2.2.2).1 : ℝ) < z (blockBoundary p) ∧
        ∀ i, (if z (blockBoundary p) < U p then (boundaryOwnerWindow o z p hp hn).2.2.1
          else (boundaryOwnerWindow o z p hp hn).2.2.2).2 i < z (blockBoundary p))
      else _) at ⊢
    simp only [hbefore,ite_true,boundaryOwnerWindow]
    rintro ⟨hl,hr,hpath⟩
    exact grouped_boundary_excluded_right_path U z p (by omega) hn hl hr
      (boundary_right_path_early z p hn hpath) hret'
  · have hafter : U p < z (blockBoundary p) := lt_of_le_of_ne (le_of_not_gt hbefore) (Ne.symm hself)
    have hpa : (boundaryLeftInternal p).succ = (blockBoundary p).castSucc := by
      apply Fin.ext
      dsimp [boundaryLeftInternal,blockBoundary]
      omega
    have hel := boundary_eligibility (12*M) (blockClocks U z) (blockBoundary p)
      (boundaryLeftInternal p) (blockBoundary p) hpa rfl
      (by change z (blockBoundary p) ≠ U (groupOf (boundaryLeftInternal p));
          rw [previous_vertex_group p (by omega)]; exact hadj)
      (by change z (blockBoundary p) ≠ U (groupOf (blockBoundary p));
          rw [boundary_vertex_group]; exact hself) hret'
    have hlate : z (blockBoundary p) < U (previousBlock p) := by
      change z (blockBoundary p) < U (groupOf (boundaryLeftInternal p)) ∨
        U (groupOf (blockBoundary p)) > z (blockBoundary p) at hel
      rw [previous_vertex_group p (by omega),boundary_vertex_group] at hel
      exact hel.resolve_right hbefore
    change (if z (blockBoundary p) < U p then _ else
      z (blockBoundary p) < U (previousBlock p) ∧
      ¬((t (if z (blockBoundary p) < U p then (boundaryOwnerWindow o z p hp hn).2.2.1
          else (boundaryOwnerWindow o z p hp hn).2.2.2).1 : ℝ) < z (blockBoundary p) ∧
        ∀ i, (if z (blockBoundary p) < U p then (boundaryOwnerWindow o z p hp hn).2.2.1
          else (boundaryOwnerWindow o z p hp hn).2.2.2).2 i < z (blockBoundary p)))
    simp only [hbefore,ite_false,boundaryOwnerWindow]
    refine ⟨hlate,?_⟩
    rintro ⟨hl,hpath⟩
    exact grouped_boundary_excluded_left_path U z p hp hl hafter
      (boundary_left_path_early z p hp hpath) hret'

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalInventory -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Conditional comparison law for a single depth-L side of the inventory window. -/
noncomputable def empiricalChainLaw (n L : ℕ) [NeZero n] :
    Measure (Fin L → Fin n × ℝ) :=
  Measure.pi (fun _ => (finiteUniform (Fin n)).prod clockLaw)
instance (n L : ℕ) [NeZero n] : IsProbabilityMeasure (empiricalChainLaw n L) := by
  unfold empiricalChainLaw
  infer_instance

def EmpiricalInventoryEvent {n L : ℕ} (t : Fin n → FanTime) (s : ℝ)
    (z : ℝ × ((Fin L → Fin n × ℝ) × (Fin L → Fin n × ℝ))) : Prop :=
  s ≤ z.1 ∧ ¬(PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z.2.1 ∧
    PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z.2.2)

lemma empiricalInventoryEvent_measurable {n L : ℕ} (t : Fin n → FanTime) (s : ℝ) :
    MeasurableSet {z | EmpiricalInventoryEvent (L := L) t s z} := by
  have hw := predicateChain_measurable (fun a => (t a : ℝ) < s) (fun b : ℝ => b < s)
    (Set.toFinite _).measurableSet measurableSet_Iio L
  exact (measurableSet_le measurable_const measurable_fst).inter
    (((hw.preimage (by fun_prop)).inter (hw.preimage (by fun_prop))).compl)

/-- Exact independent conditional comparison probability for one inventory
summand. In particular the carrier contributes its independent factor 1-s. -/
theorem empirical_inventory_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod ((empiricalChainLaw n L).prod (empiricalChainLaw n L))).real
      {z | EmpiricalInventoryEvent t s z} =
      (1-s)*(1-(empiricalChain L (ownerEarly t s) s)^2) := by
  let W : Set (Fin L → Fin n × ℝ) :=
    {z | PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z}
  have hw : MeasurableSet W := predicateChain_measurable _ _
    (Set.toFinite _).measurableSet measurableSet_Iio L
  have he : {z | EmpiricalInventoryEvent t s z} = Ici s ×ˢ (W ×ˢ W)ᶜ := by rfl
  rw [he,measureReal_prod_prod,clockLaw_Ici hs,probReal_compl_eq_one_sub (hw.prod hw),
    measureReal_prod_prod]
  have hp : (empiricalChainLaw n L).real W = empiricalChain L (ownerEarly t s) s :=
    empirical_witness_probability t L hs
  rw [hp,pow_two]

/-- Mean bound for the independent comparison inventory event. The finite-fan
sampling error and boundary positions are separate obligations. -/
theorem empirical_inventory_probability_le {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod ((empiricalChainLaw n L).prod (empiricalChainLaw n L))).real
      {z | EmpiricalInventoryEvent t s z} ≤
      (1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L := by
  rw [empirical_inventory_probability t L hs]
  exact empirical_inventory_envelope t L hs

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PermutationCoupling -/
section
namespace SubmodularSecretary.FanBound
open Equiv

/-- Swapping two unrevealed source positions commutes with fixing the image
of zero in the standard permutation decomposition. -/
theorem permutation_decode_swap {R : ℕ} (p : Fin (R+1)) (τ : Perm (Fin R)) (i j : Fin R) :
    Perm.decomposeFin.symm (p,τ * swap i j) =
      Perm.decomposeFin.symm (p,τ) * swap i.succ j.succ := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Perm.mul_apply,swap_apply_def,Ne.symm (Fin.succ_ne_zero i),Ne.symm (Fin.succ_ne_zero j)]
  · by_cases hi : k=i <;> by_cases hj : k=j
    all_goals simp [Perm.mul_apply,Perm.decomposeFin_symm_apply_succ,swap_apply_def,hi,hj]

lemma permutation_decode_eq {R : ℕ} (p : Fin (R+1)) (τ : Perm (Fin R)) :
    Perm.decomposeFin.symm (p,τ) = swap 0 p * Perm.decomposeFin.symm (0,τ) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp
  · simp [Perm.decomposeFin_symm_apply_succ]

/-- Two first-image choices in a uniformly completed permutation can be
coupled by at most two swaps. This slightly loose coupling suffices for the
paper's concentration constant when combined with sharp Hoeffding bounds. -/
theorem permutation_decode_oscillation {R : ℕ} (h : Perm (Fin (R+1)) → ℝ) (c : ℝ)
    (hc : ∀ τ i j, |h (τ * swap i j)-h τ| ≤ c)
    (p q : Fin (R+1)) (τ : Perm (Fin R)) :
    |h (Perm.decomposeFin.symm (p,τ))-h (Perm.decomposeFin.symm (q,τ))| ≤ 2*c := by
  let σ := Perm.decomposeFin.symm (0,τ)
  have hb (a : Fin (R+1)) : |h (Perm.decomposeFin.symm (a,τ))-h σ| ≤ c := by
    rw [permutation_decode_eq,Equiv.swap_mul_eq_mul_swap]
    exact hc σ _ _
  have hp := hb p
  have hq := hb q
  have ht := abs_sub_le (h (Perm.decomposeFin.symm (p,τ))) (h σ)
    (h (Perm.decomposeFin.symm (q,τ)))
  rw [abs_sub_comm (h σ)] at ht
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundedChanges -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Telescoping bounded coordinate changes over any finite set of differing
coordinates. No independence or regularity assumptions are needed. -/
theorem bounded_changes_distance {ι α : Type*} [DecidableEq ι]
    (h : (ι → α) → ℝ) (c : ℝ)
    (hc : ∀ i z a, |h (Function.update z i a)-h z| ≤ c)
    (S : Finset ι) (x y : ι → α) (hxy : ∀ i ∉ S, x i = y i) :
    |h x-h y| ≤ (S.card : ℝ)*c := by
  classical
  induction S using Finset.induction_on generalizing x y with
  | empty =>
    have he : x=y := funext fun i => hxy i (notMem_empty i)
    simp [he]
  | @insert i S hi ih =>
    let z := Function.update x i (y i)
    have hzy : ∀ j ∉ S, z j = y j := by
      intro j hj
      by_cases he : j=i
      · subst j; simp [z]
      · simp only [z,Function.update_of_ne he]
        exact hxy j (by simp [he,hj])
    have htail := ih z y hzy
    have hhead : |h x-h z| ≤ c := by simpa only [abs_sub_comm] using hc i x (y i)
    have htriangle := abs_sub_le (h x) (h z) (h y)
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    nlinarith

/-- Bounded coordinate differences imply boundedness and integrability on
a finite product under any finite measure, once measurability is known. -/
theorem bounded_changes_integrable {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty α] [MeasurableSpace α] (μ : Measure (ι → α)) [IsFiniteMeasure μ]
    (h : (ι → α) → ℝ) (hm : Measurable h) (c : ℝ)
    (hc : ∀ i z a, |h (Function.update z i a)-h z| ≤ c) : Integrable h μ := by
  classical
  let z0 : ι → α := fun _ => Classical.choice inferInstance
  let C : ℝ := (Fintype.card ι : ℝ)*c+|h z0|
  have hb : ∀ z, ‖h z‖ ≤ C := by
    intro z
    have hd := bounded_changes_distance h c hc univ z z0 (by simp)
    simp only [card_univ] at hd
    have ht := abs_sub_le (h z) (h z0) 0
    simp only [sub_zero] at ht
    rw [Real.norm_eq_abs]
    dsimp [C]
    linarith
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- The integrability conclusion of `bh:bd` follows from its stated
measurability and coordinate-change assumptions. The exponential tail bound
is a separate outstanding obligation. -/
theorem permutation_product_integrable {α : Type} [MeasurableSpace α]
    (R : ℕ) (hR : 1 ≤ R) (μ : Fin R → Measure α)
    (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (h : Equiv.Perm (Fin R) → (Fin R → α) → ℝ) (hm : ∀ τ, Measurable (h τ))
    (c : ℝ) (hc : ∀ τ i z a, |h τ (Function.update z i a)-h τ z| ≤ c) :
    ∀ τ, Integrable (h τ) (Measure.pi μ) := by
  let i0 : Fin R := ⟨0,by omega⟩
  let : IsProbabilityMeasure (μ i0) := hμ i0
  let : Nonempty α := nonempty_of_isProbabilityMeasure (μ i0)
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  intro τ
  exact bounded_changes_integrable (Measure.pi μ) (h τ) (hm τ) c (hc τ)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductSubgaussian -/
section
open scoped NNReal

namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory

/-- Two-stage sub-Gaussian composition by Fubini. Uniform centered bounds in
the second coordinate combine with a centered bound on the conditional mean.
This is a general proof tool for the bounded-differences argument, not an
assumption in any fan theorem. -/
theorem subgaussian_prod_of_fibers {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : α × β → ℝ) (c d : ℝ≥0)
    (hexp : ∀ t : ℝ, Integrable (fun z => Real.exp (t*(h z-∫ z, h z ∂μ.prod ν))) (μ.prod ν))
    (hrow : ∀ x, HasSubgaussianMGF (fun y => h (x,y)-∫ y, h (x,y) ∂ν) c ν)
    (hmean : HasSubgaussianMGF
      (fun x => (∫ y, h (x,y) ∂ν)-∫ z, h z ∂μ.prod ν) d μ) :
    HasSubgaussianMGF (fun z => h z-∫ z, h z ∂μ.prod ν) (c+d) (μ.prod ν) := by
  refine ⟨hexp,?_⟩
  intro t
  let M := ∫ z, h z ∂μ.prod ν
  let g := fun x => ∫ y, h (x,y) ∂ν
  have hpoint (x : α) :
      (∫ y, Real.exp (t*(h (x,y)-M)) ∂ν) ≤
        Real.exp (t*(g x-M))*Real.exp ((c : ℝ)*t^2/2) := by
    calc
      _ = Real.exp (t*(g x-M))*mgf (fun y => h (x,y)-g x) ν t := by
        rw [mgf,← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          dsimp only
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((hrow x).mgf_le t) (Real.exp_pos _).le
  change (∫ z, Real.exp (t*(h z-M)) ∂μ.prod ν) ≤ _
  rw [integral_prod _ (hexp t)]
  have hi : Integrable (fun x => Real.exp (t*(g x-M))*Real.exp ((c : ℝ)*t^2/2)) μ :=
    (hmean.integrable_exp_mul t).mul_const _
  calc
    _ ≤ ∫ x, Real.exp (t*(g x-M))*Real.exp ((c : ℝ)*t^2/2) ∂μ :=
      integral_mono (hexp t).integral_prod_left hi hpoint
    _ = mgf (fun x => g x-M) μ t * Real.exp ((c : ℝ)*t^2/2) := by rw [integral_mul_const]; rfl
    _ ≤ Real.exp ((d : ℝ)*t^2/2)*Real.exp ((c : ℝ)*t^2/2) :=
      mul_le_mul_of_nonneg_right (hmean.mgf_le t) (Real.exp_pos _).le
    _ = Real.exp (((c+d : ℝ≥0) : ℝ)*t^2/2) := by
      rw [← Real.exp_add,NNReal.coe_add]
      congr 1
      ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OscillationSubgaussian -/
section
open scoped NNReal

namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Set

/-- Hoeffding's lemma expressed in terms of the diameter of the value range.
The sharp parameter c²/4 is useful when a permutation reveal is coupled by
two swaps rather than one. -/
theorem oscillation_subgaussian {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (X : α → ℝ) (hm : Measurable X)
    (c : ℝ≥0) (hc : ∀ x y, |X x-X y| ≤ c) :
    HasSubgaussianMGF (fun x => X x-∫ x, X x ∂μ) ((c/2)^2) μ := by
  let : Nonempty α := nonempty_of_isProbabilityMeasure μ
  let x0 : α := Classical.choice inferInstance
  let a : ℝ := sInf (Set.range X)
  have hne : (Set.range X).Nonempty := ⟨X x0,mem_range_self x0⟩
  have hbounded : BddBelow (Set.range X) := by
    refine ⟨X x0-c,?_⟩
    rintro z ⟨x,rfl⟩
    have h := (abs_le.mp (hc x0 x)).2
    linarith
  have hl (x : α) : a ≤ X x := csInf_le hbounded (mem_range_self x)
  have hu (x : α) : X x ≤ a+c := by
    have h : X x-c ≤ a := by
      apply le_csInf hne
      rintro z ⟨y,rfl⟩
      have h := (abs_le.mp (hc x y)).2
      linarith
    linarith
  have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) hm.aemeasurable
    (Filter.Eventually.of_forall fun x => (show X x ∈ Icc a (a+c) from ⟨hl x,hu x⟩))
  have he : (‖(a+(c : ℝ))-a‖₊/2)^2 = (c/2)^2 := by simp
  rw [he] at h
  exact h

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConcentrationTools -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory

lemma integral_oscillation_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f g : α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (c : ℝ)
    (hc : ∀ x, |f x-g x| ≤ c) : |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ c := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => f x-g x) (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hc x)
  simpa only [probReal_univ,mul_one] using h

lemma bounded_changes_exp_integrable {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty α] [MeasurableSpace α] (μ : Measure (ι → α)) [IsFiniteMeasure μ]
    (h : (ι → α) → ℝ) (hm : Measurable h) (c : ℝ)
    (hc : ∀ i z a, |h (Function.update z i a)-h z| ≤ c) (M t : ℝ) :
    Integrable (fun z => Real.exp (t*(h z-M))) μ := by
  classical
  let z0 : ι → α := fun _ => Classical.choice inferInstance
  apply integrable_exp_mul_of_mem_Icc ((hm.sub_const M).aemeasurable)
    (a := h z0-(Fintype.card ι : ℝ)*c-M) (b := h z0+(Fintype.card ι : ℝ)*c-M)
  apply Filter.Eventually.of_forall
  intro z
  have hd := bounded_changes_distance h c hc Finset.univ z z0 (by simp)
  simp only [Finset.card_univ,abs_le] at hd
  exact ⟨by linarith [hd.1],by linarith [hd.2]⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PermutationSubgaussian -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Equiv

instance permutationMeasurableSpace (R : ℕ) : MeasurableSpace (Perm (Fin R)) := ⊤
instance permutationMeasurableSingleton (R : ℕ) : MeasurableSingletonClass (Perm (Fin R)) :=
  ⟨fun _ => trivial⟩

/-- Uniform-permutation bounded differences, via finite first-image
conditioning and the two-swap coupling. The sub-Gaussian parameter R c²
is sufficient for `bh:bd`. -/
theorem permutation_subgaussian (R : ℕ) (h : Perm (Fin R) → ℝ) (c : ℝ≥0)
    (hc : ∀ τ i j, |h (τ * swap i j)-h τ| ≤ c) :
    HasSubgaussianMGF (fun τ => h τ-∫ τ, h τ ∂finiteUniform (Perm (Fin R)))
      (R*c^2) (finiteUniform (Perm (Fin R))) := by
  classical
  induction R with
  | zero =>
    have he : h = fun _ => h 1 := by funext τ; congr 1; exact Subsingleton.elim _ _
    rw [he]
    simp only [integral_const,probReal_univ,one_smul,sub_self,Nat.cast_zero,zero_mul]
    exact HasSubgaussianMGF.fun_zero
  | succ R ih =>
    let e : Perm (Fin (R+1)) ≃ᵐ Fin (R+1) × Perm (Fin R) :=
      ⟨Perm.decomposeFin,measurable_of_finite _,measurable_of_finite _⟩
    let μ := finiteUniform (Fin (R+1))
    let ν := finiteUniform (Perm (Fin R))
    have hp : MeasurePreserving e (finiteUniform (Perm (Fin (R+1)))) (μ.prod ν) := by
      have h := finiteUniform_equiv (Perm.decomposeFin (n := R))
      rw [finiteUniform_prod] at h
      exact h
    have hps := hp.symm
    let H : Fin (R+1) × Perm (Fin R) → ℝ := fun z => h (e.symm z)
    have hM : (∫ z, H z ∂μ.prod ν) = ∫ τ, h τ ∂finiteUniform (Perm (Fin (R+1))) :=
      hps.integral_comp' h
    have hrows (p : Fin (R+1)) : HasSubgaussianMGF
        (fun τ => H (p,τ)-∫ τ, H (p,τ) ∂ν) (R*c^2) ν := by
      apply ih
      intro τ i j
      change |h (Perm.decomposeFin.symm (p,τ*swap i j))-h (Perm.decomposeFin.symm (p,τ))| ≤ c
      rw [permutation_decode_swap]
      exact hc _ _ _
    let g := fun p => ∫ τ, H (p,τ) ∂ν
    have hosc (p q : Fin (R+1)) : |g p-g q| ≤ (2*c : ℝ≥0) := by
      apply integral_oscillation_le ν _ _ Integrable.of_finite Integrable.of_finite
      intro τ
      exact permutation_decode_oscillation h c hc p q τ
    have hmean := oscillation_subgaussian μ g (measurable_of_finite _) (2*c) hosc
    have hgM : (∫ p, g p ∂μ) = ∫ z, H z ∂μ.prod ν := (integral_prod H Integrable.of_finite).symm
    rw [hgM] at hmean
    have hcpar : ((2*c : ℝ≥0)/2)^2 = c^2 := by ring
    rw [hcpar] at hmean
    have hprod := subgaussian_prod_of_fibers μ ν H _ _ (fun _ => Integrable.of_finite) hrows hmean
    have hpar : (R : ℝ≥0)*c^2+c^2 = (R+1 : ℕ)*c^2 := by push_cast; ring
    rw [hpar,hM,← hp.map_eq] at hprod
    have hresult := hprod.of_map hp.measurable.aemeasurable
    convert hresult using 1
    funext τ
    change h τ-_ = h (e.symm (e τ)) - _
    rw [e.symm_apply_apply]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SamplingComparison -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Equiv Set

/-- Comparing a fixed injective permutation sample with independent uniform
draws costs at most the probability of a repeated draw. The test function may
be any [0,1]-valued function, so this includes arbitrary finite witness events. -/
theorem sampling_comparison_collision (R K : ℕ) [NeZero R]
    (a : Fin K → Fin R) (ha : Function.Injective a)
    (H : (Fin K → Fin R) → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    |(∫ τ : Perm (Fin R), H (fun i => τ (a i)) ∂finiteUniform (Perm (Fin R)))-
      (∫ x, H x ∂finiteUniform (Fin K → Fin R))| ≤
      (finiteUniform (Fin K → Fin R)).real {x | ¬Function.Injective x} := by
  classical
  let π := finiteUniform (Perm (Fin R))
  let ν := finiteUniform (Fin K → Fin R)
  let A := ∫ τ : Perm (Fin R), H (fun i => τ (a i)) ∂π
  let G := fun x : Fin K → Fin R => ∫ τ : Perm (Fin R), H (fun i => τ (x i)) ∂π
  have hG (x : Fin K → Fin R) (hx : Function.Injective x) : G x = A := by
    obtain ⟨σ,hσ⟩ := Perm.exists_extending_pair a x ha hx
    dsimp only [G,A,π]
    rw [finiteUniform_integral,finiteUniform_integral]
    congr 1
    have he : (fun τ : Perm (Fin R) => H (fun i => τ (x i))) =
        (fun τ => H (fun i => (τ*σ) (a i))) := by
      funext τ
      congr 1
      funext i
      rw [Perm.mul_apply,hσ]
    rw [he]
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => H (fun i => τ (a i)))
  have hmean : (∫ x, G x ∂ν) = ∫ x, H x ∂ν := by
    calc
      _ = ∫ τ : Perm (Fin R), ∫ x, H (fun i => τ (x i)) ∂ν ∂π :=
        integral_integral_swap (by exact Integrable.of_finite)
      _ = ∫ _τ : Perm (Fin R), (∫ x, H x ∂ν) ∂π := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro τ
        dsimp only [ν]
        rw [finiteUniform_integral,finiteUniform_integral]
        congr 1
        exact Equiv.sum_comp (Equiv.piCongrRight (fun _ : Fin K => τ)) H
      _ = _ := by simp
  have hb (f : Perm (Fin R) → ℝ) (hf : ∀ τ, 0 ≤ f τ ∧ f τ ≤ 1) :
      0 ≤ (∫ τ, f τ ∂π) ∧ (∫ τ, f τ ∂π) ≤ 1 := by
    constructor
    · exact integral_nonneg fun τ => (hf τ).1
    · have h := integral_mono (μ := π) (f := f) (g := fun _ => (1 : ℝ))
        Integrable.of_finite (integrable_const _) (fun τ => (hf τ).2)
      simpa only [integral_const,probReal_univ,one_smul] using h
  have hA : 0 ≤ A ∧ A ≤ 1 := hb _ (fun τ => hH _)
  have hGB (x : Fin K → Fin R) : 0 ≤ G x ∧ G x ≤ 1 := hb _ (fun τ => hH _)
  have hpoint (x : Fin K → Fin R) : |A-G x| ≤ if ¬Function.Injective x then (1 : ℝ) else 0 := by
    by_cases hx : Function.Injective x
    · simp only [hx,not_true_eq_false,ite_false,hG x hx,sub_self,abs_zero,le_refl]
    · simp only [hx,not_false_eq_true,ite_true,abs_le]
      exact ⟨by linarith [(hGB x).2],by linarith [(hGB x).1]⟩
  change |A-(∫ x, H x ∂ν)| ≤ _
  calc
    _ = |∫ x, (A-G x) ∂ν| := by
      rw [integral_sub (integrable_const _) Integrable.of_finite,hmean,integral_const,probReal_univ,one_smul]
    _ ≤ ∫ x, |A-G x| ∂ν := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => A-G x)
    _ ≤ ∫ x, (if ¬Function.Injective x then (1 : ℝ) else 0) ∂ν :=
      integral_mono Integrable.of_finite Integrable.of_finite hpoint
    _ = _ := by
      simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
        integral_indicator_one (μ := ν)
          (Set.toFinite {x : Fin K → Fin R | ¬Function.Injective x}).measurableSet

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SamplingBound -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Equiv

/-- Uniform sampling comparison used in `bh:credit` and `bh:inventory`:
replacing K distinct permutation tokens by independent draws changes any
[0,1]-valued test expectation by at most K²/(2R). Unlike the baseline's
owner-collision estimate, the denominator here is the token count R. -/
theorem sampling_without_replacement_bound (R K : ℕ) [NeZero R]
    (a : Fin K → Fin R) (ha : Function.Injective a)
    (H : (Fin K → Fin R) → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    |(∫ τ : Perm (Fin R), H (fun i => τ (a i)) ∂finiteUniform (Perm (Fin R)))-
      (∫ x, H x ∂finiteUniform (Fin K → Fin R))| ≤ (K : ℝ)^2/(2*R) :=
  (sampling_comparison_collision R K a ha H hH).trans (independent_token_collision_bound R K)

/-- The same comparison for a conditional probability over any auxiliary
probability space; no independence between decisions and the sampled tokens
is assumed in the bounded test. -/
theorem sampling_event_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (R K : ℕ) [NeZero R]
    (a : Fin K → Fin R) (ha : Function.Injective a)
    (E : (Fin K → Fin R) → Set Ω) :
    |(∫ τ : Perm (Fin R), μ.real (E (fun i => τ (a i))) ∂finiteUniform (Perm (Fin R)))-
      (∫ x, μ.real (E x) ∂finiteUniform (Fin K → Fin R))| ≤ (K : ℝ)^2/(2*R) :=
  sampling_without_replacement_bound R K a ha _ (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.TokenSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Equiv

/-- Owner of an unpermuted token. -/
def tokenOwner {n q : ℕ} (i : Fin (n*q)) : Fin n :=
  ((finProdFinEquiv : Fin n × Fin q ≃ Fin (n*q)).symm i).1

lemma token_owner_law (n q : ℕ) [NeZero n] [NeZero q] :
    MeasurePreserving (tokenOwner (n := n) (q := q))
      (finiteUniform (Fin (n*q))) (finiteUniform (Fin n)) := by
  have hp := finiteUniform_equiv (finProdFinEquiv : Fin n × Fin q ≃ Fin (n*q)).symm
  rw [finiteUniform_prod] at hp
  exact (measurePreserving_fst (μ := finiteUniform (Fin n)) (ν := finiteUniform (Fin q))).comp hp

/-- Independent uniform tokens have independent uniform owners, even
though each owner occurs q times in the token population. -/
theorem independent_owner_labels_law (n q K : ℕ) [NeZero n] [NeZero q] :
    (finiteUniform (Fin K → Fin (n*q))).map (fun z i => tokenOwner (z i)) =
      finiteUniform (Fin K → Fin n) := by
  have h := (measurePreserving_pi (fun _ : Fin K => finiteUniform (Fin (n*q)))
    (fun _ => finiteUniform (Fin n)) (fun _ => token_owner_law n q)).map_eq
  simpa only [← finiteUniform_pi] using h

/-- Conditional owner-label sampling comparison in `bh:credit` and
`bh:inventory`. The error is K²/(2nq), not the unconditional owner-collision
error K²/(2n) used for the baseline. -/
theorem owner_sampling_without_replacement_bound (n q K : ℕ) [NeZero n] [NeZero q]
    (a : Fin K → Fin (n*q)) (ha : Function.Injective a)
    (H : (Fin K → Fin n) → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    |(∫ τ : Perm (Fin (n*q)), H (fun i => spokeOwner τ (a i)) ∂finiteUniform (Perm (Fin (n*q))))-
      (∫ x, H x ∂finiteUniform (Fin K → Fin n))| ≤ (K : ℝ)^2/(2*(n*q : ℕ)) := by
  have h := sampling_without_replacement_bound (n*q) K a ha
    (fun z => H (fun i => tokenOwner (z i))) (fun z => hH _)
  have he : (∫ x, H x ∂finiteUniform (Fin K → Fin n)) =
      ∫ z, H (fun i => tokenOwner (z i)) ∂finiteUniform (Fin K → Fin (n*q)) := by
    rw [← independent_owner_labels_law n q K]
    exact integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite H).aestronglyMeasurable
  rw [he]
  exact h

end SubmodularSecretary.FanBound
end

/-! ## FanBound.UniformSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory

noncomputable def uniformLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ => clockLaw)
instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (uniformLaw ι) := by unfold uniformLaw; infer_instance

/-- Sampling any finite family of distinct coordinates preserves the joint
uniform product law; the finite index types need not be intervals. -/
theorem uniform_selection_law {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ι) (hf : Function.Injective f) :
    (uniformLaw ι).map (fun z i => z (f i)) = uniformLaw κ := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => clockLaw) hf
  simpa only [Measure.infinitePi_eq_pi,uniformLaw] using h

/-- Splitting uniform coordinates by a sum type gives independent vectors. -/
theorem uniform_sum_split_law (ι κ : Type*) [Fintype ι] [Fintype κ] :
    (uniformLaw (ι ⊕ κ)).map (fun z => ((fun i => z (.inl i)),(fun j => z (.inr j)))) =
      (uniformLaw ι).prod (uniformLaw κ) := by
  exact (measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ => clockLaw)).map_eq

/-- Joining independent vectors gives the uniform law on their sum indices. -/
theorem uniform_sum_join_law (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ((uniformLaw ι).prod (uniformLaw κ)).map (fun z => Sum.elim z.1 z.2) = uniformLaw (ι ⊕ κ) := by
  exact (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ κ => clockLaw)).map_eq

/-- Grouping uniform coordinates in pairs gives independent uniform pairs. -/
theorem uniform_pairs_law (L : ℕ) :
    (uniformLaw (Fin L × Fin 2)).map (fun z i => (z (i,0),z (i,1))) = pairClockCube L := by
  have hcurry := Measure.infinitePi_map_curry (fun (_ : Fin L) (_ : Fin 2) => clockLaw)
  simp only [Measure.infinitePi_eq_pi] at hcurry
  have hrow : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))
      (Measure.pi (fun _ : Fin 2 => clockLaw)) (clockLaw.prod clockLaw) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw)
  have hpi := measurePreserving_pi
    (fun _ : Fin L => Measure.pi (fun _ : Fin 2 => clockLaw))
    (fun _ : Fin L => clockLaw.prod clockLaw) (fun _ => hrow)
  have h := hpi.map_eq
  rw [← hcurry,Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WindowSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

abbrev WindowIndex (L : ℕ) := Unit ⊕ ((Fin L × Fin 2) ⊕ (Fin L × Fin 2))
abbrev WindowClocks (L : ℕ) := ℝ × ((Fin L → ℝ × ℝ) × (Fin L → ℝ × ℝ))

def windowDecode (L : ℕ) (z : WindowIndex L → ℝ) : WindowClocks L :=
  ⟨z (.inl ()), ⟨(fun i => (z (.inr (.inl (i,0))),z (.inr (.inl (i,1))))),
    (fun i => (z (.inr (.inr (i,0))),z (.inr (.inr (i,1)))))⟩⟩

/-- Regrouping flat independent uniform coordinates into a carrier and two
independent exploration chains preserves the exact product law. -/
theorem window_decode_law (L : ℕ) :
    (uniformLaw (WindowIndex L)).map (windowDecode L) =
      clockLaw.prod ((pairClockCube L).prod (pairClockCube L)) := by
  have hsplit (ι κ : Type) [Fintype ι] [Fintype κ] :
      MeasurePreserving (fun z : ι ⊕ κ → ℝ => ((fun i => z (.inl i)),fun i => z (.inr i)))
        (uniformLaw (ι ⊕ κ)) ((uniformLaw ι).prod (uniformLaw κ)) :=
    ⟨by fun_prop,uniform_sum_split_law ι κ⟩
  have hpairs : MeasurePreserving (fun z : Fin L × Fin 2 → ℝ => fun i => (z (i,0),z (i,1)))
      (uniformLaw (Fin L × Fin 2)) (pairClockCube L) :=
    ⟨by fun_prop,uniform_pairs_law L⟩
  have hhead : MeasurePreserving (fun z : Unit → ℝ => z ()) (uniformLaw Unit) clockLaw :=
    measurePreserving_eval (fun _ : Unit => clockLaw) ()
  have htail := (hpairs.prod hpairs).comp (hsplit (Fin L × Fin 2) (Fin L × Fin 2))
  have h := (hhead.prod htail).comp (hsplit Unit ((Fin L × Fin 2) ⊕ (Fin L × Fin 2)))
  exact h.map_eq

/-- Any injective choice of carrier and chain coordinates has the canonical
window law, for an arbitrary finite source of independent uniform clocks. -/
theorem window_sampling_law {ι : Type*} [Fintype ι] (L : ℕ)
    (f : WindowIndex L → ι) (hf : Function.Injective f) :
    (uniformLaw ι).map (fun z => windowDecode L (fun j => z (f j))) =
      clockLaw.prod ((pairClockCube L).prod (pairClockCube L)) := by
  have h := window_decode_law L
  rw [← uniform_selection_law f hf,Measure.map_map (by unfold windowDecode; fun_prop) (by fun_prop)] at h
  exact h

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerCounting -/
section
namespace SubmodularSecretary.FanBound
open Finset
attribute [local instance] Classical.propDecidable

/-- Exact token count for every owner under every placement. -/
theorem owner_fiber_card {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (a : Fin n) :
    (univ.filter (fun i => spokeOwner τ i = a)).card = q := by
  classical
  let e : Fin (n*q) ≃ Fin n × Fin q := τ.trans finProdFinEquiv.symm
  let f : {i : Fin (n*q) // spokeOwner τ i = a} ≃ Fin q := {
    toFun := fun i => (e i.val).2
    invFun := fun b => ⟨e.symm (a,b),by simp [spokeOwner,e]⟩
    left_inv := by
      intro i
      apply Subtype.ext
      apply e.injective
      simp only [Equiv.apply_symm_apply]
      apply Prod.ext
      · exact i.property.symm
      · rfl
    right_inv := by intro b; simp }
  have h := Fintype.card_congr f
  simpa only [Fintype.card_subtype,Fintype.card_fin] using h

noncomputable def ownerCollision {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i j : Fin (n*q)) : ℝ :=
  if spokeOwner τ i = spokeOwner τ j then 1 else 0
noncomputable def collisionMass {n q : ℕ} (i j : Fin (n*q)) : ℝ := ∑ τ, ownerCollision τ i j

lemma ownerCollision_row {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q)) :
    ∑ j, ownerCollision τ i j = q := by
  have h := owner_fiber_card τ (spokeOwner τ i)
  have he : (univ.filter (fun j => spokeOwner τ i = spokeOwner τ j)).card = q := by
    simpa only [eq_comm] using h
  simp only [ownerCollision]
  simp [he]

lemma ownerCollision_erase_row {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q)) :
    (∑ j ∈ univ.erase i, ownerCollision τ i j) = (q : ℝ)-1 := by
  have h := sum_erase_add (univ : Finset (Fin (n*q))) (fun j => ownerCollision τ i j) (mem_univ i)
  rw [ownerCollision_row] at h
  have hself : ownerCollision τ i i = 1 := by simp [ownerCollision]
  rw [hself] at h
  linarith

/-- Exchangeability of the second position under a uniformly averaged
permutation, proved by composing placements with a swap. -/
lemma collisionMass_exchange {n q : ℕ} (i j k : Fin (n*q)) (hj : j ≠ i) (hk : k ≠ i) :
    collisionMass i j = collisionMass i k := by
  classical
  have hpoint (τ : Equiv.Perm (Fin (n*q))) :
      ownerCollision (τ * Equiv.swap j k) i j = ownerCollision τ i k := by
    simp [ownerCollision,spokeOwner,Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hk)]
  have hs := Equiv.sum_comp (Equiv.mulRight (Equiv.swap j k)) (fun τ => ownerCollision τ i j)
  change (∑ τ, ownerCollision (τ * Equiv.swap j k) i j) = _ at hs
  simp_rw [hpoint] at hs
  exact hs.symm

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerCollision -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Uniform probability of a same-owner pair, averaged over all placements. -/
noncomputable def ownerCollisionProbability {n q : ℕ} (i j : Fin (n*q)) : ℝ :=
  collisionMass i j/(Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)

lemma collisionMass_identity {n q : ℕ} (i j : Fin (n*q)) (hji : j ≠ i) :
    ((n*q : ℝ)-1)*collisionMass i j =
      (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)*((q : ℝ)-1) := by
  classical
  have hR : 1 ≤ n*q := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hsum : (∑ k ∈ univ.erase i, collisionMass i k) =
      (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)*((q : ℝ)-1) := by
    unfold collisionMass
    rw [sum_comm]
    simp_rw [ownerCollision_erase_row]
    simp
    ring
  have he : (∑ k ∈ univ.erase i, collisionMass i k) = ((n*q : ℝ)-1)*collisionMass i j := by
    calc
      _ = ∑ _k ∈ (univ.erase i : Finset (Fin (n*q))), collisionMass i j := by
        apply sum_congr rfl
        intro k hk
        exact (collisionMass_exchange i j k hji (mem_erase.mp hk).1).symm
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
          Nat.cast_sub hR,Nat.cast_one,Nat.cast_mul]
  rwa [he] at hsum

/-- Exact collision probability for two distinct positions. -/
theorem owner_collision_probability_exact {n q : ℕ} (i j : Fin (n*q)) (hji : j ≠ i) :
    ownerCollisionProbability i j = ((q : ℝ)-1)/((n*q : ℝ)-1) := by
  have hR : 2 ≤ n*q := by
    by_contra h
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    exact hji (Fin.ext (by omega))
  have hD : (0 : ℝ) < (n*q : ℝ)-1 := by
    have hr : (2 : ℝ) ≤ (n*q : ℝ) := by exact_mod_cast hR
    linarith
  have hK : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin (n*q))))
  unfold ownerCollisionProbability
  apply (div_eq_div_iff (ne_of_gt hK) (ne_of_gt hD)).mpr
  have h := collisionMass_identity i j hji
  nlinarith

/-- The pairwise owner-collision bound used in `bh:baseline` and
`bu3:baseline`, uniform over all positive token multiplicities q. -/
theorem owner_collision_probability_le {n q : ℕ} (i j : Fin (n*q)) (hji : j ≠ i) :
    ownerCollisionProbability i j ≤ 1/(n : ℝ) := by
  have hR : 0 < n*q := Nat.zero_lt_of_lt i.isLt
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at hR
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR2 : 2 ≤ n*q := by
    by_contra h
    exact hji (Fin.ext (by omega))
  have hD : (0 : ℝ) < (n*q : ℝ)-1 := by
    have hr : (2 : ℝ) ≤ (n*q : ℝ) := by exact_mod_cast hR2
    linarith
  rw [owner_collision_probability_exact i j hji]
  apply (div_le_div_iff₀ hD hnr).mpr
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WindowCollision -/
section
namespace SubmodularSecretary.FanBound
open Finset
attribute [local instance] Classical.propDecidable

/-- Uniform placement probability that a set of positions has repeated owners. -/
noncomputable def windowCollisionProbability {n q : ℕ} (S : Finset (Fin (n*q))) : ℝ :=
  (∑ τ : Equiv.Perm (Fin (n*q)), if ¬Set.InjOn (spokeOwner τ) (S : Set (Fin (n*q))) then 1 else 0)/
    (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)

lemma collision_indicator_le_pairs {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))) :
    2*(if ¬Set.InjOn (spokeOwner τ) (S : Set (Fin (n*q))) then (1 : ℝ) else 0) ≤
      ∑ p ∈ S.offDiag, ownerCollision τ p.1 p.2 := by
  classical
  by_cases h : Set.InjOn (spokeOwner τ) (S : Set (Fin (n*q)))
  · simp only [ite_eq_right (not_not.mpr h),mul_zero]
    apply sum_nonneg
    intro p _
    unfold ownerCollision
    split_ifs <;> norm_num
  · have hn := h
    unfold Set.InjOn at hn
    push Not at hn
    rcases hn with ⟨i,hi,j,hj,hij,hne⟩
    change i ∈ S at hi
    change j ∈ S at hj
    let C := S.offDiag.filter (fun p => spokeOwner τ p.1 = spokeOwner τ p.2)
    have hip : (i,j) ∈ C := by simp [C,mem_offDiag,hi,hj,hne,hij]
    have hjp : (j,i) ∈ C := by simp [C,mem_offDiag,hi,hj,Ne.symm hne,hij.symm]
    have hpne : (i,j) ≠ (j,i) := fun he => hne (congrArg Prod.fst he)
    have hcard : 2 ≤ C.card := by
      have hs : ({(i,j),(j,i)} : Finset _) ⊆ C :=
        insert_subset_iff.mpr ⟨hip,singleton_subset_iff.mpr hjp⟩
      simpa [hpne] using card_le_card hs
    have hsum : (∑ p ∈ S.offDiag, ownerCollision τ p.1 p.2) = (C.card : ℝ) := by
      simp [C,ownerCollision]
    rw [hsum]
    simp only [ite_eq_left h,mul_one]
    exact_mod_cast hcard

/-- Finite union bound over all unordered pairs, expressed as half the
number of ordered distinct pairs. No independent-owner assumption is used. -/
theorem window_collision_probability_le {n q : ℕ} (hn : 0 < n) (S : Finset (Fin (n*q))) :
    windowCollisionProbability S ≤ (S.offDiag.card : ℝ)/(2*n) := by
  classical
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (n*q)))
  have hK : 0 < K := by dsimp [K]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin (n*q))))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin (n*q))))) =>
    collision_indicator_le_pairs τ S)
  rw [← mul_sum,sum_comm] at hsum
  change 2*(∑ τ, if ¬Set.InjOn (spokeOwner τ) (S : Set (Fin (n*q))) then (1 : ℝ) else 0) ≤
    ∑ p ∈ S.offDiag, collisionMass p.1 p.2 at hsum
  have hp : (n : ℝ)*(∑ p ∈ S.offDiag, collisionMass p.1 p.2) ≤ (S.offDiag.card : ℝ)*K := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _p ∈ S.offDiag, K := by
        apply sum_le_sum
        intro p hp
        have hij := (mem_offDiag.mp hp).2.2
        have h := owner_collision_probability_le p.1 p.2 (Ne.symm hij)
        unfold ownerCollisionProbability at h
        have hh := (div_le_div_iff₀ hK hnr).mp h
        nlinarith
      _ = _ := by simp
  unfold windowCollisionProbability
  apply (div_le_div_iff₀ hK (mul_pos (by norm_num) hnr)).mpr
  have hm := mul_le_mul_of_nonneg_left hsum hnr.le
  nlinarith

/-- Convenient quadratic form used for a depth-L exploration window. -/
theorem window_collision_probability_le_square {n q : ℕ} (hn : 0 < n) (S : Finset (Fin (n*q))) :
    windowCollisionProbability S ≤ (S.card : ℝ)^2/(2*n) := by
  have h := window_collision_probability_le hn S
  have hc : S.offDiag.card ≤ S.card*S.card := by rw [offDiag_card]; omega
  have hr : (S.offDiag.card : ℝ) ≤ (S.card : ℝ)^2 := by
    rw [pow_two]
    exact_mod_cast hc
  have hn0 : (0 : ℝ) ≤ 2*n := by positivity
  exact h.trans (div_le_div_of_nonneg_right hr hn0)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WindowCoordinates -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

/-- Rearrange the window's labels into spoke labels and carrier labels. -/
def windowTag (L : ℕ) : WindowIndex L →
    (Fin L ⊕ Fin L) ⊕ (Unit ⊕ (Fin L ⊕ Fin L))
  | .inl u => .inr (.inl u)
  | .inr (.inl (j,c)) => if c=0 then .inl (.inl j) else .inr (.inr (.inl j))
  | .inr (.inr (j,c)) => if c=0 then .inl (.inr j) else .inr (.inr (.inr j))

lemma windowTag_injective (L : ℕ) : Function.Injective (windowTag L) := by
  intro a b h
  rcases a with a | (⟨j,c⟩ | ⟨j,c⟩) <;>
    rcases b with b | (⟨k,d⟩ | ⟨k,d⟩)
  all_goals first | fin_cases c | skip
  all_goals first | fin_cases d | skip
  all_goals simp_all [windowTag]

def windowSpokePosition {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    Fin L ⊕ Fin L → Fin R := Sum.elim (leftPosition i hL) (rightPosition i hR)
def windowBadPosition {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    Unit ⊕ (Fin L ⊕ Fin L) → Fin R :=
  Sum.elim (fun _ => i) (Sum.elim (leftPosition i hL) (rightBadPosition i hR))

lemma windowSpokePosition_injective {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    Function.Injective (windowSpokePosition i hL hR) := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with a|a <;> rcases b with b|b
  all_goals simp only [windowSpokePosition,Sum.elim_inl,Sum.elim_inr,leftPosition,rightPosition] at hv
  · congr 1; apply Fin.ext; omega
  · omega
  · omega
  · congr 1; apply Fin.ext; omega

lemma windowBadPosition_injective {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    Function.Injective (windowBadPosition i hL hR) := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with a | (a|a) <;> rcases b with b | (b|b)
  all_goals simp only [windowBadPosition,Sum.elim_inl,Sum.elim_inr,leftPosition,rightBadPosition] at hv
  · congr 1
  all_goals first | omega | (congr 2; apply Fin.ext; omega)

noncomputable def windowSpokes {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    Finset (Fin R) := Finset.univ.image (windowSpokePosition i hL hR)

lemma windowSpokes_card {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R) :
    (windowSpokes i hL hR).card = 2*L := by
  rw [windowSpokes,card_image_of_injective _ (windowSpokePosition_injective i hL hR)]
  simp [two_mul]

def windowSource {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q))
    (hL : L ≤ i.val) (hR : i.val+L < n*q) : WindowIndex L → Fin n ⊕ Fin (n*q) :=
  Sum.map (spokeOwner τ ∘ windowSpokePosition i hL hR) (windowBadPosition i hL hR) ∘ windowTag L

/-- Distinct owners in the 2L-position window make every sampled clock
coordinate distinct, including the carrier clock. -/
theorem windowSource_injective {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q))
    (hL : L ≤ i.val) (hR : i.val+L < n*q)
    (hd : Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q)))) :
    Function.Injective (windowSource τ i hL hR) := by
  apply Function.Injective.comp _ (windowTag_injective L)
  apply Function.Injective.sumMap _ (windowBadPosition_injective i hL hR)
  intro a b h
  apply windowSpokePosition_injective i hL hR
  apply hd _ _ h
  all_goals exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

/-- The exact 2L-window collision error used in `bh:baseline`. -/
theorem fan_window_collision_bound {n q L : ℕ} (hn : 0 < n) (i : Fin (n*q))
    (hL : L ≤ i.val) (hR : i.val+L < n*q) :
    windowCollisionProbability (windowSpokes i hL hR) ≤ 2*(L : ℝ)^2/n := by
  have h := window_collision_probability_le_square hn (windowSpokes i hL hR)
  rw [windowSpokes_card] at h
  push_cast at h
  convert h using 1
  ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConditionalWindowLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma measurePreserving_middle_swap {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (fun z : α × (β × γ) => (z.2.1,(z.1,z.2.2)))
      (μ.prod (ν.prod ξ)) (ν.prod (μ.prod ξ)) := by
  exact (measurePreserving_prodAssoc ν μ ξ).comp
    (((Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id ξ)).comp
      (measurePreserving_prodAssoc μ ν ξ).symm)

abbrev SideIndex (L : ℕ) := Fin L ⊕ Fin L
abbrev BadWindowIndex (L : ℕ) := Unit ⊕ SideIndex L

def conditionalWindowDecode {n L : ℕ}
    (z : (SideIndex L → Fin n) × (BadWindowIndex L → ℝ)) :
    ℝ × ((Fin L → Fin n × ℝ) × (Fin L → Fin n × ℝ)) :=
  (z.2 (.inl ()),(fun j => (z.1 (.inl j),z.2 (.inr (.inl j))),
    fun j => (z.1 (.inr j),z.2 (.inr (.inr j)))))

/-- Independent owner labels and carrier clocks give exactly the conditional
carrier-and-two-witness law; repeated owner labels are permitted. -/
theorem conditional_window_decode_law (n L : ℕ) [NeZero n] :
    ((finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (BadWindowIndex L))).map
      conditionalWindowDecode =
      clockLaw.prod ((empiricalChainLaw n L).prod (empiricalChainLaw n L)) := by
  have hhead : MeasurePreserving (fun z : Unit → ℝ => z ()) (uniformLaw Unit) clockLaw :=
    measurePreserving_eval (fun _ : Unit => clockLaw) ()
  have hb := (hhead.prod (MeasurePreserving.id (uniformLaw (SideIndex L)))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : BadWindowIndex L => clockLaw))
  have hpair := (measurePreserving_arrowProdEquivProdArrow (Fin n) ℝ (SideIndex L)
    (fun _ => finiteUniform (Fin n)) (fun _ => clockLaw)).symm
  rw [← finiteUniform_pi] at hpair
  have hs := measurePreserving_sumPiEquivProdPi
    (fun _ : SideIndex L => (finiteUniform (Fin n)).prod clockLaw)
  have ht := hs.comp hpair
  have hh := ((MeasurePreserving.id clockLaw).prod ht).comp
    ((measurePreserving_middle_swap (finiteUniform (SideIndex L → Fin n)) clockLaw
      (uniformLaw (SideIndex L))).comp
      ((MeasurePreserving.id (finiteUniform (SideIndex L → Fin n))).prod hb))
  exact hh.map_eq

/-- Reindex the conditional token comparison by any finite set of spoke
positions, so left/right windows can retain their natural sum-type indexing. -/
theorem owner_sampling_index_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n q : ℕ) [NeZero n] [NeZero q]
    (a : ι → Fin (n*q)) (ha : Function.Injective a)
    (H : (ι → Fin n) → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1) :
    |(∫ τ : Equiv.Perm (Fin (n*q)), H (fun i => spokeOwner τ (a i))
      ∂finiteUniform (Equiv.Perm (Fin (n*q))))-
      (∫ x, H x ∂finiteUniform (ι → Fin n))| ≤ (Fintype.card ι : ℝ)^2/(2*(n*q : ℕ)) := by
  let e := Fintype.equivFin ι
  have hh := owner_sampling_without_replacement_bound n q (Fintype.card ι)
    (fun k => a (e.symm k)) (ha.comp e.symm.injective)
    (fun z => H (fun i => z (e i))) (fun z => hH _)
  have he : (∫ x, H x ∂finiteUniform (ι → Fin n)) =
      ∫ z, H (fun i => z (e i)) ∂finiteUniform (Fin (Fintype.card ι) → Fin n) := by
    rw [← finiteUniform_selection (α := Fin n) e e.injective]
    exact integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite H).aestronglyMeasurable
  rw [he]
  simpa only [e.symm_apply_apply] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryCarrierLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

def boundaryBadSource {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    BadWindowIndex 12 → Fin (12*M)
  | .inl _ => blockBoundary p
  | .inr (.inl r) => ⟨12*p.val+r.val+1,by omega⟩
  | .inr (.inr r) => ⟨12*p.val-1-r.val,by omega⟩

lemma boundaryBadSource_injective {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    Function.Injective (boundaryBadSource p hp hn) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rcases a with a|a <;> rcases b with b|b
  · simp
  · rcases b with b|b <;> dsimp [boundaryBadSource,blockBoundary] at hv <;> omega
  · rcases a with a|a <;> dsimp [boundaryBadSource,blockBoundary] at hv <;> omega
  · rcases a with a|a <;> rcases b with b|b
    · congr 2
      apply Fin.ext
      dsimp [boundaryBadSource] at hv
      omega
    · dsimp [boundaryBadSource] at hv
      omega
    · dsimp [boundaryBadSource] at hv
      omega
    · congr 2
      apply Fin.ext
      dsimp [boundaryBadSource] at hv
      omega

/-- All 25 carrier coordinates in the two alternative paths are distinct.
Their actual finite-fan law is the independent uniform product law. -/
theorem boundary_carrier_law {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    MeasurePreserving (fun z : Fin (12*M) → ℝ =>
      (z (blockBoundary p),(boundaryRightPath z p hn,boundaryLeftPath z p hp)))
      (uniformClocks (12*M)) (clockLaw.prod ((clockCube 12).prod (clockCube 12))) := by
  have hselect : MeasurePreserving (fun z : Fin (12*M) → ℝ => fun i => z (boundaryBadSource p hp hn i))
      (uniformLaw (Fin (12*M))) (uniformLaw (BadWindowIndex 12)) :=
    ⟨by fun_prop,uniform_selection_law _ (boundaryBadSource_injective p hp hn)⟩
  have hu : MeasurePreserving (fun z : Unit → ℝ => z ()) (uniformLaw Unit) clockLaw :=
    measurePreserving_eval (fun _ : Unit => clockLaw) ()
  have hhead := (hu.prod (MeasurePreserving.id (uniformLaw (SideIndex 12)))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : BadWindowIndex 12 => clockLaw))
  have htail := measurePreserving_sumPiEquivProdPi (fun _ : SideIndex 12 => clockLaw)
  exact (((MeasurePreserving.id clockLaw).prod htail).comp hhead).comp hselect

lemma uniform_carrier_ae_ne (R : ℕ) (i : Fin R) (c : ℝ) :
    ∀ᵐ z ∂uniformClocks R, z i ≠ c := by
  letI : NullSingletonClass clockLaw := by unfold clockLaw; infer_instance
  exact (measurePreserving_eval (fun _ : Fin R => clockLaw) i).quasiMeasurePreserving.ae (clockLaw.ae_ne c)

/-- The deterministic allowance bound holds almost surely for fixed owner
times; endpoint ties have zero carrier probability, even with repeated owners. -/
theorem retained_boundary_allowance_probability {M n : ℕ} (t : Fin n → FanTime)
    (o : Fin M → Fin n) (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    (uniformClocks (12*M)).real {z | blockBoundary p ∈
      retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)} ≤
    (uniformClocks (12*M)).real {z | conditionalSwitch (Iio (t (o p) : ℝ))
      (boundaryOwnerWindow o z p hp hn) ∈ boundaryAllowance t (t (o p))} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [uniform_carrier_ae_ne (12*M) (blockBoundary p) (t (o p)),
    uniform_carrier_ae_ne (12*M) (blockBoundary p) (t (o (previousBlock p)))] with z hs ha
  exact retained_boundary_allowance t o z p hp hn hs ha

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RejectionMeasure -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

/-- Every real-valued function is integrable for the finitely supported
rejection measure, whether or not owner times coincide. -/
lemma integrable_rejectionMeasure {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (f : FanTime → ℝ) : Integrable f (rejectionMeasure t Z) := by
  unfold rejectionMeasure
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact integrable_dirac (by finiteness)

/-- Rejection-measure integrals are the exact finite owner averages. -/
theorem integral_rejectionMeasure {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (f : FanTime → ℝ) :
    (∫ u, f u ∂rejectionMeasure t Z) = (1/(n : ℝ))*∑ a ∈ Z, f (t a) := by
  unfold rejectionMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun i _ => integrable_dirac (by finiteness))]
  simp only [integral_dirac,smul_eq_mul]

/-- The atom multiplicities sum to at most one. -/
theorem rejection_integral_bounds {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (f : FanTime → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ c) :
    0 ≤ (∫ u, f u ∂rejectionMeasure t Z) ∧ (∫ u, f u ∂rejectionMeasure t Z) ≤ c := by
  rw [integral_rejectionMeasure]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : (Z.card : ℝ) ≤ n := by exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have hsum : (∑ a ∈ Z, f (t a)) ≤ Z.card*c := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := Z) (fun a _ => (hf (t a)).2)
  refine ⟨mul_nonneg (by positivity) (sum_nonneg (fun a _ => (hf (t a)).1)),?_⟩
  have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/(n : ℝ) by positivity)
  have hcc := mul_le_mul_of_nonneg_right hcard hc
  have hdiv : (1/(n : ℝ))*(n*c) = c := by field_simp
  exact hh.trans ((mul_le_mul_of_nonneg_left hcc (by positivity)).trans hdiv.le)

/-- A convenient elementary bound on the continuous witness tail. -/
lemma psi_le_two_thirds {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : psi u ≤ 2/3 := by
  have hi : 0 ≤ ∫ s in (0 : ℝ)..u, rho s := intervalIntegral.integral_nonneg hu.1
    (fun s hs => (rho_bounds ⟨hs.1,hs.2.trans hu.2⟩).1)
  rw [psi_split]
  have hb := psi_zero_enclosure.2
  linarith

/-- The rank-credit functional lies in [0,1] for every rejected owner set,
including tied owner times and the empty rejected set. -/
theorem rankCredit_bounds {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    0 ≤ rankCredit (rejectionMeasure t Z) ∧ rankCredit (rejectionMeasure t Z) ≤ 1 := by
  have hf (u : FanTime) : 0 ≤ psi (u : ℝ)^2 ∧ psi (u : ℝ)^2 ≤ 4/9 := by
    have hp := psi_bounds u.property
    have hq := psi_le_two_thirds u.property
    exact ⟨sq_nonneg _,by nlinarith⟩
  have hg (u v : FanTime) : 0 ≤ psi2 (max (u : ℝ) v) ∧ psi2 (max (u : ℝ) v) ≤ 4/9 := by
    have hm : max (u : ℝ) v ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans u.property.1 (le_max_left _ _),max_le u.property.2 v.property.2⟩
    have hh := hf ⟨max (u : ℝ) v,hm⟩
    change 0 ≤ max (u : ℝ) v*psi (max (u : ℝ) v)^2 ∧
      max (u : ℝ) v*psi (max (u : ℝ) v)^2 ≤ 4/9
    refine ⟨mul_nonneg hm.1 hh.1,?_⟩
    exact (mul_le_mul_of_nonneg_right hm.2 hh.1).trans (by simpa using hh.2)
  have hfirst := rejection_integral_bounds hn t Z (fun u => psi (u : ℝ)^2) (4/9) (by norm_num) hf
  have hsecond := rejection_integral_bounds hn t Z
    (fun u => ∫ v, psi2 (max (u : ℝ) v) ∂rejectionMeasure t Z) (4/9) (by norm_num)
    (fun u => rejection_integral_bounds hn t Z _ (4/9) (by norm_num) (hg u))
  unfold rankCredit
  constructor <;> linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditApproximation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

noncomputable def psiFinite (L : ℕ) (u : ℝ) : ℝ := ∫ s in u..1, rhoFinite L s
noncomputable def creditTail (L : ℕ) (ε u : ℝ) : ℝ := max (psiFinite L u-L*ε) 0
noncomputable def truncatedRankCredit (L : ℕ) (ε : ℝ) (μ : Measure FanTime) : ℝ :=
  (∫ u, creditTail L ε u ^ 2 ∂μ)+
    ∫ u, ∫ v, max (u : ℝ) v * creditTail L ε (max (u : ℝ) v)^2 ∂μ ∂μ

lemma rhoFinite_continuous (L : ℕ) : Continuous (rhoFinite L) := by
  unfold rhoFinite
  fun_prop

lemma rhoFinite_nonneg (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ rhoFinite L u := by
  unfold rhoFinite
  apply mul_nonneg hu.1
  exact sum_nonneg (fun _ _ => pow_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) _)

/-- Integrating the finite exploration tail loses at most 4^(-L). -/
theorem psiFinite_error (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ psi u-psiFinite L u ∧ psi u-psiFinite L u ≤ (1/4 : ℝ)^L := by
  have hcont := rho_continuous.sub (rhoFinite_continuous L)
  have he : psi u-psiFinite L u = ∫ s in u..1, rho s-rhoFinite L s := by
    rw [intervalIntegral.integral_sub (rho_continuous.intervalIntegrable u 1)
      ((rhoFinite_continuous L).intervalIntegrable u 1)]
    rfl
  rw [he]
  constructor
  · exact intervalIntegral.integral_nonneg hu.2
      (fun s hs => (finite_witness_formula L s ⟨hu.1.trans hs.1,hs.2⟩).2.1)
  · have hh := intervalIntegral.integral_mono_on (μ := volume) hu.2
      (hcont.intervalIntegrable u 1) (intervalIntegrable_const (c := (1/4 : ℝ)^L))
      (fun s hs => (finite_witness_formula L s ⟨hu.1.trans hs.1,hs.2⟩).2.2)
    have hp : 0 ≤ (1/4 : ℝ)^L := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show 1-u ≤ 1 by linarith [hu.1]) hp
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
    exact hh.trans (by simpa only [one_mul] using hmul)

/-- The clipped finite witness tail has squared error at most
2(Lε+4^(-L)), uniformly on [0,1]. -/
theorem credit_tail_squared_error (L : ℕ) {ε u : ℝ} (hε : 0 ≤ ε)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ psi u^2-creditTail L ε u^2 ∧
      psi u^2-creditTail L ε u^2 ≤ 2*((L : ℝ)*ε+(1/4 : ℝ)^L) := by
  have hp := psi_bounds hu
  have he := psiFinite_error L hu
  have hLε : 0 ≤ (L : ℝ)*ε := mul_nonneg (Nat.cast_nonneg L) hε
  have hx : 0 ≤ creditTail L ε u := le_max_right _ _
  have hy : creditTail L ε u ≤ psi u := max_le (by linarith) hp.1
  have hz : psi u-creditTail L ε u ≤ (L : ℝ)*ε+(1/4 : ℝ)^L := by
    have hh : psiFinite L u-L*ε ≤ creditTail L ε u := le_max_left _ _
    linarith [he.2]
  have hdiff := sub_nonneg.mpr hy
  have hsum : psi u+creditTail L ε u ≤ 2 := by linarith [hu.1]
  have hmul := mul_le_mul_of_nonneg_left hsum hdiff
  constructor <;> nlinarith

/-- The analytic 4Lε+4^(1-L) loss in the rank-credit mean calculation.
This isolates the finite-witness approximation from the token comparison. -/
theorem rankCredit_truncation_bound {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    rankCredit (rejectionMeasure t Z)-(4*L*ε+4*(1/4 : ℝ)^L) ≤
      truncatedRankCredit L ε (rejectionMeasure t Z) := by
  let μ := rejectionMeasure t Z
  let e := 2*((L : ℝ)*ε+(1/4 : ℝ)^L)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have hfirst := rejection_integral_bounds hn t Z
    (fun u => psi (u : ℝ)^2-creditTail L ε u^2) e he0
    (fun u => credit_tail_squared_error L hε u.property)
  have hinner (u : FanTime) := rejection_integral_bounds hn t Z
    (fun v => psi2 (max (u : ℝ) v)-max (u : ℝ) v*creditTail L ε (max (u : ℝ) v)^2) e he0 (by
      intro v
      have hm : max (u : ℝ) v ∈ Icc (0 : ℝ) 1 :=
        ⟨u.property.1.trans (le_max_left _ _),max_le u.property.2 v.property.2⟩
      have hh := credit_tail_squared_error L hε hm
      have hprod := mul_nonneg hm.1 hh.1
      have hbound := (mul_le_mul_of_nonneg_left hh.2 hm.1).trans
        (mul_le_mul_of_nonneg_right hm.2 he0)
      unfold psi2
      constructor <;> nlinarith)
  have hsecond := rejection_integral_bounds hn t Z
    (fun u => ∫ v, psi2 (max (u : ℝ) v)-max (u : ℝ) v*creditTail L ε (max (u : ℝ) v)^2 ∂μ)
    e he0 hinner
  rw [integral_sub (integrable_rejectionMeasure t Z _) (integrable_rejectionMeasure t Z _)] at hfirst
  dsimp [μ] at hsecond
  simp_rw [integral_sub (integrable_rejectionMeasure t Z _) (integrable_rejectionMeasure t Z _)] at hsecond
  unfold rankCredit truncatedRankCredit
  dsimp [μ,e] at hsecond hfirst
  linarith [hfirst.2,hsecond.2]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.InventoryWitness -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma chain_left_witness {R L : ℕ} (times : FanEdge R → ℝ) (i p : Fin R)
    (hL : L ≤ i.val) (hp : p.succ = i.castSucc) (t : ℝ)
    (h : ChainWitness L (leftChain times i hL) t) : LeftWitness times L p t := by
  rw [chain_witness_iff] at h
  obtain ⟨m,hm,hpath⟩ := h
  have hpv : p.val+1=i.val := congrArg Fin.val hp
  let k := leftPosition i hL m
  have hkv : k.val = i.val-1-m.val := rfl
  refine ⟨k,?_,?_,hm,?_⟩
  · change k.val ≤ p.val
    omega
  · omega
  · intro d hkd hdp
    let j : Fin L := ⟨p.val-d.val,by omega⟩
    have hjm : j < m := by change p.val-d.val < m.val; omega
    have hjd : leftPosition i hL j = d := by apply Fin.ext; simp only [leftPosition,j]; omega
    have hh := hpath j hjm
    simpa only [leftChain,hjd] using hh

lemma chain_right_witness {R L : ℕ} (times : FanEdge R → ℝ) (i : Fin R)
    (hR : i.val+L < R) (t : ℝ) (h : ChainWitness L (rightChain times i hR) t) :
    RightWitness times L i t := by
  rw [chain_witness_iff] at h
  obtain ⟨m,hm,hpath⟩ := h
  let k := rightPosition i hR m
  have hkv : k.val = i.val+m.val := rfl
  refine ⟨k,?_,?_,hm,?_⟩
  · change i.val ≤ k.val
    omega
  · omega
  · intro d hid hdk
    let j : Fin L := ⟨d.val-i.val-1,by omega⟩
    have hjm : j < m := by change d.val-i.val-1 < m.val; omega
    have hjd : rightBadPosition i hR j = d := by apply Fin.ext; simp only [rightBadPosition,j]; omega
    have hh := hpath j hjm
    simpa only [rightChain,hjd] using hh

/-- The local finite-witness upper inventory used in `bh:inventory`.
Boundary positions are charged one regardless of their carrier time. -/
noncomputable def inventoryWitnessUpper {R : ℕ} (times : FanEdge R → ℝ)
    (B : Finset (Fin R)) (L : ℕ) (t : ℝ) : ℕ := by
  classical
  exact (B.filter (fun i => if h : L ≤ i.val ∧ i.val+L < R then
    t ≤ times (.inr i) ∧ ¬(ChainWitness L (leftChain times i h.1) t ∧
      ChainWitness L (rightChain times i h.2) t) else True)).card

/-- Actual inventory is bounded pointwise by the finite local-witness count.
No independence, absence of ties, or adaptive-decision assumption is used. -/
theorem inventory_le_witness_upper {R : ℕ} (times : FanEdge R → ℝ)
    (B : Finset (Fin R)) (L : ℕ) (hLpos : 1 ≤ L) (t : ℝ) :
    inventory times B t ≤ inventoryWitnessUpper times B L t := by
  classical
  unfold inventory inventoryWitnessUpper
  apply card_le_card
  intro i hi
  obtain ⟨hiB,hti,hiG⟩ := mem_filter.mp hi
  apply mem_filter.mpr
  refine ⟨hiB,?_⟩
  split_ifs with h
  · refine ⟨hti,?_⟩
    rintro ⟨hl,hr⟩
    let p : Fin R := ⟨i.val-1,by omega⟩
    have hp : p.succ = i.castSucc := by apply Fin.ext; simp only [Fin.val_succ,Fin.val_castSucc,p]; omega
    have hleft := witness_connectivity R times L p t (Or.inl (chain_left_witness times i p h.1 hp t hl))
    have hright := witness_connectivity R times L i t (Or.inr (chain_right_witness times i h.2 t hr))
    rw [hp] at hleft
    exact hiG (hleft.symm.trans hright)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WindowIncidence -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Carrier centers whose depth-L spoke window can contain position k. -/
def spokeAffected (R L : ℕ) (k : Fin R) : Finset (Fin R) :=
  univ.filter (fun i => i.val ≤ k.val+L ∧ k.val < i.val+L)
/-- Carrier centers whose depth-L bad-edge window can contain position k. -/
def badAffected (R L : ℕ) (k : Fin R) : Finset (Fin R) :=
  univ.filter (fun i => i.val ≤ k.val+L ∧ k.val ≤ i.val+L)

theorem spoke_affected_card (R L : ℕ) (k : Fin R) : (spokeAffected R L k).card ≤ 2*L := by
  let f : spokeAffected R L k → Fin (2*L) := fun i =>
    ⟨i.val.val+L-1-k.val,by
      have hi := (mem_filter.mp i.property).2
      omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have hv := congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at hv
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem bad_affected_card (R L : ℕ) (k : Fin R) : (badAffected R L k).card ≤ 2*L+1 := by
  let f : badAffected R L k → Fin (2*L+1) := fun i =>
    ⟨i.val.val+L-k.val,by
      have hi := (mem_filter.mp i.property).2
      omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have hv := congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at hv
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

lemma spoke_window_affected {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R)
    (j : Fin L ⊕ Fin L) : i ∈ spokeAffected R L (windowSpokePosition i hL hR j) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases j with j|j
  · change i.val ≤ (i.val-1-j.val)+L ∧ i.val-1-j.val < i.val+L
    omega
  · change i.val ≤ (i.val+j.val)+L ∧ i.val+j.val < i.val+L
    omega

lemma bad_window_affected {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L < R)
    (j : Unit ⊕ (Fin L ⊕ Fin L)) : i ∈ badAffected R L (windowBadPosition i hL hR j) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rcases j with j|(j|j)
  · change i.val ≤ i.val+L ∧ i.val ≤ i.val+L
    omega
  · change i.val ≤ (i.val-1-j.val)+L ∧ i.val-1-j.val ≤ i.val+L
    omega
  · change i.val ≤ (i.val+j.val+1)+L ∧ i.val+j.val+1 ≤ i.val+L
    omega

end SubmodularSecretary.FanBound
end

/-! ## FanBound.InventoryLocality -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- A filter count changes by at most the number of positions at which its
predicate can change. This bound does not assume that all affected positions
belong to the counted set. -/
lemma filter_card_change_le {α : Type*} [DecidableEq α] (B A : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i ∈ B, i ∉ A → (P i ↔ Q i)) :
    |((B.filter P).card : ℝ)-(B.filter Q).card| ≤ A.card := by
  have hp : B.filter P ⊆ B.filter Q ∪ A := by
    intro i hi
    obtain ⟨hiB,hiP⟩ := mem_filter.mp hi
    by_cases hiA : i ∈ A
    · exact mem_union_right _ hiA
    · exact mem_union_left _ (mem_filter.mpr ⟨hiB,(h i hiB hiA).mp hiP⟩)
  have hq : B.filter Q ⊆ B.filter P ∪ A := by
    intro i hi
    obtain ⟨hiB,hiQ⟩ := mem_filter.mp hi
    by_cases hiA : i ∈ A
    · exact mem_union_right _ hiA
    · exact mem_union_left _ (mem_filter.mpr ⟨hiB,(h i hiB hiA).mpr hiQ⟩)
  have hpc := (card_le_card hp).trans (card_union_le _ _)
  have hqc := (card_le_card hq).trans (card_union_le _ _)
  have hpr : ((B.filter P).card : ℝ) ≤ (B.filter Q).card+A.card := by exact_mod_cast hpc
  have hqr : ((B.filter Q).card : ℝ) ≤ (B.filter P).card+A.card := by exact_mod_cast hqc
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma leftChain_congr {R L : ℕ} (x y : FanEdge R → ℝ) (i : Fin R)
    (hL : L ≤ i.val) (hR : i.val+L < R)
    (hs : ∀ j, x (.inl (windowSpokePosition i hL hR j)) = y (.inl (windowSpokePosition i hL hR j)))
    (hb : ∀ j, x (.inr (windowBadPosition i hL hR j)) = y (.inr (windowBadPosition i hL hR j))) :
    leftChain x i hL = leftChain y i hL := by
  funext j
  exact Prod.ext (hs (.inl j)) (hb (.inr (.inl j)))

lemma rightChain_congr {R L : ℕ} (x y : FanEdge R → ℝ) (i : Fin R)
    (hL : L ≤ i.val) (hR : i.val+L < R)
    (hs : ∀ j, x (.inl (windowSpokePosition i hL hR j)) = y (.inl (windowSpokePosition i hL hR j)))
    (hb : ∀ j, x (.inr (windowBadPosition i hL hR j)) = y (.inr (windowBadPosition i hL hR j))) :
    rightChain x i hR = rightChain y i hR := by
  funext j
  exact Prod.ext (hs (.inr j)) (hb (.inr (.inr j)))

/-- Only carrier centers whose finite windows intersect a changed coordinate
can change the witness upper inventory. -/
theorem inventory_witness_change_le {R : ℕ} (x y : FanEdge R → ℝ)
    (B A : Finset (Fin R)) (L : ℕ) (t : ℝ)
    (h : ∀ i ∈ B, i ∉ A → ∀ (hL : L ≤ i.val) (hR : i.val+L < R),
      (∀ j, x (.inl (windowSpokePosition i hL hR j)) = y (.inl (windowSpokePosition i hL hR j))) ∧
      (∀ j, x (.inr (windowBadPosition i hL hR j)) = y (.inr (windowBadPosition i hL hR j)))) :
    |(inventoryWitnessUpper x B L t : ℝ)-inventoryWitnessUpper y B L t| ≤ A.card := by
  classical
  unfold inventoryWitnessUpper
  apply filter_card_change_le
  intro i hiB hiA
  split_ifs with hi
  · obtain ⟨hs,hb⟩ := h i hiB hiA hi.1 hi.2
    rw [leftChain_congr x y i hi.1 hi.2 hs hb,rightChain_congr x y i hi.1 hi.2 hs hb]
    rw [show x (.inr i) = y (.inr i) from hb (.inl ())]
  · rfl

/-- One spoke-coordinate change affects at most 2L witness summands. -/
theorem inventory_witness_spoke_change {R : ℕ} (x y : FanEdge R → ℝ)
    (B : Finset (Fin R)) (L : ℕ) (t : ℝ) (k : Fin R)
    (h : ∀ e, e ≠ Sum.inl k → x e = y e) :
    |(inventoryWitnessUpper x B L t : ℝ)-inventoryWitnessUpper y B L t| ≤ 2*L := by
  have hh := inventory_witness_change_le x y B (spokeAffected R L k) L t (by
    intro i hiB hiA hL hR
    constructor
    · intro j
      apply h
      intro he
      have he' := Sum.inl.inj he
      have hm := spoke_window_affected i hL hR j
      rw [he'] at hm
      exact hiA hm
    · intro j
      exact h _ (by simp))
  have hc : ((spokeAffected R L k).card : ℝ) ≤ 2*L := by exact_mod_cast spoke_affected_card R L k
  exact hh.trans hc

/-- One carrier-coordinate change affects at most 2L+1 witness summands. -/
theorem inventory_witness_bad_change {R : ℕ} (x y : FanEdge R → ℝ)
    (B : Finset (Fin R)) (L : ℕ) (t : ℝ) (k : Fin R)
    (h : ∀ e, e ≠ Sum.inr k → x e = y e) :
    |(inventoryWitnessUpper x B L t : ℝ)-inventoryWitnessUpper y B L t| ≤ 2*L+1 := by
  have hh := inventory_witness_change_le x y B (badAffected R L k) L t (by
    intro i hiB hiA hL hR
    constructor
    · intro j
      exact h _ (by simp)
    · intro j
      apply h
      intro he
      have he' := Sum.inr.inj he
      have hm := bad_window_affected i hL hR j
      rw [he'] at hm
      exact hiA hm)
  have hc : ((badAffected R L k).card : ℝ) ≤ 2*L+1 := by exact_mod_cast bad_affected_card R L k
  exact hh.trans hc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

lemma arrivedEdges_measurable (R : ℕ) :
    Measurable (fun z : (FanEdge R → ℝ) × ℝ => arrivedEdges z.1 z.2) := by
  classical
  apply measurable_finset_iff.mpr
  intro e
  simp only [arrivedEdges,Finset.mem_filter,Finset.mem_univ,true_and]
  exact measurableSet_setOfPred.mp (measurableSet_lt (by fun_prop) (by fun_prop))

/-- Exclusion is a measurable event in the actual finite fan's clock vector. -/
lemma excluded_measurable (R : ℕ) (i : Fin R) :
    MeasurableSet {times : FanEdge R → ℝ | i ∉ retainedBad times} := by
  classical
  have h : Measurable (fun times : FanEdge R → ℝ => arrivedEdges times (times (.inr i))) :=
    (arrivedEdges_measurable R).comp (show Measurable (fun times : FanEdge R → ℝ => (times,times (.inr i))) by fun_prop)
  have hg := (measurable_of_finite (fun S : Finset (FanEdge R) =>
    (fanGraph S).Reachable i.castSucc i.succ)).comp h
  have he : {times : FanEdge R → ℝ | i ∉ retainedBad times} =
      {times | (fanGraph (arrivedEdges times (times (.inr i)))).Reachable i.castSucc i.succ} := by
    ext times
    change (¬ i ∈ retainedBad times) ↔ _
    unfold retainedBad
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,not_not,graphBefore]
    rfl
  rw [he]
  exact measurableSet_setOfPred.mpr hg

lemma ownedClocks_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) :
    Measurable (fun z : (Fin n → ℝ) × (Fin (n*q) → ℝ) => ownedClocks τ z.1 z.2) := by
  apply Measurable.of_eval
  intro e
  rcases e with i|i <;> simp only [ownedClocks] <;> fun_prop

/-- On a placement with distinct window owners, the actual fan window has
exactly the independent carrier-and-two-chains law. -/
theorem fan_window_law {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q))
    (hL : L ≤ i.val) (hR : i.val+L < n*q)
    (hd : Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q)))) :
    ((uniformClocks n).prod (uniformClocks (n*q))).map
      (fun z => (z.2 i,(leftChain (ownedClocks τ z.1 z.2) i hL,
        rightChain (ownedClocks τ z.1 z.2) i hR))) =
      clockLaw.prod ((pairClockCube L).prod (pairClockCube L)) := by
  have h := window_sampling_law L (windowSource τ i hL hR) (windowSource_injective τ i hL hR hd)
  rw [← uniform_sum_join_law (Fin n) (Fin (n*q)),
    Measure.map_map (by unfold windowDecode; fun_prop)
      (by apply Measurable.of_eval; intro j; rcases j with j|j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop)] at h
  exact h

/-- Conditional finite-fan baseline bound for a fixed placement whose
exploration window has distinct owners. -/
theorem excluded_probability_distinct {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q))) (i : Fin (n*q))
    (hLp : 1 ≤ L) (hL : L ≤ i.val) (hR : i.val+L < n*q)
    (hd : Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q)))) :
    ((uniformClocks n).prod (uniformClocks (n*q))).real
      {z | i ∉ retainedBad (ownedClocks τ z.1 z.2)} ≤ kappa+2*(1/4 : ℝ)^L := by
  let F := fun z : (Fin n → ℝ) × (Fin (n*q) → ℝ) =>
    (z.2 i,(leftChain (ownedClocks τ z.1 z.2) i hL,rightChain (ownedClocks τ z.1 z.2) i hR))
  have hm : Measurable F := by unfold F leftChain rightChain ownedClocks; fun_prop
  have he : {z | i ∉ retainedBad (ownedClocks τ z.1 z.2)} ⊆
      F ⁻¹' {z | ChainWindow L z.2 z.1} := by
    intro z hz
    exact excluded_edge_window (ownedClocks τ z.1 z.2) i hLp hL hR hz
  have hb := measureReal_mono (μ := (uniformClocks n).prod (uniformClocks (n*q))) he
  rw [← map_measureReal_apply hm (chainWindow_measurable L)] at hb
  rw [show ((uniformClocks n).prod (uniformClocks (n*q))).map F =
      clockLaw.prod ((pairClockCube L).prod (pairClockCube L)) from fan_window_law τ i hL hR hd] at hb
  exact hb.trans (chain_window_integrated_bound L)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductBoundedDifferences -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory

/-- Bounded differences for an independent finite product: its centered
functional is sub-Gaussian with parameter R c²/4. This is the independent
coordinate part of `bh:bd`. -/
theorem product_bounded_changes_subgaussian {α : Type*} [MeasurableSpace α] [Nonempty α]
    (R : ℕ) (μ : Fin R → Measure α) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (h : (Fin R → α) → ℝ) (hm : Measurable h) (c : ℝ≥0)
    (hc : ∀ i z a, |h (Function.update z i a)-h z| ≤ c) :
    HasSubgaussianMGF (fun z => h z-∫ z, h z ∂Measure.pi μ) (R*(c/2)^2) (Measure.pi μ) := by
  classical
  induction R with
  | zero =>
    let : ∀ i, IsProbabilityMeasure (μ i) := hμ
    let z0 : Fin 0 → α := Fin.elim0
    have he : h = fun _ => h z0 := by funext z; congr 1; exact Subsingleton.elim _ _
    rw [he]
    simp only [integral_const,probReal_univ,one_smul,sub_self,Nat.cast_zero,zero_mul]
    exact HasSubgaussianMGF.fun_zero
  | succ R ih =>
    let : ∀ i, IsProbabilityMeasure (μ i) := hμ
    let ν := Measure.pi (fun i : Fin R => μ i.succ)
    let H : α × (Fin R → α) → ℝ := fun z => h (Fin.cons z.1 z.2)
    have hcons : Measurable (fun z : α × (Fin R → α) => (Fin.cons z.1 z.2 : Fin (R+1) → α)) := by
      apply Measurable.of_eval
      intro j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> fun_prop
    have hH : Measurable H := hm.comp hcons
    have hrowM (a : α) : Measurable (fun z => H (a,z)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hrowC (a : α) (i : Fin R) (z : Fin R → α) (b : α) :
        |H (a,Function.update z i b)-H (a,z)| ≤ c := by
      dsimp only [H]
      rw [Fin.cons_update]
      exact hc i.succ _ b
    have hrowI (a : α) : Integrable (fun z => H (a,z)) ν :=
      bounded_changes_integrable ν _ (hrowM a) c (hrowC a)
    let g := fun a => ∫ z, H (a,z) ∂ν
    have hg : Measurable g := hH.stronglyMeasurable.integral_prod_right'.measurable
    have hgosc (a b : α) : |g a-g b| ≤ c := by
      apply integral_oscillation_le ν _ _ (hrowI a) (hrowI b)
      intro z
      have hc0 := hc 0 (Fin.cons b z) a
      simpa only [Fin.update_cons_zero,H] using hc0
    have hp := measurePreserving_piFinSuccAbove μ 0
    simp only [Fin.succAbove_zero] at hp
    have hps := hp.symm
    have heq : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R+1) => α) 0).symm =
        (fun z : α × (Fin R → α) => (Fin.cons z.1 z.2 : Fin (R+1) → α)) := by
      funext z
      exact Fin.insertNth_zero' z.1 z.2
    have hM : (∫ z, H z ∂((μ 0).prod ν)) = ∫ z, h z ∂Measure.pi μ := by
      simpa only [heq,H,ν] using hps.integral_comp' h
    have hHI : Integrable H ((μ 0).prod ν) :=
      by simpa only [heq,Function.comp_def,H,ν] using
        hps.integrable_comp_of_integrable (bounded_changes_integrable (Measure.pi μ) h hm c hc)
    have hgM : (∫ a, g a ∂μ 0) = ∫ z, H z ∂((μ 0).prod ν) := (integral_prod H hHI).symm
    have hmean := oscillation_subgaussian (μ 0) g hg c hgosc
    rw [hgM] at hmean
    have hrows (a : α) : HasSubgaussianMGF
        (fun z => H (a,z)-∫ z, H (a,z) ∂ν) (R*(c/2)^2) ν :=
      ih (fun i => μ i.succ) (fun i => hμ i.succ) _ (hrowM a) (hrowC a)
    have hexp (t : ℝ) : Integrable
        (fun z => Real.exp (t*(H z-∫ z, H z ∂((μ 0).prod ν)))) ((μ 0).prod ν) := by
      rw [hM]
      simpa only [heq,Function.comp_def,H,ν] using hps.integrable_comp_of_integrable
        (bounded_changes_exp_integrable (Measure.pi μ) h hm c hc (∫ z, h z ∂Measure.pi μ) t)
    have hprod := subgaussian_prod_of_fibers (μ 0) ν H _ _ hexp hrows hmean
    have hpar : (R : ℝ≥0)*(c/2)^2+(c/2)^2 = (R+1 : ℕ)*(c/2)^2 := by push_cast; ring
    rw [hpar,hM] at hprod
    rw [← hp.map_eq] at hprod
    have hresult := hprod.of_map hp.measurable.aemeasurable
    convert hresult using 1
    funext z
    change h z-_ = h (Fin.cons (z 0) (fun i => z i.succ)) - _
    have he : Fin.cons (z 0) (fun i => z i.succ) = z := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [he]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PermutationProductSubgaussian -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Equiv

/-- Increasing the variance proxy preserves a sub-Gaussian bound. -/
lemma subgaussian_mono_parameter {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X : α → ℝ} {c d : ℝ≥0} (h : HasSubgaussianMGF X c μ) (hcd : c ≤ d) :
    HasSubgaussianMGF X d μ := by
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) (sq_nonneg t)) (by norm_num)

lemma permutation_product_measurable {α : Type*} [MeasurableSpace α] (R : ℕ)
    (h : Perm (Fin R) → (Fin R → α) → ℝ) (hm : ∀ τ, Measurable (h τ)) :
    Measurable (fun z : Perm (Fin R) × (Fin R → α) => h z.1 z.2) :=
  measurable_from_prod_countable_right hm

/-- Joint permutation and independent-coordinate bounded differences.
A parameter of 2R c² gives exactly the two tails in `bh:bd`. -/
theorem permutation_product_subgaussian {α : Type*} [MeasurableSpace α] [Nonempty α]
    (R : ℕ) (μ : Fin R → Measure α) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (h : Perm (Fin R) → (Fin R → α) → ℝ) (hm : ∀ τ, Measurable (h τ)) (c : ℝ≥0)
    (hperm : ∀ τ i j z, |h (τ * swap i j) z-h τ z| ≤ c)
    (hcoord : ∀ τ i z a, |h τ (Function.update z i a)-h τ z| ≤ c) :
    HasSubgaussianMGF
      (fun z : Perm (Fin R) × (Fin R → α) => h z.1 z.2-
        ∫ z : Perm (Fin R) × (Fin R → α), h z.1 z.2 ∂(finiteUniform (Perm (Fin R))).prod (Measure.pi μ))
      (2*R*c^2) ((finiteUniform (Perm (Fin R))).prod (Measure.pi μ)) := by
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  let ν := Measure.pi μ
  let π := finiteUniform (Perm (Fin R))
  let H : Perm (Fin R) × (Fin R → α) → ℝ := fun z => h z.1 z.2
  have hH : Measurable H := permutation_product_measurable R h hm
  have hrowI (τ : Perm (Fin R)) : Integrable (h τ) ν :=
    bounded_changes_integrable ν _ (hm τ) c (hcoord τ)
  have hHI : Integrable H (π.prod ν) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
    exact ⟨Filter.Eventually.of_forall hrowI,Integrable.of_finite⟩
  let g := fun τ => ∫ z, h τ z ∂ν
  have hgC (τ : Perm (Fin R)) (i j : Fin R) : |g (τ*swap i j)-g τ| ≤ c := by
    apply integral_oscillation_le ν _ _ (hrowI _) (hrowI _)
    exact hperm τ i j
  have hmean := permutation_subgaussian R g c hgC
  have hgM : (∫ τ, g τ ∂π) = ∫ z, H z ∂π.prod ν := (integral_prod H hHI).symm
  rw [hgM] at hmean
  have hrows (τ : Perm (Fin R)) : HasSubgaussianMGF
      (fun z => H (τ,z)-∫ z, H (τ,z) ∂ν) (R*(c/2)^2) ν :=
    product_bounded_changes_subgaussian R μ hμ _ (hm τ) c (hcoord τ)
  have hexp (t : ℝ) : Integrable (fun z => Real.exp (t*(H z-∫ z, H z ∂π.prod ν))) (π.prod ν) := by
    apply (integrable_prod_iff (by fun_prop)).mpr
    refine ⟨Filter.Eventually.of_forall fun τ => ?_,Integrable.of_finite⟩
    exact bounded_changes_exp_integrable ν (h τ) (hm τ) c (hcoord τ) _ t
  have hprod := subgaussian_prod_of_fibers π ν H _ _ hexp hrows hmean
  apply subgaussian_mono_parameter hprod
  have hc0 : (0 : ℝ) ≤ c := c.property
  apply NNReal.coe_le_coe.mp
  push_cast
  nlinarith [sq_nonneg (c : ℝ),mul_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) (sq_nonneg (c : ℝ))]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Concentration -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Equiv

lemma permutation_product_mean_integral {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (h : Perm (Fin R) → (Fin R → α) → ℝ) (hm : ∀ τ, Measurable (h τ))
    (hi : ∀ τ, Integrable (h τ) (Measure.pi μ)) :
    (∫ z : Perm (Fin R) × (Fin R → α), h z.1 z.2
      ∂(finiteUniform (Perm (Fin R))).prod (Measure.pi μ)) = permutationProductMean R μ h := by
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  have hI : Integrable (fun z : Perm (Fin R) × (Fin R → α) => h z.1 z.2)
      ((finiteUniform (Perm (Fin R))).prod (Measure.pi μ)) := by
    apply (integrable_prod_iff (permutation_product_measurable R h hm).aestronglyMeasurable).mpr
    exact ⟨Filter.Eventually.of_forall hi,Integrable.of_finite⟩
  rw [integral_prod _ hI,finiteUniform_integral]
  rfl

lemma permutation_product_probability_integral {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (E : Perm (Fin R) → (Fin R → α) → Prop)
    (hE : MeasurableSet {z : Perm (Fin R) × (Fin R → α) | E z.1 z.2}) :
    ((finiteUniform (Perm (Fin R))).prod (Measure.pi μ)).real
      {z : Perm (Fin R) × (Fin R → α) | E z.1 z.2} = permutationProductProbability R μ E := by
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  rw [probability_fibers _ _ _ hE,finiteUniform_integral]
  rfl

/-- `bh:bd`, with both tails and all integrability obligations proved.
The proof uses sharp Hoeffding bounds and a two-swap permutation coupling;
its joint variance proxy is weakened to 2R c² to give the paper's constant. -/
theorem fan_bounded_differences : FanBoundedDifferences := by
  intro α mα R hR μ hμ h hm c hc hperm hcoord
  let : ∀ i, IsProbabilityMeasure (μ i) := hμ
  let i0 : Fin R := ⟨0,by omega⟩
  let : Nonempty α := nonempty_of_isProbabilityMeasure (μ i0)
  have hi := permutation_product_integrable R hR μ hμ h hm c hcoord
  refine ⟨hi,?_⟩
  intro Δ hΔ
  let C : ℝ≥0 := ⟨c,hc.le⟩
  have hsg := permutation_product_subgaussian R μ hμ h hm C hperm hcoord
  rw [permutation_product_mean_integral R μ hμ h hm hi] at hsg
  have hup := hsg.measure_ge_le hΔ.le
  have hlo := hsg.neg.measure_ge_le hΔ.le
  have hH := permutation_product_measurable R h hm
  have hlowM : MeasurableSet {z : Perm (Fin R) × (Fin R → α) |
      h z.1 z.2 ≤ permutationProductMean R μ h-Δ} := measurableSet_le hH measurable_const
  have huppM : MeasurableSet {z : Perm (Fin R) × (Fin R → α) |
      permutationProductMean R μ h+Δ ≤ h z.1 z.2} := measurableSet_le measurable_const hH
  constructor
  · rw [← permutation_product_probability_integral R μ hμ _ hlowM]
    convert hlo using 1
    · congr 1
      ext z
      change (h z.1 z.2 ≤ permutationProductMean R μ h-Δ) ↔
        Δ ≤ -(h z.1 z.2-permutationProductMean R μ h)
      constructor <;> intro hz <;> linarith
    · congr 1
      change -Δ^2/(4*R*c^2) = -Δ^2/(2*((2 : ℝ)*R*c^2))
      congr 1
      ring
  · rw [← permutation_product_probability_integral R μ hμ _ huppM]
    convert hup using 1
    · congr 1
      ext z
      change (permutationProductMean R μ h+Δ ≤ h z.1 z.2) ↔
        Δ ≤ h z.1 z.2-permutationProductMean R μ h
      constructor <;> intro hz <;> linarith
    · congr 1
      change -Δ^2/(4*R*c^2) = -Δ^2/(2*((2 : ℝ)*R*c^2))
      congr 1
      ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.InventoryConcentration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma inventoryWitnessUpper_measurable (R : ℕ) (B : Finset (Fin R)) (L : ℕ) (s : ℝ) :
    Measurable (fun times : FanEdge R → ℝ => (inventoryWitnessUpper times B L s : ℝ)) := by
  classical
  have hf : Measurable (fun times : FanEdge R → ℝ => B.filter (fun i =>
      if h : L ≤ i.val ∧ i.val+L < R then s ≤ times (.inr i) ∧
        ¬(ChainWitness L (leftChain times i h.1) s ∧ ChainWitness L (rightChain times i h.2) s)
      else True)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_filter]
    apply measurableSet_setOfPred.mp
    by_cases hi : i ∈ B
    · simp only [hi,true_and]
      by_cases h : L ≤ i.val ∧ i.val+L < R
      · simp only [dite_eq_left h]
        apply (measurableSet_le measurable_const (measurable_pi_apply _)).inter
        apply MeasurableSet.compl
        exact ((chainWitness_joint_measurable L).preimage
          (f := fun times => (s,leftChain times i h.1)) (by unfold leftChain; fun_prop)).inter
          ((chainWitness_joint_measurable L).preimage
          (f := fun times => (s,rightChain times i h.2)) (by unfold rightChain; fun_prop))
      · simp only [dite_eq_right h]
        exact MeasurableSet.univ
    · simp only [hi,false_and]
      exact MeasurableSet.empty
  exact (measurable_of_finite (fun S : Finset (Fin R) => (S.card : ℝ))).comp hf

/-- Swapping two token positions affects at most 4L local inventory summands. -/
theorem inventory_witness_swap_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (n*q) → ℝ) (B : Finset (Fin (n*q)))
    (L : ℕ) (s : ℝ) (a b : Fin (n*q)) :
    |(inventoryWitnessUpper (ownedClocks (τ * Equiv.swap a b) t z) B L s : ℝ)-
      inventoryWitnessUpper (ownedClocks τ t z) B L s| ≤ 4*L := by
  classical
  have hh := inventory_witness_change_le (ownedClocks (τ * Equiv.swap a b) t z)
    (ownedClocks τ t z) B (spokeAffected (n*q) L a ∪ spokeAffected (n*q) L b) L s (by
      intro i hiB hiA hL hR
      have hiA' : i ∉ spokeAffected (n*q) L a ∧ i ∉ spokeAffected (n*q) L b := by simpa only [mem_union,not_or] using hiA
      constructor
      · intro j
        have ha : windowSpokePosition i hL hR j ≠ a := by
          intro he
          have hm := spoke_window_affected i hL hR j
          rw [he] at hm
          exact hiA'.1 hm
        have hb : windowSpokePosition i hL hR j ≠ b := by
          intro he
          have hm := spoke_window_affected i hL hR j
          rw [he] at hm
          exact hiA'.2 hm
        simp only [ownedClocks,spokeOwner,Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne ha hb]
      · intro j
        rfl)
  have hc := (card_union_le (spokeAffected (n*q) L a) (spokeAffected (n*q) L b)).trans
    (Nat.add_le_add (spoke_affected_card (n*q) L a) (spoke_affected_card (n*q) L b))
  have hcr : ((spokeAffected (n*q) L a ∪ spokeAffected (n*q) L b).card : ℝ) ≤ 4*L := by
    exact_mod_cast (show (spokeAffected (n*q) L a ∪ spokeAffected (n*q) L b).card ≤ 4*L by omega)
  exact hh.trans hcr

theorem inventory_witness_update_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (n*q) → ℝ) (B : Finset (Fin (n*q)))
    (L : ℕ) (s : ℝ) (k : Fin (n*q)) (v : ℝ) :
    |(inventoryWitnessUpper (ownedClocks τ t (Function.update z k v)) B L s : ℝ)-
      inventoryWitnessUpper (ownedClocks τ t z) B L s| ≤ 2*L+1 := by
  apply inventory_witness_bad_change
  intro e he
  rcases e with i|i
  · rfl
  · have hi : i ≠ k := fun h => he (congrArg Sum.inr h)
    simp only [ownedClocks,Function.update_of_ne hi]

/-- Applying `bh:bd` to the actual finite local-witness upper inventory.
The remaining inventory theorem needs its conditional mean estimate and a
finite grid union bound. -/
theorem inventory_witness_concentration {n q : ℕ} (hR : 1 ≤ n*q)
    (t : Fin n → ℝ) (B : Finset (Fin (n*q))) (L : ℕ) (hL : 1 ≤ L) (s : ℝ)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    permutationProductProbability (n*q) (fun _ => clockLaw) (fun τ z =>
      permutationProductMean (n*q) (fun _ => clockLaw)
        (fun τ z => (inventoryWitnessUpper (ownedClocks τ t z) B L s : ℝ))+Δ ≤
      inventoryWitnessUpper (ownedClocks τ t z) B L s) ≤
      Real.exp (-Δ^2/(4*(n*q : ℕ)*(4*L)^2)) := by
  have hm : ∀ τ : Equiv.Perm (Fin (n*q)), Measurable
      (fun z => (inventoryWitnessUpper (ownedClocks τ t z) B L s : ℝ)) := by
    intro τ
    exact (inventoryWitnessUpper_measurable (n*q) B L s).comp
      ((ownedClocks_measurable τ).comp (measurable_const.prodMk measurable_id))
  have hc : (0 : ℝ) < 4*L := by positivity
  have hb := fan_bounded_differences ℝ inferInstance (n*q) hR (fun _ => clockLaw)
    (fun _ => inferInstance) (fun τ z => (inventoryWitnessUpper (ownedClocks τ t z) B L s : ℝ)) hm
    (4*L) hc (fun τ a b z => inventory_witness_swap_change τ t z B L s a b)
    (by
      intro τ k z v
      have hh := inventory_witness_update_change τ t z B L s k v
      have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
      linarith)
  exact (hb.2 Δ hΔ).2

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConditionalInventoryMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

lemma predicate_chain_clock_iff {α : Type*} (u : α → ℝ) (s : ℝ)
    (L : ℕ) (z : Fin L → α × ℝ) :
    PredicateChain (fun a => u a < s) (fun b => b < s) L z ↔
      ChainWitness L (fun j => (u (z j).1,(z j).2)) s := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [PredicateChain,ChainWitness,not_lt,ih]

noncomputable def conditionalWindowTest {n L : ℕ} (t : Fin n → FanTime) (s : ℝ)
    (x : SideIndex L → Fin n) : ℝ :=
  (uniformLaw (BadWindowIndex L)).real
    {z | EmpiricalInventoryEvent t s (conditionalWindowDecode (x,z))}

lemma conditionalWindowTest_bounds {n L : ℕ} (t : Fin n → FanTime) (s : ℝ)
    (x : SideIndex L → Fin n) : 0 ≤ conditionalWindowTest t s x ∧ conditionalWindowTest t s x ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Mean of the conditional local test under independent owner labels. -/
theorem conditional_window_test_mean {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ x, conditionalWindowTest (L := L) t s x ∂finiteUniform (SideIndex L → Fin n)) =
      (1-s)*(1-(empiricalChain L (ownerEarly t s) s)^2) := by
  let E := {z | EmpiricalInventoryEvent (L := L) t s z}
  have hE : MeasurableSet E := empiricalInventoryEvent_measurable t s
  have hd : Measurable (conditionalWindowDecode (n := n) (L := L)) := by
    unfold conditionalWindowDecode
    fun_prop
  have hm := conditional_window_decode_law n L
  have hp := congrArg ENNReal.toReal (Measure.map_apply hd hE
    (μ := (finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (BadWindowIndex L))))
  change (((finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (BadWindowIndex L))).map
    conditionalWindowDecode).real E =
    ((finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (BadWindowIndex L))).real
      (conditionalWindowDecode ⁻¹' E) at hp
  rw [hm,probability_fibers _ _ _ (hE.preimage hd)] at hp
  exact hp.symm.trans (empirical_inventory_probability t L hs)

/-- Exact identification of the conditional finite-fan inventory summand with
its local owner-label test. Distinctness is required for carrier coordinates,
but repeated owners are allowed. -/
theorem conditional_window_test_actual {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (i : Fin (n*q)) (hL : L ≤ i.val) (hR : i.val+L < n*q) (s : ℝ) :
    conditionalWindowTest t s (fun j => spokeOwner τ (windowSpokePosition i hL hR j)) =
      (uniformClocks (n*q)).real {z | s ≤ z i ∧
        ¬(ChainWitness L (leftChain (ownedClocks τ (fun a => t a) z) i hL) s ∧
          ChainWitness L (rightChain (ownedClocks τ (fun a => t a) z) i hR) s)} := by
  let x := fun j => spokeOwner τ (windowSpokePosition i hL hR j)
  let E := {z | EmpiricalInventoryEvent t s (conditionalWindowDecode (x,z))}
  have hE : MeasurableSet E := (empiricalInventoryEvent_measurable t s).preimage
    (by unfold conditionalWindowDecode; fun_prop)
  have hm := uniform_selection_law (windowBadPosition i hL hR)
    (windowBadPosition_injective i hL hR)
  unfold conditionalWindowTest
  rw [← hm,Measure.real,Measure.map_apply (by fun_prop) hE]
  change (uniformClocks (n*q)).real ((fun z j => z (windowBadPosition i hL hR j)) ⁻¹' E) = _
  apply congrArg (fun S => (uniformClocks (n*q)).real S)
  ext z
  simp only [E,Set.mem_preimage,Set.mem_ofPred_eq,EmpiricalInventoryEvent,conditionalWindowDecode,
    predicate_chain_clock_iff]
  rfl

/-- Conditional expectation bound for an interior inventory summand in the
actual finite fan, with the paper's token-collision error 2L²/R. -/
theorem conditional_inventory_summand_bound {n q L : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (i : Fin (n*q)) (hL : L ≤ i.val) (hR : i.val+L < n*q)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ τ : Equiv.Perm (Fin (n*q)), (uniformClocks (n*q)).real {z | s ≤ z i ∧
      ¬(ChainWitness L (leftChain (ownedClocks τ (fun a => t a) z) i hL) s ∧
        ChainWitness L (rightChain (ownedClocks τ (fun a => t a) z) i hR) s)}
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
      (1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L+2*(L : ℝ)^2/(n*q) := by
  have hh := owner_sampling_index_bound n q (windowSpokePosition i hL hR)
    (windowSpokePosition_injective i hL hR) (conditionalWindowTest t s)
    (conditionalWindowTest_bounds t s)
  simp_rw [conditional_window_test_actual _ t i hL hR s] at hh
  rw [conditional_window_test_mean t L hs] at hh
  have he := empirical_inventory_envelope t L hs
  have hc : (Fintype.card (SideIndex L) : ℝ)^2/(2*(n*q : ℕ)) = 2*(L : ℝ)^2/(n*q) := by
    simp only [SideIndex,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    ring
  rw [hc] at hh
  linarith [(abs_le.mp hh).2]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditTailProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma integrable_section_probability {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (E : Set (α × β)) (hE : MeasurableSet E) :
    Integrable (fun a => ν.real {b | (a,b) ∈ E}) μ := by
  have hf := ((integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) (μ.prod ν)).indicator hE).integral_prod_left
  convert hf using 1
  funext a
  exact (integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))).symm

/-- One side of an E¹/E² component event, conditional on the central owner's
arrival u: an independent boundary clock arrives later than u and has an
outward early-spoke witness. -/
def CreditTailEvent {n L : ℕ} (t : Fin n → FanTime) (u : ℝ)
    (z : ℝ × (Fin L → Fin n × ℝ)) : Prop :=
  u < z.1 ∧ PredicateChain (fun a => (t a : ℝ) < z.1) (fun b => b < z.1) L z.2

lemma creditTailEvent_measurable {n L : ℕ} (t : Fin n → FanTime) (u : ℝ) :
    MeasurableSet {z | CreditTailEvent (L := L) t u z} := by
  have ht : Measurable (fun a => (t a : ℝ)) := measurable_of_finite _
  have hw := (chainWitness_joint_measurable L).preimage
    (f := fun z : ℝ × (Fin L → Fin n × ℝ) => (z.1,fun j => ((t (z.2 j).1 : ℝ),(z.2 j).2)))
    (by fun_prop)
  have he : {z | CreditTailEvent (L := L) t u z} =
      {z : ℝ × (Fin L → Fin n × ℝ) | u < z.1} ∩
        {z | ChainWitness L (fun j => ((t (z.2 j).1 : ℝ),(z.2 j).2)) z.1} := by
    ext z
    simp only [CreditTailEvent,Set.mem_inter_iff,Set.mem_ofPred_eq,predicate_chain_clock_iff]
  rw [he]
  exact (measurableSet_lt measurable_const measurable_fst).inter hw

noncomputable def creditTailProbability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) (u : ℝ) : ℝ :=
  (clockLaw.prod (empiricalChainLaw n L)).real {z | CreditTailEvent t u z}

/-- The actual independent conditional boundary-and-witness probability is
at least the clipped finite tail used in `bh:credit`. -/
theorem credit_tail_probability_lower {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    creditTail L (empiricalError t) u ≤ creditTailProbability t L u := by
  let E := {z | CreditTailEvent (L := L) t u z}
  let f : ℝ → ℝ := (Ioi u).indicator (fun s => rhoFinite L s-L*empiricalError t)
  have hE : MeasurableSet E := creditTailEvent_measurable t u
  have hf : Integrable f clockLaw :=
    (((rhoFinite_continuous L).sub continuous_const).integrableOn_Icc).indicator measurableSet_Ioi
  have hg := integrable_section_probability clockLaw (empiricalChainLaw n L) E hE
  have hcomp : (∫ s, f s ∂clockLaw) ≤ creditTailProbability t L u := by
    rw [creditTailProbability,probability_fibers _ _ _ hE]
    apply integral_mono_ae hf hg
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    by_cases hus : u < s
    · have he : {z | (s,z) ∈ E} =
        {z | PredicateChain (fun a => (t a : ℝ) < s) (fun b => b < s) L z} := by
        ext z
        simp only [E,CreditTailEvent,Set.mem_ofPred_eq,hus,true_and]
      change f s ≤ (empiricalChainLaw n L).real {z | (s,z) ∈ E}
      rw [he]
      have hb := empirical_witness_lower t L hs
      have hl : rhoFinite L s-L*empiricalError t ≤
          max (rhoFinite L s-L*empiricalError t) 0 := le_max_left _ _
      rw [show f s = rhoFinite L s-L*empiricalError t from Set.indicator_of_mem hus _]
      exact hl.trans hb
    · change f s ≤ _
      rw [show f s=0 from Set.indicator_of_notMem hus _]
      exact measureReal_nonneg
  have he : (∫ s, f s ∂clockLaw) = psiFinite L u-(1-u)*(L*empiricalError t) := by
    unfold f
    rw [integral_indicator measurableSet_Ioi]
    change (∫ s, rhoFinite L s-L*empiricalError t
      ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Ioi u)) = _
    rw [Measure.restrict_restrict measurableSet_Ioi]
    have hi : Ioi u ∩ Icc (0 : ℝ) 1 = Ioc u 1 := by
      ext s
      simp only [mem_inter_iff,mem_Ioi,mem_Icc,mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.1.trans h.1.le,h.2⟩⟩
    rw [hi,← intervalIntegral.integral_of_le hu.2,
      intervalIntegral.integral_sub ((rhoFinite_continuous L).intervalIntegrable u 1) intervalIntegrable_const,
      intervalIntegral.integral_const]
    rfl
  have hε := (empirical_error_cdf (Nat.pos_of_ne_zero (NeZero.ne n)) t).1
  have hLε : 0 ≤ (L : ℝ)*empiricalError t := mul_nonneg (Nat.cast_nonneg L) hε
  rw [he] at hcomp
  unfold creditTail
  apply max_le
  · have hh := mul_le_mul_of_nonneg_right (show 1-u ≤ 1 by linarith [hu.1]) hLε
    linarith
  · exact measureReal_nonneg

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditComparison -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

noncomputable def creditSideLaw (n L : ℕ) [NeZero n] := clockLaw.prod (empiricalChainLaw n L)
instance (n L : ℕ) [NeZero n] : IsProbabilityMeasure (creditSideLaw n L) := by
  unfold creditSideLaw
  infer_instance

lemma creditTailEvent_joint_measurable {n L : ℕ} (t : Fin n → FanTime) :
    MeasurableSet {z : ℝ × (ℝ × (Fin L → Fin n × ℝ)) | CreditTailEvent t z.1 z.2} := by
  have ht : Measurable (fun a => (t a : ℝ)) := measurable_of_finite _
  have hw := (chainWitness_joint_measurable L).preimage
    (f := fun z : ℝ × (ℝ × (Fin L → Fin n × ℝ)) =>
      (z.2.1,fun j => ((t (z.2.2 j).1 : ℝ),(z.2.2 j).2))) (by fun_prop)
  have he : {z : ℝ × (ℝ × (Fin L → Fin n × ℝ)) | CreditTailEvent t z.1 z.2} =
      {z | z.1 < z.2.1} ∩ {z | ChainWitness L
        (fun j => ((t (z.2.2 j).1 : ℝ),(z.2.2 j).2)) z.2.1} := by
    ext z
    simp only [CreditTailEvent,Set.mem_inter_iff,Set.mem_ofPred_eq,predicate_chain_clock_iff]
  rw [he]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter hw

lemma rejection_integral_uniform {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (f : FanTime → ℝ) :
    (∫ a : Fin n, if a ∈ Z then f (t a) else 0 ∂finiteUniform (Fin n)) =
      ∫ u, f u ∂rejectionMeasure t Z := by
  classical
  rw [finiteUniform_integral,integral_rejectionMeasure]
  simp only [Fintype.card_fin,one_div]
  congr 1
  simp

/-- Exact independent E¹ side probability, conditional on its owner time. -/
theorem singleton_side_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) (u : ℝ) :
    ((creditSideLaw n L).prod (creditSideLaw n L)).real
      {z | CreditTailEvent t u z.1 ∧ CreditTailEvent t u z.2} =
      creditTailProbability t L u^2 := by
  change ((creditSideLaw n L).prod (creditSideLaw n L)).real
    ({z | CreditTailEvent t u z} ×ˢ {z | CreditTailEvent t u z}) = _
  rw [measureReal_prod_prod,pow_two]
  rfl

/-- Exact independent E² side probability, conditional on the maximum of
its two owner times: the internal carrier contributes the factor u. -/
theorem pair_side_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (L : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (clockLaw.prod ((creditSideLaw n L).prod (creditSideLaw n L))).real
      {z | z.1 < u ∧ CreditTailEvent t u z.2.1 ∧ CreditTailEvent t u z.2.2} =
      u*creditTailProbability t L u^2 := by
  change (clockLaw.prod ((creditSideLaw n L).prod (creditSideLaw n L))).real
    (Iio u ×ˢ {z | CreditTailEvent t u z.1 ∧ CreditTailEvent t u z.2}) = _
  rw [measureReal_prod_prod,clockLaw_Iio hu,singleton_side_probability]

/-- Independent comparison probability for the rejected E¹ component. -/
theorem singleton_comparison_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) :
    ((finiteUniform (Fin n)).prod ((creditSideLaw n L).prod (creditSideLaw n L))).real
      {z | z.1 ∈ Z ∧ CreditTailEvent t (t z.1) z.2.1 ∧ CreditTailEvent t (t z.1) z.2.2} =
      ∫ u, creditTailProbability t L u^2 ∂rejectionMeasure t Z := by
  classical
  have ht : Measurable (fun a => (t a : ℝ)) := measurable_of_finite _
  have hE : MeasurableSet
      {z : Fin n × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ))) |
        z.1 ∈ Z ∧ CreditTailEvent t (t z.1) z.2.1 ∧ CreditTailEvent t (t z.1) z.2.2} := by
    exact ((Z.finite_toSet.measurableSet).preimage measurable_fst).inter
      (((creditTailEvent_joint_measurable t).preimage
        (f := fun z : Fin n × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ))) => ((t z.1 : ℝ),z.2.1)) (by fun_prop)).inter
        ((creditTailEvent_joint_measurable t).preimage
        (f := fun z : Fin n × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ))) => ((t z.1 : ℝ),z.2.2)) (by fun_prop)))
  rw [probability_fibers _ _ _ hE]
  have he (a : Fin n) :
      ((creditSideLaw n L).prod (creditSideLaw n L)).real
        {z | a ∈ Z ∧ CreditTailEvent t (t a) z.1 ∧ CreditTailEvent t (t a) z.2} =
        if a ∈ Z then creditTailProbability t L (t a)^2 else 0 := by
    by_cases ha : a ∈ Z
    · simp only [ha,true_and,ite_true,singleton_side_probability]
    · simp only [ha,false_and,ite_false,Set.ofPred_false,measureReal_empty]
  change (∫ a, ((creditSideLaw n L).prod (creditSideLaw n L)).real
    {z | a ∈ Z ∧ CreditTailEvent t (t a) z.1 ∧ CreditTailEvent t (t a) z.2}
      ∂finiteUniform (Fin n)) = _
  simp_rw [he]
  convert rejection_integral_uniform t Z (fun u => creditTailProbability t L u^2) using 1

lemma rejection_double_integral_uniform {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (f : FanTime → FanTime → ℝ) :
    (∫ ab : Fin n × Fin n, if ab.1 ∈ Z ∧ ab.2 ∈ Z then f (t ab.1) (t ab.2) else 0
      ∂finiteUniform (Fin n × Fin n)) =
      ∫ u, ∫ v, f u v ∂rejectionMeasure t Z ∂rejectionMeasure t Z := by
  classical
  rw [finiteUniform_prod,integral_prod _ Integrable.of_finite]
  have hi (a : Fin n) :
      (∫ b : Fin n, if a ∈ Z ∧ b ∈ Z then f (t a) (t b) else 0 ∂finiteUniform (Fin n)) =
      if a ∈ Z then (∫ v, f (t a) v ∂rejectionMeasure t Z) else 0 := by
    by_cases ha : a ∈ Z
    · simp only [ha,true_and,ite_true]
      exact rejection_integral_uniform t Z _
    · simp only [ha,false_and,ite_false,integral_zero]
  simp_rw [hi]
  convert rejection_integral_uniform t Z (fun u => ∫ v, f u v ∂rejectionMeasure t Z) using 1

/-- Independent comparison probability for the rejected E² component. -/
theorem pair_comparison_probability {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) :
    ((finiteUniform (Fin n × Fin n)).prod
      (clockLaw.prod ((creditSideLaw n L).prod (creditSideLaw n L)))).real
      {z | z.1.1 ∈ Z ∧ z.1.2 ∈ Z ∧ z.2.1 < max (t z.1.1 : ℝ) (t z.1.2) ∧
        CreditTailEvent t (max (t z.1.1 : ℝ) (t z.1.2)) z.2.2.1 ∧
        CreditTailEvent t (max (t z.1.1 : ℝ) (t z.1.2)) z.2.2.2} =
      ∫ u, ∫ v, max (u : ℝ) v*creditTailProbability t L (max (u : ℝ) v)^2
        ∂rejectionMeasure t Z ∂rejectionMeasure t Z := by
  classical
  let m (ab : Fin n × Fin n) := max (t ab.1 : ℝ) (t ab.2)
  have hm : Measurable m := measurable_of_finite _
  have hZ : MeasurableSet {ab : Fin n × Fin n | ab.1 ∈ Z ∧ ab.2 ∈ Z} :=
    (Set.toFinite _).measurableSet
  have hE : MeasurableSet
      {z : (Fin n × Fin n) × (ℝ × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)))) |
        z.1.1 ∈ Z ∧ z.1.2 ∈ Z ∧ z.2.1 < m z.1 ∧
          CreditTailEvent t (m z.1) z.2.2.1 ∧ CreditTailEvent t (m z.1) z.2.2.2} := by
    have h := (hZ.preimage measurable_fst).inter
      ((measurableSet_lt (f := fun z : (Fin n × Fin n) × (ℝ × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)))) => z.2.1) (by fun_prop) (hm.comp measurable_fst)).inter
        (((creditTailEvent_joint_measurable t).preimage
          (f := fun z : (Fin n × Fin n) × (ℝ × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)))) => (m z.1,z.2.2.1)) (by fun_prop)).inter
          ((creditTailEvent_joint_measurable t).preimage
          (f := fun z : (Fin n × Fin n) × (ℝ × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)))) => (m z.1,z.2.2.2)) (by fun_prop))))
    change MeasurableSet {z : (Fin n × Fin n) × (ℝ × ((ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)))) | (z.1.1 ∈ Z ∧ z.1.2 ∈ Z) ∧ z.2.1 < m z.1 ∧
      CreditTailEvent t (m z.1) z.2.2.1 ∧ CreditTailEvent t (m z.1) z.2.2.2} at h
    simpa only [and_assoc] using h
  rw [probability_fibers _ _ _ hE]
  have he (ab : Fin n × Fin n) :
      (clockLaw.prod ((creditSideLaw n L).prod (creditSideLaw n L))).real
        {z | ab.1 ∈ Z ∧ ab.2 ∈ Z ∧ z.1 < m ab ∧
          CreditTailEvent t (m ab) z.2.1 ∧ CreditTailEvent t (m ab) z.2.2} =
      if ab.1 ∈ Z ∧ ab.2 ∈ Z then m ab*creditTailProbability t L (m ab)^2 else 0 := by
    by_cases ha : ab.1 ∈ Z
    · by_cases hb : ab.2 ∈ Z
      · simp only [ha,hb,true_and,ite_true]
        exact pair_side_probability t L
          ⟨(t ab.1).property.1.trans (le_max_left _ _),max_le (t ab.1).property.2 (t ab.2).property.2⟩
      · simp only [hb,false_and,and_false,ite_false,Set.ofPred_false,measureReal_empty]
    · simp only [ha,false_and,ite_false,Set.ofPred_false,measureReal_empty]
  change (∫ ab, (clockLaw.prod ((creditSideLaw n L).prod (creditSideLaw n L))).real
    {z | ab.1 ∈ Z ∧ ab.2 ∈ Z ∧ z.1 < m ab ∧ CreditTailEvent t (m ab) z.2.1 ∧ CreditTailEvent t (m ab) z.2.2}
      ∂finiteUniform (Fin n × Fin n)) = _
  simp_rw [he]
  convert rejection_double_integral_uniform t Z
    (fun u v => max (u : ℝ) v*creditTailProbability t L (max (u : ℝ) v)^2) using 1

end SubmodularSecretary.FanBound
end


/-! ## FanBound.CreditWindowLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma measurePreserving_four_shuffle {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ) (η : Measure δ)
    [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite η] :
    MeasurePreserving (fun z : (α × β) × (γ × δ) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((μ.prod ν).prod (ξ.prod η)) ((μ.prod ξ).prod (ν.prod η)) := by
  exact (measurePreserving_prodAssoc μ ξ (ν.prod η)).symm.comp
    (((MeasurePreserving.id μ).prod (measurePreserving_middle_swap ν ξ η)).comp
      (measurePreserving_prodAssoc μ ν (ξ.prod η)))

/-- Pair independent owner labels with independent outward carrier clocks,
then split the two outward chains. -/
lemma mixed_sides_law (n L : ℕ) [NeZero n] :
    MeasurePreserving
      (fun z : (SideIndex L → Fin n) × (SideIndex L → ℝ) =>
        ((fun j => (z.1 (.inl j),z.2 (.inl j))),fun j => (z.1 (.inr j),z.2 (.inr j))))
      ((finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (SideIndex L)))
      ((empiricalChainLaw n L).prod (empiricalChainLaw n L)) := by
  have hpair := (measurePreserving_arrowProdEquivProdArrow (Fin n) ℝ (SideIndex L)
    (fun _ => finiteUniform (Fin n)) (fun _ => clockLaw)).symm
  rw [← finiteUniform_pi] at hpair
  exact (measurePreserving_sumPiEquivProdPi
    (fun _ : SideIndex L => (finiteUniform (Fin n)).prod clockLaw)).comp hpair

abbrev CreditBadSides (L : ℕ) := Fin 2 ⊕ SideIndex L

def creditSidesDecode {n L : ℕ} (z : (SideIndex L → Fin n) × (CreditBadSides L → ℝ)) :
    (ℝ × (Fin L → Fin n × ℝ)) × (ℝ × (Fin L → Fin n × ℝ)) :=
  ((z.2 (.inl 0),fun j => (z.1 (.inl j),z.2 (.inr (.inl j)))),
    (z.2 (.inl 1),fun j => (z.1 (.inr j),z.2 (.inr (.inr j)))))

/-- Regrouping independent clock and label coordinates into two independent
boundary-and-witness sides preserves the exact product law. -/
theorem credit_sides_decode_law (n L : ℕ) [NeZero n] :
    MeasurePreserving (creditSidesDecode (n := n) (L := L))
      ((finiteUniform (SideIndex L → Fin n)).prod (uniformLaw (CreditBadSides L)))
      ((creditSideLaw n L).prod (creditSideLaw n L)) := by
  have hb := ((measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw)).prod
    (MeasurePreserving.id (uniformLaw (SideIndex L)))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : CreditBadSides L => clockLaw))
  have hs := ((MeasurePreserving.id (clockLaw.prod clockLaw)).prod (mixed_sides_law n L)).comp
    ((measurePreserving_middle_swap (finiteUniform (SideIndex L → Fin n))
      (clockLaw.prod clockLaw) (uniformLaw (SideIndex L))).comp
      ((MeasurePreserving.id (finiteUniform (SideIndex L → Fin n))).prod hb))
  exact (measurePreserving_four_shuffle clockLaw clockLaw (empiricalChainLaw n L) (empiricalChainLaw n L)).comp hs

/-- Selecting arbitrary distinct spoke and carrier coordinates in an
independent comparison fan preserves the independent label-clock law. -/
theorem mixed_selection_law {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (n R : ℕ) [NeZero n] (a : ι → Fin R) (ha : Function.Injective a)
    (b : κ → Fin R) (hb : Function.Injective b) :
    MeasurePreserving
      (fun z : (Fin R → Fin n) × (Fin R → ℝ) => ((fun i => z.1 (a i)),fun j => z.2 (b j)))
      ((finiteUniform (Fin R → Fin n)).prod (uniformLaw (Fin R)))
      ((finiteUniform (ι → Fin n)).prod (uniformLaw κ)) := by
  exact (show MeasurePreserving (fun z : Fin R → Fin n => fun i => z (a i))
    (finiteUniform (Fin R → Fin n)) (finiteUniform (ι → Fin n)) from
      ⟨measurable_of_finite _,finiteUniform_selection a ha⟩).prod
    ⟨by fun_prop,uniform_selection_law b hb⟩

def creditFrontDecode {ι : Type*} {n L : ℕ}
    (z : ((ι ⊕ SideIndex L) → Fin n) × (CreditBadSides L → ℝ)) :=
  ((fun i => z.1 (.inl i)),creditSidesDecode ((fun j => z.1 (.inr j)),z.2))

/-- Keep any finite family of central owner labels independent of the two
boundary-and-witness sides. This supplies both E¹ and E² comparison laws. -/
theorem credit_front_decode_law (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n L : ℕ) [NeZero n] :
    MeasurePreserving (creditFrontDecode (ι := ι) (n := n) (L := L))
      ((finiteUniform ((ι ⊕ SideIndex L) → Fin n)).prod (uniformLaw (CreditBadSides L)))
      ((finiteUniform (ι → Fin n)).prod ((creditSideLaw n L).prod (creditSideLaw n L))) := by
  have ho := measurePreserving_sumPiEquivProdPi
    (fun _ : ι ⊕ SideIndex L => finiteUniform (Fin n))
  simp_rw [← finiteUniform_pi] at ho
  exact ((MeasurePreserving.id (finiteUniform (ι → Fin n))).prod (credit_sides_decode_law n L)).comp
    ((measurePreserving_prodAssoc (finiteUniform (ι → Fin n))
      (finiteUniform (SideIndex L → Fin n)) (uniformLaw (CreditBadSides L))).comp
      (ho.prod (MeasurePreserving.id (uniformLaw (CreditBadSides L)))))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryComparisonLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

def boundaryOwnerPositions {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M)
    (i : Fin 4) : Fin M :=
  if i=0 then p else if i=1 then previousBlock p else if i=2 then ⟨p.val+1,hn⟩ else ⟨p.val-2,by omega⟩

lemma boundaryOwnerPositions_injective {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    Function.Injective (boundaryOwnerPositions p hp hn) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (norm_num [boundaryOwnerPositions,previousBlock] at hv <;> omega)

lemma boundary_owner_tuple_law (n : ℕ) [NeZero n] :
    MeasurePreserving (fun v : Fin 4 → Fin n => (v 0,(v 1,(v 2,v 3))))
      (finiteUniform (Fin 4 → Fin n))
      ((finiteUniform (Fin n)).prod ((finiteUniform (Fin n)).prod
        ((finiteUniform (Fin n)).prod (finiteUniform (Fin n))))) := by
  rw [finiteUniform_pi]
  exact ((MeasurePreserving.id (finiteUniform (Fin n))).prod
    (((MeasurePreserving.id (finiteUniform (Fin n))).prod
      (measurePreserving_piFinTwo (fun _ : Fin 2 => finiteUniform (Fin n)))).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => finiteUniform (Fin n)) 0))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => finiteUniform (Fin n)) 0)

lemma measurePreserving_boundary_rearrange {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure A) (μ : Measure B) (ξ : Measure C)
    [SFinite ν] [SFinite μ] [SFinite ξ] :
    MeasurePreserving
      (fun z : (A × (A × (A × A))) × (B × (C × C)) =>
        (z.1.1,(z.2.1,(z.1.2.1,((z.1.2.2.1,z.2.2.1),(z.1.2.2.2,z.2.2.2))))))
      ((ν.prod (ν.prod (ν.prod ν))).prod (μ.prod (ξ.prod ξ)))
      (ν.prod (μ.prod (ν.prod ((ν.prod ξ).prod (ν.prod ξ))))) := by
  have hfar := measurePreserving_four_shuffle ν ν ξ ξ
  have hinner := (measurePreserving_prodAssoc μ ν ((ν.prod ξ).prod (ν.prod ξ))).comp
    (((Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod
      (MeasurePreserving.id ((ν.prod ξ).prod (ν.prod ξ)))).comp
      (((MeasurePreserving.id (ν.prod μ)).prod hfar).comp
        (measurePreserving_four_shuffle ν (ν.prod ν) μ (ξ.prod ξ))))
  exact ((MeasurePreserving.id ν).prod hinner).comp
    (measurePreserving_prodAssoc ν (ν.prod (ν.prod ν)) (μ.prod (ξ.prod ξ)))

def independentBoundaryWindow {M n : ℕ} (v : Fin 4 → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))) :=
  (z (blockBoundary p),(v 1,((v 2,boundaryRightPath z p hn),(v 3,boundaryLeftPath z p hp))))

/-- Independent labels at the four relevant block positions and actual
finite-fan carrier clocks give precisely the independent comparison law. -/
theorem boundary_independent_window_law {M n : ℕ} [NeZero n]
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    MeasurePreserving (fun x : (Fin 4 → Fin n) × (Fin (12*M) → ℝ) =>
      (x.1 0,independentBoundaryWindow x.1 x.2 p hp hn))
      ((finiteUniform (Fin 4 → Fin n)).prod (uniformClocks (12*M)))
      ((finiteUniform (Fin n)).prod (clockLaw.prod ((finiteUniform (Fin n)).prod
        (((finiteUniform (Fin n)).prod (clockCube 12)).prod
          ((finiteUniform (Fin n)).prod (clockCube 12)))))) := by
  exact (measurePreserving_boundary_rearrange (finiteUniform (Fin n)) clockLaw (clockCube 12)).comp
    ((boundary_owner_tuple_law n).prod (boundary_carrier_law p hp hn))

lemma boundaryOwnerWindow_positions {M n : ℕ} (o : Fin M → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    independentBoundaryWindow (fun i => o (boundaryOwnerPositions p hp hn i)) z p hp hn =
      boundaryOwnerWindow o z p hp hn := by
  simp [independentBoundaryWindow,boundaryOwnerPositions,boundaryOwnerWindow]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundarySamplingMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

noncomputable def independentBoundaryTest {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) (v : Fin 4 → Fin n) : ℝ :=
  (uniformClocks (12*M)).real {z | v 0 ∈ Z ∧
    conditionalSwitch (Iio (t (v 0) : ℝ)) (independentBoundaryWindow v z p hp hn) ∈
      boundaryAllowance t (t (v 0))}

lemma independentBoundaryTest_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) (v : Fin 4 → Fin n) :
    0 ≤ independentBoundaryTest t Z p hp hn v ∧ independentBoundaryTest t Z p hp hn v ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Mean independent allowance with the central owner restricted to an
arbitrary rejected set. The actual rejected set will be selected only after
simultaneous concentration over all sets. -/
theorem independent_boundary_test_mean {M n : ℕ} [NeZero n]
    (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    (∫ v, independentBoundaryTest t Z p hp hn v ∂finiteUniform (Fin 4 → Fin n)) ≤
    ∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n) := by
  classical
  let E : Set (Fin n × (ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))))) :=
    {v | v.1 ∈ Z ∧ conditionalSwitch (Iio (t v.1 : ℝ)) v.2 ∈ boundaryAllowance t (t v.1)}
  have hE : MeasurableSet E := by
    apply measurableSet_setOfPred.mpr
    apply measurable_from_prod_countable_right
    intro a
    exact measurableSet_setOfPred.mp ((MeasurableSet.const (a ∈ Z)).inter
      ((boundaryAllowance_measurable t (t a)).preimage
        (conditionalSwitch_measurable (Iio (t a : ℝ)) measurableSet_Iio)))
  have hdecode := boundary_independent_window_law (n := n) p hp hn
  have heq : (∫ v, independentBoundaryTest t Z p hp hn v ∂finiteUniform (Fin 4 → Fin n)) =
      ((finiteUniform (Fin n)).prod (clockLaw.prod ((finiteUniform (Fin n)).prod
        (((finiteUniform (Fin n)).prod (clockCube 12)).prod
          ((finiteUniform (Fin n)).prod (clockCube 12)))))).real E := by
    have hm := congrArg ENNReal.toReal (hdecode.measure_preimage hE.nullMeasurableSet)
    change Measure.real _ _ = Measure.real _ _ at hm
    rw [← hm, probability_fibers _ _ _ (hE.preimage hdecode.measurable)]
    rfl
  rw [heq,probability_fibers _ _ _ hE]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro a
  by_cases ha : a ∈ Z
  · simp only [ha,ite_true]
    have he : {v | (a,v) ∈ E} = conditionalSwitch (Iio (t a : ℝ)) ⁻¹' boundaryAllowance t (t a) := by
      ext v
      simp only [E,mem_ofPred_eq,ha,true_and,Set.mem_preimage]
    rw [he]
    exact switched_boundary_allowance_probability t (t a).property
  · have he : {v | (a,v) ∈ E} = ∅ := by ext v; simp [E,ha]
    simp [ha,he]

lemma actual_boundary_test_upper {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (if spokeOwner τ p ∈ Z then (uniformClocks (12*(n*q))).real
      {z | blockBoundary p ∈ retainedBad (groupedOwnedClocks τ (fun a => (t a : ℝ)) z)} else 0) ≤
    independentBoundaryTest t Z p hp hn (fun i => spokeOwner τ (boundaryOwnerPositions p hp hn i)) := by
  classical
  have hc : boundaryOwnerPositions p hp hn 0 = p := by simp [boundaryOwnerPositions]
  unfold independentBoundaryTest
  simp only [hc]
  simp_rw [boundaryOwnerWindow_positions]
  by_cases hZ : spokeOwner τ p ∈ Z
  · simp only [hZ,ite_true,true_and]
    exact retained_boundary_allowance_probability t (spokeOwner τ) p hp hn
  · simp [hZ]

/-- The actual selected-owner boundary incidence has its comparison mean
plus at most 8/M from sampling four distinct tokens without replacement. -/
theorem selected_boundary_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), if spokeOwner τ p ∈ Z then
      (uniformClocks (12*(n*q))).real {z | blockBoundary p ∈
        retainedBad (groupedOwnedClocks τ (fun a => (t a : ℝ)) z)} else 0
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have hsample := owner_sampling_index_bound n q (boundaryOwnerPositions p hp hn)
    (boundaryOwnerPositions_injective p hp hn) (independentBoundaryTest t Z p hp hn)
    (independentBoundaryTest_bounds t Z p hp hn)
  have hmean := independent_boundary_test_mean t Z p hp hn
  have hmono := integral_mono (μ := finiteUniform (Equiv.Perm (Fin (n*q))))
    Integrable.of_finite Integrable.of_finite (fun τ => actual_boundary_test_upper τ t Z p hp hn)
  have hh := (abs_le.mp hsample).2
  have hc : (Fintype.card (Fin 4) : ℝ)^2 / (2 * (n*q : ℕ)) = 8/(n*q : ℕ) := by
    norm_num only [Fintype.card_fin]
    ring
  rw [hc] at hh
  linarith

/-- Mean of the placed local allowance itself, before restricting to retained edges. -/
theorem placed_boundary_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), independentBoundaryTest t Z p hp hn
      (fun i => spokeOwner τ (boundaryOwnerPositions p hp hn i))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have hsample := owner_sampling_index_bound n q (boundaryOwnerPositions p hp hn)
    (boundaryOwnerPositions_injective p hp hn) (independentBoundaryTest t Z p hp hn)
    (independentBoundaryTest_bounds t Z p hp hn)
  have hmean := independent_boundary_test_mean t Z p hp hn
  have hh := (abs_le.mp hsample).2
  have hc : (Fintype.card (Fin 4) : ℝ)^2 / (2 * (n*q : ℕ)) = 8/(n*q : ℕ) := by
    norm_num only [Fintype.card_fin]
    ring
  rw [hc] at hh
  linarith


end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryLeftAllowance -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

/-- The window for the selected owner to the left of the boundary. Its
before-owner exclusion uses the left path; its after-owner exclusion uses
the right path. -/
def boundaryLeftOwnerWindow {M n : ℕ} (o : Fin M → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))) :=
  (z (blockBoundary p),(o p,
    ((o ⟨p.val-2,by omega⟩,boundaryLeftPath z p hp),
      (o ⟨p.val+1,hn⟩,boundaryRightPath z p hn))))

/-- Mirror of the actual-fan W1/W2 allowance, for the left incident owner. -/
theorem retained_boundary_left_allowance {M n : ℕ} (t : Fin n → FanTime)
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M)
    (hp : 2 ≤ p.val) (hn : p.val+1 < M)
    (hself : z (blockBoundary p) ≠ (t (o (previousBlock p)) : ℝ))
    (hadj : z (blockBoundary p) ≠ (t (o p) : ℝ))
    (hret : blockBoundary p ∈ retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)) :
    conditionalSwitch (Iio (t (o (previousBlock p)) : ℝ))
      (boundaryLeftOwnerWindow o z p hp hn) ∈ boundaryAllowance t (t (o (previousBlock p))) := by
  classical
  let U := fun k => (t (o k) : ℝ)
  have hret' : blockBoundary p ∈ retainedBad (blockClocks U z) := hret
  by_cases hbefore : z (blockBoundary p) < U (previousBlock p)
  · change (if z (blockBoundary p) < U (previousBlock p) then
      ¬(U p < z (blockBoundary p) ∧
        (t (if z (blockBoundary p) < U (previousBlock p) then
          (boundaryLeftOwnerWindow o z p hp hn).2.2.1
          else (boundaryLeftOwnerWindow o z p hp hn).2.2.2).1 : ℝ) < z (blockBoundary p) ∧
        ∀ i, (if z (blockBoundary p) < U (previousBlock p) then
          (boundaryLeftOwnerWindow o z p hp hn).2.2.1
          else (boundaryLeftOwnerWindow o z p hp hn).2.2.2).2 i < z (blockBoundary p)) else _)
    simp only [hbefore,ite_true,boundaryLeftOwnerWindow]
    rintro ⟨hr,hl,hpath⟩
    exact grouped_boundary_excluded_left_path U z p hp hl hr
      (boundary_left_path_early z p hp hpath) hret'
  · have hafter : U (previousBlock p) < z (blockBoundary p) :=
      lt_of_le_of_ne (le_of_not_gt hbefore) (Ne.symm hself)
    have hpa : (boundaryLeftInternal p).succ = (blockBoundary p).castSucc := by
      apply Fin.ext
      dsimp [boundaryLeftInternal,blockBoundary]
      omega
    have hel := boundary_eligibility (12*M) (blockClocks U z) (blockBoundary p)
      (boundaryLeftInternal p) (blockBoundary p) hpa rfl
      (by change z (blockBoundary p) ≠ U (groupOf (boundaryLeftInternal p));
          rw [previous_vertex_group p (by omega)]; exact hself)
      (by change z (blockBoundary p) ≠ U (groupOf (blockBoundary p));
          rw [boundary_vertex_group]; exact hadj) hret'
    have hlate : z (blockBoundary p) < U p := by
      change z (blockBoundary p) < U (groupOf (boundaryLeftInternal p)) ∨
        U (groupOf (blockBoundary p)) > z (blockBoundary p) at hel
      rw [previous_vertex_group p (by omega),boundary_vertex_group] at hel
      exact hel.resolve_left hbefore
    change (if z (blockBoundary p) < U (previousBlock p) then _ else
      z (blockBoundary p) < U p ∧
      ¬((t (if z (blockBoundary p) < U (previousBlock p) then
          (boundaryLeftOwnerWindow o z p hp hn).2.2.1
          else (boundaryLeftOwnerWindow o z p hp hn).2.2.2).1 : ℝ) < z (blockBoundary p) ∧
        ∀ i, (if z (blockBoundary p) < U (previousBlock p) then
          (boundaryLeftOwnerWindow o z p hp hn).2.2.1
          else (boundaryLeftOwnerWindow o z p hp hn).2.2.2).2 i < z (blockBoundary p)))
    simp only [hbefore,ite_false,boundaryLeftOwnerWindow]
    refine ⟨hlate,?_⟩
    rintro ⟨hr,hpath⟩
    exact grouped_boundary_excluded_right_path U z p (by omega) hn hafter hr
      (boundary_right_path_early z p hn hpath) hret'

theorem retained_boundary_left_allowance_probability {M n : ℕ} (t : Fin n → FanTime)
    (o : Fin M → Fin n) (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    (uniformClocks (12*M)).real {z | blockBoundary p ∈
      retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)} ≤
    (uniformClocks (12*M)).real {z | conditionalSwitch (Iio (t (o (previousBlock p)) : ℝ))
      (boundaryLeftOwnerWindow o z p hp hn) ∈ boundaryAllowance t (t (o (previousBlock p)))} := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [uniform_carrier_ae_ne (12*M) (blockBoundary p) (t (o (previousBlock p))),
    uniform_carrier_ae_ne (12*M) (blockBoundary p) (t (o p))] with z hs ha
  exact retained_boundary_left_allowance t o z p hp hn hs ha

/-- Interchanging the two independent path vectors preserves their law. -/
theorem boundary_left_carrier_law {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    MeasurePreserving (fun z : Fin (12*M) → ℝ =>
      (z (blockBoundary p),(boundaryLeftPath z p hp,boundaryRightPath z p hn)))
      (uniformClocks (12*M)) (clockLaw.prod ((clockCube 12).prod (clockCube 12))) := by
  exact ((MeasurePreserving.id clockLaw).prod
    (Measure.measurePreserving_swap (μ := clockCube 12) (ν := clockCube 12))).comp
      (boundary_carrier_law p hp hn)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryLeftComparisonLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

def boundaryLeftOwnerPositions {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M)
    (i : Fin 4) : Fin M :=
  if i=0 then previousBlock p else if i=1 then p else if i=2 then ⟨p.val-2,by omega⟩ else ⟨p.val+1,hn⟩

lemma boundaryLeftOwnerPositions_injective {M : ℕ} (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    Function.Injective (boundaryLeftOwnerPositions p hp hn) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (norm_num [boundaryLeftOwnerPositions,previousBlock] at hv <;> omega)

def independentLeftBoundaryWindow {M n : ℕ} (v : Fin 4 → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))) :=
  (z (blockBoundary p),(v 1,((v 2,boundaryLeftPath z p hp),(v 3,boundaryRightPath z p hn))))

/-- Independent labels at the four relevant block positions and actual
finite-fan carrier clocks give precisely the independent comparison law. -/
theorem boundary_left_independent_window_law {M n : ℕ} [NeZero n]
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    MeasurePreserving (fun x : (Fin 4 → Fin n) × (Fin (12*M) → ℝ) =>
      (x.1 0,independentLeftBoundaryWindow x.1 x.2 p hp hn))
      ((finiteUniform (Fin 4 → Fin n)).prod (uniformClocks (12*M)))
      ((finiteUniform (Fin n)).prod (clockLaw.prod ((finiteUniform (Fin n)).prod
        (((finiteUniform (Fin n)).prod (clockCube 12)).prod
          ((finiteUniform (Fin n)).prod (clockCube 12)))))) := by
  exact (measurePreserving_boundary_rearrange (finiteUniform (Fin n)) clockLaw (clockCube 12)).comp
    ((boundary_owner_tuple_law n).prod (boundary_left_carrier_law p hp hn))

lemma boundaryLeftOwnerWindow_positions {M n : ℕ} (o : Fin M → Fin n) (z : Fin (12*M) → ℝ)
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    independentLeftBoundaryWindow (fun i => o (boundaryLeftOwnerPositions p hp hn i)) z p hp hn =
      boundaryLeftOwnerWindow o z p hp hn := by
  simp [independentLeftBoundaryWindow,boundaryLeftOwnerPositions,boundaryLeftOwnerWindow]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryLeftSamplingMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

noncomputable def independentLeftBoundaryTest {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) (v : Fin 4 → Fin n) : ℝ :=
  (uniformClocks (12*M)).real {z | v 0 ∈ Z ∧
    conditionalSwitch (Iio (t (v 0) : ℝ)) (independentLeftBoundaryWindow v z p hp hn) ∈
      boundaryAllowance t (t (v 0))}

lemma independentLeftBoundaryTest_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) (v : Fin 4 → Fin n) :
    0 ≤ independentLeftBoundaryTest t Z p hp hn v ∧ independentLeftBoundaryTest t Z p hp hn v ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

/-- Mean independent allowance with the central owner restricted to an
arbitrary rejected set. The actual rejected set will be selected only after
simultaneous concentration over all sets. -/
theorem independent_left_boundary_test_mean {M n : ℕ} [NeZero n]
    (t : Fin n → FanTime) (Z : Finset (Fin n))
    (p : Fin M) (hp : 2 ≤ p.val) (hn : p.val+1 < M) :
    (∫ v, independentLeftBoundaryTest t Z p hp hn v ∂finiteUniform (Fin 4 → Fin n)) ≤
    ∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n) := by
  classical
  let E : Set (Fin n × (ℝ × (Fin n × ((Fin n × (Fin 12 → ℝ)) × (Fin n × (Fin 12 → ℝ)))))) :=
    {v | v.1 ∈ Z ∧ conditionalSwitch (Iio (t v.1 : ℝ)) v.2 ∈ boundaryAllowance t (t v.1)}
  have hE : MeasurableSet E := by
    apply measurableSet_setOfPred.mpr
    apply measurable_from_prod_countable_right
    intro a
    exact measurableSet_setOfPred.mp ((MeasurableSet.const (a ∈ Z)).inter
      ((boundaryAllowance_measurable t (t a)).preimage
        (conditionalSwitch_measurable (Iio (t a : ℝ)) measurableSet_Iio)))
  have hdecode := boundary_left_independent_window_law (n := n) p hp hn
  have heq : (∫ v, independentLeftBoundaryTest t Z p hp hn v ∂finiteUniform (Fin 4 → Fin n)) =
      ((finiteUniform (Fin n)).prod (clockLaw.prod ((finiteUniform (Fin n)).prod
        (((finiteUniform (Fin n)).prod (clockCube 12)).prod
          ((finiteUniform (Fin n)).prod (clockCube 12)))))).real E := by
    have hm := congrArg ENNReal.toReal (hdecode.measure_preimage hE.nullMeasurableSet)
    change Measure.real _ _ = Measure.real _ _ at hm
    rw [← hm, probability_fibers _ _ _ (hE.preimage hdecode.measurable)]
    rfl
  rw [heq,probability_fibers _ _ _ hE]
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro a
  by_cases ha : a ∈ Z
  · simp only [ha,ite_true]
    have he : {v | (a,v) ∈ E} = conditionalSwitch (Iio (t a : ℝ)) ⁻¹' boundaryAllowance t (t a) := by
      ext v
      simp only [E,mem_ofPred_eq,ha,true_and,Set.mem_preimage]
    rw [he]
    exact switched_boundary_allowance_probability t (t a).property
  · have he : {v | (a,v) ∈ E} = ∅ := by ext v; simp [E,ha]
    simp [ha,he]

lemma actual_boundary_left_test_upper {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (if spokeOwner τ (previousBlock p) ∈ Z then (uniformClocks (12*(n*q))).real
      {z | blockBoundary p ∈ retainedBad (groupedOwnedClocks τ (fun a => (t a : ℝ)) z)} else 0) ≤
    independentLeftBoundaryTest t Z p hp hn (fun i => spokeOwner τ (boundaryLeftOwnerPositions p hp hn i)) := by
  classical
  have hc : boundaryLeftOwnerPositions p hp hn 0 = previousBlock p := by simp [boundaryLeftOwnerPositions]
  unfold independentLeftBoundaryTest
  simp only [hc]
  simp_rw [boundaryLeftOwnerWindow_positions]
  by_cases hZ : spokeOwner τ (previousBlock p) ∈ Z
  · simp only [hZ,ite_true,true_and]
    exact retained_boundary_left_allowance_probability t (spokeOwner τ) p hp hn
  · simp [hZ]

/-- The actual selected-owner boundary incidence has its comparison mean
plus at most 8/M from sampling four distinct tokens without replacement. -/
theorem selected_boundary_left_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), if spokeOwner τ (previousBlock p) ∈ Z then
      (uniformClocks (12*(n*q))).real {z | blockBoundary p ∈
        retainedBad (groupedOwnedClocks τ (fun a => (t a : ℝ)) z)} else 0
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have hsample := owner_sampling_index_bound n q (boundaryLeftOwnerPositions p hp hn)
    (boundaryLeftOwnerPositions_injective p hp hn) (independentLeftBoundaryTest t Z p hp hn)
    (independentLeftBoundaryTest_bounds t Z p hp hn)
  have hmean := independent_left_boundary_test_mean t Z p hp hn
  have hmono := integral_mono (μ := finiteUniform (Equiv.Perm (Fin (n*q))))
    Integrable.of_finite Integrable.of_finite (fun τ => actual_boundary_left_test_upper τ t Z p hp hn)
  have hh := (abs_le.mp hsample).2
  have hc : (Fintype.card (Fin 4) : ℝ)^2 / (2 * (n*q : ℕ)) = 8/(n*q : ℕ) := by
    norm_num only [Fintype.card_fin]
    ring
  rw [hc] at hh
  linarith

/-- Mean of the placed local allowance itself, before restricting to retained edges. -/
theorem placed_boundary_left_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), independentLeftBoundaryTest t Z p hp hn
      (fun i => spokeOwner τ (boundaryLeftOwnerPositions p hp hn i))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have hsample := owner_sampling_index_bound n q (boundaryLeftOwnerPositions p hp hn)
    (boundaryLeftOwnerPositions_injective p hp hn) (independentLeftBoundaryTest t Z p hp hn)
    (independentLeftBoundaryTest_bounds t Z p hp hn)
  have hmean := independent_left_boundary_test_mean t Z p hp hn
  have hh := (abs_le.mp hsample).2
  have hc : (Fintype.card (Fin 4) : ℝ)^2 / (2 * (n*q : ℕ)) = 8/(n*q : ℕ) := by
    norm_num only [Fintype.card_fin]
    ring
  rw [hc] at hh
  linarith


end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockBaselineProbability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Independent comparison event for an internal bad edge: either the block
owner has arrived, or all twelve other bad edges on the path through the
block have arrived and both outward explorations reach the hub or their caps. -/
def BlockInternalWindow (L : ℕ)
    (z : BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) (t : ℝ) : Prop :=
  z.1.1 < t ∨ (t ≤ z.1.1 ∧ (∀ j, z.1.2 j < t) ∧ BlockChainWindow L z.2 t)

lemma blockInternalWindow_measurable (L : ℕ) :
    MeasurableSet {z : ℝ × (BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) |
      BlockInternalWindow L z.2 z.1} := by
  have h1 : MeasurableSet {z : ℝ × (BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) |
      z.2.1.1 < z.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {z : ℝ × (BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) |
      z.1 ≤ z.2.1.1} := measurableSet_le (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {z : ℝ × (BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) |
      ∀ j, z.2.1.2 j < z.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.union (h2.inter (h3.inter ((blockChainWindow_measurable L).preimage
    (f := fun z : ℝ × (BlockClock × ((Fin L → BlockClock) × (Fin L → BlockClock))) =>
      (z.1,z.2.2)) (by fun_prop))))

/-- Exact grouped internal-edge comparison probability, conditional on its
carrier clock. This is the s+(1-s)s^h v_L² calculation, with capped tails. -/
theorem block_internal_window_probability (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L))).real
      {z | BlockInternalWindow L z t} = t+(1-t)*t^12*
        ((blockChainLaw L).prod (blockChainLaw L)).real {z | BlockChainWindow L z t} := by
  exact block_extension_probability _ _
    ((blockChainWindow_measurable L).preimage (measurable_const.prodMk measurable_id)) ht

theorem block_internal_window_probability_le (L : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L))).real
      {z | BlockInternalWindow L z t} ≤ t+(1-t)*t^12*blockV t^2+2*(1/13 : ℝ)^L := by
  rw [block_internal_window_probability L ht]
  have hz := z_bounds ht
  have h := mul_le_mul_of_nonneg_left (block_chain_window_probability_le L ht) hz.1
  have he : 0 ≤ 2*(1/13 : ℝ)^L := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (show (1-t)*t^12 ≤ 1 by linarith [hz.2]) he]

/-- Average of the independent capped comparison events over the twelve
edge positions and over their uniform carrier clock. The finite fan coupling
is a separate obligation. -/
noncomputable def blockBaselineComparison (L : ℕ) : ℝ :=
  ∫ t, (((blockChainLaw L).prod (blockChainLaw L)).real {z | BlockChainWindow L z t} +
    11*((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L))).real
      {z | BlockInternalWindow L z t})/12 ∂clockLaw

/-- Independent probability part of `bu3:baseline`, including the uniform
finite exploration error. No infinite-chain limit is assumed. -/
theorem block_baseline_comparison_bound (L : ℕ) :
    blockBaselineComparison L ≤ beta+2*(1/13 : ℝ)^L := by
  have hb := integrable_section_probability clockLaw ((blockChainLaw L).prod (blockChainLaw L))
    _ (blockChainWindow_measurable L)
  have hi := integrable_section_probability clockLaw
    ((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L)))
    _ (blockInternalWindow_measurable L)
  have hv : Integrable (fun t => (1+11*(1-t)*t^12)*blockV t^2) clockLaw :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      block_integrand_integrable
  have hid : Integrable (fun t : ℝ => t) clockLaw := continuous_id.integrableOn_Icc
  have hmain : Integrable (fun t : ℝ => (11*t+(1+11*(1-t)*t^12)*blockV t^2)/12) clockLaw :=
    (hid.const_mul 11 |>.add hv).div_const 12
  have hmajor : Integrable (fun t : ℝ => (11*t+(1+11*(1-t)*t^12)*blockV t^2)/12+
      2*(1/13 : ℝ)^L) clockLaw := ((hid.const_mul 11 |>.add hv).div_const 12).add (integrable_const _)
  have h := integral_mono_ae ((hb.add (hi.const_mul 11)).div_const 12) hmajor
    ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => by
      have h1 := block_chain_window_probability_le L ht
      have h2 := block_internal_window_probability_le L ht
      simp only [Pi.add_apply, Set.mem_ofPred_eq]
      nlinarith))
  refine h.trans_eq ?_
  rw [integral_add hmain (integrable_const _),
    integral_const,probReal_univ,one_smul,integral_div,integral_add (f := fun t : ℝ => 11*t) (hid.const_mul 11) hv,
    integral_const_mul,clockLaw_integral,clockLaw_integral]
  have ht : (∫ t in (0 : ℝ)..1, t) = 1/2 := by norm_num
  rw [ht]
  unfold beta
  ring

noncomputable def blockBoundaryComparison (L : ℕ) : ℝ :=
  (clockLaw.prod ((blockChainLaw L).prod (blockChainLaw L))).real
    {z | BlockChainWindow L z.2 z.1}

noncomputable def blockInternalComparison (L : ℕ) : ℝ :=
  (clockLaw.prod ((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L)))).real
    {z | BlockInternalWindow L z.2 z.1}

lemma block_comparison_average (L : ℕ) :
    (blockBoundaryComparison L+11*blockInternalComparison L)/12 = blockBaselineComparison L := by
  unfold blockBoundaryComparison blockInternalComparison blockBaselineComparison
  rw [probability_fibers _ _ _ (blockChainWindow_measurable L),
    probability_fibers _ _ _ (blockInternalWindow_measurable L)]
  have hb := integrable_section_probability clockLaw ((blockChainLaw L).prod (blockChainLaw L))
    _ (blockChainWindow_measurable L)
  have hi := integrable_section_probability clockLaw
    ((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L)))
    _ (blockInternalWindow_measurable L)
  rw [integral_div,integral_add
    (f := fun t => ((blockChainLaw L).prod (blockChainLaw L)).real {z | BlockChainWindow L z t})
    (g := fun t => 11*((clockLaw.prod (clockCube 12)).prod ((blockChainLaw L).prod (blockChainLaw L))).real
      {z | BlockInternalWindow L z t}) hb (hi.const_mul 11),integral_const_mul]
  rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedInternalWindow -/
section
namespace SubmodularSecretary.FanBound

def blockEdge {M : ℕ} (p : Fin M) (r : Fin 12) : Fin (12*M) := ⟨12*p.val+r.val,by omega⟩

def nextBlock {M L : ℕ} (p : Fin M) (hR : p.val+L+1 < M) : Fin M := ⟨p.val+1,by omega⟩

/-- The twelve other bad edges between the two neighbouring blocks, with
the internal carrier itself omitted. -/
def internalOtherBad {M : ℕ} (z : Fin (12*M) → ℝ) (p : Fin M)
    (r : Fin 12) (hp : p.val+1 < M) : Fin 12 → ℝ :=
  fun j => if j.val < r.val then z ⟨12*p.val+j.val,by omega⟩
    else z ⟨12*p.val+j.val+1,by omega⟩

lemma left_internal_tail_flatten {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (r : Fin 12) (hL : L ≤ p.val) :
    (fun j : Fin (12*L) => leftChain (blockClocks u z) (blockEdge p r)
      (L := r.val+12*L) (by dsimp [blockEdge]; omega) (j.natAdd r.val)) =
      flattenBlockChain (leftBlockChain u z p hL) := by
  funext j
  apply Prod.ext
  · change u (groupOf (leftPosition (blockEdge p r) _ (j.natAdd r.val))) =
      u (leftPosition p hL ⟨j.val/12,by omega⟩)
    congr 1
    apply Fin.ext
    dsimp [groupOf,leftPosition,blockEdge]
    omega
  · change z (leftPosition (blockEdge p r) _ (j.natAdd r.val)) =
      z ⟨12*(p.val-j.val/12)-1-j.val%12,by omega⟩
    congr 1
    apply Fin.ext
    dsimp [leftPosition,blockEdge]
    omega

lemma right_internal_tail_flatten {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (r : Fin 12) (hR : p.val+L+1 < M) :
    (fun j : Fin (12*L) => rightChain (blockClocks u z) (blockEdge p r)
      (L := 12-r.val+12*L) (by dsimp [blockEdge]; omega) (j.natAdd (12-r.val))) =
      flattenBlockChain (rightBlockChain u z (nextBlock p hR) (by dsimp [nextBlock]; omega)) := by
  funext j
  apply Prod.ext
  · change u (groupOf (rightPosition (blockEdge p r) _ (j.natAdd (12-r.val)))) =
      u (rightPosition (nextBlock p hR) _ ⟨j.val/12,by omega⟩)
    congr 1
    apply Fin.ext
    dsimp [groupOf,rightPosition,blockEdge,nextBlock]
    omega
  · change z (rightBadPosition (blockEdge p r) _ (j.natAdd (12-r.val))) =
      z ⟨12*((nextBlock p hR).val+j.val/12)+j.val%12+1,by dsimp [nextBlock]; omega⟩
    congr 1
    apply Fin.ext
    dsimp [rightBadPosition,blockEdge,nextBlock]
    omega

/-- Deterministic internal-edge bridge in `bu3:baseline`: an excluded edge
has an early owner, or a late owner with all twelve other central bad edges
early and both outward block explorations successful or capped. -/
theorem excluded_internal_block_window {M L : ℕ} (u : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (p : Fin M) (r : Fin 12) (hr : 0 < r.val) (hLpos : 1 ≤ L)
    (hL : L+1 ≤ p.val) (hR : p.val+L+1 < M)
    (hex : blockEdge p r ∉ retainedBad (blockClocks u z)) :
    BlockInternalWindow L ((u p,internalOtherBad z p r (by omega)),
      (leftBlockChain u z p (by omega),
        rightBlockChain u z (nextBlock p hR) (by dsimp [nextBlock]; omega))) (z (blockEdge p r)) := by
  let t := z (blockEdge p r)
  by_cases hu : u p < t
  · exact Or.inl hu
  have hlate : t ≤ u p := le_of_not_gt hu
  have hl := (excluded_edge_window (blockClocks u z) (blockEdge p r)
    (L := r.val+12*L) (by omega) (by dsimp [blockEdge]; omega)
    (by dsimp [blockEdge]; omega) hex).1
  have hr' := (excluded_edge_window (blockClocks u z) (blockEdge p r)
    (L := 12-r.val+12*L) (by omega) (by dsimp [blockEdge]; omega)
    (by dsimp [blockEdge]; omega) hex).2
  have hleft := chain_cap_drop_prefix (K := r.val) (L := 12*L)
    (leftChain (blockClocks u z) (blockEdge p r) _) (u p) t (by
      intro j
      change u (groupOf (leftPosition (blockEdge p r) _ (j.castAdd (12*L)))) = u p
      congr 1
      apply Fin.ext
      dsimp [groupOf,leftPosition,blockEdge]
      omega) hlate hl
  have hright := chain_cap_drop_prefix (K := 12-r.val) (L := 12*L)
    (rightChain (blockClocks u z) (blockEdge p r) _) (u p) t (by
      intro j
      change u (groupOf (rightPosition (blockEdge p r) _ (j.castAdd (12*L)))) = u p
      congr 1
      apply Fin.ext
      dsimp [groupOf,rightPosition,blockEdge]
      omega) hlate hr'
  refine Or.inr ⟨hlate,?_,?_⟩
  · intro j
    dsimp only [internalOtherBad]
    split_ifs with hj
    · let a : Fin r.val := ⟨r.val-1-j.val,by omega⟩
      have hb := hleft.1 a
      change z (leftPosition (blockEdge p r) _ (a.castAdd (12*L))) < t at hb
      have he : leftPosition (blockEdge p r) (by dsimp [blockEdge]; omega) (a.castAdd (12*L)) =
          (⟨12*p.val+j.val,by omega⟩ : Fin (12*M)) := by
        apply Fin.ext
        dsimp [leftPosition,blockEdge,a]
        omega
      simpa only [he] using hb
    · let a : Fin (12-r.val) := ⟨j.val-r.val,by omega⟩
      have hb := hright.1 a
      change z (rightBadPosition (blockEdge p r) _ (a.castAdd (12*L))) < t at hb
      have he : rightBadPosition (blockEdge p r) (by dsimp [blockEdge]; omega) (a.castAdd (12*L)) =
          (⟨12*p.val+j.val+1,by omega⟩ : Fin (12*M)) := by
        apply Fin.ext
        dsimp [rightBadPosition,blockEdge,a]
        omega
      simpa only [he] using hb
  · have hlc := hleft.2
    have hrc := hright.2
    rw [left_internal_tail_flatten u z p r (by omega)] at hlc
    rw [right_internal_tail_flatten u z p r hR] at hrc
    exact ⟨chain_cap_flatten _ _ hlc,chain_cap_flatten _ _ hrc⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockWindowLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Group owner clocks and twelve carrier clocks into independent block rows. -/
theorem block_family_decode_law (ι : Type*) [Fintype ι] :
    MeasurePreserving
      (fun z : (ι → ℝ) × (ι × Fin 12 → ℝ) => fun i => (z.1 i,fun r => z.2 (i,r)))
      ((uniformLaw ι).prod (uniformLaw (ι × Fin 12)))
      (Measure.pi (fun _ : ι => clockLaw.prod (clockCube 12))) := by
  have hcurry := Measure.infinitePi_map_curry (fun (_ : ι) (_ : Fin 12) => clockLaw)
  simp only [Measure.infinitePi_eq_pi] at hcurry
  have hb : MeasurePreserving (fun z : ι × Fin 12 → ℝ => fun i r => z (i,r))
      (uniformLaw (ι × Fin 12)) (Measure.pi (fun _ : ι => clockCube 12)) :=
    ⟨by fun_prop,hcurry⟩
  exact (measurePreserving_arrowProdEquivProdArrow ℝ (Fin 12 → ℝ) ι
    (fun _ => clockLaw) (fun _ => clockCube 12)).symm.comp
      ((MeasurePreserving.id (uniformLaw ι)).prod hb)

abbrev BlockBadIndex (ι : Type*) := Unit ⊕ (ι × Fin 12)

def blockWindowDecode {ι : Type*} (z : (ι → ℝ) × (BlockBadIndex ι → ℝ)) :=
  (z.2 (.inl ()),fun i => (z.1 i,fun r => z.2 (.inr (i,r))))

/-- A separate carrier stays independent of the decoded block rows. -/
theorem block_window_decode_law (ι : Type*) [Fintype ι] :
    MeasurePreserving (blockWindowDecode (ι := ι))
      ((uniformLaw ι).prod (uniformLaw (BlockBadIndex ι)))
      (clockLaw.prod (Measure.pi (fun _ : ι => clockLaw.prod (clockCube 12)))) := by
  have hhead : MeasurePreserving (fun z : Unit → ℝ => z ()) (uniformLaw Unit) clockLaw :=
    measurePreserving_eval (fun _ : Unit => clockLaw) ()
  have hb := (hhead.prod (MeasurePreserving.id (uniformLaw (ι × Fin 12)))).comp
    (measurePreserving_sumPiEquivProdPi (fun _ : BlockBadIndex ι => clockLaw))
  exact ((MeasurePreserving.id clockLaw).prod (block_family_decode_law ι)).comp
    ((measurePreserving_middle_swap (uniformLaw ι) clockLaw (uniformLaw (ι × Fin 12))).comp
      ((MeasurePreserving.id (uniformLaw ι)).prod hb))

def blockBoundaryDecode {L : ℕ}
    (z : (SideIndex L → ℝ) × (BlockBadIndex (SideIndex L) → ℝ)) :=
  (z.2 (.inl ()),
    (fun j => (z.1 (.inl j),fun r => z.2 (.inr (.inl j,r))),
      fun j => (z.1 (.inr j),fun r => z.2 (.inr (.inr j,r)))))

theorem block_boundary_decode_law (L : ℕ) :
    MeasurePreserving (blockBoundaryDecode (L := L))
      ((uniformLaw (SideIndex L)).prod (uniformLaw (BlockBadIndex (SideIndex L))))
      (clockLaw.prod ((blockChainLaw L).prod (blockChainLaw L))) := by
  exact ((MeasurePreserving.id clockLaw).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : SideIndex L => clockLaw.prod (clockCube 12)))).comp
      (block_window_decode_law (SideIndex L))

def blockInternalDecode {L : ℕ}
    (z : ((Unit ⊕ SideIndex L) → ℝ) × (BlockBadIndex (Unit ⊕ SideIndex L) → ℝ)) :=
  (z.2 (.inl ()),
    ((z.1 (.inl ()),fun r => z.2 (.inr (.inl (),r))),
      (fun j => (z.1 (.inr (.inl j)),fun r => z.2 (.inr (.inr (.inl j),r))),
        fun j => (z.1 (.inr (.inr j)),fun r => z.2 (.inr (.inr (.inr j),r))))))

theorem block_internal_decode_law (L : ℕ) :
    MeasurePreserving (blockInternalDecode (L := L))
      ((uniformLaw (Unit ⊕ SideIndex L)).prod (uniformLaw (BlockBadIndex (Unit ⊕ SideIndex L))))
      (clockLaw.prod ((clockLaw.prod (clockCube 12)).prod
        ((blockChainLaw L).prod (blockChainLaw L)))) := by
  have hhead : MeasurePreserving (fun z : Unit → BlockClock => z ())
      (Measure.pi (fun _ : Unit => clockLaw.prod (clockCube 12))) (clockLaw.prod (clockCube 12)) :=
    measurePreserving_eval (fun _ : Unit => clockLaw.prod (clockCube 12)) ()
  have hs := (hhead.prod (measurePreserving_sumPiEquivProdPi
    (fun _ : SideIndex L => clockLaw.prod (clockCube 12)))).comp
      (measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ SideIndex L => clockLaw.prod (clockCube 12)))
  exact ((MeasurePreserving.id clockLaw).prod hs).comp (block_window_decode_law (Unit ⊕ SideIndex L))

/-- Distinct sampled owner clocks and carrier clocks retain their independent
uniform laws even when their source vectors have different lengths. -/
theorem uniform_owner_bad_selection {ι κ : Type*} [Fintype ι] [Fintype κ]
    (n R : ℕ) (a : ι → Fin n) (b : κ → Fin R)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin R → ℝ) => ((fun i => z.1 (a i)),fun j => z.2 (b j)))
      ((uniformLaw (Fin n)).prod (uniformLaw (Fin R))) ((uniformLaw ι).prod (uniformLaw κ)) := by
  exact (show MeasurePreserving (fun z : Fin n → ℝ => fun i => z (a i))
    (uniformLaw (Fin n)) (uniformLaw ι) from ⟨by fun_prop,uniform_selection_law a ha⟩).prod
      ⟨by fun_prop,uniform_selection_law b hb⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCoordinates -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

/-- The common owner window for all twelve edges of a block. -/
noncomputable def groupWindowBlocks {M : ℕ} (p : Fin M) (L : ℕ) : Finset (Fin M) :=
  univ.filter (fun k => p.val-L ≤ k.val ∧ k.val ≤ p.val+L)

lemma groupWindowBlocks_card {M : ℕ} (p : Fin M) (L : ℕ) :
    (groupWindowBlocks p L).card ≤ 2*L+1 := by
  classical
  let f : groupWindowBlocks p L → Fin (2*L+1) :=
    fun k => ⟨k.val.val-(p.val-L),by have hk := (mem_filter.mp k.property).2; omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have he := congrArg Fin.val hab
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at he
    omega
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_fin] using h

def groupBoundaryBadSource {M L : ℕ} (p : Fin M) (hL : L ≤ p.val) (hR : p.val+L < M) :
    BlockBadIndex (SideIndex L) → Fin (12*M) :=
  Sum.elim (fun _ => blockBoundary p) (fun (s,r) =>
    s.elim (fun k => ⟨12*(p.val-k.val)-1-r.val,by omega⟩)
      (fun k => ⟨12*(p.val+k.val)+r.val+1,by omega⟩))

lemma groupBoundaryBadSource_injective {M L : ℕ} (p : Fin M)
    (hL : L ≤ p.val) (hR : p.val+L < M) :
    Function.Injective (groupBoundaryBadSource p hL hR) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rcases a with a | ⟨(a|a),r⟩ <;> rcases b with b | ⟨(b|b),s⟩
  all_goals simp only [groupBoundaryBadSource,Sum.elim_inl,Sum.elim_inr,blockBoundary] at hv
  · congr 1
  · omega
  · omega
  · omega
  · have ha : a = b := by apply Fin.ext; omega
    have hr : r = s := by apply Fin.ext; omega
    simp [ha,hr]
  · omega
  · omega
  · omega
  · have ha : a = b := by apply Fin.ext; omega
    have hr : r = s := by apply Fin.ext; omega
    simp [ha,hr]

def groupInternalOwnerSource {M L : ℕ} (p : Fin M) (hL : L ≤ p.val) (hR : p.val+L+1 < M) :
    Unit ⊕ SideIndex L → Fin M :=
  Sum.elim (fun _ => p) (Sum.elim (leftPosition p hL)
    (rightPosition (nextBlock p hR) (by dsimp [nextBlock]; omega)))

lemma groupInternalOwnerSource_injective {M L : ℕ} (p : Fin M)
    (hL : L ≤ p.val) (hR : p.val+L+1 < M) :
    Function.Injective (groupInternalOwnerSource p hL hR) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rcases a with a | (a|a) <;> rcases b with b | (b|b)
  all_goals simp only [groupInternalOwnerSource,Sum.elim_inl,Sum.elim_inr,
    leftPosition,rightPosition,nextBlock] at hv
  · congr 1
  all_goals first | omega | (congr 2; apply Fin.ext; omega)

lemma group_internal_owner_mem {M L : ℕ} (p : Fin M) (hL : L ≤ p.val)
    (hR : p.val+L+1 < M) (a : Unit ⊕ SideIndex L) :
    groupInternalOwnerSource p hL hR a ∈ groupWindowBlocks p L := by
  classical
  rcases a with a | (a|a)
  all_goals simp only [groupWindowBlocks,mem_filter,mem_univ,true_and,
    groupInternalOwnerSource,Sum.elim_inl,Sum.elim_inr,leftPosition,rightPosition,nextBlock]
  all_goals omega

lemma group_boundary_owner_mem {M L : ℕ} (p : Fin M) (hL : L ≤ p.val)
    (hR : p.val+L < M) (a : SideIndex L) :
    windowSpokePosition p hL hR a ∈ groupWindowBlocks p L := by
  classical
  rcases a with a|a
  all_goals simp only [groupWindowBlocks,mem_filter,mem_univ,true_and,
    windowSpokePosition,Sum.elim_inl,Sum.elim_inr,leftPosition,rightPosition]
  all_goals omega

def groupInternalBadSource {M L : ℕ} (p : Fin M) (r : Fin 12)
    (hL : L ≤ p.val) (hR : p.val+L+1 < M) :
    BlockBadIndex (Unit ⊕ SideIndex L) → Fin (12*M) :=
  Sum.elim (fun _ => blockEdge p r) (fun (s,b) => s.elim
    (fun _ => if b.val < r.val then ⟨12*p.val+b.val,by omega⟩
      else ⟨12*p.val+b.val+1,by omega⟩)
    (fun s => s.elim (fun k => ⟨12*(p.val-k.val)-1-b.val,by omega⟩)
      (fun k => ⟨12*(p.val+1+k.val)+b.val+1,by omega⟩)))

lemma groupInternalBadSource_injective {M L : ℕ} (p : Fin M) (r : Fin 12)
    (hL : L ≤ p.val) (hR : p.val+L+1 < M) :
    Function.Injective (groupInternalBadSource p r hL hR) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  rcases a with a | ⟨(a|(a|a)),v⟩ <;> rcases b with b | ⟨(b|(b|b)),w⟩
  all_goals simp only [groupInternalBadSource,Sum.elim_inl,Sum.elim_inr,blockEdge] at hv
  all_goals try split_ifs at hv
  all_goals try dsimp only at hv
  all_goals first | omega | skip
  all_goals try simp only [Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq]
  all_goals first | trivial | exact Subsingleton.elim _ _ | (constructor <;> first | trivial | exact Subsingleton.elim _ _ | (apply Fin.ext; omega))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedProbability -/
section
set_option maxHeartbeats 800000

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

lemma groupedOwnedClocks_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) :
    Measurable (fun z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) => groupedOwnedClocks τ z.1 z.2) := by
  apply Measurable.of_eval
  intro e
  rcases e with i|i <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

/-- Exact grouped boundary-window law on any owner-distinct placement. -/
theorem grouped_boundary_window_law {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) (hL : L ≤ p.val) (hR : p.val+L < n*q)
    (hd : Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q)))) :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) =>
        (z.2 (blockBoundary p),(leftBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p hL,
          rightBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p hR)))
      ((uniformClocks n).prod (uniformClocks (12*(n*q))))
      (clockLaw.prod ((blockChainLaw L).prod (blockChainLaw L))) := by
  have ho : Function.Injective (fun a => spokeOwner τ (windowSpokePosition p hL hR a)) := by
    intro a b hab
    apply windowSpokePosition_injective p hL hR
    exact hd (group_boundary_owner_mem p hL hR a) (group_boundary_owner_mem p hL hR b) hab
  exact (block_boundary_decode_law L).comp
    (uniform_owner_bad_selection n (12*(n*q)) _ (groupBoundaryBadSource p hL hR) ho
      (groupBoundaryBadSource_injective p hL hR))

/-- Exact grouped internal-window law, including its central owner's clock
and the twelve other bad edges in that block path. -/
theorem grouped_internal_window_law {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) (r : Fin 12) (hL : L ≤ p.val) (hR : p.val+L+1 < n*q)
    (hd : Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q)))) :
    MeasurePreserving
      (fun z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) =>
        (z.2 (blockEdge p r),((z.1 (spokeOwner τ p),internalOtherBad z.2 p r (by omega)),
          (leftBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p hL,
            rightBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 (nextBlock p hR)
              (by dsimp [nextBlock]; omega)))))
      ((uniformClocks n).prod (uniformClocks (12*(n*q))))
      (clockLaw.prod ((clockLaw.prod (clockCube 12)).prod
        ((blockChainLaw L).prod (blockChainLaw L)))) := by
  have ho : Function.Injective (fun a => spokeOwner τ (groupInternalOwnerSource p hL hR a)) := by
    intro a b hab
    apply groupInternalOwnerSource_injective p hL hR
    exact hd (group_internal_owner_mem p hL hR a) (group_internal_owner_mem p hL hR b) hab
  have h := (block_internal_decode_law L).comp
    (uniform_owner_bad_selection n (12*(n*q)) _ (groupInternalBadSource p r hL hR) ho
      (groupInternalBadSource_injective p r hL hR))
  convert h using 1
  funext z
  simp only [Function.comp_apply,blockInternalDecode,groupInternalOwnerSource,groupInternalBadSource,
    Sum.elim_inl,Sum.elim_inr,leftBlockChain,rightBlockChain,leftPosition,rightPosition,
    nextBlock,internalOtherBad]
  congr 5
  funext j
  simp only [internalOtherBad]
  split_ifs <;> rfl
  rfl

theorem grouped_boundary_excluded_probability {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) (hLp : 1 ≤ L) (hL : L ≤ p.val) (hR : p.val+L < n*q)
    (hd : Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q)))) :
    ((uniformClocks n).prod (uniformClocks (12*(n*q)))).real
      {z | blockBoundary p ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} ≤ blockBoundaryComparison L := by
  have hp := grouped_boundary_window_law τ p hL hR hd
  have he := hp.measure_preimage (blockChainWindow_measurable L).nullMeasurableSet
  have hr := congrArg ENNReal.toReal he
  apply le_trans (measureReal_mono (μ := (uniformClocks n).prod (uniformClocks (12*(n*q))))
    (show {z | blockBoundary p ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} ⊆
      (fun z => (z.2 (blockBoundary p),(leftBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p hL,
        rightBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p hR))) ⁻¹'
        {z | BlockChainWindow L z.2 z.1} from
      fun z hz => excluded_boundary_block_window _ _ p hLp hL hR hz))
  exact le_of_eq hr

theorem grouped_internal_excluded_probability {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) (r : Fin 12) (hr : 0 < r.val) (hLp : 1 ≤ L)
    (hL : L+1 ≤ p.val) (hR : p.val+L+1 < n*q)
    (hd : Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q)))) :
    ((uniformClocks n).prod (uniformClocks (12*(n*q)))).real
      {z | blockEdge p r ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} ≤ blockInternalComparison L := by
  have hp := grouped_internal_window_law τ p r (by omega) hR hd
  have he := hp.measure_preimage (blockInternalWindow_measurable L).nullMeasurableSet
  have he' := congrArg ENNReal.toReal he
  apply le_trans (measureReal_mono (μ := (uniformClocks n).prod (uniformClocks (12*(n*q))))
    (show {z | blockEdge p r ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} ⊆
      (fun z => (z.2 (blockEdge p r),((z.1 (spokeOwner τ p),internalOtherBad z.2 p r (by omega)),
        (leftBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 p (by omega),
          rightBlockChain (fun k => z.1 (spokeOwner τ k)) z.2 (nextBlock p hR)
            (by dsimp [nextBlock]; omega))))) ⁻¹'
        {z | BlockInternalWindow L z.2 z.1} from
      by
        intro z hz
        have hc : groupedOwnedClocks τ z.1 z.2 =
            blockClocks (fun k => z.1 (spokeOwner τ k)) z.2 := rfl
        change blockEdge p r ∉ retainedBad (groupedOwnedClocks τ z.1 z.2) at hz
        rw [hc] at hz
        exact excluded_internal_block_window (fun k => z.1 (spokeOwner τ k)) z.2 p r hr hLp hL hR hz))
  exact le_of_eq he'

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BaselineAverage -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Probability that a specified bad edge is excluded, averaging both clocks
and the uniformly random placement. -/
noncomputable def excludedProbability (n q : ℕ) (i : Fin (n*q)) : ℝ :=
  (∑ τ : Equiv.Perm (Fin (n*q)),
    ((uniformClocks n).prod (uniformClocks (n*q))).real
      {z | i ∉ retainedBad (ownedClocks τ z.1 z.2)}) /
        (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)

lemma excluded_probability_le_one (n q : ℕ) (i : Fin (n*q)) : excludedProbability n q i ≤ 1 := by
  unfold excludedProbability
  have hK : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (n*q))) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ ∑ _τ : Equiv.Perm (Fin (n*q)), (1 : ℝ) := sum_le_sum fun _ _ => measureReal_le_one
    _ = _ := by simp

lemma kappa_nonneg : 0 ≤ kappa :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)

/-- Interior-edge baseline estimate after averaging over placements. The
collision error is uniform in the number q of tokens per owner. -/
theorem excluded_probability_bound {n q L : ℕ} (hn : 0 < n) (i : Fin (n*q))
    (hLp : 1 ≤ L) (hL : L ≤ i.val) (hR : i.val+L < n*q) :
    excludedProbability n q i ≤ kappa+2*(1/4 : ℝ)^L+2*(L : ℝ)^2/n := by
  classical
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (n*q)))
  have hK : 0 < K := by dsimp [K]; exact_mod_cast Fintype.card_pos
  let b : ℝ := kappa+2*(1/4 : ℝ)^L
  have hb : 0 ≤ b := add_nonneg kappa_nonneg (by positivity)
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      ((uniformClocks n).prod (uniformClocks (n*q))).real
        {z | i ∉ retainedBad (ownedClocks τ z.1 z.2)} ≤
      b+(if ¬Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q))) then 1 else 0) := by
    by_cases hd : Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q)))
    · simp only [not_true_eq_false,hd,ite_false,add_zero]
      exact excluded_probability_distinct τ i hLp hL hR hd
    · simp only [hd,not_false_eq_true,ite_true]
      exact (measureReal_le_one (μ := (uniformClocks n).prod (uniformClocks (n*q)))).trans (by linarith)
  have hs := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin (n*q))))) => hτ τ)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have havg : excludedProbability n q i ≤ b+windowCollisionProbability (windowSpokes i hL hR) := by
    unfold excludedProbability windowCollisionProbability
    apply (div_le_iff₀ hK).mpr
    have hid : (b+(∑ τ : Equiv.Perm (Fin (n*q)),
        if ¬Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q))) then (1 : ℝ) else 0)/K)*K =
        K*b+∑ τ : Equiv.Perm (Fin (n*q)),
          if ¬Set.InjOn (spokeOwner τ) (windowSpokes i hL hR : Set (Fin (n*q))) then (1 : ℝ) else 0 := by
      field_simp
    rw [hid]
    exact hs
  have hc := fan_window_collision_bound hn i hL hR
  exact havg.trans (add_le_add_right hc b)

lemma missing_card_sum {R : ℕ} (S : Finset (Fin R)) :
    (R : ℝ)-(S.card : ℝ) = ∑ i : Fin R, if i ∉ S then (1 : ℝ) else 0 := by
  classical
  have he : (∑ i : Fin R, if i ∉ S then (1 : ℝ) else 0) =
      ∑ i : Fin R, (1-(if i ∈ S then (1 : ℝ) else 0)) := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S <;> simp [hi]
  rw [he,sum_sub_distrib]
  simp

/-- Linearity of the finite-fan expectation: missing-edge count equals the
sum of the individual exclusion probabilities. All measurability is proved. -/
theorem fanMean_missing_eq (n q : ℕ) :
    fanMean n q (fun τ t z => (n*q : ℝ)-(retainedBad (ownedClocks τ t z)).card) =
      ∑ i : Fin (n*q), excludedProbability n q i := by
  classical
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, ((n*q : ℕ) : ℝ)-(retainedBad (ownedClocks τ z.1 z.2)).card
        ∂((uniformClocks n).prod (uniformClocks (n*q)))) =
      ∑ i : Fin (n*q), ((uniformClocks n).prod (uniformClocks (n*q))).real
        {z | i ∉ retainedBad (ownedClocks τ z.1 z.2)} := by
    have hm (i : Fin (n*q)) : MeasurableSet
        {z : (Fin n → ℝ) × (Fin (n*q) → ℝ) | i ∉ retainedBad (ownedClocks τ z.1 z.2)} :=
      (excluded_measurable (n*q) i).preimage (ownedClocks_measurable τ)
    have hint (i : Fin (n*q)) : Integrable
        (fun z => if i ∉ retainedBad (ownedClocks τ z.1 z.2) then (1 : ℝ) else 0)
        ((uniformClocks n).prod (uniformClocks (n*q))) := by
      apply Integrable.of_mem_Icc 0 1
        ((Measurable.ite (hm i) measurable_const measurable_const).aemeasurable)
      exact Filter.Eventually.of_forall fun z => by split_ifs <;> norm_num
    simp_rw [missing_card_sum]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    apply sum_congr rfl
    intro i _
    simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
      integral_indicator_one (μ := (uniformClocks n).prod (uniformClocks (n*q))) (hm i)
  unfold fanMean
  simp only [Nat.cast_mul] at hτ
  simp_rw [hτ]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold excludedProbability
  rw [div_eq_mul_inv,mul_comm]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedAverage -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Probability that a specified bad edge is excluded, averaging both clocks
and the uniformly random placement. -/
noncomputable def groupedExcludedProbability (n q : ℕ) (i : Fin (12*(n*q))) : ℝ :=
  (∑ τ : Equiv.Perm (Fin (n*q)),
    ((uniformClocks n).prod (uniformClocks (12*(n*q)))).real
      {z | i ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)}) /
        (Fintype.card (Equiv.Perm (Fin (n*q))) : ℝ)

lemma grouped_excluded_probability_le_one (n q : ℕ) (i : Fin (12*(n*q))) : groupedExcludedProbability n q i ≤ 1 := by
  unfold groupedExcludedProbability
  have hK : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (n*q))) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hK).mpr
  calc
    _ ≤ ∑ _τ : Equiv.Perm (Fin (n*q)), (1 : ℝ) := sum_le_sum fun _ _ => measureReal_le_one
    _ = _ := by simp

/-- Linearity of the finite-fan expectation: missing-edge count equals the
sum of the individual exclusion probabilities. All measurability is proved. -/
theorem groupedFanMean_missing_eq (n q : ℕ) :
    groupedFanMean n q (fun τ t z => (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ t z)).card) =
      ∑ i : Fin (12*(n*q)), groupedExcludedProbability n q i := by
  classical
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, ((12*(n*q) : ℕ) : ℝ)-(retainedBad (groupedOwnedClocks τ z.1 z.2)).card
        ∂((uniformClocks n).prod (uniformClocks (12*(n*q))))) =
      ∑ i : Fin (12*(n*q)), ((uniformClocks n).prod (uniformClocks (12*(n*q)))).real
        {z | i ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} := by
    have hm (i : Fin (12*(n*q))) : MeasurableSet
        {z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) | i ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} :=
      (excluded_measurable (12*(n*q)) i).preimage (groupedOwnedClocks_measurable τ)
    have hint (i : Fin (12*(n*q))) : Integrable
        (fun z => if i ∉ retainedBad (groupedOwnedClocks τ z.1 z.2) then (1 : ℝ) else 0)
        ((uniformClocks n).prod (uniformClocks (12*(n*q)))) := by
      apply Integrable.of_mem_Icc 0 1
        ((Measurable.ite (hm i) measurable_const measurable_const).aemeasurable)
      exact Filter.Eventually.of_forall fun z => by split_ifs <;> norm_num
    simp_rw [missing_card_sum]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    apply sum_congr rfl
    intro i _
    simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using
      integral_indicator_one (μ := (uniformClocks n).prod (uniformClocks (12*(n*q)))) (hm i)
  unfold groupedFanMean
  norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hτ
  simp_rw [hτ]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold groupedExcludedProbability
  rw [div_eq_mul_inv,mul_comm]


noncomputable def blockPositionComparison (L : ℕ) (r : Fin 12) : ℝ :=
  if r.val=0 then blockBoundaryComparison L else blockInternalComparison L

lemma blockPositionComparison_nonneg (L : ℕ) (r : Fin 12) : 0 ≤ blockPositionComparison L r := by
  unfold blockPositionComparison blockBoundaryComparison blockInternalComparison
  split_ifs <;> exact measureReal_nonneg

lemma group_window_collision_bound {n q : ℕ} (hn : 0 < n) (p : Fin (n*q)) (L : ℕ) :
    windowCollisionProbability (groupWindowBlocks p L) ≤ (2*L+1 : ℝ)^2/n := by
  have h := window_collision_probability_le_square hn (groupWindowBlocks p L)
  have hc : ((groupWindowBlocks p L).card : ℝ) ≤ 2*L+1 := by
    exact_mod_cast groupWindowBlocks_card p L
  have hsq : ((groupWindowBlocks p L).card : ℝ)^2 ≤ (2*L+1 : ℝ)^2 := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ ((groupWindowBlocks p L).card : ℝ)^2/(2*n) := h
    _ ≤ (2*L+1 : ℝ)^2/(2*n) := div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ (2*L+1 : ℝ)^2/n := div_le_div_of_nonneg_left (sq_nonneg _) hn0 (by linarith)

/-- Averaging over placements costs at most the common local owner-collision
probability, uniformly for all twelve edge positions. -/
theorem grouped_excluded_probability_bound {n q L : ℕ} (hn : 0 < n)
    (p : Fin (n*q)) (r : Fin 12) (hLp : 1 ≤ L)
    (hL : L+1 ≤ p.val) (hR : p.val+L+1 < n*q) :
    groupedExcludedProbability n q (blockEdge p r) ≤
      blockPositionComparison L r+(2*L+1 : ℝ)^2/n := by
  classical
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (n*q)))
  have hK : 0 < K := by dsimp [K]; exact_mod_cast Fintype.card_pos
  let b := blockPositionComparison L r
  have hb : 0 ≤ b := blockPositionComparison_nonneg L r
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      ((uniformClocks n).prod (uniformClocks (12*(n*q)))).real
        {z | blockEdge p r ∉ retainedBad (groupedOwnedClocks τ z.1 z.2)} ≤
      b+(if ¬Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q))) then 1 else 0) := by
    by_cases hd : Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q)))
    · simp only [hd,not_true_eq_false,ite_false,add_zero]
      by_cases hr : r.val=0
      · have he : blockEdge p r = blockBoundary p := by apply Fin.ext; dsimp [blockEdge,blockBoundary]; omega
        rw [he]
        simpa only [b,blockPositionComparison,hr,ite_true] using
          grouped_boundary_excluded_probability τ p hLp (by omega) (by omega) hd
      · simpa only [b,blockPositionComparison,hr,ite_false] using
          grouped_internal_excluded_probability τ p r (by omega) hLp hL hR hd
    · simp only [hd,not_false_eq_true,ite_true]
      exact (measureReal_le_one (μ := (uniformClocks n).prod (uniformClocks (12*(n*q))))).trans (by linarith)
  have hs := sum_le_sum (fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin (n*q))))) => hτ τ)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have havg : groupedExcludedProbability n q (blockEdge p r) ≤ b+windowCollisionProbability (groupWindowBlocks p L) := by
    unfold groupedExcludedProbability windowCollisionProbability
    apply (div_le_iff₀ hK).mpr
    have hid : (b+(∑ τ : Equiv.Perm (Fin (n*q)),
        if ¬Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q))) then (1 : ℝ) else 0)/K)*K =
        K*b+∑ τ : Equiv.Perm (Fin (n*q)),
          if ¬Set.InjOn (spokeOwner τ) (groupWindowBlocks p L : Set (Fin (n*q))) then (1 : ℝ) else 0 := by
      field_simp
    rw [hid]
    exact hs
  exact havg.trans (add_le_add_right (group_window_collision_bound hn p L) b)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BoundaryCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- At most 2L carrier indices fail the two-sided depth-L margin. -/
theorem boundary_count_le (R L : ℕ) :
    (univ.filter (fun i : Fin R => ¬(L ≤ i.val ∧ i.val+L < R))).card ≤ 2*L := by
  classical
  let B := univ.filter (fun i : Fin R => ¬(L ≤ i.val ∧ i.val+L < R))
  let f : B → Fin L ⊕ Fin L := fun i =>
    if h : i.val.val < L then .inl ⟨i.val.val,h⟩ else .inr ⟨R-1-i.val.val,by
      have hi := (mem_filter.mp i.property).2
      have hir := i.val.isLt
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha := a.val.isLt
    have hb := b.val.isLt
    dsimp [f] at hab
    split_ifs at hab
    all_goals simp only [Sum.inl.injEq,Sum.inr.injEq] at hab
    all_goals
      have he := congrArg (Fin.val (n := L)) hab
      apply Subtype.ext
      apply Fin.ext
      dsimp at he
      omega
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin,← two_mul] using hc

/-- Sum a uniform interior estimate with the trivial probability bound on
boundary indices, without requiring the two boundary windows to be disjoint. -/
theorem sum_with_boundary_bound (R L : ℕ) (p : Fin R → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hp : ∀ i, p i ≤ 1) (hi : ∀ i, L ≤ i.val → i.val+L < R → p i ≤ b) :
    ∑ i, p i ≤ (R : ℝ)*b+2*L := by
  classical
  have hs : (∑ i, p i) ≤ ∑ i : Fin R,
      (b+(if ¬(L ≤ i.val ∧ i.val+L < R) then (1 : ℝ) else 0)) := by
    apply sum_le_sum
    intro i _
    by_cases h : L ≤ i.val ∧ i.val+L < R
    · simpa [h] using hi i h.1 h.2
    · simp only [h,not_false_eq_true,ite_true]
      exact (hp i).trans (by linarith)
  rw [sum_add_distrib] at hs
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole] at hs
  have hc : ((univ.filter (fun i : Fin R => ¬(L ≤ i.val ∧ i.val+L < R))).card : ℝ) ≤ 2*L := by
    exact_mod_cast boundary_count_le R L
  exact hs.trans (add_le_add_right hc _)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedBaseline -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Enumerate every bad edge by its block and its position within that block. -/
def blockEdgeEquiv (M : ℕ) : (Fin M × Fin 12) ≃ Fin (12*M) where
  toFun := fun a => blockEdge a.1 a.2
  invFun := fun i => (groupOf i,⟨i.val%12,by omega⟩)
  left_inv := by
    intro a
    apply Prod.ext
    · apply Fin.ext
      dsimp [groupOf,blockEdge]
      omega
    · apply Fin.ext
      dsimp [blockEdge]
      omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp [blockEdge,groupOf]
    omega

noncomputable def groupedBlockProbability (n q : ℕ) (p : Fin (n*q)) : ℝ :=
  (∑ r : Fin 12, groupedExcludedProbability n q (blockEdge p r))/12

lemma grouped_block_probability_le_one (n q : ℕ) (p : Fin (n*q)) :
    groupedBlockProbability n q p ≤ 1 := by
  have h := sum_le_sum (fun r (_ : r ∈ (univ : Finset (Fin 12))) =>
    grouped_excluded_probability_le_one n q (blockEdge p r))
  norm_num at h
  unfold groupedBlockProbability
  linarith

lemma block_position_comparison_sum (L : ℕ) :
    (∑ r : Fin 12, blockPositionComparison L r) = 12*blockBaselineComparison L := by
  have h := block_comparison_average L
  have hs : (∑ r : Fin 12, blockPositionComparison L r) =
      blockBoundaryComparison L+11*blockInternalComparison L := by
    norm_num [Fin.sum_univ_succ,blockPositionComparison]
  rw [hs]
  linarith

lemma grouped_block_probability_bound {n q L : ℕ} (hn : 0 < n) (p : Fin (n*q))
    (hLp : 1 ≤ L) (hL : L+1 ≤ p.val) (hR : p.val+(L+1) < n*q) :
    groupedBlockProbability n q p ≤ beta+2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n := by
  have h := sum_le_sum (fun r (_ : r ∈ (univ : Finset (Fin 12))) =>
    grouped_excluded_probability_bound hn p r hLp hL (by omega))
  rw [sum_add_distrib,block_position_comparison_sum] at h
  norm_num only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hb := block_baseline_comparison_bound L
  unfold groupedBlockProbability
  linarith

lemma groupedFanMean_blocks (n q : ℕ) :
    groupedFanMean n q (fun τ t z => (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ t z)).card) =
      12*∑ p : Fin (n*q), groupedBlockProbability n q p := by
  rw [groupedFanMean_missing_eq]
  have hs := Equiv.sum_comp (blockEdgeEquiv (n*q)) (groupedExcludedProbability n q)
  rw [← hs,Fintype.sum_prod_type]
  simp only [blockEdgeEquiv,Equiv.coe_fn_mk]
  unfold groupedBlockProbability
  rw [← sum_div]
  ring

lemma beta_nonneg : 0 ≤ beta := by
  have hi : 0 ≤ ∫ s in (0 : ℝ)..1, (1+11*(1-s)*s^12)*blockV s^2 :=
    intervalIntegral.integral_nonneg (by norm_num) (fun s hs =>
      mul_nonneg (by have hz := (z_bounds hs).1; nlinarith) (sq_nonneg _))
  unfold beta
  positivity

/-- `bu3:baseline` with explicit finite exploration, owner-collision, and
boundary-block errors. It uses the actual finite grouped fan. -/
theorem grouped_baseline_finite : GroupedBaselineFinite := by
  intro n q L hn hq hL
  rw [groupedFanMean_blocks]
  have hb : 0 ≤ beta+2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n := by
    have hβ := beta_nonneg
    positivity
  have h := sum_with_boundary_bound (n*q) (L+1) (groupedBlockProbability n q) _ hb
    (grouped_block_probability_le_one n q)
    (fun p hp hp' => grouped_block_probability_bound (by omega) p hL hp hp')
  push_cast at h
  push_cast
  nlinarith

/-- `bu3:baseline`: the grouped missing-edge fraction is at most β12+ε for
all sufficiently large n, uniformly over every positive token multiplicity q. -/
theorem grouped_baseline : GroupedBaseline := by
  intro ε hε
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε/4 by positivity)
    (show (1/13 : ℝ) < 1 by norm_num)
  let L := l+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hpow : 2*(1/13 : ℝ)^L < ε/2 := by
    have hp : (1/13 : ℝ)^L ≤ (1/13 : ℝ)^l := by
      dsimp [L]
      rw [pow_succ]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/13) l]
    linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (((2*L+1 : ℝ)^2+2*(L+1))/(ε/2))
  refine ⟨M+1,by omega,?_⟩
  intro n q hn hq
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnn : n ≤ n*q := by nlinarith
  have hnnr : (n : ℝ) ≤ n*q := by exact_mod_cast hnn
  have hR : (0 : ℝ) < n*q := hn0.trans_le hnnr
  have hMn : (M : ℝ) < n := by exact_mod_cast (show M < n by omega)
  have hratio : ((2*L+1 : ℝ)^2+2*(L+1))/n ≤ ε/2 := by
    apply (div_le_iff₀ hn0).mpr
    have h := (div_lt_iff₀ (show (0 : ℝ) < ε/2 by positivity)).mp (hM.trans hMn)
    linarith
  have hboundary : 2*(L+1 : ℝ)/(n*q) ≤ 2*(L+1)/n :=
    div_le_div_of_nonneg_left (by positivity) hn0 hnnr
  have herr : 2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n+2*(L+1)/(n*q) ≤ ε := by
    rw [add_div] at hratio
    linarith
  calc
    _ ≤ (12*(n*q) : ℝ)*(beta+2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n)+24*(L+1) :=
      grouped_baseline_finite n q L (by omega) hq hL
    _ = (12*(n*q) : ℝ)*(beta+(2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n+2*(L+1)/(n*q))) := by
      field_simp
      <;> ring
    _ ≤ (12*(n*q) : ℝ)*(beta+ε) :=
      mul_le_mul_of_nonneg_left (add_le_add_right herr beta) (by positivity)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierVectors -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Package the twelve independent bad clocks of each block as one coordinate. -/
def flattenBlockCarriers {M : ℕ} (z : Fin M → Fin 12 → ℝ) : Fin (12*M) → ℝ :=
  fun i => z (groupOf i) ⟨i.val%12,by omega⟩

theorem flatten_block_carriers_law (M : ℕ) :
    MeasurePreserving (flattenBlockCarriers (M := M))
      (Measure.pi (fun _ : Fin M => clockCube 12)) (uniformClocks (12*M)) := by
  have hcurry := Measure.infinitePi_map_curry (fun (_ : Fin M) (_ : Fin 12) => clockLaw)
  simp only [Measure.infinitePi_eq_pi] at hcurry
  have hc : MeasurePreserving (MeasurableEquiv.curry (Fin M) (Fin 12) ℝ)
      (uniformLaw (Fin M × Fin 12)) (Measure.pi (fun _ : Fin M => clockCube 12)) :=
    ⟨by fun_prop,hcurry⟩
  have hs : MeasurePreserving
      (fun z : Fin M × Fin 12 → ℝ => fun i : Fin (12*M) => z ((blockEdgeEquiv M).symm i))
      (uniformLaw (Fin M × Fin 12)) (uniformLaw (Fin (12*M))) :=
    ⟨by fun_prop,uniform_selection_law _ (blockEdgeEquiv M).symm.injective⟩
  exact hs.comp hc.symm

lemma flattenBlockCarriers_measurable (M : ℕ) :
    Measurable (flattenBlockCarriers (M := M)) := by
  unfold flattenBlockCarriers
  fun_prop

lemma right_internal_vertex_group {M : ℕ} (p : Fin M) :
    groupOf (boundaryRightInternal p) = p := by
  apply Fin.ext
  dsimp [groupOf,boundaryRightInternal]
  omega

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditLocal -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set
attribute [local instance] Classical.propDecidable

/-- Early internal-edge cost of a selected block, before using retention. -/
noncomputable def blockEarlyCost {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) : ℝ :=
  if o p ∈ Z then ∑ r : Fin 11, if z ⟨12*p.val+r.val+1,by omega⟩ < (t (o p) : ℝ) then 1 else 0
  else 0

/-- Boundary cost for the right owner. The three possible end positions
are conservatively charged one, irrespective of rejection. -/
noncomputable def boundaryRightCost {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) : ℝ :=
  if h : 2 ≤ p.val ∧ p.val+1 < M then
    if o p ∈ Z ∧ conditionalSwitch (Iio (t (o p) : ℝ)) (boundaryOwnerWindow o z p h.1 h.2) ∈
      boundaryAllowance t (t (o p)) then 1 else 0
  else 1

/-- Boundary cost for the left owner, with the same end correction. -/
noncomputable def boundaryLeftCost {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) : ℝ :=
  if h : 2 ≤ p.val ∧ p.val+1 < M then
    if o (previousBlock p) ∈ Z ∧ conditionalSwitch (Iio (t (o (previousBlock p)) : ℝ))
      (boundaryLeftOwnerWindow o z p h.1 h.2) ∈ boundaryAllowance t (t (o (previousBlock p))) then 1 else 0
  else 1

noncomputable def groupedCreditCostAt {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) : ℝ :=
  blockEarlyCost t Z o z p + boundaryRightCost t Z o z p + boundaryLeftCost t Z o z p

noncomputable def groupedCreditCost {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) : ℝ := ∑ p, groupedCreditCostAt t Z o z p

lemma blockEarlyCost_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) :
    0 ≤ blockEarlyCost t Z o z p ∧ blockEarlyCost t Z o z p ≤ 11 := by
  unfold blockEarlyCost
  split_ifs
  · constructor
    · exact sum_nonneg (fun r _ => by split_ifs <;> norm_num)
    · calc
        _ ≤ ∑ r : Fin 11, (1 : ℝ) := sum_le_sum (fun r _ => by split_ifs <;> norm_num)
        _ = 11 := by simp
  · norm_num

lemma boundaryRightCost_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) :
    0 ≤ boundaryRightCost t Z o z p ∧ boundaryRightCost t Z o z p ≤ 1 := by
  unfold boundaryRightCost
  split_ifs <;> norm_num

lemma boundaryLeftCost_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) :
    0 ≤ boundaryLeftCost t Z o z p ∧ boundaryLeftCost t Z o z p ≤ 1 := by
  unfold boundaryLeftCost
  split_ifs <;> norm_num

lemma groupedCreditCostAt_bounds {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (z : Fin (12*M) → ℝ) (p : Fin M) :
    0 ≤ groupedCreditCostAt t Z o z p ∧ groupedCreditCostAt t Z o z p ≤ 13 := by
  have h1 := blockEarlyCost_bounds t Z o z p
  have h2 := boundaryRightCost_bounds t Z o z p
  have h3 := boundaryLeftCost_bounds t Z o z p
  unfold groupedCreditCostAt
  constructor <;> linarith

lemma blockEarlyCost_measurable {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (p : Fin M) : Measurable (fun z => blockEarlyCost t Z o z p) := by
  unfold blockEarlyCost
  split_ifs
  · apply Finset.measurable_sum
    intro r _
    exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
      measurable_const measurable_const
  · exact measurable_const

lemma boundaryRightCost_measurable {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (p : Fin M) : Measurable (fun z => boundaryRightCost t Z o z p) := by
  unfold boundaryRightCost
  split_ifs with h
  · apply Measurable.ite _ measurable_const measurable_const
    apply (MeasurableSet.const (o p ∈ Z)).inter
    exact (boundaryAllowance_measurable t (t (o p))).preimage
      ((conditionalSwitch_measurable _ measurableSet_Iio).comp
        (by unfold boundaryOwnerWindow boundaryRightPath boundaryLeftPath; fun_prop))
  · exact measurable_const

lemma boundaryLeftCost_measurable {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (p : Fin M) : Measurable (fun z => boundaryLeftCost t Z o z p) := by
  unfold boundaryLeftCost
  split_ifs with h
  · apply Measurable.ite _ measurable_const measurable_const
    apply (MeasurableSet.const (o (previousBlock p) ∈ Z)).inter
    exact (boundaryAllowance_measurable t (t (o (previousBlock p)))).preimage
      ((conditionalSwitch_measurable _ measurableSet_Iio).comp
        (by unfold boundaryLeftOwnerWindow boundaryRightPath boundaryLeftPath; fun_prop))
  · exact measurable_const

lemma groupedCreditCost_measurable {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) : Measurable (groupedCreditCost t Z o) := by
  apply Finset.measurable_sum
  intro p _
  exact ((blockEarlyCost_measurable t Z o p).add (boundaryRightCost_measurable t Z o p)).add
    (boundaryLeftCost_measurable t Z o p)

/-- Each cost summand uses only owners and bad-clock blocks in a window
from p-2 to p+1. This fixed window is independent of the fan size. -/
lemma groupedCreditCostAt_congr {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o o' : Fin M → Fin n) (z z' : Fin (12*M) → ℝ) (p : Fin M)
    (ho : ∀ k : Fin M, p.val ≤ k.val+2 → k.val ≤ p.val+1 → o k = o' k)
    (hz : ∀ i : Fin (12*M), p.val ≤ (groupOf i).val+2 → (groupOf i).val ≤ p.val+1 → z i = z' i) :
    groupedCreditCostAt t Z o z p = groupedCreditCostAt t Z o' z' p := by
  have h0 := ho p (by omega) (by omega)
  have hi : blockEarlyCost t Z o z p = blockEarlyCost t Z o' z' p := by
    unfold blockEarlyCost
    rw [h0]
    congr 1
    apply sum_congr rfl
    intro r _
    rw [hz ⟨12*p.val+r.val+1,by omega⟩ (by dsimp [groupOf]; omega) (by dsimp [groupOf]; omega)]
  unfold groupedCreditCostAt
  rw [hi]
  by_cases h : 2 ≤ p.val ∧ p.val+1 < M
  · have h1 := ho (previousBlock p) (by dsimp [previousBlock]; omega) (by dsimp [previousBlock]; omega)
    have h2 := ho ⟨p.val+1,h.2⟩ (by dsimp; omega) (by dsimp; omega)
    have h3 := ho ⟨p.val-2,by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hc := hz (blockBoundary p) (by rw [boundary_vertex_group]; omega)
      (by rw [boundary_vertex_group]; omega)
    have hr : boundaryRightPath z p h.2 = boundaryRightPath z' p h.2 := by
      funext r
      exact hz _ (by dsimp [groupOf]; omega) (by dsimp [groupOf]; omega)
    have hl : boundaryLeftPath z p h.1 = boundaryLeftPath z' p h.1 := by
      funext r
      exact hz _ (by dsimp [groupOf]; omega) (by dsimp [groupOf]; omega)
    simp only [boundaryRightCost,boundaryLeftCost,dif_pos h,boundaryOwnerWindow,
      boundaryLeftOwnerWindow,h0,h1,h2,h3,hc,hr,hl]
    rfl
  · simp only [boundaryRightCost,boundaryLeftCost,dif_neg h]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.LocalOwnerSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Extend labels on an injectively selected window to all spoke positions.
The value outside the window is immaterial for a local test. -/
noncomputable def extendOwnerLabels {ι : Type*} {n R : ℕ} [NeZero n]
    (a : ι → Fin R) (x : ι → Fin n) (i : Fin R) : Fin n := by
  classical
  exact if h : ∃ j, a j=i then x h.choose else 0

lemma extendOwnerLabels_apply {ι : Type*} {n R : ℕ} [NeZero n]
    (a : ι → Fin R) (ha : Function.Injective a) (x : ι → Fin n) (j : ι) :
    extendOwnerLabels a x (a j) = x j := by
  classical
  unfold extendOwnerLabels
  split_ifs with h
  · rw [ha h.choose_spec]
  · exact False.elim (h ⟨j,rfl⟩)

/-- Sampling comparison for any bounded test depending only on K selected
spoke positions, expressed directly on full owner vectors. This avoids
imposing artificial independence on repeated owners in the actual fan. -/
theorem local_owner_sampling_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n q : ℕ) [NeZero n] [NeZero q] (a : ι → Fin (n*q)) (ha : Function.Injective a)
    (H : (Fin (n*q) → Fin n) → ℝ) (hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1)
    (hlocal : ∀ x y, (∀ j, x (a j)=y (a j)) → H x=H y) :
    |(∫ τ : Equiv.Perm (Fin (n*q)), H (spokeOwner τ) ∂finiteUniform (Equiv.Perm (Fin (n*q))))-
      (∫ x, H x ∂finiteUniform (Fin (n*q) → Fin n))| ≤
      (Fintype.card ι : ℝ)^2/(2*(n*q : ℕ)) := by
  let F (x : ι → Fin n) := H (extendOwnerLabels a x)
  have hF (x : Fin (n*q) → Fin n) : F (fun j => x (a j)) = H x := by
    apply hlocal
    intro j
    exact extendOwnerLabels_apply a ha _ j
  have hh := owner_sampling_index_bound n q a ha F (fun x => hH _)
  have he : (∫ x, F x ∂finiteUniform (ι → Fin n)) =
      ∫ x, H x ∂finiteUniform (Fin (n*q) → Fin n) := by
    rw [← finiteUniform_selection (α := Fin n) a ha]
    rw [integral_map (measurable_of_finite _).aemeasurable (measurable_of_finite F).aestronglyMeasurable]
    simp only [hF]
  simp_rw [hF,he] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditIsolation -/
section
namespace SubmodularSecretary.FanBound
open Finset SimpleGraph

/-- Removing the spoke and the incident path edges isolates a fan vertex.
The rightmost vertex needs no nonexistent outgoing path edge. -/
lemma isolated_vertex_cut {R : ℕ} (S : Finset (FanEdge R)) (p : Fin R)
    (hs : Sum.inl p ∉ S) (hl : Sum.inr p ∉ S)
    (hr : ∀ k : Fin R, p.succ = k.castSucc → Sum.inr k ∉ S) :
    ∀ e ∈ S, (edgeLeft e = p.succ ↔ edgeRight e = p.succ) := by
  intro e he
  rcases e with k|k
  · have hkp : k ≠ p := fun h => hs (h ▸ he)
    simp only [edgeLeft,edgeRight]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp at hv
    · intro h
      exact False.elim (hkp (Fin.succ_inj.mp h))
  · have hleft : k.castSucc ≠ p.succ := fun h => hr k h.symm he
    have hright : k.succ ≠ p.succ := fun h => hl (Fin.succ_inj.mp h ▸ he)
    simp only [edgeLeft,edgeRight,hleft,hright]

lemma isolated_vertex_not_reachable {R : ℕ} (S : Finset (FanEdge R)) (p : Fin R)
    (hs : Sum.inl p ∉ S) (hl : Sum.inr p ∉ S)
    (hr : ∀ k : Fin R, p.succ = k.castSucc → Sum.inr k ∉ S)
    (v : FanVertex R) (hv : v ≠ p.succ) : ¬(fanGraph S).Reachable p.succ v := by
  intro h
  have hc := reachable_preserves_cut (fun w => w=p.succ)
    (fan_cut_closed S (fun w => w=p.succ) (isolated_vertex_cut S p hs hl hr)) h
  exact hv (hc.mp rfl)

/-- An as-yet isolated endpoint forces a bad edge to be retained. -/
lemma late_vertex_disconnects {R : ℕ} (times : FanEdge R → ℝ) (p r : Fin R)
    (hpr : p.succ = r.castSucc) (s : ℝ)
    (hu : s ≤ times (.inl p)) (hl : s ≤ times (.inr p)) (hr : s ≤ times (.inr r))
    (v : FanVertex R) (hv : v ≠ p.succ) :
    ¬(graphBefore times s).Reachable p.succ v := by
  apply isolated_vertex_not_reachable (arrivedEdges times s) p
  · simpa only [arrivedEdges,mem_filter,mem_univ,true_and,not_lt] using hu
  · simpa only [arrivedEdges,mem_filter,mem_univ,true_and,not_lt] using hl
  · intro k hk
    have he : k=r := Fin.castSucc_inj.mp (hk.symm.trans hpr)
    subst k
    simpa only [arrivedEdges,mem_filter,mem_univ,true_and,not_lt] using hr
  · exact hv

/-- Singleton component event E¹ in `bh:credit`, with adjacent indices
supplied explicitly so all finite endpoint conditions remain visible. -/
def SingletonCreditEvent {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (a b c : Fin R) : Prop :=
  times (.inl b) < min (times (.inr b)) (times (.inr c)) ∧
  LeftWitness times L a (times (.inr b)) ∧ RightWitness times L c (times (.inr c))

/-- Two-vertex component event E² in `bh:credit`. -/
def PairCreditEvent {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (a b c d : Fin R) : Prop :=
  times (.inr c) < max (times (.inl b)) (times (.inl c)) ∧
  max (times (.inl b)) (times (.inl c)) < min (times (.inr b)) (times (.inr d)) ∧
  LeftWitness times L a (times (.inr b)) ∧ RightWitness times L d (times (.inr d))

/-- E¹ excludes both incident bad edges, as asserted in the rank-credit proof. -/
theorem singleton_credit_excludes {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (a b c : Fin R)
    (hab : a.succ=b.castSucc) (hbc : b.succ=c.castSucc)
    (h : SingletonCreditEvent times L a b c) : b ∉ retainedBad times ∧ c ∉ retainedBad times := by
  obtain ⟨hu,hl,hr⟩ := h
  have hub := lt_min_iff.mp hu
  constructor
  · apply two_hub_paths_exclude times b
    · rw [← hab]
      exact witness_connectivity R times L a _ (Or.inl hl)
    · exact spoke_reachable times b _ hub.1
  · apply two_hub_paths_exclude times c
    · rw [← hbc]
      exact spoke_reachable times b _ hub.2
    · exact witness_connectivity R times L c _ (Or.inr hr)

/-- E² excludes its two boundary edges and retains its middle edge. Thus it
identifies an actual two-vertex component of the retained bad path. -/
theorem pair_credit_retention {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (a b c d : Fin R)
    (hab : a.succ=b.castSucc) (hbc : b.succ=c.castSucc) (hcd : c.succ=d.castSucc)
    (h : PairCreditEvent times L a b c d) :
    b ∉ retainedBad times ∧ c ∈ retainedBad times ∧ d ∉ retainedBad times := by
  obtain ⟨hmid,houter,hl,hr⟩ := h
  have ho := lt_min_iff.mp houter
  have hb0 := lt_of_le_of_lt (le_max_left _ _) ho.1
  have hc0 := lt_of_le_of_lt (le_max_right _ _) ho.2
  refine ⟨?_,?_,?_⟩
  · apply two_hub_paths_exclude times b
    · rw [← hab]
      exact witness_connectivity R times L a _ (Or.inl hl)
    · exact spoke_reachable times b _ hb0
  · simp only [retainedBad,mem_filter,mem_univ,true_and]
    by_cases hub : times (.inr c) ≤ times (.inl b)
    · rw [← hbc]
      apply late_vertex_disconnects times b c hbc _ hub (hmid.trans ho.1).le le_rfl
      intro he
      have hv := congrArg Fin.val (he.trans hbc)
      simp at hv
    · have huc : times (.inr c) ≤ times (.inl c) := by
        rcases lt_max_iff.mp hmid with hh|hh
        · exact False.elim (hub hh.le)
        · exact hh.le
      intro hconn
      apply late_vertex_disconnects times c d hcd _ huc le_rfl (hmid.trans ho.2).le c.castSucc
        (by intro he; have hv := congrArg Fin.val he; simp at hv)
      exact hconn.symm
  · apply two_hub_paths_exclude times d
    · rw [← hcd]
      exact spoke_reachable times c _ hc0
    · exact witness_connectivity R times L d _ (Or.inr hr)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ComponentCredit -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

/-- Distinct non-hub components each contribute one unit of fan rank loss. -/
theorem component_credit_bound {R : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (FanEdge R)) (p : ι → FanVertex R)
    (hroot : ∀ i, ¬(fanGraph S).Reachable 0 (p i))
    (hsep : ∀ i j, i ≠ j → ¬(fanGraph S).Reachable (p i) (p j)) :
    Fintype.card ι ≤ R-fanRank S := by
  let f : Option ι → (fanGraph S).ConnectedComponent := fun x =>
    (fanGraph S).connectedComponentMk (x.elim 0 p)
  have hf : Function.Injective f := by
    intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact False.elim (hroot j (ConnectedComponent.exact he))
    | some i =>
      cases b with
      | none => exact False.elim (hroot i (ConnectedComponent.exact he).symm)
      | some j =>
        by_cases hij : i=j
        · exact congrArg some hij
        · exact False.elim (hsep i j hij (ConnectedComponent.exact he))
  have hc := Nat.card_le_card_of_injective f hf
  have hu : Nat.card (fanGraph S).ConnectedComponent ≤ R+1 := by
    have h := Nat.card_le_card_of_surjective (fanGraph S).connectedComponentMk Quot.mk_surjective
    simpa only [Nat.card_fin] using h
  simp only [Nat.card_eq_fintype_card,Fintype.card_option] at hc
  unfold fanRank
  have hnat : Nat.card (fanGraph S).ConnectedComponent = Fintype.card (fanGraph S).ConnectedComponent :=
    Nat.card_eq_fintype_card
  omega

/-- Closed cuts certify the non-hub components needed for rank credit. The
sets need not be internally connected: the estimate counts only the chosen
representative from each set. -/
theorem isolated_sets_credit {R : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (FanEdge R)) (C : ι → Set (FanVertex R)) (p : ι → FanVertex R)
    (hp : ∀ i, p i ∈ C i) (hroot : ∀ i, 0 ∉ C i)
    (hsep : ∀ i j, i ≠ j → p j ∉ C i)
    (hc : ∀ i e, e ∈ S → (edgeLeft e ∈ C i ↔ edgeRight e ∈ C i)) :
    Fintype.card ι ≤ R-fanRank S := by
  apply component_credit_bound S p
  · intro i hi
    have h := reachable_preserves_cut (fun v => v ∈ C i) (fan_cut_closed S _ (hc i)) hi
    exact hroot i (h.mpr (hp i))
  · intro i j hij hr
    have h := reachable_preserves_cut (fun v => v ∈ C i) (fan_cut_closed S _ (hc i)) hr
    exact hsep i j hij (h.mp (hp i))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RankProperties -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

@[simp] theorem fanRank_empty (R : ℕ) : fanRank (∅ : Finset (FanEdge R)) = 0 := by
  have hg : fanGraph (∅ : Finset (FanEdge R)) = ⊥ := by ext u v; simp [fanGraph]
  have hi : Function.Injective (⊥ : SimpleGraph (FanVertex R)).connectedComponentMk := by
    intro u v h
    exact reachable_bot.mp (ConnectedComponent.exact h)
  have hc := Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph (FanVertex R)).connectedComponentMk
    ⟨hi,Quot.mk_surjective⟩)
  simp only [Nat.card_fin] at hc
  unfold fanRank
  rw [hg,← hc]
  omega

lemma fanRank_insert_le {R : ℕ} (S : Finset (FanEdge R)) (e : FanEdge R) :
    fanRank (insert e S) ≤ fanRank S+1 := by
  by_cases h : (fanGraph S).Reachable (edgeLeft e) (edgeRight e)
  · rw [connected_insert_rank_eq S e h]
    omega
  · rw [disconnected_insert_rank_eq S e h]

lemma fanRank_le_card {R : ℕ} (S : Finset (FanEdge R)) : fanRank S ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [card_insert_of_notMem he]
    exact (fanRank_insert_le S e).trans (Nat.add_le_add_right ih 1)

lemma fanRank_diminishing {R : ℕ} {S T : Finset (FanEdge R)} (hST : S ⊆ T)
    (e : FanEdge R) : fanRank (insert e T)+fanRank S ≤ fanRank (insert e S)+fanRank T := by
  by_cases h : (fanGraph S).Reachable (edgeLeft e) (edgeRight e)
  · rw [connected_insert_rank_eq S e h,
      connected_insert_rank_eq T e (h.mono (fanGraph_mono hST))]
    omega
  · rw [disconnected_insert_rank_eq S e h]
    have ht := fanRank_insert_le T e
    omega

lemma fanRank_union_diminishing {R : ℕ} (X A B : Finset (FanEdge R)) (hAB : A ⊆ B) :
    fanRank (X ∪ B)+fanRank A ≤ fanRank (X ∪ A)+fanRank B := by
  classical
  induction X using Finset.induction_on with
  | empty => simp [Nat.add_comm]
  | @insert e X he ih =>
    simp only [insert_union]
    have hd := fanRank_diminishing (union_subset_union_right hAB : X ∪ A ⊆ X ∪ B) e
    omega

/-- The full submodular rank inequality, including the parallel 01 edges. -/
theorem fanRank_submodular {R : ℕ} (S T : Finset (FanEdge R)) :
    fanRank (S ∪ T)+fanRank (S ∩ T) ≤ fanRank S+fanRank T := by
  have h := fanRank_union_diminishing S (S ∩ T) T inter_subset_right
  rwa [union_eq_left.mpr inter_subset_left] at h

lemma bad_missing_disconnected {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allBad R)
    (i : Fin R) (hi : Sum.inr i ∉ S) :
    ¬(fanGraph S).Reachable i.castSucc i.succ := by
  let C : FanVertex R → Prop := fun v => v.val ≤ i.val
  have hc : ∀ e ∈ S, C (edgeLeft e) ↔ C (edgeRight e) := by
    intro e he
    have hb := hS he
    rcases mem_image.mp hb with ⟨p,_,rfl⟩
    have hp : p.val ≠ i.val := by
      intro h
      exact hi (Fin.ext h ▸ he)
    simp only [C,edgeLeft,edgeRight,Fin.val_castSucc,Fin.val_succ]
    omega
  intro h
  have hh := reachable_preserves_cut C (fan_cut_closed S C hc) h
  simp [C] at hh

/-- Every subset of the bad path is independent in the graphic rank. -/
theorem bad_subset_rank {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allBad R) :
    fanRank S = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    have hb := hS (mem_insert_self e S)
    rcases mem_image.mp hb with ⟨i,_,rfl⟩
    have hS' : S ⊆ allBad R := (subset_insert _ _).trans hS
    rw [disconnected_insert_rank_eq S (.inr i) (bad_missing_disconnected S hS' i he),
      ih hS',card_insert_of_notMem he]

/-- The fan component objective is normalized and nonnegative. -/
theorem fanValue_normalized_nonnegative {R : ℕ} :
    fanValue (∅ : Finset (FanEdge R)) = 0 ∧ ∀ S : Finset (FanEdge R), 0 ≤ fanValue S := by
  classical
  refine ⟨by simp [fanValue],?_⟩
  intro S
  have hc := bad_subset_rank (S ∩ allBad R) inter_subset_right
  have hm := fanRank_mono (inter_subset_left : S ∩ allBad R ⊆ S)
  rw [hc] at hm
  exact sub_nonneg.mpr (by exact_mod_cast hm)

/-- The fan objective is submodular; its subtracted bad-edge count is modular. -/
theorem fanValue_submodular {R : ℕ} (S T : Finset (FanEdge R)) :
    fanValue (S ∪ T)+fanValue (S ∩ T) ≤ fanValue S+fanValue T := by
  have hr : (fanRank (S ∪ T) : ℝ)+fanRank (S ∩ T) ≤ fanRank S+fanRank T := by
    exact_mod_cast fanRank_submodular S T
  have hc : (((S ∪ T) ∩ allBad R).card : ℝ)+((S ∩ T) ∩ allBad R).card =
      (S ∩ allBad R).card+(T ∩ allBad R).card := by
    have h := card_union_add_card_inter (S ∩ allBad R) (T ∩ allBad R)
    rw [← union_inter_distrib_right] at h
    have he : (S ∩ allBad R) ∩ (T ∩ allBad R) = (S ∩ T) ∩ allBad R := by
      ext e; simp only [mem_inter]; tauto
    rw [he] at h
    exact_mod_cast h
  unfold fanValue
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanMatroid -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

/-- Independence of a finite edge set in the fan. -/
def FanIndependent {R : ℕ} (S : Finset (FanEdge R)) : Prop := fanRank S = S.card

lemma fan_independent_subset {R : ℕ} {S T : Finset (FanEdge R)}
    (hT : FanIndependent T) (hST : S ⊆ T) : FanIndependent S := by
  have hr := fanRank_submodular S (T \ S)
  rw [union_sdiff_of_subset hST,inter_sdiff_self,fanRank_empty] at hr
  have hc := card_sdiff_add_card_eq_card hST
  have hd := fanRank_le_card (T \ S)
  have hs := fanRank_le_card S
  unfold FanIndependent at *
  omega

lemma fanRank_union_eq_of_connected {R : ℕ} (S T : Finset (FanEdge R))
    (hc : ∀ e ∈ T, (fanGraph S).Reachable (edgeLeft e) (edgeRight e)) :
    fanRank (S ∪ T) = fanRank S := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e T he ih =>
    rw [union_insert,connected_insert_rank_eq (S ∪ T) e
      ((hc e (mem_insert_self _ _)).mono (fanGraph_mono subset_union_left))]
    exact ih (fun d hd => hc d (mem_insert_of_mem hd))

lemma member_endpoints_connected {R : ℕ} {S : Finset (FanEdge R)} {e : FanEdge R}
    (he : e ∈ S) : (fanGraph S).Reachable (edgeLeft e) (edgeRight e) :=
  Adj.reachable ⟨edge_endpoints_ne e,Or.inl ⟨e,he,rfl,rfl⟩⟩

lemma fan_independent_augment {R : ℕ} {I J : Finset (FanEdge R)}
    (hI : FanIndependent I) (hJ : FanIndependent J) (hcard : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ FanIndependent (insert e I) := by
  classical
  by_contra! hn
  have hc : ∀ e ∈ J, (fanGraph I).Reachable (edgeLeft e) (edgeRight e) := by
    intro e he
    by_cases hei : e ∈ I
    · exact member_endpoints_connected hei
    · by_contra hd
      apply hn e he hei
      unfold FanIndependent at *
      rw [disconnected_insert_rank_eq I e hd,card_insert_of_notMem hei,hI]
  have hr := fanRank_union_eq_of_connected I J hc
  have hm := fanRank_mono (subset_union_right : J ⊆ I ∪ J)
  unfold FanIndependent at *
  omega

/-- The fan as an actual mathlib matroid, obtained from the proved finite
independence axioms. Its edge type preserves the two parallel copies of 01. -/
noncomputable def fanMatroid (R : ℕ) : Matroid (FanEdge R) :=
  (IndepMatroid.ofFinset Set.univ FanIndependent
    (by simp [FanIndependent])
    (fun _ _ => fan_independent_subset)
    (fun _ _ => fan_independent_augment)
    (fun _ _ => Set.subset_univ _)).matroid

@[simp] theorem fanMatroid_ground (R : ℕ) : (fanMatroid R).E = Set.univ := rfl

@[simp] theorem fanMatroid_indep_iff {R : ℕ} (S : Finset (FanEdge R)) :
    (fanMatroid R).Indep (S : Set (FanEdge R)) ↔ FanIndependent S := by
  change (∀ T : Finset (FanEdge R), (T : Set (FanEdge R)) ⊆ S → FanIndependent T) ↔ _
  exact ⟨fun h => h S Set.Subset.rfl,
    fun h T hTS => fan_independent_subset h (Finset.coe_subset.mp hTS)⟩

/-- Independence of the whole bad path and of every subset thereof. -/
theorem bad_subset_independent {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allBad R) :
    (fanMatroid R).Indep (S : Set (FanEdge R)) :=
  (fanMatroid_indep_iff S).mpr (bad_subset_rank S hS)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.MatroidRank -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset

/-- The actual matroid rank equals vertices minus connected components. -/
theorem fanMatroid_rank {R : ℕ} (S : Finset (FanEdge R)) :
    (fanMatroid R).eRk (S : Set (FanEdge R)) = (fanRank S : ℕ∞) := by
  classical
  obtain ⟨B,hB⟩ := (fanMatroid R).exists_isBasis (S : Set (FanEdge R)) (by simp)
  let T := B.toFinset
  have hT : (T : Set (FanEdge R)) = B := Set.coe_toFinset B
  have hTS : T ⊆ S := Finset.coe_subset.mp (hT ▸ hB.subset)
  have hTI : FanIndependent T := (fanMatroid_indep_iff T).mp (hT ▸ hB.indep)
  have hc : ∀ e ∈ S, (fanGraph T).Reachable (edgeLeft e) (edgeRight e) := by
    intro e he
    by_contra hd
    have heT : e ∉ T := fun h => hd (member_endpoints_connected h)
    have hi : FanIndependent (insert e T) := by
      unfold FanIndependent at *
      rw [disconnected_insert_rank_eq T e hd,card_insert_of_notMem heT,hTI]
    have him : (fanMatroid R).Indep (insert e B) := by
      have h := (fanMatroid_indep_iff (insert e T)).mpr hi
      simpa only [coe_insert,hT] using h
    have hem := hB.mem_of_insert_indep he him
    exact heT (by simpa [T] using hem)
  have hr := fanRank_union_eq_of_connected T S hc
  rw [union_eq_right.mpr hTS] at hr
  rw [hB.eRk_eq_encard,← hT,Set.encard_coe_eq_coe_finsetCard,hr,hTI]

lemma spoke_missing_disconnected {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allSpokes R)
    (i : Fin R) (hi : Sum.inl i ∉ S) :
    ¬(fanGraph S).Reachable 0 i.succ := by
  have hz : (0 : FanVertex R) ≠ i.succ := edge_endpoints_ne (.inl i)
  let C : FanVertex R → Prop := fun v => v = i.succ
  have hc : ∀ e ∈ S, C (edgeLeft e) ↔ C (edgeRight e) := by
    intro e he
    rcases mem_image.mp (hS he) with ⟨p,_,rfl⟩
    have hp : p ≠ i := fun h => hi (h ▸ he)
    simp [C,edgeLeft,edgeRight,hp,hz]
  intro h
  have hh := reachable_preserves_cut C (fan_cut_closed S C hc) h
  simp [C,hz] at hh

/-- Every subset of the spokes is independent, including the spokes assigned
to a single owner in either fan construction. -/
theorem spoke_subset_rank {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allSpokes R) :
    fanRank S = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rcases mem_image.mp (hS (mem_insert_self _ _)) with ⟨i,_,rfl⟩
    have hS' : S ⊆ allSpokes R := (subset_insert _ _).trans hS
    rw [disconnected_insert_rank_eq S (.inl i) (spoke_missing_disconnected S hS' i he),
      ih hS',card_insert_of_notMem he]

theorem spoke_subset_independent {R : ℕ} (S : Finset (FanEdge R)) (hS : S ⊆ allSpokes R) :
    (fanMatroid R).Indep (S : Set (FanEdge R)) :=
  (fanMatroid_indep_iff S).mpr (spoke_subset_rank S hS)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ForestCount -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

lemma outsideVertexSpokes_reachable {R : ℕ} (Z : Finset (Fin R)) (p : Fin R) (hp : p ∉ Z) :
    (fanGraph (outsideVertexSpokes Z)).Reachable 0 p.succ := by
  apply member_endpoints_connected (e := Sum.inl p)
  simp [outsideVertexSpokes,hp]

lemma nonincident_connected {R : ℕ} (Z : Finset (Fin R)) (i : Fin R) (hi : ¬BadIncident Z i) :
    (fanGraph (outsideVertexSpokes Z)).Reachable i.castSucc i.succ := by
  have hr := outsideVertexSpokes_reachable Z i (fun h => hi (Or.inl h))
  have hv : ∀ v : FanVertex R, (∀ p ∈ Z, p.succ ≠ v) →
      (fanGraph (outsideVertexSpokes Z)).Reachable 0 v := by
    intro v
    refine Fin.cases (fun _ => Reachable.rfl) (fun p h => ?_) v
    exact outsideVertexSpokes_reachable Z p (fun hp => h p hp rfl)
  have hl := hv i.castSucc (fun p hp he => hi (Or.inr ⟨p,hp,he⟩))
  exact hl.symm.trans hr

lemma fanRank_union_le_add {R : ℕ} (S T : Finset (FanEdge R)) :
    fanRank (S ∪ T) ≤ fanRank S+fanRank T := by
  have h := fanRank_submodular S T
  omega

/-- A deterministic incidence bound, valid for arbitrary rejected vertices
and arbitrary bad-edge subsets. Edges with both endpoints outside the rejected
vertices add no rank once the outside spokes are present. -/
theorem rank_le_outside_plus_incident {R : ℕ} (Z A : Finset (Fin R)) :
    fanRank (outsideVertexSpokes Z ∪ A.image Sum.inr) ≤
      R-Z.card+(A.filter (BadIncident Z)).card := by
  classical
  let I := A.filter (BadIncident Z)
  let D := A.filter (fun i => ¬BadIncident Z i)
  let G := outsideVertexSpokes Z
  have hsplit : A = I ∪ D := by ext i; simp [I,D]; tauto
  have hr := fanRank_union_eq_of_connected (G ∪ I.image Sum.inr) (D.image Sum.inr) (by
    intro e he
    rcases mem_image.mp he with ⟨i,hi,rfl⟩
    exact (nonincident_connected Z i (mem_filter.mp hi).2).mono
      (fanGraph_mono subset_union_left))
  have heq : G ∪ A.image Sum.inr = (G ∪ I.image Sum.inr) ∪ D.image Sum.inr := by
    rw [hsplit,image_union,union_assoc]
  rw [heq,hr]
  have hg : fanRank G = R-Z.card := by
    rw [spoke_subset_rank G (by apply image_subset_image; exact sdiff_subset)]
    change ((univ \ Z).image Sum.inl).card = _
    rw [card_image_of_injective _ Sum.inl_injective,card_sdiff_of_subset (subset_univ Z),card_univ,Fintype.card_fin]
  have hi : fanRank (I.image Sum.inr) ≤ I.card := by
    simpa only [card_image_of_injective _ Sum.inr_injective] using fanRank_le_card (I.image Sum.inr)
  have hu := fanRank_union_le_add G (I.image Sum.inr)
  rw [hg] at hu
  change fanRank (G ∪ I.image Sum.inr) ≤ R-Z.card+I.card
  omega

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SmallComponentCount -/
section
namespace SubmodularSecretary.FanBound
open SimpleGraph Finset
attribute [local instance] Classical.propDecidable

/-- A retained-path singleton whose owner has been rejected. -/
def IsolatedSingle {R : ℕ} (Z T : Finset (Fin R)) (i : Fin R) : Prop :=
  i ∈ Z ∧ i ∉ T ∧ ∀ j : Fin R, i.succ=j.castSucc → j ∉ T

/-- A retained-path pair, recorded at its left vertex, with both owners
rejected and with its internal path edge retained. -/
def IsolatedPair {R : ℕ} (Z T : Finset (Fin R)) (i : Fin R) : Prop :=
  ∃ j : Fin R, i.succ=j.castSucc ∧ i ∈ Z ∧ j ∈ Z ∧ i ∉ T ∧ j ∈ T ∧
    ∀ k : Fin R, j.succ=k.castSucc → k ∉ T

lemma isolated_single_cut {R : ℕ} (Z T : Finset (Fin R)) (i : Fin R)
    (h : IsolatedSingle Z T i) :
    ∀ e ∈ outsideVertexSpokes Z ∪ T.image Sum.inr,
      (edgeLeft e = i.succ ↔ edgeRight e = i.succ) := by
  apply isolated_vertex_cut
  · simp [outsideVertexSpokes,h.1]
  · simp [outsideVertexSpokes,h.2.1]
  · intro k hk
    simp [outsideVertexSpokes,h.2.2 k hk]

/-- The two-vertex cut used for E² rank credit. -/
lemma isolated_pair_cut {R : ℕ} (Z T : Finset (Fin R)) (i j : Fin R)
    (hij : i.succ=j.castSucc) (hiZ : i ∈ Z) (hjZ : j ∈ Z)
    (hiT : i ∉ T) (hkT : ∀ k : Fin R, j.succ=k.castSucc → k ∉ T) :
    ∀ e ∈ outsideVertexSpokes Z ∪ T.image Sum.inr,
      ((edgeLeft e=i.succ ∨ edgeLeft e=j.succ) ↔
        (edgeRight e=i.succ ∨ edgeRight e=j.succ)) := by
  intro e he
  rcases mem_union.mp he with he|he
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    have hkZ : k ∉ Z := (mem_sdiff.mp hk).2
    have hki : k ≠ i := fun h => hkZ (h ▸ hiZ)
    have hkj : k ≠ j := fun h => hkZ (h ▸ hjZ)
    simp only [edgeLeft,edgeRight]
    have hi0 : (0 : FanVertex R) ≠ i.succ := by intro h; have hv := congrArg Fin.val h; simp at hv
    have hj0 : (0 : FanVertex R) ≠ j.succ := by intro h; have hv := congrArg Fin.val h; simp at hv
    simp only [hi0,hj0,Fin.succ_inj,hki,hkj,or_self]
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    have hki : k ≠ i := fun h => hiT (h ▸ hk)
    have hkr : k.castSucc ≠ j.succ := fun h => hkT k h.symm hk
    have hmid : k.castSucc=i.succ ↔ k.succ=j.succ := by
      rw [hij,Fin.castSucc_inj,Fin.succ_inj]
    simp only [edgeLeft,edgeRight,hkr,Fin.succ_inj,hki,false_or,or_false]
    simpa only [Fin.succ_inj] using hmid

/-- Count all isolated rejected singleton and pair components of an arbitrary
retained bad path. No probability assumptions enter this rank estimate. -/
theorem small_component_rank_credit {R : ℕ} (Z T : Finset (Fin R)) :
    (Finset.univ.filter (fun i => IsolatedSingle Z T i ∨ IsolatedPair Z T i)).card ≤
      R-fanRank (outsideVertexSpokes Z ∪ T.image Sum.inr) := by
  classical
  let A := Finset.univ.filter (fun i => IsolatedSingle Z T i ∨ IsolatedPair Z T i)
  let next (i : A) : Fin R := if h : IsolatedPair Z T i.val then h.choose else i.val
  let C (i : A) : Set (FanVertex R) := {i.val.succ,(next i).succ}
  have hi (i : A) : IsolatedSingle Z T i.val ∨ IsolatedPair Z T i.val := (mem_filter.mp i.property).2
  have hiT (i : A) : i.val ∉ T := by
    rcases hi i with h|h
    · exact h.2.1
    · exact h.choose_spec.2.2.2.1
  have hc : ∀ i : A, ∀ e ∈ outsideVertexSpokes Z ∪ T.image Sum.inr,
      (edgeLeft e ∈ C i ↔ edgeRight e ∈ C i) := by
    intro i
    by_cases h : IsolatedPair Z T i.val
    · have hh := h.choose_spec
      simpa only [C,next,dite_eq_left h,Set.mem_insert_iff,Set.mem_singleton_iff] using
        isolated_pair_cut Z T i.val h.choose hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.2
    · have hh : IsolatedSingle Z T i.val := (hi i).resolve_right h
      simpa only [C,next,dite_eq_right h,Set.mem_insert_iff,Set.mem_singleton_iff,or_self] using
        isolated_single_cut Z T i.val hh
  have hsep (i j : A) (hij : i ≠ j) : j.val.succ ∉ C i := by
    intro hmem
    have hne : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    simp only [C,Set.mem_insert_iff,Set.mem_singleton_iff,Fin.succ_inj] at hmem
    rcases hmem with h|h
    · exact hne h
    · by_cases hp : IsolatedPair Z T i.val
      · have hn : next i ∈ T := by
          simp only [next,dite_eq_left hp]
          exact hp.choose_spec.2.2.2.2.1
        exact hiT j (h ▸ hn)
      · have he : next i=i.val := by simp only [next,dite_eq_right hp]
        exact hne (h.trans he)
  have hh := isolated_sets_credit (outsideVertexSpokes Z ∪ T.image Sum.inr) C (fun i => i.val.succ)
    (fun i => by simp [C])
    (fun i => by
      change ¬(0=i.val.succ ∨ 0=(next i).succ)
      rintro (h|h) <;> have hv := congrArg Fin.val h <;> simp at hv) hsep hc
  simpa only [Fintype.card_coe] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The E¹/E² count in the rank-credit proof, indexed by the leftmost spoke
position of the component. Missing neighboring indices cannot qualify. -/
def CreditAt {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (Z : Finset (Fin R)) (i : Fin R) : Prop :=
  ∃ a c : Fin R, a.succ=i.castSucc ∧ i.succ=c.castSucc ∧
    ((SingletonCreditEvent times L a i c ∧ i ∈ Z) ∨
      ∃ d : Fin R, c.succ=d.castSucc ∧ PairCreditEvent times L a i c d ∧ i ∈ Z ∧ c ∈ Z)

noncomputable def creditCount {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (Z : Finset (Fin R)) : ℕ := by
  classical
  exact (univ.filter (CreditAt times L Z)).card

lemma creditAt_isolated {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (Z : Finset (Fin R))
    (i : Fin R) (h : CreditAt times L Z i) :
    IsolatedSingle Z (retainedBad times) i ∨ IsolatedPair Z (retainedBad times) i := by
  obtain ⟨a,c,ha,hc,hs|hp⟩ := h
  · have he := singleton_credit_excludes times L a i c ha hc hs.1
    left
    refine ⟨hs.2,he.1,?_⟩
    intro k hk
    have hkc : k=c := Fin.castSucc_inj.mp (hk.symm.trans hc)
    simpa only [hkc] using he.2
  · obtain ⟨d,hd,hE,hiZ,hcZ⟩ := hp
    have he := pair_credit_retention times L a i c d ha hc hd hE
    right
    refine ⟨c,hc,hiZ,hcZ,he.1,he.2.1,?_⟩
    intro k hk
    have hkd : k=d := Fin.castSucc_inj.mp (hk.symm.trans hd)
    simpa only [hkd] using he.2.2

/-- Complete deterministic rank-loss inequality R-r ≥ N(Z) from the proof
of `bh:credit`. The conditional lower bound for N(Z) is separate. -/
theorem credit_count_rank_bound {R : ℕ} (times : FanEdge R → ℝ) (L : ℕ) (Z : Finset (Fin R)) :
    creditCount times L Z ≤ R-fanRank (outsideVertexSpokes Z ∪ (retainedBad times).image Sum.inr) := by
  classical
  apply le_trans _ (small_component_rank_credit Z (retainedBad times))
  unfold creditCount
  apply card_le_card
  intro i hi
  obtain ⟨_,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,creditAt_isolated times L Z i h⟩

noncomputable def rejectedPositions {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (Z : Finset (Fin n)) : Finset (Fin (n*q)) := by
  classical
  exact univ.filter (fun i => spokeOwner τ i ∈ Z)

lemma outsideSpokes_eq_positions {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (Z : Finset (Fin n)) :
    outsideSpokes τ Z = outsideVertexSpokes (rejectedPositions τ Z) := by
  classical
  unfold outsideSpokes outsideVertexSpokes rejectedPositions
  congr 1
  ext i
  simp

/-- Deterministic credit inequality expressed in the owner-based fan model
used by the conditional rank-credit target. -/
theorem owned_credit_count_rank_bound {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (times : FanEdge (n*q) → ℝ) (L : ℕ) (Z : Finset (Fin n)) :
    (creditCount times L (rejectedPositions τ Z) : ℝ) ≤
      (n*q : ℝ)-fanRank (outsideSpokes τ Z ∪ badEdgeSet (retainedBad times)) := by
  rw [outsideSpokes_eq_positions]
  have hr := fanRank_le (outsideVertexSpokes (rejectedPositions τ Z) ∪ (retainedBad times).image Sum.inr)
  have hh := credit_count_rank_bound times L (rejectedPositions τ Z)
  have hc := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast [Nat.cast_sub hr] at hc
  exact hc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.WitnessLocality -/
section
namespace SubmodularSecretary.FanBound

lemma left_witness_transfer {R : ℕ} (x y : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (s : ℝ)
    (hs : ∀ k : Fin R, k ≤ p → p.val-k.val < L → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, k ≤ p → p.val-k.val < L → x (.inr k)=y (.inr k)) :
    LeftWitness x L p s → LeftWitness y L p s := by
  rintro ⟨k,hkp,hlen,hk,hpath⟩
  refine ⟨k,hkp,hlen,?_,?_⟩
  · rwa [← hs k hkp hlen]
  · intro d hkd hdp
    have hlen' : p.val-d.val < L := by change k.val < d.val at hkd; omega
    rw [← hb d hdp hlen']
    exact hpath d hkd hdp

lemma left_witness_congr {R : ℕ} (x y : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (s : ℝ)
    (hs : ∀ k : Fin R, k ≤ p → p.val-k.val < L → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, k ≤ p → p.val-k.val < L → x (.inr k)=y (.inr k)) :
    LeftWitness x L p s ↔ LeftWitness y L p s :=
  ⟨left_witness_transfer x y L p s hs hb,
    left_witness_transfer y x L p s (fun k hk hl => (hs k hk hl).symm) (fun k hk hl => (hb k hk hl).symm)⟩

lemma right_witness_transfer {R : ℕ} (x y : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (s : ℝ)
    (hs : ∀ k : Fin R, p ≤ k → k.val-p.val < L → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, p ≤ k → k.val-p.val < L → x (.inr k)=y (.inr k)) :
    RightWitness x L p s → RightWitness y L p s := by
  rintro ⟨k,hpk,hlen,hk,hpath⟩
  refine ⟨k,hpk,hlen,?_,?_⟩
  · rwa [← hs k hpk hlen]
  · intro d hpd hdk
    have hpd' : p ≤ d := le_of_lt hpd
    have hlen' : d.val-p.val < L := by change d.val ≤ k.val at hdk; omega
    rw [← hb d hpd' hlen']
    exact hpath d hpd hdk

lemma right_witness_congr {R : ℕ} (x y : FanEdge R → ℝ) (L : ℕ) (p : Fin R) (s : ℝ)
    (hs : ∀ k : Fin R, p ≤ k → k.val-p.val < L → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, p ≤ k → k.val-p.val < L → x (.inr k)=y (.inr k)) :
    RightWitness x L p s ↔ RightWitness y L p s :=
  ⟨right_witness_transfer x y L p s hs hb,
    right_witness_transfer y x L p s (fun k hk hl => (hs k hk hl).symm) (fun k hk hl => (hb k hk hl).symm)⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditCoordinates -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Centers of interval windows [i-A,i+B] that can contain a fixed position. -/
def intervalCenters (R A B : ℕ) (k : Fin R) : Finset (Fin R) :=
  univ.filter (fun i => i.val ≤ k.val+A ∧ k.val ≤ i.val+B)

lemma interval_centers_card (R A B : ℕ) (k : Fin R) :
    (intervalCenters R A B k).card ≤ A+B+1 := by
  let f : intervalCenters R A B k → Fin (A+B+1) := fun i =>
    ⟨i.val.val+B-k.val,by have hi := (mem_filter.mp i.property).2; omega⟩
  have hf : Function.Injective f := by
    intro a b h
    have ha := (mem_filter.mp a.property).2
    have hb := (mem_filter.mp b.property).2
    have hv := congrArg Fin.val h
    apply Subtype.ext
    apply Fin.ext
    dsimp [f] at hv
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The 2L+2 spoke positions in the union of the E¹/E² windows. -/
def creditSpokePosition {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L+1 < R)
    (j : Fin (2*L+2)) : Fin R := ⟨i.val-L+j.val,by omega⟩

lemma creditSpokePosition_injective {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L+1 < R) :
    Function.Injective (creditSpokePosition i hL hR) := by
  intro a b h
  have hv := congrArg Fin.val h
  apply Fin.ext
  dsimp [creditSpokePosition] at hv
  omega

lemma creditSpokePosition_range {R L : ℕ} (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L+1 < R)
    (k : Fin R) :
    (∃ j, creditSpokePosition i hL hR j=k) ↔ i.val-L ≤ k.val ∧ k.val ≤ i.val+L+1 := by
  constructor
  · rintro ⟨j,rfl⟩
    dsimp [creditSpokePosition]
    omega
  · intro h
    refine ⟨⟨k.val-(i.val-L),by omega⟩,?_⟩
    apply Fin.ext
    dsimp [creditSpokePosition]
    omega

/-- At most A+B positions miss a left/right margin of A and B. -/
lemma boundary_count_margins (R A B : ℕ) :
    (univ.filter (fun i : Fin R => ¬(A ≤ i.val ∧ i.val+B < R))).card ≤ A+B := by
  classical
  let S := univ.filter (fun i : Fin R => ¬(A ≤ i.val ∧ i.val+B < R))
  let f : S → Fin A ⊕ Fin B := fun i =>
    if h : i.val.val < A then .inl ⟨i.val.val,h⟩ else .inr ⟨R-1-i.val.val,by
      have hi := (mem_filter.mp i.property).2
      have hir := i.val.isLt
      omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have ha := a.val.isLt
    have hb := b.val.isLt
    dsimp [f] at hab
    split_ifs at hab
    all_goals simp only [Sum.inl.injEq,Sum.inr.injEq] at hab
    all_goals
      have he := congrArg Fin.val hab
      apply Subtype.ext
      apply Fin.ext
      dsimp at he
      omega
  simpa only [Fintype.card_coe,Fintype.card_sum,Fintype.card_fin] using Fintype.card_le_of_injective f hf

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditLocality -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- E¹/E² membership at i depends only on the 2L+2 spoke-position window,
including rejected-owner indicators, and the carrier clocks in that window. -/
lemma creditAt_transfer {R : ℕ} (x y : FanEdge R → ℝ) (Z W : Finset (Fin R))
    (L : ℕ) (hL : 1 ≤ L) (i : Fin R)
    (hs : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → x (.inr k)=y (.inr k))
    (hZ : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → (k ∈ Z ↔ k ∈ W)) :
    CreditAt x L Z i → CreditAt y L W i := by
  have hl (a : Fin R) (ha : a.succ=i.castSucc) (s : ℝ) :
      LeftWitness x L a s ↔ LeftWitness y L a s := by
    have hav : a.val+1=i.val := congrArg Fin.val ha
    apply left_witness_congr
    · intro k hk hlen
      apply hs <;> change k.val ≤ a.val at hk <;> omega
    · intro k hk hlen
      apply hb <;> change k.val ≤ a.val at hk <;> omega
  have hr (c : Fin R) (hc : c.val=i.val+1 ∨ c.val=i.val+2) (s : ℝ) :
      RightWitness x L c s ↔ RightWitness y L c s := by
    apply right_witness_congr
    · intro k hk hlen
      apply hs <;> change c.val ≤ k.val at hk <;> omega
    · intro k hk hlen
      apply hb <;> change c.val ≤ k.val at hk <;> omega
  have hsi := hs i (by omega) (by omega)
  have hbi := hb i (by omega) (by omega)
  have hZi := hZ i (by omega) (by omega)
  rintro ⟨a,c,ha,hc,hSingle|hPair⟩
  · have hcv : c.val=i.val+1 := (congrArg Fin.val hc).symm
    have hbc := hb c (by omega) (by omega)
    refine ⟨a,c,ha,hc,Or.inl ⟨?_,hZi.mp hSingle.2⟩⟩
    obtain ⟨hu,hleft,hright⟩ := hSingle.1
    refine ⟨?_,?_,?_⟩
    · simpa only [hsi,hbi,hbc] using hu
    · rw [← hbi]
      exact (hl a ha _).mp hleft
    · rw [← hbc]
      exact (hr c (Or.inl hcv) _).mp hright
  · obtain ⟨d,hd,hE,hiZ,hcZ⟩ := hPair
    have hcv : c.val=i.val+1 := (congrArg Fin.val hc).symm
    have hdv : d.val=i.val+2 := by have h := congrArg Fin.val hd; dsimp at h; omega
    have hsc := hs c (by omega) (by omega)
    have hbc := hb c (by omega) (by omega)
    have hbd := hb d (by omega) (by omega)
    have hZc := hZ c (by omega) (by omega)
    refine ⟨a,c,ha,hc,Or.inr ⟨d,hd,?_,hZi.mp hiZ,hZc.mp hcZ⟩⟩
    obtain ⟨hmid,houter,hleft,hright⟩ := hE
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [hsi,hsc,hbc] using hmid
    · simpa only [hsi,hsc,hbi,hbd] using houter
    · rw [← hbi]
      exact (hl a ha _).mp hleft
    · rw [← hbd]
      exact (hr d (Or.inr hdv) _).mp hright

lemma creditAt_congr {R : ℕ} (x y : FanEdge R → ℝ) (Z W : Finset (Fin R))
    (L : ℕ) (hL : 1 ≤ L) (i : Fin R)
    (hs : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → x (.inl k)=y (.inl k))
    (hb : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → x (.inr k)=y (.inr k))
    (hZ : ∀ k : Fin R, i.val ≤ k.val+L → k.val ≤ i.val+L+1 → (k ∈ Z ↔ k ∈ W)) :
    CreditAt x L Z i ↔ CreditAt y L W i :=
  ⟨creditAt_transfer x y Z W L hL i hs hb hZ,
    creditAt_transfer y x W Z L hL i (fun k hk h => (hs k hk h).symm)
      (fun k hk h => (hb k hk h).symm) (fun k hk h => (hZ k hk h).symm)⟩

/-- Changing one spoke clock and its rejection indicator changes N(Z) by at
most 2L+2. This is the local bound behind the two-position permutation swap. -/
theorem credit_count_spoke_change {R : ℕ} (x y : FanEdge R → ℝ) (Z W : Finset (Fin R))
    (L : ℕ) (hL : 1 ≤ L) (k : Fin R)
    (hs : ∀ j : Fin R, j ≠ k → x (.inl j)=y (.inl j))
    (hb : ∀ j : Fin R, x (.inr j)=y (.inr j))
    (hZ : ∀ j : Fin R, j ≠ k → (j ∈ Z ↔ j ∈ W)) :
    |(creditCount x L Z : ℝ)-creditCount y L W| ≤ 2*L+2 := by
  classical
  have hh : |(creditCount x L Z : ℝ)-creditCount y L W| ≤
      (intervalCenters R L (L+1) k).card := by
    unfold creditCount
    apply filter_card_change_le
    intro i _ hi
    have hne (j : Fin R) (hj1 : i.val ≤ j.val+L) (hj2 : j.val ≤ i.val+L+1) : j ≠ k := by
      intro he
      subst j
      exact hi (mem_filter.mpr ⟨mem_univ _,hj1,hj2⟩)
    exact creditAt_congr x y Z W L hL i (fun j h1 h2 => hs j (hne j h1 h2))
      (fun j _ _ => hb j) (fun j h1 h2 => hZ j (hne j h1 h2))
  have hc : ((intervalCenters R L (L+1) k).card : ℝ) ≤ 2*L+2 := by
    exact_mod_cast (show (intervalCenters R L (L+1) k).card ≤ 2*L+2 by
      have h := interval_centers_card R L (L+1) k
      omega)
  exact hh.trans hc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditMeasurability -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

lemma leftWitness_joint_measurable (R L : ℕ) (p : Fin R) :
    MeasurableSet {z : (FanEdge R → ℝ) × ℝ | LeftWitness z.1 L p z.2} := by
  simp only [LeftWitness,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hpath : MeasurableSet {z : (FanEdge R → ℝ) × ℝ |
      ∀ d : Fin R, k.val < d.val → d.val ≤ p.val → z.1 (.inr d) < z.2} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro d
    apply MeasurableSet.iInter
    intro _
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt (f := fun z : (FanEdge R → ℝ) × ℝ => z.1 (.inr d))
      (g := fun z => z.2) (by fun_prop) (by fun_prop)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_lt (f := fun z : (FanEdge R → ℝ) × ℝ => z.1 (.inl k)) (g := fun z => z.2) (by fun_prop) (by fun_prop)).inter hpath))

lemma rightWitness_joint_measurable (R L : ℕ) (p : Fin R) :
    MeasurableSet {z : (FanEdge R → ℝ) × ℝ | RightWitness z.1 L p z.2} := by
  simp only [RightWitness,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hpath : MeasurableSet {z : (FanEdge R → ℝ) × ℝ |
      ∀ d : Fin R, p.val < d.val → d.val ≤ k.val → z.1 (.inr d) < z.2} := by
    simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro d
    apply MeasurableSet.iInter
    intro _
    apply MeasurableSet.iInter
    intro _
    exact measurableSet_lt (f := fun z : (FanEdge R → ℝ) × ℝ => z.1 (.inr d))
      (g := fun z => z.2) (by fun_prop) (by fun_prop)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_lt (f := fun z : (FanEdge R → ℝ) × ℝ => z.1 (.inl k)) (g := fun z => z.2) (by fun_prop) (by fun_prop)).inter hpath))

lemma singletonCreditEvent_measurable (R L : ℕ) (a b c : Fin R) :
    MeasurableSet {times | SingletonCreditEvent (R := R) times L a b c} := by
  exact (measurableSet_lt (f := fun times : FanEdge R → ℝ => times (.inl b))
    (g := fun times => min (times (.inr b)) (times (.inr c))) (by fun_prop) (by fun_prop)).inter
    (((leftWitness_joint_measurable R L a).preimage
      (f := fun times : FanEdge R → ℝ => (times,times (.inr b))) (by fun_prop)).inter
    ((rightWitness_joint_measurable R L c).preimage
      (f := fun times : FanEdge R → ℝ => (times,times (.inr c))) (by fun_prop)))

lemma pairCreditEvent_measurable (R L : ℕ) (a b c d : Fin R) :
    MeasurableSet {times | PairCreditEvent (R := R) times L a b c d} := by
  exact (measurableSet_lt (f := fun times : FanEdge R → ℝ => times (.inr c))
    (g := fun times => max (times (.inl b)) (times (.inl c))) (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (f := fun times : FanEdge R → ℝ => max (times (.inl b)) (times (.inl c)))
    (g := fun times => min (times (.inr b)) (times (.inr d))) (by fun_prop) (by fun_prop)).inter
    (((leftWitness_joint_measurable R L a).preimage
      (f := fun times : FanEdge R → ℝ => (times,times (.inr b))) (by fun_prop)).inter
    ((rightWitness_joint_measurable R L d).preimage
      (f := fun times : FanEdge R → ℝ => (times,times (.inr d))) (by fun_prop))))

lemma creditAt_measurable (R L : ℕ) (Z : Finset (Fin R)) (i : Fin R) :
    MeasurableSet {times | CreditAt (R := R) times L Z i} := by
  have hpair (a c : Fin R) : MeasurableSet {times : FanEdge R → ℝ |
      ∃ d : Fin R, c.succ=d.castSucc ∧ PairCreditEvent times L a i c d ∧ i ∈ Z ∧ c ∈ Z} := by
    simp only [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro d
    exact (MeasurableSet.const _).inter ((pairCreditEvent_measurable R L a i c d).inter
      ((MeasurableSet.const _).inter (MeasurableSet.const _)))
  simp only [CreditAt,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro c
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (((singletonCreditEvent_measurable R L a i c).inter (MeasurableSet.const _)).union (hpair a c)))

/-- Measurability of the actual finite rank-credit count. -/
theorem creditCount_measurable (R L : ℕ) (Z : Finset (Fin R)) :
    Measurable (fun times : FanEdge R → ℝ => (creditCount times L Z : ℝ)) := by
  classical
  have hm : Measurable (fun times : FanEdge R → ℝ => univ.filter (CreditAt times L Z)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp (creditAt_measurable R L Z i)
  exact (measurable_of_finite (fun S : Finset (Fin R) => (S.card : ℝ))).comp hm

end SubmodularSecretary.FanBound
end

/-! ## FanBound.InventoryCountMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

/-- Integral of a finite filter count, with measurability of each membership
predicate supplied explicitly. -/
lemma integral_filter_card {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Finset α) (P : α → Ω → Prop) [∀ i z, Decidable (P i z)]
    (hP : ∀ i, MeasurableSet {z | P i z}) :
    (∫ z, ((B.filter (fun i => P i z)).card : ℝ) ∂μ) = ∑ i ∈ B, μ.real {z | P i z} := by
  classical
  have he (z : Ω) : ((B.filter (fun i => P i z)).card : ℝ) =
      ∑ i ∈ B, if P i z then (1 : ℝ) else 0 := by simp
  have hi (i : α) : Integrable (fun z => if P i z then (1 : ℝ) else 0) μ := by
    apply Integrable.of_mem_Icc 0 1 ((Measurable.ite (hP i) measurable_const measurable_const).aemeasurable)
    exact Filter.Eventually.of_forall fun z => by split_ifs <;> norm_num
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i _
  simpa only [Set.indicator,Set.mem_ofPred_eq,Pi.one_apply] using integral_indicator_one (μ := μ) (hP i)

/-- Local membership predicate for the witness upper inventory, including
the paper's deterministic charge for boundary positions. -/
def InventorySummand {n q : ℕ} (t : Fin n → FanTime) (L : ℕ) (s : ℝ)
    (i : Fin (n*q)) (τ : Equiv.Perm (Fin (n*q))) (z : Fin (n*q) → ℝ) : Prop :=
  if h : L ≤ i.val ∧ i.val+L < n*q then s ≤ z i ∧
    ¬(ChainWitness L (leftChain (ownedClocks τ (fun a => t a) z) i h.1) s ∧
      ChainWitness L (rightChain (ownedClocks τ (fun a => t a) z) i h.2) s)
  else True

lemma inventorySummand_measurable {n q : ℕ} (t : Fin n → FanTime) (L : ℕ) (s : ℝ)
    (i : Fin (n*q)) (τ : Equiv.Perm (Fin (n*q))) :
    MeasurableSet {z | InventorySummand t L s i τ z} := by
  unfold InventorySummand
  split_ifs with h
  · apply (measurableSet_le measurable_const (measurable_pi_apply i)).inter
    apply MeasurableSet.compl
    exact ((chainWitness_joint_measurable L).preimage
      (f := fun z => (s,leftChain (ownedClocks τ (fun a => t a) z) i h.1))
      (by unfold leftChain ownedClocks; fun_prop)).inter
      ((chainWitness_joint_measurable L).preimage
      (f := fun z => (s,rightChain (ownedClocks τ (fun a => t a) z) i h.2))
      (by unfold rightChain ownedClocks; fun_prop))
  · exact MeasurableSet.univ

noncomputable def inventorySummandProbability {n q : ℕ} (t : Fin n → FanTime) (L : ℕ) (s : ℝ)
    (i : Fin (n*q)) : ℝ :=
  ∫ τ : Equiv.Perm (Fin (n*q)), (uniformClocks (n*q)).real {z | InventorySummand t L s i τ z}
    ∂finiteUniform (Equiv.Perm (Fin (n*q)))

lemma inventory_witness_mean_sum {n q : ℕ} (t : Fin n → FanTime)
    (B : Finset (Fin (n*q))) (L : ℕ) (s : ℝ) :
    permutationProductMean (n*q) (fun _ => clockLaw)
      (fun τ z => (inventoryWitnessUpper (ownedClocks τ (fun a => t a) z) B L s : ℝ)) =
      ∑ i ∈ B, inventorySummandProbability t L s i := by
  classical
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, (inventoryWitnessUpper (ownedClocks τ (fun a => t a) z) B L s : ℝ)
        ∂Measure.pi (fun _ => clockLaw)) =
        ∑ i ∈ B, (uniformClocks (n*q)).real {z | InventorySummand t L s i τ z} := by
    have he (z : Fin (n*q) → ℝ) :
        inventoryWitnessUpper (ownedClocks τ (fun a => t a) z) B L s =
          (B.filter (fun i => InventorySummand t L s i τ z)).card := by
      unfold inventoryWitnessUpper
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro i _
      unfold InventorySummand
      split_ifs <;> rfl
    simp_rw [he]
    exact integral_filter_card (uniformClocks (n*q)) B (fun i z => InventorySummand t L s i τ z)
      (fun i => inventorySummand_measurable t L s i τ)
  unfold permutationProductMean
  simp_rw [hτ]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [inventorySummandProbability,finiteUniform_integral]

/-- Conditional mean bound for the actual finite local-witness inventory,
including sampling without replacement and all boundary positions. -/
theorem inventory_witness_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (B : Finset (Fin (n*q))) (L : ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    permutationProductMean (n*q) (fun _ => clockLaw)
      (fun τ z => (inventoryWitnessUpper (ownedClocks τ (fun a => t a) z) B L s : ℝ)) ≤
      B.card*((1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L+2*(L : ℝ)^2/(n*q))+2*L := by
  classical
  let b := (1-s)*(1-rho s^2)+2*L*empiricalError t+2*(1/4 : ℝ)^L+2*(L : ℝ)^2/(n*q)
  have hb : 0 ≤ b := by
    have hr := rho_bounds hs
    have he := (empirical_error_cdf (Nat.pos_of_ne_zero (NeZero.ne n)) t).1
    have hc : 0 ≤ 1-rho s^2 := by nlinarith
    have hs0 : 0 ≤ 1-s := sub_nonneg.mpr hs.2
    dsimp [b]
    positivity
  have hp (i : Fin (n*q)) : inventorySummandProbability t L s i ≤ 1 := by
    unfold inventorySummandProbability
    have hh := integral_mono (μ := finiteUniform (Equiv.Perm (Fin (n*q))))
      (f := fun τ => (uniformClocks (n*q)).real {z | InventorySummand t L s i τ z})
      (g := fun _ => (1 : ℝ)) Integrable.of_finite Integrable.of_finite
      (fun _ => measureReal_le_one)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  have hi (i : Fin (n*q)) (h : L ≤ i.val ∧ i.val+L < n*q) : inventorySummandProbability t L s i ≤ b := by
    unfold inventorySummandProbability InventorySummand
    simp only [dite_eq_left h]
    exact conditional_inventory_summand_bound t i h.1 h.2 hs
  rw [inventory_witness_mean_sum]
  have hh : (∑ i ∈ B, inventorySummandProbability t L s i) ≤
      ∑ i ∈ B, (b+if ¬(L ≤ i.val ∧ i.val+L < n*q) then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    by_cases h : L ≤ i.val ∧ i.val+L < n*q
    · simpa [h] using hi i h
    · simp only [h,not_false_eq_true,ite_true]
      linarith [hp i]
  rw [sum_add_distrib] at hh
  simp only [sum_const,nsmul_eq_mul,sum_boole] at hh
  have hc : (B.filter (fun i => ¬(L ≤ i.val ∧ i.val+L < n*q))).card ≤ 2*L :=
    (Finset.card_le_card (filter_subset_filter _ (subset_univ B))).trans (boundary_count_le (n*q) L)
  have hcr : ((B.filter (fun i => ¬(L ≤ i.val ∧ i.val+L < n*q))).card : ℝ) ≤ 2*L := by exact_mod_cast hc
  exact hh.trans (by dsimp [b]; linarith)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Clock vector for arbitrary owner labels, including independently sampled
labels in the comparison model. -/
def labelClocks {n R : ℕ} (o : Fin R → Fin n) (t : Fin n → FanTime)
    (z : Fin R → ℝ) : FanEdge R → ℝ := Sum.elim (fun i => t (o i)) z
noncomputable def labelRejected {n R : ℕ} (o : Fin R → Fin n) (Z : Finset (Fin n)) : Finset (Fin R) := by
  classical
  exact univ.filter (fun i => o i ∈ Z)
noncomputable def creditProbabilityTest {n R : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (L : ℕ) (i : Fin R) (o : Fin R → Fin n) : ℝ :=
  (uniformClocks R).real {z | CreditAt (labelClocks o t z) L (labelRejected o Z) i}
noncomputable def independentCreditProbability {n R : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) (i : Fin R) : ℝ :=
  ∫ o, creditProbabilityTest t Z L i o ∂finiteUniform (Fin R → Fin n)
noncomputable def finiteCreditProbability {n q : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) (i : Fin (n*q)) : ℝ :=
  ∫ τ : Equiv.Perm (Fin (n*q)), creditProbabilityTest t Z L i (spokeOwner τ)
    ∂finiteUniform (Equiv.Perm (Fin (n*q)))

lemma credit_probability_test_local {n R L : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (hLpos : 1 ≤ L) (i : Fin R) (hL : L ≤ i.val) (hR : i.val+L+1 < R)
    (x y : Fin R → Fin n)
    (h : ∀ j, x (creditSpokePosition i hL hR j)=y (creditSpokePosition i hL hR j)) :
    creditProbabilityTest t Z L i x=creditProbabilityTest t Z L i y := by
  classical
  have ho (k : Fin R) (h1 : i.val ≤ k.val+L) (h2 : k.val ≤ i.val+L+1) : x k=y k := by
    obtain ⟨j,rfl⟩ := (creditSpokePosition_range i hL hR k).mpr ⟨by omega,h2⟩
    exact h j
  unfold creditProbabilityTest
  apply congrArg (fun E => (uniformClocks R).real E)
  ext z
  apply creditAt_congr _ _ _ _ L hLpos i
  · intro k h1 h2
    simp only [labelClocks,Sum.elim_inl,ho k h1 h2]
  · intro _ _ _
    rfl
  · intro k h1 h2
    simp only [labelRejected,mem_filter,mem_univ,true_and,ho k h1 h2]

/-- The finite-fan E¹/E² event differs from the independent-label event by
at most (2L+2)²/(2R), conditional on every owner-time vector. -/
theorem finite_credit_sampling_error {n q L : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (hLpos : 1 ≤ L)
    (i : Fin (n*q)) (hL : L ≤ i.val) (hR : i.val+L+1 < n*q) :
    |finiteCreditProbability t Z L i-independentCreditProbability t Z L i| ≤
      (2*L+2 : ℝ)^2/(2*(n*q : ℕ)) := by
  have hh := local_owner_sampling_bound n q (creditSpokePosition i hL hR)
    (creditSpokePosition_injective i hL hR) (creditProbabilityTest t Z L i)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    (credit_probability_test_local t Z hLpos i hL hR)
  simpa only [finiteCreditProbability,independentCreditProbability,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hh

/-- Linearity of conditional expectation for the actual rank-credit count. -/
theorem credit_count_mean_sum {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) (L : ℕ) :
    permutationProductMean (n*q) (fun _ => clockLaw)
      (fun τ z => (creditCount (ownedClocks τ (fun a => t a) z) L (rejectedPositions τ Z) : ℝ)) =
    ∑ i : Fin (n*q), finiteCreditProbability t Z L i := by
  classical
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, (creditCount (ownedClocks τ (fun a => t a) z) L (rejectedPositions τ Z) : ℝ)
        ∂Measure.pi (fun _ => clockLaw)) =
      ∑ i : Fin (n*q), creditProbabilityTest t Z L i (spokeOwner τ) := by
    have hm (i : Fin (n*q)) := (creditAt_measurable (n*q) L (rejectedPositions τ Z) i).preimage
      ((ownedClocks_measurable τ).comp
        (show Measurable (fun z : Fin (n*q) → ℝ => ((fun a => (t a : ℝ)),z)) from
          measurable_const.prodMk measurable_id))
    exact integral_filter_card (uniformClocks (n*q)) univ
      (fun i z => CreditAt (ownedClocks τ (fun a => t a) z) L (rejectedPositions τ Z) i) hm
  unfold permutationProductMean
  simp_rw [hτ]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [finiteCreditProbability,finiteUniform_integral]

end SubmodularSecretary.FanBound
end


/-! ## FanBound.CreditMeanComparison -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Sum of the independent E¹/E² comparison probabilities, conditional on
fixed owner times and a rejected owner set. -/
noncomputable def independentRankCredit {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) : ℝ :=
  (∫ u, creditTailProbability t L u^2 ∂rejectionMeasure t Z)+
    ∫ u, ∫ v, max (u : ℝ) v*creditTailProbability t L (max (u : ℝ) v)^2
      ∂rejectionMeasure t Z ∂rejectionMeasure t Z

/-- The independent comparison retains the paper's rank credit up to exactly
4Lε+4·4^(-L). Sampling without replacement and finite boundaries are separate. -/
theorem independent_rank_credit_lower {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (L : ℕ) :
    rankCredit (rejectionMeasure t Z)-(4*L*empiricalError t+4*(1/4 : ℝ)^L) ≤
      independentRankCredit t Z L := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hε := (empirical_error_cdf hn t).1
  apply (rankCredit_truncation_bound hn t Z L hε).trans
  have hsquare (u : FanTime) : creditTail L (empiricalError t) u^2 ≤ creditTailProbability t L u^2 := by
    have hh := credit_tail_probability_lower t L u.property
    have hx : 0 ≤ creditTail L (empiricalError t) u := le_max_right _ _
    nlinarith
  have hfirst := integral_mono (integrable_rejectionMeasure t Z _)
    (integrable_rejectionMeasure t Z _) hsquare
  have hsecond :
      (∫ u, ∫ v, max (u : ℝ) v*creditTail L (empiricalError t) (max (u : ℝ) v)^2
        ∂rejectionMeasure t Z ∂rejectionMeasure t Z) ≤
      ∫ u, ∫ v, max (u : ℝ) v*creditTailProbability t L (max (u : ℝ) v)^2
        ∂rejectionMeasure t Z ∂rejectionMeasure t Z := by
    apply integral_mono (integrable_rejectionMeasure t Z _) (integrable_rejectionMeasure t Z _)
    intro u
    apply integral_mono (integrable_rejectionMeasure t Z _) (integrable_rejectionMeasure t Z _)
    intro v
    have hm : max (u : ℝ) v ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨u.property.1.trans (le_max_left _ _),max_le u.property.2 v.property.2⟩
    exact mul_le_mul_of_nonneg_left (hsquare ⟨max (u : ℝ) v,hm⟩) hm.1
  exact add_le_add hfirst hsecond

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditConcentration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma credit_count_bad_change {R : ℕ} (x y : FanEdge R → ℝ) (Z : Finset (Fin R))
    (L : ℕ) (hL : 1 ≤ L) (k : Fin R)
    (hs : ∀ j : Fin R, x (.inl j)=y (.inl j))
    (hb : ∀ j : Fin R, j ≠ k → x (.inr j)=y (.inr j)) :
    |(creditCount x L Z : ℝ)-creditCount y L Z| ≤ 2*L+2 := by
  classical
  have hh : |(creditCount x L Z : ℝ)-creditCount y L Z| ≤
      (intervalCenters R L (L+1) k).card := by
    unfold creditCount
    apply filter_card_change_le
    intro i _ hi
    have hne (j : Fin R) (hj1 : i.val ≤ j.val+L) (hj2 : j.val ≤ i.val+L+1) : j ≠ k := by
      intro he
      subst j
      exact hi (mem_filter.mpr ⟨mem_univ _,hj1,hj2⟩)
    exact creditAt_congr x y Z Z L hL i (fun j _ _ => hs j)
      (fun j h1 h2 => hb j (hne j h1 h2)) (fun _ _ _ => Iff.rfl)
  have hc : ((intervalCenters R L (L+1) k).card : ℝ) ≤ 2*L+2 := by
    exact_mod_cast (show (intervalCenters R L (L+1) k).card ≤ 2*L+2 by
      have h := interval_centers_card R L (L+1) k
      omega)
  exact hh.trans hc

/-- A token transposition changes the actual E¹/E² count by at most 4L+4. -/
theorem credit_count_swap_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (n*q) → ℝ) (Z : Finset (Fin n))
    (L : ℕ) (hL : 1 ≤ L) (a b : Fin (n*q)) :
    |(creditCount (ownedClocks (τ * Equiv.swap a b) t z) L (rejectedPositions (τ * Equiv.swap a b) Z) : ℝ)-
      creditCount (ownedClocks τ t z) L (rejectedPositions τ Z)| ≤ 4*L+4 := by
  classical
  let A := intervalCenters (n*q) L (L+1) a ∪ intervalCenters (n*q) L (L+1) b
  have hh : |(creditCount (ownedClocks (τ * Equiv.swap a b) t z) L (rejectedPositions (τ * Equiv.swap a b) Z) : ℝ)-
      creditCount (ownedClocks τ t z) L (rejectedPositions τ Z)| ≤ A.card := by
    unfold creditCount
    apply filter_card_change_le
    intro i _ hi
    have hne (j : Fin (n*q)) (h1 : i.val ≤ j.val+L) (h2 : j.val ≤ i.val+L+1) : j ≠ a ∧ j ≠ b := by
      constructor
      · intro he
        subst j
        exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩))
      · intro he
        subst j
        exact hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩))
    have ho (j : Fin (n*q)) (h1 : i.val ≤ j.val+L) (h2 : j.val ≤ i.val+L+1) :
        spokeOwner (τ * Equiv.swap a b) j=spokeOwner τ j := by
      have hj := hne j h1 h2
      simp only [spokeOwner,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
    apply creditAt_congr _ _ _ _ L hL i
    · intro j h1 h2
      simp only [ownedClocks,ho j h1 h2]
    · intro j _ _
      rfl
    · intro j h1 h2
      simp only [rejectedPositions,mem_filter,mem_univ,true_and,ho j h1 h2]
  have hc : (A.card : ℝ) ≤ 4*L+4 := by
    have h := (card_union_le (intervalCenters (n*q) L (L+1) a) (intervalCenters (n*q) L (L+1) b)).trans
      (Nat.add_le_add (interval_centers_card (n*q) L (L+1) a) (interval_centers_card (n*q) L (L+1) b))
    exact_mod_cast (show A.card ≤ 4*L+4 by dsimp [A]; omega)
  exact hh.trans hc

lemma credit_count_update_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (n*q) → ℝ) (Z : Finset (Fin n))
    (L : ℕ) (hL : 1 ≤ L) (k : Fin (n*q)) (v : ℝ) :
    |(creditCount (ownedClocks τ t (Function.update z k v)) L (rejectedPositions τ Z) : ℝ)-
      creditCount (ownedClocks τ t z) L (rejectedPositions τ Z)| ≤ 4*L+4 := by
  have hh := credit_count_bad_change (ownedClocks τ t (Function.update z k v)) (ownedClocks τ t z)
    (rejectedPositions τ Z) L hL k (fun _ => rfl) (fun j hj => by simp only [ownedClocks,Function.update_of_ne hj])
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  linarith

/-- Lower-tail concentration of N(Z) for an arbitrary fixed rejected owner
set and arbitrary fixed owner times. The finite-fan mean bound is separate. -/
theorem credit_count_concentration {n q : ℕ} (hR : 1 ≤ n*q) (t : Fin n → ℝ)
    (Z : Finset (Fin n)) (L : ℕ) (hL : 1 ≤ L) (Δ : ℝ) (hΔ : 0 < Δ) :
    permutationProductProbability (n*q) (fun _ => clockLaw) (fun τ z =>
      (creditCount (ownedClocks τ t z) L (rejectedPositions τ Z) : ℝ) ≤
        permutationProductMean (n*q) (fun _ => clockLaw)
          (fun τ z => (creditCount (ownedClocks τ t z) L (rejectedPositions τ Z) : ℝ))-Δ) ≤
      Real.exp (-Δ^2/(4*(n*q : ℕ)*(4*L+4)^2)) := by
  have hm (τ : Equiv.Perm (Fin (n*q))) : Measurable
      (fun z => (creditCount (ownedClocks τ t z) L (rejectedPositions τ Z) : ℝ)) :=
    (creditCount_measurable (n*q) L (rejectedPositions τ Z)).comp
      ((ownedClocks_measurable τ).comp (measurable_const.prodMk measurable_id))
  have hc : (0 : ℝ) < 4*L+4 := by positivity
  have hh := fan_bounded_differences ℝ inferInstance (n*q) hR (fun _ => clockLaw)
    (fun _ => inferInstance) (fun τ z => (creditCount (ownedClocks τ t z) L (rejectedPositions τ Z) : ℝ))
    hm (4*L+4) hc (fun τ a b z => credit_count_swap_change τ t z Z L hL a b)
    (fun τ k z v => credit_count_update_change τ t z Z L hL k v)
  exact (hh.2 Δ hΔ).1

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FiniteProbabilityBounds -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set Finset

lemma permutation_probability_average {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) (E : Equiv.Perm (Fin R) → (Fin R → α) → Prop) :
    permutationProductProbability R μ E =
      ∫ τ : Equiv.Perm (Fin R), (Measure.pi μ).real {z | E τ z}
        ∂finiteUniform (Equiv.Perm (Fin R)) := by
  rw [finiteUniform_integral]
  rfl

lemma permutation_probability_mono {α : Type*} [MeasurableSpace α] (R : ℕ)
    (μ : Fin R → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (E F : Equiv.Perm (Fin R) → (Fin R → α) → Prop)
    (h : ∀ τ z, E τ z → F τ z) :
    permutationProductProbability R μ E ≤ permutationProductProbability R μ F := by
  rw [permutation_probability_average,permutation_probability_average]
  exact integral_mono Integrable.of_finite Integrable.of_finite (fun τ => measureReal_mono (h τ))

/-- Finite union bound in lower-probability form. -/
lemma probability_all_ge {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ι → Set Ω)
    (hE : ∀ i, MeasurableSet (E i)) :
    1-∑ i, μ.real (E i)ᶜ ≤ μ.real {z | ∀ i, z ∈ E i} := by
  have he : {z | ∀ i, z ∈ E i} = (⋃ i, (E i)ᶜ)ᶜ := by ext z; simp
  rw [he,probReal_compl_eq_one_sub (MeasurableSet.iUnion fun i => (hE i).compl)]
  have h := measureReal_iUnion_fintype_le (μ := μ) (fun i => (E i)ᶜ)
  linarith

/-- Union bound over finitely many tests in the permutation-product model. -/
theorem permutation_probability_all_ge {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (R : ℕ) (μ : Fin R → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (E : ι → Equiv.Perm (Fin R) → (Fin R → α) → Prop)
    (hE : ∀ i τ, MeasurableSet {z | E i τ z}) :
    1-∑ i, permutationProductProbability R μ (fun τ z => ¬E i τ z) ≤
      permutationProductProbability R μ (fun τ z => ∀ i, E i τ z) := by
  simp_rw [permutation_probability_average]
  have hh := integral_mono (μ := finiteUniform (Equiv.Perm (Fin R)))
    (f := fun τ => 1-∑ i, (Measure.pi μ).real {z | ¬E i τ z})
    (g := fun τ => (Measure.pi μ).real {z | ∀ i, E i τ z})
    Integrable.of_finite Integrable.of_finite
    (fun τ => probability_all_ge (Measure.pi μ) (fun i => {z | E i τ z}) (fun i => hE i τ))
  rw [integral_sub Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.InventoryDeviation -/
section
namespace SubmodularSecretary.FanBound

/-- The explicit deviation used in the p-point inventory union bound. -/
noncomputable def inventoryDeviation (R L p : ℕ) (ζ : ℝ) : ℝ :=
  8*L*Real.sqrt ((R : ℝ)*Real.log (p/ζ))

lemma inventory_deviation_pos (R L p : ℕ) (hR : 1 ≤ R) (hL : 1 ≤ L) (hp : 1 ≤ p)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) : 0 < inventoryDeviation R L p ζ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hratio : (1 : ℝ) < p/ζ := (lt_div_iff₀ hζ).mpr (by linarith)
  have hl := Real.log_pos hratio
  have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  unfold inventoryDeviation
  positivity

/-- Substituting the paper's inventory deviation makes the one-point tail
exactly ζ/p, so the p-point union bound loses at most ζ. -/
theorem inventory_deviation_tail (R L p : ℕ) (hR : 1 ≤ R) (hL : 1 ≤ L) (hp : 1 ≤ p)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    Real.exp (-(inventoryDeviation R L p ζ)^2/(4*R*(4*L)^2)) = ζ/p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hratio : (1 : ℝ) < p/ζ := (lt_div_iff₀ hζ).mpr (by linarith)
  have hl := Real.log_pos hratio
  have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hx : 0 ≤ (R : ℝ)*Real.log (p/ζ) := mul_nonneg hRr.le hl.le
  have hs := Real.sq_sqrt hx
  have he : -(inventoryDeviation R L p ζ)^2/(4*R*(4*L)^2) = -Real.log (p/ζ) := by
    unfold inventoryDeviation
    apply (div_eq_iff (by positivity : (4 : ℝ)*R*(4*L)^2 ≠ 0)).mpr
    nlinarith
  rw [he,Real.exp_neg,Real.exp_log (by positivity : (0 : ℝ) < p/ζ)]
  simp only [inv_div]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditUniformConcentration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The simultaneous concentration step in `bh:credit`: one event controls
N(Z) relative to its conditional mean for every rejected owner set, even if
that set is chosen after seeing the entire run. -/
theorem credit_count_uniform_concentration {n q : ℕ} (hR : 1 ≤ n*q)
    (t : Fin n → ℝ) (L : ℕ) (hL : 1 ≤ L) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockLaw) (fun τ z =>
      ∀ Z : Finset (Fin n),
        permutationProductMean (n*q) (fun _ => clockLaw)
          (fun τ z => (creditCount (ownedClocks τ t z) L (rejectedPositions τ Z) : ℝ))-
          inventoryDeviation (n*q) (L+1) (2^n) ζ ≤
        creditCount (ownedClocks τ t z) L (rejectedPositions τ Z)) := by
  let Δ := inventoryDeviation (n*q) (L+1) (2^n) ζ
  let N (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) (z : Fin (n*q) → ℝ) : ℝ :=
    creditCount (ownedClocks τ t z) L (rejectedPositions τ Z)
  let G (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) (z : Fin (n*q) → ℝ) : Prop :=
    permutationProductMean (n*q) (fun _ => clockLaw) (N Z)-Δ ≤ N Z τ z
  have hpow : 1 ≤ 2^n := Nat.one_le_pow n 2 (by omega)
  have hΔ : 0 < Δ := inventory_deviation_pos (n*q) (L+1) (2^n) hR (by omega) hpow hζ hζ1
  have hG (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) : MeasurableSet {z | G Z τ z} := by
    apply measurableSet_le measurable_const
    exact (creditCount_measurable (n*q) L (rejectedPositions τ Z)).comp
      ((ownedClocks_measurable τ).comp
        (show Measurable (fun z : Fin (n*q) → ℝ => (t,z)) from measurable_const.prodMk measurable_id))
  have htail (Z : Finset (Fin n)) : permutationProductProbability (n*q) (fun _ => clockLaw)
      (fun τ z => ¬G Z τ z) ≤ ζ/(2^n : ℕ) := by
    have hh := credit_count_concentration hR t Z L hL Δ hΔ
    have hc : (4 : ℝ)*L+4=4*(L+1 : ℕ) := by push_cast; ring
    rw [hc,inventory_deviation_tail (n*q) (L+1) (2^n) hR (by omega) hpow hζ hζ1] at hh
    apply le_trans _ hh
    apply permutation_probability_mono
    intro τ z hz
    exact le_of_lt (lt_of_not_ge hz)
  have hsum : (∑ Z : Finset (Fin n), permutationProductProbability (n*q) (fun _ => clockLaw)
      (fun τ z => ¬G Z τ z)) ≤ ζ := by
    have hh := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) (fun Z _ => htail Z)
    have hp : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
    simpa only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hp] using hh
  have hh := permutation_probability_all_ge (n*q) (fun _ => clockLaw) G hG
  change 1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockLaw) (fun τ z => ∀ Z, G Z τ z)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditDeviation -/
section
namespace SubmodularSecretary.FanBound

/-- Convert the 2^n-set union-bound deviation to the paper's normalized
rank-credit error, including the exact 8L+8 coefficient. -/
theorem credit_deviation_eq (R n L : ℕ) (hR : 1 ≤ R) {ζ : ℝ} (hζ : 0 < ζ) :
    inventoryDeviation R (L+1) (2^n) ζ =
      (R : ℝ)*(8*L+8)*Real.sqrt (((n : ℝ)*Real.log 2+Real.log (1/ζ))/R) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hlog : Real.log (((2^n : ℕ) : ℝ)/ζ) =
      (n : ℝ)*Real.log 2+Real.log (1/ζ) := by
    push_cast
    rw [Real.log_div (by positivity) hζ.ne',Real.log_pow,one_div,Real.log_inv]
    ring
  have hs (A : ℝ) : Real.sqrt ((R : ℝ)*A) = R*Real.sqrt (A/R) := by
    calc
      _ = Real.sqrt ((R : ℝ)^2*(A/R)) := by congr 1; field_simp
      _ = Real.sqrt ((R : ℝ)^2)*Real.sqrt (A/R) := Real.sqrt_mul (sq_nonneg _) _
      _ = _ := by rw [Real.sqrt_sq hRr.le]
  unfold inventoryDeviation
  rw [hlog,hs]
  push_cast
  ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditAssembly -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- W6 conditional mean estimate in `bh:credit`, proved by
`fan_credit_count_mean` in `Credit.lean`. This is not a Transfer/W2 assumption. -/
def FanCreditCountMean : Prop := ∀ n q L : ℕ, 1 ≤ n → 1 ≤ q → 1 ≤ L →
  ∀ (t : Fin n → FanTime) (Z : Finset (Fin n)),
    (n*q : ℝ)*(rankCredit (rejectionMeasure t Z)-4*L*empiricalError t-4*(1/4 : ℝ)^L)-
      (2*L+2 : ℝ)^2 ≤
    permutationProductMean (n*q) (fun _ => clockLaw)
      (fun τ z => (creditCount (ownedClocks τ (fun a => t a) z) L (rejectedPositions τ Z) : ℝ))

/-- Conditional assembly of `bh:credit` from its W6 finite-fan mean estimate. Deterministic rank loss, measurability, concentration,
the union over all rejected sets, and error normalization are proved here.
This supporting theorem does not by itself prove `FanRankCredit`. -/
theorem fan_rank_credit_of_mean (hmean : FanCreditCountMean) : FanRankCredit := by
  intro n q L hn hq hL ζ hζ hζ1 t
  have hR : 1 ≤ n*q := Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
  have hRr : (0 : ℝ) < n*q := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hp := credit_count_uniform_concentration hR (fun a => (t a : ℝ)) L hL hζ hζ1
  change 1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockLaw) _
  apply hp.trans
  apply permutation_probability_mono
  intro τ z hgood Z
  have hm := hmean n q L hn hq hL t Z
  have hg := hgood Z
  have hr := owned_credit_count_rank_bound τ (ownedClocks τ (fun a => t a) z) L Z
  have hΔ := credit_deviation_eq (n*q) n L hR hζ
  simp only [Nat.cast_mul] at hΔ
  rw [hΔ] at hg
  have hdiv : (n*q : ℝ)*((2*L+2 : ℝ)^2/(n*q)) = (2*L+2 : ℝ)^2 :=
    mul_div_cancel₀ _ hRr.ne'
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CreditMeanBridge -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma sum_lower_with_margins (R A B : ℕ) (p : Fin R → ℝ) (b : ℝ) (hb : b ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hi : ∀ i, A ≤ i.val → i.val+B < R → b ≤ p i) :
    (R : ℝ)*b-(A+B) ≤ ∑ i, p i := by
  classical
  have hh : (∑ i : Fin R, (b-if ¬(A ≤ i.val ∧ i.val+B < R) then (1 : ℝ) else 0)) ≤
      ∑ i, p i := by
    apply sum_le_sum
    intro i _
    by_cases h : A ≤ i.val ∧ i.val+B < R
    · simpa [h] using hi i h.1 h.2
    · simp only [h,not_false_eq_true,ite_true]
      linarith [hp i]
  rw [sum_sub_distrib] at hh
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole] at hh
  have hc : ((univ.filter (fun i : Fin R => ¬(A ≤ i.val ∧ i.val+B < R))).card : ℝ) ≤ A+B := by
    exact_mod_cast boundary_count_margins R A B
  linarith

/-- Identification of the independent finite-fan E¹/E² event
with its canonical comparison probabilities. The margin includes one unused
rightmost clock, whose boundary cost is absorbed in (2L+2)². Proved by `independent_credit_lower` in `CreditIndependent.lean`. -/
def FanIndependentCreditLower : Prop := ∀ (n R L : ℕ) [NeZero n], 1 ≤ L →
  ∀ (t : Fin n → FanTime) (Z : Finset (Fin n)) (i : Fin R),
    L ≤ i.val → i.val+L+2 < R →
      independentRankCredit t Z L ≤ independentCreditProbability t Z L i

/-- The sampling and boundary steps of the rank-credit mean bound. This
supporting reduction isolates the independent-event identification;
it is not an assumption delegated to Transfer. -/
theorem credit_mean_of_independent_lower (hlocal : FanIndependentCreditLower) : FanCreditCountMean := by
  intro n q L hn hq hL t Z
  let : NeZero n := ⟨by omega⟩
  let : NeZero q := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  have hRr : (0 : ℝ) < n*q := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  let b := rankCredit (rejectionMeasure t Z)-4*L*empiricalError t-4*(1/4 : ℝ)^L-
    (2*L+2 : ℝ)^2/(2*(n*q : ℕ))
  have hε := (empirical_error_cdf hn0 t).1
  have hb : b ≤ 1 := by
    have hg := (rankCredit_bounds hn0 t Z).2
    have he : 0 ≤ 4*(L : ℝ)*empiricalError t := by positivity
    have ht : 0 ≤ 4*(1/4 : ℝ)^L := by positivity
    have hc : 0 ≤ (2*L+2 : ℝ)^2/(2*(n*q : ℕ)) := by positivity
    dsimp [b]
    linarith
  have hp (i : Fin (n*q)) : 0 ≤ finiteCreditProbability t Z L i :=
    integral_nonneg (fun _ => measureReal_nonneg)
  have hi (i : Fin (n*q)) (hil : L ≤ i.val) (hir : i.val+(L+2) < n*q) :
      b ≤ finiteCreditProbability t Z L i := by
    have hs := finite_credit_sampling_error t Z hL i hil (by omega)
    have hc := hlocal n (n*q) L hL t Z i hil (by omega)
    have ha := independent_rank_credit_lower t Z L
    dsimp [b]
    linarith [(abs_le.mp hs).1]
  have hh := sum_lower_with_margins (n*q) L (L+2) (finiteCreditProbability t Z L) b hb hp hi
  rw [← credit_count_mean_sum] at hh
  have hcancel : (n*q : ℝ)*((2*L+2 : ℝ)^2/(2*(n*q : ℕ))) = (2*L+2 : ℝ)^2/2 := by
    push_cast
    field_simp
    <;> ring
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  dsimp [b] at hh
  push_cast at hh hcancel
  nlinarith [sq_nonneg (L : ℝ)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditCostMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set
attribute [local instance] Classical.propDecidable

lemma integral_event_indicator {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (P : α → Prop) [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    (∫ x, if P x then (1 : ℝ) else 0 ∂μ) = μ.real {x | P x} := by
  have he : (fun x => if P x then (1 : ℝ) else 0) = {x | P x}.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases h : P x <;> simp [h]
  rw [he]
  exact integral_indicator_one hP

lemma uniform_early_indicator_mean {R : ℕ} (i : Fin R) (u : FanTime) :
    (∫ z, if z i < (u : ℝ) then (1 : ℝ) else 0 ∂uniformClocks R) = u := by
  rw [integral_event_indicator _ _ (measurableSet_lt (measurable_pi_apply i) measurable_const)]
  have h := congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin R => clockLaw) i).measure_preimage
    measurableSet_Iio.nullMeasurableSet (s := Iio (u : ℝ)))
  change (uniformClocks R).real {z | z i < (u : ℝ)} = clockLaw.real (Iio (u : ℝ)) at h
  rw [h,clockLaw_Iio u.property]

lemma blockEarlyCost_mean {M n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (o : Fin M → Fin n) (p : Fin M) :
    (∫ z, blockEarlyCost t Z o z p ∂uniformClocks (12*M)) =
      if o p ∈ Z then 11*(t (o p) : ℝ) else 0 := by
  unfold blockEarlyCost
  split_ifs with h
  · rw [integral_finsetSum]
    · simp only [uniform_early_indicator_mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    · intro r _
      exact (integrable_const (1 : ℝ)).indicator
        (measurableSet_lt (measurable_pi_apply _) measurable_const)
  · simp

lemma owner_sum {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (f : Fin n → ℝ) :
    (∑ p, f (spokeOwner τ p)) = q*∑ a, f a := by
  have h := Equiv.sum_comp (τ.trans finProdFinEquiv.symm) (fun x : Fin n × Fin q => f x.1)
  simpa only [Equiv.trans_apply,spokeOwner,Fintype.sum_prod_type,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum] using h

lemma boundaryRightCost_mean {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), ∫ z, boundaryRightCost t Z (spokeOwner τ) z p
      ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have he (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, boundaryRightCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) =
      independentBoundaryTest t Z p hp hn (fun i => spokeOwner τ (boundaryOwnerPositions p hp hn i)) := by
    simp only [boundaryRightCost,dif_pos (show 2 ≤ p.val ∧ p.val+1 < n*q from ⟨hp,hn⟩)]
    unfold independentBoundaryTest
    simp only [show boundaryOwnerPositions p hp hn 0 = p by simp [boundaryOwnerPositions],
      boundaryOwnerWindow_positions]
    apply integral_event_indicator
    exact (MeasurableSet.const _).inter ((boundaryAllowance_measurable t _).preimage
        ((conditionalSwitch_measurable _ measurableSet_Iio).comp
          (by unfold boundaryOwnerWindow boundaryRightPath boundaryLeftPath; fun_prop)))
  simp_rw [he]
  exact placed_boundary_mean_bound t Z p hp hn

lemma boundaryLeftCost_mean {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q))
    (hp : 2 ≤ p.val) (hn : p.val+1 < n*q) :
    (∫ τ : Equiv.Perm (Fin (n*q)), ∫ z, boundaryLeftCost t Z (spokeOwner τ) z p
      ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
    (∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
      ∂finiteUniform (Fin n))+8/(n*q : ℕ) := by
  have he (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) =
      independentLeftBoundaryTest t Z p hp hn (fun i => spokeOwner τ (boundaryLeftOwnerPositions p hp hn i)) := by
    simp only [boundaryLeftCost,dif_pos (show 2 ≤ p.val ∧ p.val+1 < n*q from ⟨hp,hn⟩)]
    unfold independentLeftBoundaryTest
    simp only [show boundaryLeftOwnerPositions p hp hn 0 = previousBlock p by simp [boundaryLeftOwnerPositions],
      boundaryLeftOwnerWindow_positions]
    apply integral_event_indicator
    exact (MeasurableSet.const _).inter ((boundaryAllowance_measurable t _).preimage
        ((conditionalSwitch_measurable _ measurableSet_Iio).comp
          (by unfold boundaryLeftOwnerWindow boundaryRightPath boundaryLeftPath; fun_prop)))
  simp_rw [he]
  exact placed_boundary_left_mean_bound t Z p hp hn

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ClockSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory

/-- Selecting distinct coordinates from independent uniform clocks gives
exactly the independent uniform product law on the selected coordinates. -/
theorem clock_sampling_law {n L : ℕ} (f : Fin L → Fin n) (hf : Function.Injective f) :
    (clockCube n).map (fun z i => z (f i)) = clockCube L := by
  have hind : iIndepFun (fun i : Fin n => fun z : Fin n → ℝ => z i) (clockCube n) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hsub := iIndepFun.precomp hf hind
  have hm := iIndepFun.map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable) hsub
  have he (i : Fin L) : (clockCube n).map (fun z : Fin n → ℝ => z (f i)) = clockLaw :=
    (measurePreserving_eval (fun _ : Fin n => clockLaw) (f i)).map_eq
  refine hm.trans ?_
  unfold clockCube
  congr 1
  funext i
  exact he i

/-- For any fixed placement with distinct sampled owners, their arrival
clocks have the independent uniform law. This supplies the distributional
part of the owner-distinctness argument without conditioning on algorithmic
choices or on the clocks themselves. -/
theorem distinct_owner_clock_law {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (positions : Fin L → Fin (n*q)) (howners : Function.Injective (fun i => spokeOwner τ (positions i))) :
    (clockCube n).map (fun z i => z (spokeOwner τ (positions i))) = clockCube L :=
  clock_sampling_law _ howners

/-- Independent sampling on the owner and carrier coordinates preserves
independence between the two selected clock vectors. -/
theorem owner_carrier_sampling_law {n q L K : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (spokes : Fin L → Fin (n*q)) (bad : Fin K → Fin (n*q))
    (hsp : Function.Injective (fun i => spokeOwner τ (spokes i))) (hb : Function.Injective bad) :
    ((clockCube n).prod (clockCube (n*q))).map
      (fun z => ((fun i => z.1 (spokeOwner τ (spokes i))),(fun i => z.2 (bad i)))) =
        (clockCube L).prod (clockCube K) := by
  change ((clockCube n).prod (clockCube (n*q))).map
    (Prod.map (fun z i => z (spokeOwner τ (spokes i))) (fun z i => z (bad i))) = _
  rw [← Measure.map_prod_map (clockCube n) (clockCube (n*q))
    (f := fun z i => z (spokeOwner τ (spokes i))) (g := fun z i => z (bad i))
    (by fun_prop) (by fun_prop)]
  rw [distinct_owner_clock_law τ spokes hsp,clock_sampling_law bad hb]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPool -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Selected blocks whose two boundary clocks are later than s. Boundary
indices are consecutive, so adjacent blocks may share one clock. -/
noncomputable def latePairCount {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (M+1) → ℝ) : ℕ := by
  classical
  exact (P.filter (fun p => s < z p.castSucc ∧ s < z p.succ)).card

lemma latePairCount_measurable {M : ℕ} (P : Finset (Fin M)) (s : ℝ) :
    Measurable (fun z => (latePairCount P s z : ℝ)) := by
  classical
  have hm : Measurable (fun z : Fin (M+1) → ℝ => P.filter (fun p => s < z p.castSucc ∧ s < z p.succ)) := by
    apply measurable_finset_iff.mpr
    intro p
    apply measurableSet_setOfPred.mp
    simp only [mem_filter]
    exact (MeasurableSet.const _).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply _)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _)))
  exact (measurable_of_finite (fun T : Finset (Fin M) => (T.card : ℝ))).comp hm

lemma latePairCount_bounds {M : ℕ} (P : Finset (Fin M)) (s : ℝ) (z : Fin (M+1) → ℝ) :
    0 ≤ (latePairCount P s z : ℝ) ∧ (latePairCount P s z : ℝ) ≤ P.card := by
  classical
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast card_filter_le P (fun p => s < z p.castSucc ∧ s < z p.succ)⟩

lemma latePairCount_integrable {M : ℕ} (P : Finset (Fin M)) (s : ℝ) :
    Integrable (fun z => (latePairCount P s z : ℝ)) (uniformClocks (M+1)) := by
  apply Integrable.mono' (integrable_const (P.card : ℝ)) (latePairCount_measurable P s).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (latePairCount_bounds P s z).1]
  exact (latePairCount_bounds P s z).2

lemma uniform_late_pair_probability {M : ℕ} (p : Fin M) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (uniformClocks (M+1)).real {z | s < z p.castSucc ∧ s < z p.succ} = (1-s)^2 := by
  let f : Fin 2 → Fin (M+1) := ![p.castSucc,p.succ]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
    all_goals have hv := congrArg Fin.val hij; simp only [Fin.val_castSucc,Fin.val_succ] at hv; omega
  have hselect : MeasurePreserving (fun z : Fin (M+1) → ℝ => fun i => z (f i))
      (uniformClocks (M+1)) (clockCube 2) := ⟨by fun_prop,clock_sampling_law f hf⟩
  have hpair : MeasurePreserving (fun z : Fin (M+1) → ℝ => (z p.castSucc,z p.succ))
      (uniformClocks (M+1)) (clockLaw.prod clockLaw) := by
    simpa [Function.comp_def,f] using (measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw)).comp hselect
  have hh := congrArg ENNReal.toReal (hpair.measure_preimage
    (s := Set.Ioi s ×ˢ Set.Ioi s) (measurableSet_Ioi.prod measurableSet_Ioi).nullMeasurableSet)
  change (uniformClocks (M+1)).real {z | s < z p.castSucc ∧ s < z p.succ} =
    (clockLaw.prod clockLaw).real (Set.Ioi s ×ˢ Set.Ioi s) at hh
  rw [hh,measureReal_prod_prod,clockLaw_Ioi hs]
  ring

/-- Exact conditional mean of the isolated-block pool used in `bu3:joint`.
Shared boundaries do not alter the mean; no false independence of adjacent
blocks is assumed. -/
theorem late_pair_count_mean {M : ℕ} (P : Finset (Fin M)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z, (latePairCount P s z : ℝ) ∂uniformClocks (M+1)) = P.card*(1-s)^2 := by
  classical
  have he (z : Fin (M+1) → ℝ) : (latePairCount P s z : ℝ) =
      ∑ p ∈ P, if s < z p.castSucc ∧ s < z p.succ then (1 : ℝ) else 0 := by
    simp [latePairCount]
  have hm (p : Fin M) : MeasurableSet {z : Fin (M+1) → ℝ | s < z p.castSucc ∧ s < z p.succ} :=
    (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply _))
  have hi (p : Fin M) : Integrable (fun z : Fin (M+1) → ℝ =>
      if s < z p.castSucc ∧ s < z p.succ then (1 : ℝ) else 0) (uniformClocks (M+1)) :=
    by
      apply Integrable.mono' (integrable_const (1 : ℝ))
        ((measurable_const.ite (hm p) measurable_const).aestronglyMeasurable)
      filter_upwards [] with z
      split <;> norm_num
  simp_rw [he]
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integral_event_indicator _ _ (hm _),uniform_late_pair_probability _ hs]
  simp

/-- At most two adjacent-block indicators change when one boundary clock
changes. This includes all shared-boundary dependence explicitly. -/
theorem late_pair_count_update {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (M+1) → ℝ) (i : Fin (M+1)) (u : ℝ) :
    |(latePairCount P s (Function.update z i u) : ℝ)-latePairCount P s z| ≤ 2 := by
  classical
  let L := P.filter (fun p => p.castSucc=i)
  let R := P.filter (fun p => p.succ=i)
  have hL : L.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    exact Fin.castSucc_injective M ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hR : R.card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    exact Fin.succ_injective M ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  have hh : |(latePairCount P s (Function.update z i u) : ℝ)-latePairCount P s z| ≤ (L ∪ R).card := by
    apply filter_card_change_le
    intro p hp hpA
    have hl : p.castSucc ≠ i := by intro h; exact hpA (mem_union_left _ (mem_filter.mpr ⟨hp,h⟩))
    have hr : p.succ ≠ i := by intro h; exact hpA (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    rw [Function.update_of_ne hl,Function.update_of_ne hr]
  have hc : (L ∪ R).card ≤ 2 := (card_union_le _ _).trans (by omega)
  exact hh.trans (by exact_mod_cast hc)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SupportedBoundedDifferences -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Finset

/-- Bounded differences charged only to coordinates on which a function
depends. This avoids a population-size loss for a small isolated-block pool. -/
theorem supported_bounded_changes_subgaussian {R : ℕ}
    (A : Finset (Fin R)) (f : (Fin R → ℝ) → ℝ) (hm : Measurable f)
    (hsupport : ∀ x y, (∀ i ∈ A, x i=y i) → f x=f y)
    (c : ℝ≥0) (hc : ∀ i z u, |f (Function.update z i u)-f z| ≤ c) :
    HasSubgaussianMGF (fun z => f z-∫ x, f x ∂uniformClocks R)
      (A.card*(c/2)^2) (uniformClocks R) := by
  classical
  let e : Fin A.card ≃ A := by simpa using (Fintype.equivFin A).symm
  let g : Fin A.card → Fin R := fun k => (e k).val
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  let lift : (Fin A.card → ℝ) → Fin R → ℝ := fun y i =>
    if hi : i ∈ A then y (e.symm ⟨i,hi⟩) else 0
  have hlm : Measurable lift := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ A
    · simpa [lift,hi] using (measurable_pi_apply (e.symm ⟨i,hi⟩))
    · simp only [lift,hi,dite_false]
      exact measurable_const
  have hlu (y : Fin A.card → ℝ) (k : Fin A.card) (u : ℝ) :
      lift (Function.update y k u) = Function.update (lift y) (g k) u := by
    funext i
    by_cases hi : i ∈ A
    · have he : e.symm ⟨i,hi⟩ = k ↔ i=g k := by
        constructor
        · intro h
          have hh := congrArg (fun v => (e v).val) h
          simpa [g] using hh
        · intro h
          have hh : (⟨i,hi⟩ : A) = e k := Subtype.ext h
          rw [hh,Equiv.symm_apply_apply]
      simp only [lift,hi,dite_true,Function.update_apply,he]
    · have hne : i ≠ g k := by intro h; exact hi (h ▸ (e k).property)
      simp [lift,hi,Function.update_of_ne hne]
  have hcomp (z : Fin R → ℝ) : f (lift (fun k => z (g k))) = f z := by
    apply hsupport
    intro i hi
    simp [lift,hi,g]
  have hp : MeasurePreserving (fun z : Fin R → ℝ => fun k => z (g k))
      (uniformClocks R) (uniformClocks A.card) := ⟨by fun_prop,clock_sampling_law g hg⟩
  have hmean : (∫ y, f (lift y) ∂uniformClocks A.card) = ∫ z, f z ∂uniformClocks R := by
    have hml : Measurable (fun y => f (lift y)) := hm.comp hlm
    rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hml.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [] with z
    exact hcomp z
  have hsg := product_bounded_changes_subgaussian A.card (fun _ => clockLaw) (fun _ => inferInstance)
    (fun y => f (lift y)) (hm.comp hlm) c (fun k y u => by rw [hlu]; exact hc _ _ _)
  change HasSubgaussianMGF (fun y => f (lift y)-∫ y, f (lift y) ∂uniformClocks A.card)
    (A.card*(c/2)^2) (uniformClocks A.card) at hsg
  rw [hmean,← hp.map_eq] at hsg
  have hh := hsg.of_map hp.measurable.aemeasurable
  simpa only [Function.comp_def,hcomp] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProbabilityExpectation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- A high-probability lower bound gives an expectation bound even when the
quantity tested is selected using all the randomness. The loss on failure is
controlled by the upper bound on f and nonnegativity of g. -/
theorem expectation_of_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hmf : Measurable f) (hmg : Measurable g)
    {C e ζ : ℝ} (hC : 0 ≤ C) (he : 0 ≤ e)
    (hfC : ∀ ω, f ω ≤ C) (hg0 : ∀ ω, 0 ≤ g ω)
    (hp : 1-ζ ≤ μ.real {ω | f ω-e ≤ g ω}) :
    (∫ ω, f ω ∂μ)-e-C*ζ ≤ ∫ ω, g ω ∂μ := by
  classical
  let G := {ω | f ω-e ≤ g ω}
  have hG : MeasurableSet G := measurableSet_le (hmf.sub_const e) hmg
  have hbad : μ.real Gᶜ ≤ ζ := by
    rw [probReal_compl_eq_one_sub hG]
    linarith
  have hi : Integrable (Gᶜ.indicator (fun _ => C)) μ := (integrable_const C).indicator hG.compl
  have hb : ∀ ω, f ω-g ω ≤ e+Gᶜ.indicator (fun _ => C) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [indicator_of_notMem (notMem_compl_iff.mpr hω),add_zero]
      change f ω-e ≤ g ω at hω
      linarith
    · rw [indicator_of_mem hω]
      linarith [hfC ω,hg0 ω]
  have hh := integral_mono (hf.sub hg) ((integrable_const e).add hi) hb
  change (∫ ω, f ω-g ω ∂μ) ≤ ∫ ω, e+Gᶜ.indicator (fun _ => C) ω ∂μ at hh
  rw [integral_sub hf hg,integral_add (integrable_const e) hi,integral_const,
    probReal_univ,one_smul,integral_indicator hG.compl,integral_const,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_left hbad hC]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProbabilityUpperExpectation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- An upper-tail event controls the expected positive excess of a bounded
variable. The center b need only be nonnegative, and the threshold Δ is explicit. -/
theorem positive_excess_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    {C b Δ ζ : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (hXC : ∀ ω, X ω ≤ C) (hp : 1-ζ ≤ μ.real {ω | X ω ≤ b+Δ}) :
    (∫ ω, max (X ω-b) 0 ∂μ) ≤ Δ+C*ζ := by
  let Y := fun ω => max (X ω-b) 0
  have hmY : Measurable Y := (hX.sub_const b).max measurable_const
  have hY (ω) : 0 ≤ Y ω ∧ Y ω ≤ C := by
    exact ⟨le_max_right _ _,max_le (by linarith [hXC ω]) hC⟩
  have hiY : Integrable Y μ := Integrable.of_mem_Icc 0 C hmY.aemeasurable
    (Filter.Eventually.of_forall hY)
  have hprob : 1-ζ ≤ μ.real {ω | C-Δ ≤ C-Y ω} := by
    apply hp.trans
    apply measureReal_mono (μ := μ) (h₂ := measure_ne_top _ _)
    intro ω hω
    change X ω ≤ b+Δ at hω
    change C-Δ ≤ C-Y ω
    have hh : Y ω ≤ Δ := max_le (by linarith) hΔ
    linarith
  have hh := expectation_of_probability μ (integrable_const C)
    ((integrable_const C).sub hiY) measurable_const (measurable_const.sub hmY)
    hC hΔ (fun _ => le_rfl) (fun ω => sub_nonneg.mpr (hY ω).2) hprob
  change (∫ _ : Ω, C ∂μ)-Δ-C*ζ ≤ ∫ ω, C-Y ω ∂μ at hh
  rw [integral_sub (f := fun _ : Ω => C) (g := Y) (integrable_const C) hiY] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  change (∫ ω, Y ω ∂μ) ≤ Δ+C*ζ
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolConcentration -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Finset

/-- The isolated-block count has variance proxy at most twice the selected
pool size, irrespective of the ambient fan size. Adjacent blocks can be
dependent; at most two indicators use each independent boundary clock. -/
theorem late_pair_count_subgaussian {M : ℕ} (P : Finset (Fin M)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun z => (latePairCount P s z : ℝ)-P.card*(1-s)^2)
      (2*P.card) (uniformClocks (M+1)) := by
  classical
  let A := P.image Fin.castSucc ∪ P.image Fin.succ
  have hc : A.card ≤ 2*P.card := by
    have h₁ := card_image_le (s := P) (f := Fin.castSucc)
    have h₂ := card_image_le (s := P) (f := Fin.succ)
    exact (card_union_le _ _).trans (by omega)
  have hsupport (x y : Fin (M+1) → ℝ) (hxy : ∀ i ∈ A, x i=y i) : latePairCount P s x=latePairCount P s y := by
    unfold latePairCount
    congr 1
    apply filter_congr
    intro p hp
    rw [hxy p.castSucc (mem_union_left _ (mem_image.mpr ⟨p,hp,rfl⟩)),
      hxy p.succ (mem_union_right _ (mem_image.mpr ⟨p,hp,rfl⟩))]
  have hh := supported_bounded_changes_subgaussian A (fun z => (latePairCount P s z : ℝ))
    (latePairCount_measurable P s) (fun x y hxy => by rw [hsupport x y hxy]) 2
    (fun i z u => late_pair_count_update P s z i u)
  rw [late_pair_count_mean P hs] at hh
  norm_num only [div_self (by norm_num : (2 : ℝ≥0) ≠ 0),one_pow,mul_one] at hh
  exact subgaussian_mono_parameter hh (by exact_mod_cast hc)

/-- Two-sided isolated-pool fluctuation bound. -/
theorem late_pair_count_tail {M : ℕ} (P : Finset (Fin M)) {s Δ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hΔ : 0 ≤ Δ) :
    (uniformClocks (M+1)).real {z | Δ < |(latePairCount P s z : ℝ)-P.card*(1-s)^2|} ≤
      2*Real.exp (-Δ^2/(4*P.card)) := by
  have hsg := late_pair_count_subgaussian P hs
  have hu := hsg.measure_ge_le hΔ
  have hl := hsg.neg.measure_ge_le hΔ
  have hsub : {z | Δ < |(latePairCount P s z : ℝ)-P.card*(1-s)^2|} ⊆
      {z | Δ ≤ (latePairCount P s z : ℝ)-P.card*(1-s)^2} ∪
      {z | Δ ≤ -((latePairCount P s z : ℝ)-P.card*(1-s)^2)} := by
    intro z hz
    change Δ < |(latePairCount P s z : ℝ)-P.card*(1-s)^2| at hz
    by_cases h : 0 ≤ (latePairCount P s z : ℝ)-P.card*(1-s)^2
    · exact Or.inl (by rw [abs_of_nonneg h] at hz; exact hz.le)
    · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at hz; exact hz.le)
  have hh := (measureReal_mono (μ := uniformClocks (M+1)) (h₂ := measure_ne_top _ _) hsub).trans
    (measureReal_union_le _ _)
  have hc : (2*((2*P.card : ℝ≥0) : ℝ)) = 4*(P.card : ℝ) := by push_cast; ring
  rw [hc] at hu hl
  simp only [Pi.neg_apply] at hl
  linarith

/-- Conditional expected absolute error for the isolated-block pool. For
|P|≤q this is o(q), by taking Δ=εq and then q→∞. The finite constants are
less sharp than the paper's variance argument, but the dependence is on q,
not on the total number of blocks. -/
theorem late_pair_count_absolute_error {M : ℕ} (P : Finset (Fin M)) {s Δ : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hΔ : 0 ≤ Δ) :
    (∫ z, |(latePairCount P s z : ℝ)-P.card*(1-s)^2| ∂uniformClocks (M+1)) ≤
      Δ+2*P.card*Real.exp (-Δ^2/(4*P.card)) := by
  let Y := fun z : Fin (M+1) → ℝ => |(latePairCount P s z : ℝ)-P.card*(1-s)^2|
  have hm : Measurable Y := ((latePairCount_measurable P s).sub measurable_const).abs
  have hb (z) : Y z ≤ P.card := by
    have hh := latePairCount_bounds P s z
    have ht : 0 ≤ (1-s)^2 ∧ (1-s)^2 ≤ 1 := ⟨sq_nonneg _,by nlinarith [hs.1,hs.2]⟩
    have hC := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)
    dsimp [Y]
    rw [abs_le]
    constructor <;> nlinarith
  have hp : 1-2*Real.exp (-Δ^2/(4*P.card)) ≤
      (uniformClocks (M+1)).real {z | Y z ≤ 0+Δ} := by
    have hbad := late_pair_count_tail P hs hΔ
    have hset : {z | Δ < |(latePairCount P s z : ℝ)-P.card*(1-s)^2|} = {z | Y z ≤ 0+Δ}ᶜ := by
      ext z
      simp [Y]
    rw [hset,probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)] at hbad
    linarith
  have hh := positive_excess_expectation (uniformClocks (M+1)) Y hm (Nat.cast_nonneg P.card)
    (b := 0) (by norm_num) hΔ hb hp
  dsimp [Y] at hh
  simp only [sub_zero, max_eq_left (abs_nonneg (α := ℝ) _)] at hh
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolExpected -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The late-boundary-pair population error is o(q), uniformly in the
ambient fan, any selected pool of at most q blocks, and the owner time.
This is the clock-fluctuation component of `bu3:joint`. -/
theorem late_pair_count_expected : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ M : ℕ, ∀ P : Finset (Fin M), P.card ≤ q →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      (∫ z, |(latePairCount P s z : ℝ)-P.card*(1-s)^2| ∂uniformClocks (M+1)) ≤ q*ε := by
  intro ε hε
  let C := ε^2/16
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Q,hQ⟩ := exists_nat_ge (4/(C*ε))
  refine ⟨max 1 Q,le_max_left _ _,?_⟩
  intro q hq M P hP s hs
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hQq : (Q : ℝ) ≤ q := by exact_mod_cast (le_max_right 1 Q).trans hq
  have hscale := (div_le_iff₀ (mul_pos hC hε)).mp (hQ.trans hQq)
  by_cases hP0 : P.card=0
  · have hPe : P=∅ := card_eq_zero.mp hP0
    subst P
    simp only [latePairCount,filter_empty,card_empty,Nat.cast_zero,zero_mul,sub_self,abs_zero,integral_zero]
    positivity
  have hPr : (0 : ℝ) < P.card := by exact_mod_cast (Nat.pos_of_ne_zero hP0)
  have hPq : (P.card : ℝ) ≤ q := by exact_mod_cast hP
  let Δ := (q : ℝ)*ε/2
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hexp : Real.exp (-(C*q)) ≤ ε/4 := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos (C*q))).mpr
    have he := Real.add_one_le_exp (C*q)
    nlinarith
  have hratio : C*q ≤ Δ^2/(4*P.card) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4*P.card)).mpr
    have hh := mul_le_mul_of_nonneg_left hPq (show 0 ≤ (q : ℝ)*ε^2 by positivity)
    dsimp [C,Δ]
    nlinarith
  have htail : Real.exp (-Δ^2/(4*P.card)) ≤ ε/4 := by
    apply le_trans _ hexp
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg hratio
  have hh := late_pair_count_absolute_error P hs hΔ
  apply hh.trans
  have ht := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 2*P.card by positivity)
  have hp := mul_le_mul_of_nonneg_right hPq hε.le
  dsimp [Δ]
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedFanPool -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma isolatedFanPool_card {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) :
    (isolatedFanPool P s z).card = latePairCount P s (fun p => z (blockBoundary p)) := rfl

lemma block_boundary_clock_law (M : ℕ) :
    MeasurePreserving (fun z : Fin (12*M) → ℝ => fun p : Fin M => z (blockBoundary p))
      (uniformClocks (12*M)) (uniformClocks M) := by
  refine ⟨by fun_prop,clock_sampling_law blockBoundary ?_⟩
  intro p q h
  apply Fin.ext
  have hh := congrArg Fin.val h
  dsimp [blockBoundary] at hh
  omega

lemma isolatedFanPool_integral {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z, F ((isolatedFanPool P s z).card : ℝ) ∂uniformClocks (12*(M+1))) =
      ∫ z, F (latePairCount P s z) ∂uniformClocks (M+1) := by
  have hp := block_boundary_clock_law (M+1)
  have hm : Measurable (fun z => F (latePairCount P s z)) := hF.comp (latePairCount_measurable P s)
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

/-- Exact pool mean under the actual independent bad-edge clocks. -/
theorem isolated_fan_pool_mean {M : ℕ} (P : Finset (Fin M)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z, ((isolatedFanPool P s z).card : ℝ) ∂uniformClocks (12*(M+1))) = P.card*(1-s)^2 := by
  have hh := isolatedFanPool_integral P s id measurable_id
  simpa only [id_eq] using hh.trans (late_pair_count_mean P hs)

/-- The isolated-pool o(q) error for the actual finite fan, uniformly in
its size, any set of at most q candidate blocks, and the fixed owner time. -/
theorem isolated_fan_pool_expected : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ q : ℕ, Q ≤ q → ∀ M : ℕ, ∀ P : Finset (Fin M), P.card ≤ q →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      (∫ z, |((isolatedFanPool P s z).card : ℝ)-P.card*(1-s)^2| ∂uniformClocks (12*(M+1))) ≤ q*ε := by
  intro ε hε
  obtain ⟨Q,hQ,hh⟩ := late_pair_count_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro q hq M P hP s hs
  rw [isolatedFanPool_integral P s (fun x => |x-P.card*(1-s)^2|) (by fun_prop)]
  exact hh q hq M P hP s hs

/-- Every internal edge of an isolated block arriving before its owner is
retained in the actual fan. All other owner and carrier times are arbitrary. -/
theorem isolated_fan_pool_internal_retained {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ) (p : Fin M)
    (hp : p ∈ isolatedFanPool P s z) (hU : U p.castSucc = s) (r : Fin 11)
    (hr : z (blockEdge p.castSucc r.succ) < s) :
    blockEdge p.castSucc r.succ ∈ retainedBad (blockClocks U z) := by
  classical
  have hlate : s < z (blockBoundary p.castSucc) := (mem_filter.mp hp).2.1
  apply internal_retained_before_owner (blockClocks U z) (blockBoundary p.castSucc)
    (blockEdge p.castSucc r.succ) s
  · dsimp [blockBoundary,blockEdge]
    omega
  · exact hlate.le
  · intro i hlo hhi
    change s ≤ U (groupOf i)
    have hg : groupOf i=p.castSucc := by
      apply Fin.ext
      dsimp [blockBoundary,blockEdge,groupOf] at hlo hhi ⊢
      have hrr := r.isLt
      omega
    rw [hg,hU]
  · exact hr

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedFanInvisibility -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Removing arbitrary internal roles of an isolated block preserves every
query on already arrived edges before its owner. This is the actual fan
component of the oracle invariance used to condition in `bu3:joint`. -/
theorem isolated_fan_pool_query_deletion {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ) (p : Fin M)
    (hp : p ∈ isolatedFanPool P s z) (hU : s ≤ U p.castSucc)
    (H : Finset (FanEdge (12*(M+1)))) (hH : H ⊆ arrivedEdges (blockClocks U z) s)
    (B : Finset (Fin (12*(M+1))))
    (hB : ∀ i ∈ B, groupOf i=p.castSucc ∧ i.val%12 ≠ 0) :
    fanValue (H\B.image Sum.inr) = fanValue H := by
  classical
  have hlate : s < z (blockBoundary p.castSucc) := (mem_filter.mp hp).2.1
  apply isolated_block_deletion H (blockBoundary p.castSucc) (blockEdge p.castSucc 11)
  · intro h
    have hh : z (blockBoundary p.castSucc) < s := by
      exact (mem_filter.mp (hH h)).2
    linarith
  · intro i hlo hhi hi
    have hg : groupOf i=p.castSucc := by
      apply Fin.ext
      dsimp [groupOf,blockBoundary,blockEdge] at hlo hhi ⊢
      omega
    have hh : U (groupOf i) < s := by exact (mem_filter.mp (hH hi)).2
    rw [hg] at hh
    exact (not_lt_of_ge hU) hh
  · intro i hi
    have hb := hB i hi
    have hg := congrArg Fin.val hb.1
    dsimp [groupOf] at hg
    dsimp [blockBoundary,blockEdge]
    omega

/-- Two different placements of an isolated block's internal roles give
the same fan answer whenever their arrived query sets agree after removing
those internal edges. This is a value-query equality, not merely a rank
bound or a claim about the final selected set. -/
theorem isolated_fan_pool_query_invariant {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z z' : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ) (p : Fin M)
    (hp : p ∈ isolatedFanPool P s z) (hp' : p ∈ isolatedFanPool P s z') (hU : s ≤ U p.castSucc)
    (H H' : Finset (FanEdge (12*(M+1))))
    (hH : H ⊆ arrivedEdges (blockClocks U z) s)
    (hH' : H' ⊆ arrivedEdges (blockClocks U z') s)
    (B : Finset (Fin (12*(M+1))))
    (hB : ∀ i ∈ B, groupOf i=p.castSucc ∧ i.val%12 ≠ 0)
    (heq : H\B.image Sum.inr = H'\B.image Sum.inr) : fanValue H=fanValue H' := by
  rw [← isolated_fan_pool_query_deletion P s z U p hp hU H hH B hB,heq]
  exact isolated_fan_pool_query_deletion P s z' U p hp' hU H' hH' B hB

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolInvisibility -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Simultaneous deletion of internal roles from any number of isolated
blocks preserves every already-arrived fan query. This is the full pool
version needed when one owner has q blocks. -/
theorem isolated_pool_query_deletion {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ)
    (hU : ∀ p ∈ isolatedFanPool P s z, s ≤ U p.castSucc)
    (B : Finset (Fin (12*(M+1))))
    (hB : ∀ i ∈ B, ∃ p ∈ isolatedFanPool P s z, groupOf i=p.castSucc ∧ i.val%12 ≠ 0)
    (H : Finset (FanEdge (12*(M+1)))) (hH : H ⊆ arrivedEdges (blockClocks U z) s) :
    fanValue (H\B.image Sum.inr) = fanValue H := by
  classical
  induction B using Finset.induction_on generalizing H with
  | empty => simp
  | @insert i B hi ih =>
    obtain ⟨p,hp,hpi,hmod⟩ := hB i (mem_insert_self _ _)
    have hrest : ∀ k ∈ B, ∃ p ∈ isolatedFanPool P s z, groupOf k=p.castSucc ∧ k.val%12 ≠ 0 :=
      fun k hk => hB k (mem_insert_of_mem hk)
    have hsingle : fanValue (H\{Sum.inr i})=fanValue H := by
      simpa only [image_singleton] using isolated_fan_pool_query_deletion P s z U p hp (hU p hp)
        H hH {i} (by intro k hk; have he : k=i := mem_singleton.mp hk; subst k; exact ⟨hpi,hmod⟩)
    have hsubset : H\{Sum.inr i} ⊆ arrivedEdges (blockClocks U z) s := sdiff_subset.trans hH
    have hh := ih hrest (H\{Sum.inr i}) hsubset
    have he : H\(insert i B).image Sum.inr = (H\{Sum.inr i})\B.image Sum.inr := by
      ext e
      simp
      tauto
    rw [he,hh]
    exact hsingle

/-- Pool-level oracle invariance under reassignment of all internal roles.
The surrounding arrived query may otherwise be arbitrary. -/
theorem isolated_pool_query_invariant {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z z' : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ)
    (hU : ∀ p ∈ isolatedFanPool P s z, s ≤ U p.castSucc)
    (hU' : ∀ p ∈ isolatedFanPool P s z', s ≤ U p.castSucc)
    (B : Finset (Fin (12*(M+1))))
    (hB : ∀ i ∈ B, ∃ p ∈ isolatedFanPool P s z, groupOf i=p.castSucc ∧ i.val%12 ≠ 0)
    (hB' : ∀ i ∈ B, ∃ p ∈ isolatedFanPool P s z', groupOf i=p.castSucc ∧ i.val%12 ≠ 0)
    (H H' : Finset (FanEdge (12*(M+1))))
    (hH : H ⊆ arrivedEdges (blockClocks U z) s)
    (hH' : H' ⊆ arrivedEdges (blockClocks U z') s)
    (heq : H\B.image Sum.inr = H'\B.image Sum.inr) : fanValue H=fanValue H' := by
  rw [← isolated_pool_query_deletion P s z U hU B hB H hH,heq]
  exact isolated_pool_query_deletion P s z' U hU' B hB' H' hH'

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedForest -/
section
namespace SubmodularSecretary.FanBound
open Finset
attribute [local instance] Classical.propDecidable

lemma internal_incident_iff {M : ℕ} (Z : Finset (Fin M)) (i : Fin (12*M))
    (hi : i.val % 12 ≠ 0) : BadIncident (groupVertices Z) i ↔ groupOf i ∈ Z := by
  constructor
  · rintro (hr|⟨p,hp,he⟩)
    · simpa [groupVertices] using hr
    · have hv : p.val+1 = i.val := congrArg Fin.val he
      have hg : groupOf p = groupOf i := by
        apply Fin.ext
        dsimp [groupOf]
        omega
      simpa [groupVertices,hg] using hp
  · intro h
    exact Or.inl (by simpa [groupVertices] using h)

lemma incident_decomposition {M : ℕ} (A : Finset (Fin (12*M))) (Z : Finset (Fin M)) :
    A.filter (BadIncident (groupVertices Z)) =
      internalSelected A Z ∪ (rightBoundary A Z ∪ leftBoundary A Z) := by
  ext i
  rw [mem_filter]
  by_cases hi : i.val % 12 = 0
  · simp [internalSelected,rightBoundary,leftBoundary,hi,BadIncident,groupVertices]
    tauto
  · simp [internalSelected,rightBoundary,leftBoundary,hi,internal_incident_iff Z i hi]

lemma internal_card_split {M : ℕ} (T A : Finset (Fin (12*M))) (Z : Finset (Fin M))
    (hA : A ⊆ T) :
    (internalSelected (T\A) Z).card+(internalSelected A Z).card = (internalSelected T Z).card := by
  have hs : internalSelected A Z ⊆ internalSelected T Z := filter_subset_filter _ hA
  have he : internalSelected (T\A) Z = internalSelected T Z \ internalSelected A Z := by
    ext i
    simp only [internalSelected,mem_filter,mem_sdiff]
    tauto
  rw [he]
  exact card_sdiff_add_card_eq_card hs

lemma incident_count_bound {M : ℕ} (T A : Finset (Fin (12*M))) (Z : Finset (Fin M))
    (hA : A ⊆ T) :
    (A.filter (BadIncident (groupVertices Z))).card+
      (internalSelected (T\A) Z).card+(rightBoundary T Z ∩ leftBoundary T Z).card ≤
        (internalSelected T Z).card+(rightBoundary T Z).card+(leftBoundary T Z).card := by
  have hmono : rightBoundary A Z ∪ leftBoundary A Z ⊆ rightBoundary T Z ∪ leftBoundary T Z :=
    union_subset_union (filter_subset_filter _ hA) (filter_subset_filter _ hA)
  have hc := card_le_card hmono
  have hu := card_union_le (internalSelected A Z) (rightBoundary A Z ∪ leftBoundary A Z)
  have hb := card_union_add_card_inter (rightBoundary T Z) (leftBoundary T Z)
  have hs := internal_card_split T A Z hA
  rw [← incident_decomposition A Z] at hu
  omega

/-- Complete deterministic `bu3:forest`, with the paper's h=12 blocks. -/
theorem grouped_forest : GroupedForest := by
  intro M Z T A hA
  have hr := rank_le_outside_plus_incident (groupVertices Z) A
  have hz : (groupVertices Z).card ≤ 12*M := by
    simpa using (card_le_univ (groupVertices Z))
  have hr' : (fanRank (outsideVertexSpokes (groupVertices Z) ∪ A.image Sum.inr) : ℝ) ≤
      (12*M : ℝ)-(groupVertices Z).card+(A.filter (BadIncident (groupVertices Z))).card := by
    have h := (Nat.cast_le (α := ℝ)).mpr hr
    push_cast [Nat.cast_sub hz] at h
    exact h
  have hc := incident_count_bound T A Z hA
  have hc' : ((A.filter (BadIncident (groupVertices Z))).card : ℝ)+
      (internalSelected (T\A) Z).card+(rightBoundary T Z ∩ leftBoundary T Z).card ≤
        (internalSelected T Z).card+(rightBoundary T Z).card+(leftBoundary T Z).card := by
    exact_mod_cast hc
  have hd : ((T\A).card : ℝ)+A.card = T.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hA
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditCount -/
section
namespace SubmodularSecretary.FanBound
open Finset
attribute [local instance] Classical.propDecidable

lemma sum_bad_by_blocks {M : ℕ} (f : Fin (12*M) → ℝ) :
    (∑ i, f i) = ∑ p : Fin M, ∑ r : Fin 12, f (blockEdge p r) := by
  have h := (Equiv.sum_comp (blockEdgeEquiv M) f).symm
  rw [Fintype.sum_prod_type] at h
  exact h

lemma blockEdge_group {M : ℕ} (p : Fin M) (r : Fin 12) : groupOf (blockEdge p r) = p := by
  apply Fin.ext
  dsimp [groupOf,blockEdge]
  omega

lemma blockEdge_mod {M : ℕ} (p : Fin M) (r : Fin 12) : (blockEdge p r).val % 12 = r.val := by
  dsimp [blockEdge]
  omega

lemma filter_card_sum_univ {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (P : α → Prop) [DecidablePred P] :
    ((T.filter P).card : ℝ) = ∑ i, if i ∈ T ∧ P i then (1 : ℝ) else 0 := by
  have he : T.filter P = univ.filter (fun i => i ∈ T ∧ P i) := by ext i; simp
  rw [he]
  simp

lemma internal_selected_sum {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    ((internalSelected T S).card : ℝ) =
      ∑ p : Fin M, ∑ r : Fin 11, if blockEdge p r.succ ∈ T ∧ p ∈ S then (1 : ℝ) else 0 := by
  rw [internalSelected,filter_card_sum_univ,sum_bad_by_blocks]
  apply sum_congr rfl
  intro p _
  rw [Fin.sum_univ_succ]
  simp only [blockEdge_group,blockEdge_mod,Fin.val_zero,ne_eq,not_true_eq_false,and_false,false_and,ite_false,zero_add]
  apply sum_congr rfl
  intro r _
  simp

lemma right_boundary_sum {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    ((rightBoundary T S).card : ℝ) =
      ∑ p : Fin M, if blockBoundary p ∈ T ∧ p ∈ S then (1 : ℝ) else 0 := by
  rw [rightBoundary,filter_card_sum_univ,sum_bad_by_blocks]
  apply sum_congr rfl
  intro p _
  rw [Fin.sum_univ_succ]
  simp only [blockEdge_group,blockEdge_mod,Fin.val_zero,Fin.val_succ]
  simp only [Nat.add_one_ne_zero,false_and,and_false,ite_false,sum_const_zero,add_zero,true_and]
  rfl

lemma boundary_left_incident_iff {M : ℕ} (p : Fin M) (S : Finset (Fin M)) :
    (∃ i ∈ groupVertices S, i.succ = (blockBoundary p).castSucc) ↔
      0 < p.val ∧ previousBlock p ∈ S := by
  constructor
  · rintro ⟨i,hi,he⟩
    have hv := congrArg Fin.val he
    dsimp [blockBoundary] at hv
    have hp : 0 < p.val := by omega
    have he' : i = boundaryLeftInternal p := by
      apply Fin.ext
      dsimp [boundaryLeftInternal]
      omega
    subst i
    simpa only [groupVertices,mem_filter,mem_univ,true_and,previous_vertex_group p hp] using
      And.intro hp hi
  · rintro ⟨hp,hs⟩
    refine ⟨boundaryLeftInternal p,?_,?_⟩
    · simpa [groupVertices,previous_vertex_group p hp] using hs
    · apply Fin.ext
      dsimp [boundaryLeftInternal,blockBoundary]
      omega

lemma left_boundary_sum {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    ((leftBoundary T S).card : ℝ) =
      ∑ p : Fin M, if blockBoundary p ∈ T ∧ 0 < p.val ∧ previousBlock p ∈ S then (1 : ℝ) else 0 := by
  rw [leftBoundary,filter_card_sum_univ,sum_bad_by_blocks]
  apply sum_congr rfl
  intro p _
  rw [Fin.sum_univ_succ]
  have he : blockEdge p 0 = blockBoundary p := rfl
  simp only [blockEdge_mod,Fin.val_zero]
  simp only [he,boundary_left_incident_iff,true_and]
  have hz : (∑ r : Fin 11, if blockEdge p r.succ ∈ T ∧ (r.succ.val = 0 ∧
      ∃ i ∈ groupVertices S, i.succ = (blockEdge p r.succ).castSucc) then (1 : ℝ) else 0) = 0 := by
    apply sum_eq_zero
    intro r _
    simp
  rw [hz,add_zero]

lemma retained_internal_early {M n : ℕ} (t : Fin n → FanTime) (o : Fin M → Fin n)
    (z : Fin (12*M) → ℝ) (p : Fin M) (r : Fin 11)
    (hne : z (blockEdge p r.succ) ≠ (t (o p) : ℝ))
    (hr : blockEdge p r.succ ∈ retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)) :
    z (blockEdge p r.succ) < (t (o p) : ℝ) := by
  apply internal_before_owner (12*M) (blockClocks (fun k => (t (o k) : ℝ)) z)
    (blockEdge p r.succ) (blockEdge p r.castSucc) (blockEdge p r.succ) (t (o p))
  · apply Fin.ext
    dsimp [blockEdge]
    omega
  · rfl
  · change (t (o (groupOf (blockEdge p r.castSucc))) : ℝ) = _
    rw [blockEdge_group]
  · change (t (o (groupOf (blockEdge p r.succ))) : ℝ) = _
    rw [blockEdge_group]
  · exact hne
  · exact hr

/-- The local cost dominates all internal and boundary incidences at the
selected blocks. The no-tie condition holds almost surely for arbitrary fixed
owner times under the uniform carrier law. -/
theorem grouped_credit_incidence_le_cost {M n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (o : Fin M → Fin n) (z : Fin (12*M) → ℝ)
    (hne : ∀ i a, z i ≠ (t a : ℝ)) :
    let T := retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z)
    let S := univ.filter (fun p => o p ∈ Z)
    ((internalSelected T S).card : ℝ)+(rightBoundary T S).card+(leftBoundary T S).card ≤
      groupedCreditCost t Z o z := by
  dsimp only
  rw [internal_selected_sum,right_boundary_sum,left_boundary_sum]
  unfold groupedCreditCost groupedCreditCostAt
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hi : (∑ r : Fin 11, if blockEdge p r.succ ∈ retainedBad
        (blockClocks (fun k => (t (o k) : ℝ)) z) ∧ p ∈ univ.filter (fun p => o p ∈ Z)
        then (1 : ℝ) else 0) ≤ blockEarlyCost t Z o z p := by
    unfold blockEarlyCost
    by_cases hZ : o p ∈ Z
    · simp only [hZ,ite_true,mem_filter,mem_univ,true_and,and_true]
      apply sum_le_sum
      intro r _
      split_ifs with hr he
      · rfl
      · exact False.elim (he (retained_internal_early t o z p r (hne _ _) hr))
      · norm_num
      · rfl
    · simp [hZ]
  have hr : (if blockBoundary p ∈ retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z) ∧
      p ∈ univ.filter (fun p => o p ∈ Z) then (1 : ℝ) else 0) ≤ boundaryRightCost t Z o z p := by
    unfold boundaryRightCost
    split_ifs with hret h htest
    all_goals first | norm_num | skip
    · exact False.elim (htest ⟨(mem_filter.mp hret.2).2,
        retained_boundary_allowance t o z p h.1 h.2 (hne _ _) (hne _ _) hret.1⟩)
  have hl : (if blockBoundary p ∈ retainedBad (blockClocks (fun k => (t (o k) : ℝ)) z) ∧
      0 < p.val ∧ previousBlock p ∈ univ.filter (fun p => o p ∈ Z) then (1 : ℝ) else 0) ≤
      boundaryLeftCost t Z o z p := by
    unfold boundaryLeftCost
    split_ifs with hret h htest
    all_goals first | norm_num | skip
    · exact False.elim (htest ⟨(mem_filter.mp hret.2.2).2,
        retained_boundary_left_allowance t o z p h.1 h.2 (hne _ _) (hne _ _) hret.1⟩)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolInternalEdges -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma poolInternalEdges_mem {M : ℕ} (P : Finset (Fin M)) (i : Fin (12*(M+1))) :
    i ∈ poolInternalEdges P ↔ ∃ p ∈ P, ∃ r : Fin 11, blockEdge p.castSucc r.succ=i := by
  classical
  simp only [poolInternalEdges,mem_image,mem_product,mem_univ,and_true,Prod.exists]
  aesop

/-- Exactly eleven distinct internal roles per pool block. This supplies
the sample-cardinality field of the carrier-pool model without a probability
or oracle assumption. -/
theorem pool_internal_edges_card {M : ℕ} (P : Finset (Fin M)) :
    (poolInternalEdges P).card = 11*P.card := by
  classical
  have hinj : Function.Injective (fun pr : Fin M × Fin 11 => blockEdge pr.1.castSucc pr.2.succ) := by
    intro x y h
    have hh : (x.1.castSucc,x.2.succ)=(y.1.castSucc,y.2.succ) := by
      apply (blockEdgeEquiv (M+1)).injective
      exact h
    exact Prod.ext (Fin.castSucc_injective M (congrArg Prod.fst hh))
      (Fin.succ_injective 11 (congrArg Prod.snd hh))
  change ((P ×ˢ (univ : Finset (Fin 11))).image (fun pr => blockEdge pr.1.castSucc pr.2.succ)).card = 11*P.card
  rw [card_image_of_injective _ hinj,card_product]
  simp [Nat.mul_comm]

lemma pool_internal_edges_group {M : ℕ} (P : Finset (Fin M))
    (i : Fin (12*(M+1))) (hi : i ∈ poolInternalEdges P) :
    ∃ p ∈ P, groupOf i=p.castSucc ∧ i.val%12 ≠ 0 := by
  obtain ⟨p,hp,r,rfl⟩ := (poolInternalEdges_mem P i).mp hi
  exact ⟨p,hp,blockEdge_group _ _,by rw [blockEdge_mod]; exact Nat.succ_ne_zero _⟩

/-- All early internal edges of the actual isolated pool are retained. -/
theorem pool_internal_edges_retained {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ)
    (hU : ∀ p ∈ isolatedFanPool P s z, U p.castSucc=s)
    (i : Fin (12*(M+1))) (hi : i ∈ poolInternalEdges (isolatedFanPool P s z))
    (ht : z i < s) : i ∈ retainedBad (blockClocks U z) := by
  obtain ⟨p,hp,r,rfl⟩ := (poolInternalEdges_mem _ i).mp hi
  exact isolated_fan_pool_internal_retained P s z U p hp (hU p hp) r ht

/-- The complete pool of internal roles is invisible to every fan query
made before its owner, as required for the conditional carrier sampling. -/
theorem pool_internal_edges_query_deletion {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ)
    (hU : ∀ p ∈ isolatedFanPool P s z, s ≤ U p.castSucc)
    (H : Finset (FanEdge (12*(M+1)))) (hH : H ⊆ arrivedEdges (blockClocks U z) s) :
    fanValue (H\(poolInternalEdges (isolatedFanPool P s z)).image Sum.inr) = fanValue H :=
  isolated_pool_query_deletion P s z U hU _ (pool_internal_edges_group _) H hH

end SubmodularSecretary.FanBound
end

/-! ## FanBound.TimedFanHistory -/
section
/-! Policy locality for the actual fan oracles. The two generic fold/run
congruence proofs below are reproduced from W2's `Transfer/TimedHistory.lean`
with its namespace changed, so this workstream remains independently buildable.
No measurability of intermediate policy decisions is required. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Agreement on the table of arrived subsets gives agreement of the full
execution state, including arbitrary private memory. -/
theorem timedFold_congr_on {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f g : Objective n) (times : Fin n → ℝ) (U : Finset (Fin n))
    (hfg : ∀ S, S ⊆ U → f S = g S) (l : List (Fin n))
    (hl : l.toFinset ⊆ U) (s : TimedState P) (hs : s.seen ⊆ U) :
    l.foldl (timedAdvance P k f times) s = l.foldl (timedAdvance P k g times) s := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
    have he : e ∈ U := hl (by simp)
    have hl' : l.toFinset ⊆ U := fun a ha => hl (by simp [ha])
    have hi : insert e s.seen ⊆ U := insert_subset he hs
    have hstep := timedAdvance_congr P k f g times times s e rfl
      (fun S hS => hfg S (hS.trans hi))
    simp only [List.foldl_cons]
    rw [hstep]
    apply ih hl'
    simp only [timedAdvance]
    split <;> exact hi

theorem timedRunList_congr_on {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f g : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (hfg : ∀ S, S ⊆ l.toFinset → f S = g S) :
    timedRunList P k f seed times l = timedRunList P k g seed times l := by
  have hempty := hfg ∅ (empty_subset _)
  unfold timedRunList
  rw [hempty]
  exact timedFold_congr_on P k f g times l.toFinset hfg l Subset.rfl _ (empty_subset _)

lemma fanCarriedAtoms_mono {R n : ℕ} (carrier : FanEdge R → Fin n)
    {S T : Finset (Fin n)} (h : S ⊆ T) :
    fanCarriedAtoms carrier S ⊆ fanCarriedAtoms carrier T := by
  classical
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp he).2⟩

/-- A fan query-deletion identity implies equality of the complete actual
policy history, including private memory, under the reference oracle. The
other objective components and the private seed are completely arbitrary. -/
theorem fan_deletion_history {Ω : Type} {R n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (carrier : FanEdge R → Fin n) (B : Finset (FanEdge R))
    (w : ℝ) (other : Objective n)
    (hdel : ∀ S ⊆ history.toFinset,
      fanValue (fanCarriedAtoms carrier S) = fanValue (fanCarriedAtoms carrier S \ B)) :
    timedRunList P cap (fun S => other S + w * fanValue (fanCarriedAtoms carrier S))
      seed times history =
    timedRunList P cap (fun S => other S + w * fanValue (fanCarriedAtoms carrier S \ B))
      seed times history := by
  apply timedRunList_congr_on
  intro S hS
  rw [hdel S hS]

/-- At a retained bad edge's arrival, suppressing that edge in its fan
component preserves the actual history and current decision. The prefix
condition states the required relation between carrier and fan clocks. -/
theorem retained_fan_history {Ω : Type} {R n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (carrier : FanEdge R → Fin n) (fanTimes : FanEdge R → ℝ) (i : Fin R)
    (hi : i ∈ retainedBad fanTimes)
    (hpast : fanCarriedAtoms carrier history.toFinset ⊆
      insert (.inr i) (arrivedEdges fanTimes (fanTimes (.inr i))))
    (w : ℝ) (other : Objective n) :
    timedRunList P cap (fun S => other S + w * fanValue (fanCarriedAtoms carrier S))
      seed times history =
    timedRunList P cap (fun S => other S + w * fanValue ((fanCarriedAtoms carrier S).erase (.inr i)))
      seed times history := by
  apply timedRunList_congr_on
  intro S hS
  rw [retained_fan_query_delete fanTimes i hi _ ((fanCarriedAtoms_mono carrier hS).trans hpast)]

/-- Before an isolated pool's owner arrives, suppressing every internal
role preserves the actual policy state. This instantiates the oracle premise
with the geometric fan invisibility theorem, rather than assuming that
policy rejections are independent of the hidden roles. -/
theorem isolated_pool_history {Ω : Type} {M n : ℕ} (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (carrier : FanEdge (12*(M+1)) → Fin n) (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (U : Fin (M+1) → ℝ)
    (hU : ∀ p ∈ isolatedFanPool P s z, s ≤ U p.castSucc)
    (hpast : fanCarriedAtoms carrier history.toFinset ⊆ arrivedEdges (blockClocks U z) s)
    (w : ℝ) (other : Objective n) :
    timedRunList policy cap (fun S => other S + w * fanValue (fanCarriedAtoms carrier S))
      seed times history =
    timedRunList policy cap (fun S => other S + w * fanValue
      (fanCarriedAtoms carrier S \ (poolInternalEdges (isolatedFanPool P s z)).image Sum.inr))
      seed times history := by
  apply fan_deletion_history
  intro S hS
  exact (pool_internal_edges_query_deletion P s z U hU _
    ((fanCarriedAtoms_mono carrier hS).trans hpast)).symm

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPrefixReference -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma fanReferenceObjective_apply {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (w : ℝ) (other : Objective n)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) :
    fanReferenceObjective good item role w other j l S =
      other S+w*fanValue (fanPrefixAtoms good item role j l S) := rfl

/-- The strict-prefix indexing identity also used in W2's RoleOracle. -/
lemma fan_arrivalPrefix_get {ν : ℕ} (π : Equiv.Perm (Fin ν)) (j i : Fin ν) (hij : i < j) :
    (arrivalPrefix π j.val)[i.val]?=some (π i) := by
  simp only [arrivalPrefix,List.getElem?_map]
  rw [List.getElem?_take_of_lt hij]
  simp

lemma mem_fanPrefixRoles {n ν : ℕ} (item : Fin ν → Fin n) (π : Equiv.Perm (Fin ν))
    (j : Fin ν) (S : Finset (Fin n)) (r : Fin ν) :
    r ∈ fanPrefixRoles item j (arrivalPrefix π j.val) S ↔
      π.symm r < j ∧ item (π.symm r) ∈ S := by
  classical
  simp only [fanPrefixRoles,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,hiS,he⟩
    rw [fan_arrivalPrefix_get π j i hi] at he
    have hh : i=π.symm r := (π.eq_symm_apply).mpr (Option.some.inj he)
    subst i
    exact ⟨hi,hiS⟩
  · rintro ⟨hi,hiS⟩
    exact ⟨π.symm r,hi,hiS,by simpa using fan_arrivalPrefix_get π j (π.symm r) hi⟩

lemma mem_fanCarriedAtoms {R n : ℕ} (c : FanEdge R → Fin n)
    (S : Finset (Fin n)) (e : FanEdge R) : e ∈ fanCarriedAtoms c S ↔ c e ∈ S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma mem_fanPrefixAtoms_good {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (j : Fin ν) (l : List (Fin ν))
    (S : Finset (Fin n)) (i : Fin R) :
    Sum.inl i ∈ fanPrefixAtoms good item role j l S ↔ good i ∈ S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma mem_fanPrefixAtoms_bad {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (j : Fin ν) (l : List (Fin ν))
    (S : Finset (Fin n)) (i : Fin R) :
    Sum.inr i ∈ fanPrefixAtoms good item role j l S ↔ role i ∈ fanPrefixRoles item j l S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- If the current slot carries bad edge i, the strict-prefix atom oracle
is exactly deletion of i on every observed query. -/
theorem fan_prefix_atoms_erase {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (hinj : Function.Injective role)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) (i : Fin R) (hrole : role i=π j)
    (S : Finset (Fin n)) (hseen : ∀ k, item k ∈ S → k ≤ j) :
    fanPrefixAtoms good item role j (arrivalPrefix π j.val) S =
      (fanCarriedAtoms (fanRoleCarrier good item role π) S).erase (.inr i) := by
  classical
  ext e
  cases e with
  | inl k =>
    simp only [mem_fanPrefixAtoms_good,mem_erase,mem_fanCarriedAtoms,fanRoleCarrier,Sum.elim_inl]
    exact ⟨fun h => ⟨(by intro he; cases he),h⟩,And.right⟩
  | inr k =>
    have he : π.symm (role k)=j ↔ k=i := by
      constructor
      · intro h
        apply hinj
        rw [hrole,←h,π.apply_symm_apply]
      · rintro rfl
        rw [hrole,π.symm_apply_apply]
    rw [mem_fanPrefixAtoms_bad,mem_fanPrefixRoles,mem_erase,mem_fanCarriedAtoms]
    change (π.symm (role k) < j ∧ item (π.symm (role k)) ∈ S) ↔
      (Sum.inr k ≠ Sum.inr i ∧ item (π.symm (role k)) ∈ S)
    constructor
    · rintro ⟨hk,hS⟩
      exact ⟨fun h => (ne_of_lt hk) (he.mpr (Sum.inr.inj h)),hS⟩
    · rintro ⟨hk,hS⟩
      exact ⟨lt_of_le_of_ne (hseen _ hS) (fun h => hk (congrArg Sum.inr (he.mp h))),hS⟩

/-- On a dummy role, the strict-prefix atom oracle equals the actual one. -/
theorem fan_prefix_atoms_dummy {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (π : Equiv.Perm (Fin ν))
    (j : Fin ν) (hdummy : π j ∉ (univ : Finset (Fin R)).image role)
    (S : Finset (Fin n)) (hseen : ∀ k, item k ∈ S → k ≤ j) :
    fanPrefixAtoms good item role j (arrivalPrefix π j.val) S =
      fanCarriedAtoms (fanRoleCarrier good item role π) S := by
  classical
  ext e
  cases e with
  | inl k => simp only [mem_fanPrefixAtoms_good,mem_erase,mem_fanCarriedAtoms,
      fanRoleCarrier,Sum.elim_inl,Sum.inl_ne_inr,not_false_eq_true,true_and]
  | inr k =>
    rw [mem_fanPrefixAtoms_bad,mem_fanPrefixRoles,mem_fanCarriedAtoms]
    change (π.symm (role k) < j ∧ item (π.symm (role k)) ∈ S) ↔
      item (π.symm (role k)) ∈ S
    refine ⟨And.right,fun hS => ⟨?_,hS⟩⟩
    apply lt_of_le_of_ne (hseen _ hS)
    intro h
    apply hdummy
    refine mem_image.mpr ⟨k,mem_univ _,?_⟩
    rw [←h,π.apply_symm_apply]

lemma fanTimedRejection_bounds {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (history : List (Fin n)) (e : Fin n) :
    0 ≤ fanTimedRejection P cap f seed times history e ∧
      fanTimedRejection P cap f seed times history e ≤ 1 := by
  classical
  unfold fanTimedRejection
  split <;> norm_num

/-- A retained hit has the same actual decision under the strict-prefix
reference. The reference is defined for every revealed list, without access
to the current role or any hidden completion. -/
theorem fan_reference_retained_history {Ω : Type} {R n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (good : Fin R → Fin n) (item : Fin ν → Fin n) (role : Fin R → Fin ν)
    (hinj : Function.Injective role) (π : Equiv.Perm (Fin ν)) (j : Fin ν) (i : Fin R)
    (hrole : role i=π j) (hseen : ∀ k, item k ∈ history.toFinset → k ≤ j)
    (fanTimes : FanEdge R → ℝ) (hi : i ∈ retainedBad fanTimes)
    (hpast : fanCarriedAtoms (fanRoleCarrier good item role π) history.toFinset ⊆
      insert (.inr i) (arrivedEdges fanTimes (fanTimes (.inr i))))
    (w : ℝ) (other : Objective n) :
    timedRunList P cap (fun S => other S+w*fanValue
      (fanCarriedAtoms (fanRoleCarrier good item role π) S)) seed times history =
    timedRunList P cap (fanReferenceObjective good item role w other j (arrivalPrefix π j.val))
      seed times history := by
  apply timedRunList_congr_on
  intro S hS
  rw [fanReferenceObjective_apply]
  rw [fan_prefix_atoms_erase good item role hinj π j i hrole S (fun k hk => hseen k (hS hk))]
  rw [retained_fan_query_delete fanTimes i hi _ ((fanCarriedAtoms_mono _ hS).trans hpast)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPartialReference -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma fanPartialReference_apply {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (w : ℝ) (other : Objective n) (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) :
    fanPartialReference base item B role w other j l S =
      other S+w*fanValue (fanPartialPrefixAtoms base item B role j l S) := rfl

lemma fan_partial_clocks {R n ν : ℕ} (times : Fin n → ℝ) (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (π : Equiv.Perm (Fin ν)) :
    (fun e => times (fanPartialRoleCarrier base item B role π e)) =
      stagedFanClocks (fun i => times (base (.inl i))) (fun i => times (base (.inr i)))
        B role (fun j => times (item j)) π := by
  classical
  funext e
  cases e with
  | inl i => rfl
  | inr i => by_cases hi : i ∈ B <;> simp [fanPartialRoleCarrier,stagedFanClocks,hi]

lemma mem_fanPartialPrefixAtoms_good {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) (i : Fin R) :
    Sum.inl i ∈ fanPartialPrefixAtoms base item B role j l S ↔ base (.inl i) ∈ S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

lemma mem_fanPartialPrefixAtoms_bad {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) (i : Fin R) :
    Sum.inr i ∈ fanPartialPrefixAtoms base item B role j l S ↔
      if i ∈ B then role i ∈ fanPrefixRoles item j l S else base (.inr i) ∈ S := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

/-- Class-restricted strict-prefix oracle equals deletion of the current
bad edge. No injectivity of roles outside the class is required. -/
theorem fan_partial_prefix_erase {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R))) (π : Equiv.Perm (Fin ν))
    (j : Fin ν) (i : Fin R) (hi : i ∈ B) (hrole : role i=π j)
    (S : Finset (Fin n)) (hseen : ∀ k, item k ∈ S → k ≤ j) :
    fanPartialPrefixAtoms base item B role j (arrivalPrefix π j.val) S =
      (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S).erase (.inr i) := by
  classical
  ext e
  cases e with
  | inl k =>
    simp only [mem_fanPartialPrefixAtoms_good,mem_erase,mem_fanCarriedAtoms,fanPartialRoleCarrier,Sum.elim_inl]
    exact ⟨fun h => ⟨(by intro he; cases he),h⟩,And.right⟩
  | inr k =>
    rw [mem_fanPartialPrefixAtoms_bad,mem_erase,mem_fanCarriedAtoms]
    by_cases hk : k ∈ B
    · rw [if_pos hk]
      rw [mem_fanPrefixRoles]
      have hc : fanPartialRoleCarrier base item B role π (.inr k)=item (π.symm (role k)) := by
        simp [fanPartialRoleCarrier,hk]
      rw [hc]
      have he : π.symm (role k)=j ↔ k=i := by
        constructor
        · intro h
          apply hinj hk hi
          rw [hrole,←h,π.apply_symm_apply]
        · rintro rfl
          rw [hrole,π.symm_apply_apply]
      constructor
      · rintro ⟨hlt,hm⟩
        exact ⟨fun h => (ne_of_lt hlt) (he.mpr (Sum.inr.inj h)),hm⟩
      · rintro ⟨hne,hm⟩
        exact ⟨lt_of_le_of_ne (hseen _ hm) (fun h => hne (congrArg Sum.inr (he.mp h))),hm⟩
    · have hne : k ≠ i := by rintro rfl; exact hk hi
      simp [hk,fanPartialRoleCarrier,hne]

/-- The actual oracle agrees with the strict prefix on dummy slots. -/
theorem fan_partial_prefix_dummy {R n ν : ℕ} (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) (hdummy : π j ∉ B.image role)
    (S : Finset (Fin n)) (hseen : ∀ k, item k ∈ S → k ≤ j) :
    fanPartialPrefixAtoms base item B role j (arrivalPrefix π j.val) S =
      fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S := by
  classical
  ext e
  cases e with
  | inl k => simp only [mem_fanPartialPrefixAtoms_good,mem_fanCarriedAtoms,
      fanPartialRoleCarrier,Sum.elim_inl]
  | inr k =>
    rw [mem_fanPartialPrefixAtoms_bad,mem_fanCarriedAtoms]
    by_cases hk : k ∈ B
    · rw [if_pos hk,mem_fanPrefixRoles]
      have hc : fanPartialRoleCarrier base item B role π (.inr k)=item (π.symm (role k)) := by
        simp [fanPartialRoleCarrier,hk]
      rw [hc]
      refine ⟨And.right,fun hm => ⟨?_,hm⟩⟩
      apply lt_of_le_of_ne (hseen _ hm)
      intro h
      apply hdummy
      refine mem_image.mpr ⟨k,hk,?_⟩
      rw [←h,π.apply_symm_apply]
    · simp [hk,fanPartialRoleCarrier]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.MultiLevelFanCarrier -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- A fan's carrier map on the common product prior of level-role
permutations. Good atoms keep their owners; a bad atom follows its role
in its assigned destination level. -/
noncomputable def multiLevelFanCarrier {m R g : ℕ} (ν : Fin m → ℕ)
    (good : Fin R → Fin g) (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : Fin R → (j : Fin m) × Fin (ν j))
    (π : ∀ j, Equiv.Perm (Fin (ν j))) : FanEdge R → Fin g :=
  Sum.elim good (fun i => item ((Equiv.sigmaCongrRight (fun j => (π j).symm)) (slot i)))

/-- Every bad atom has a distinct actual carrier on every product-prior
outcome if the initial slots and the level-item embedding are injective. -/
theorem multi_level_bad_carrier_injective {m R g : ℕ} (ν : Fin m → ℕ)
    (good : Fin R → Fin g) (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : Fin R → (j : Fin m) × Fin (ν j))
    (hi : Function.Injective item) (hs : Function.Injective slot)
    (π : ∀ j, Equiv.Perm (Fin (ν j))) :
    Function.Injective (fun i => multiLevelFanCarrier ν good item slot π (.inr i)) :=
  hi.comp ((Equiv.sigmaCongrRight (fun j => (π j).symm)).injective.comp hs)

/-- Resampling exactly one level in the common product prior gives the
partial-class carrier map used by the proved full-prior hazard and joint
lemmas. All other level coordinates are left as explicit parameters. -/
theorem multi_level_carrier_update {m R g : ℕ} (ν : Fin m → ℕ)
    (good : Fin R → Fin g) (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : Fin R → (j : Fin m) × Fin (ν j))
    (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m)
    (B : Finset (Fin R)) (role : Fin R → Fin (ν ℓ))
    (hmatch : ∀ i ∈ B, slot i=⟨ℓ,role i⟩)
    (hout : ∀ i, i ∉ B → (slot i).1 ≠ ℓ) (ρ : Equiv.Perm (Fin (ν ℓ))) :
    multiLevelFanCarrier ν good item slot (Function.update π ℓ ρ) =
      fanPartialRoleCarrier (multiLevelFanCarrier ν good item slot π)
        (fun j => item ⟨ℓ,j⟩) B role ρ := by
  classical
  funext x
  cases x with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ B
    · simp only [multiLevelFanCarrier,Sum.elim_inr,fanPartialRoleCarrier,if_pos hi]
      rw [hmatch i hi]
      simp
    · simp only [multiLevelFanCarrier,Sum.elim_inr,fanPartialRoleCarrier,if_neg hi]
      simp [Equiv.sigmaCongrRight,Function.update_of_ne (hout i hi)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.MultiLevelFanRoles -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The bad atoms of a fan assigned to one destination level. -/
noncomputable def levelFanBadClass {m R : ℕ} {ν : Fin m → ℕ}
    (slot : Fin R → (j : Fin m) × Fin (ν j)) (ℓ : Fin m) : Finset (Fin R) := by
  classical
  exact univ.filter (fun i => (slot i).1=ℓ)

/-- A total local role map, with its values off the class irrelevant. -/
noncomputable def levelFanRole {m R : ℕ} {ν : Fin m → ℕ}
    (slot : Fin R → (j : Fin m) × Fin (ν j)) (ℓ : Fin m) (hν : 0 < ν ℓ) :
    Fin R → Fin (ν ℓ) := fun i =>
  if h : (slot i).1=ℓ then Fin.cast (congrArg ν h) (slot i).2 else ⟨0,hν⟩

lemma level_fan_role_match {m R : ℕ} {ν : Fin m → ℕ}
    (slot : Fin R → (j : Fin m) × Fin (ν j)) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (i : Fin R) (hi : i ∈ levelFanBadClass slot ℓ) :
    slot i=⟨ℓ,levelFanRole slot ℓ hν i⟩ := by
  have hh : (slot i).1=ℓ := (mem_filter.mp hi).2
  cases hs : slot i with
  | mk j r =>
    have hj : j=ℓ := by simpa only [hs] using hh
    subst j
    simp [levelFanRole,hs]
    apply Fin.ext
    simpa using (congrArg (fun x : (j : Fin m) × Fin (ν j) => x.2.val) hs).symm

lemma level_fan_role_injOn {m R : ℕ} {ν : Fin m → ℕ}
    (slot : Fin R → (j : Fin m) × Fin (ν j)) (hs : Function.Injective slot)
    (ℓ : Fin m) (hν : 0 < ν ℓ) :
    Set.InjOn (levelFanRole slot ℓ hν) (levelFanBadClass slot ℓ : Set _) := by
  intro i hi j hj he
  apply hs
  rw [level_fan_role_match slot ℓ hν i hi,level_fan_role_match slot ℓ hν j hj,he]

/-- The actual product-prior coordinate has exactly the canonical class
and role map, rather than an existential local carrier representation. -/
theorem multi_level_carrier_coordinate {m R g : ℕ} (ν : Fin m → ℕ)
    (good : Fin R → Fin g) (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : Fin R → (j : Fin m) × Fin (ν j))
    (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (ρ : Equiv.Perm (Fin (ν ℓ))) :
    multiLevelFanCarrier ν good item slot (Function.update π ℓ ρ) =
      fanPartialRoleCarrier (multiLevelFanCarrier ν good item slot π)
        (fun j => item ⟨ℓ,j⟩) (levelFanBadClass slot ℓ) (levelFanRole slot ℓ hν) ρ := by
  apply multi_level_carrier_update
  · exact level_fan_role_match slot ℓ hν
  · intro i hi he
    exact hi (mem_filter.mpr ⟨mem_univ _,he⟩)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.MultiLevelOutsideRoles -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exactly the occupied roles of other components in one destination
level. Unoccupied slots are not revealed: retaining them in the remaining
population is essential to the small-load error bounds. -/
noncomputable def multiLevelOutsideRoles {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {ν : Fin m → ℕ} (R : ι → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) : Finset (Fin (ν ℓ)) := by
  classical
  exact (univ.erase target).biUnion (fun c =>
    (levelFanBadClass (slot c) ℓ).image (levelFanRole (slot c) ℓ hν))

lemma other_level_role_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {ν : Fin m → ℕ} (R : ι → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) (c : ι) (hc : c ≠ target)
    (i : Fin (R c)) (hi : i ∈ levelFanBadClass (slot c) ℓ) :
    levelFanRole (slot c) ℓ hν i ∈ multiLevelOutsideRoles R slot target ℓ hν := by
  classical
  exact mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨hc,mem_univ _⟩,mem_image.mpr ⟨i,hi,rfl⟩⟩

/-- Injectivity of the common initial bad-slot assignment separates all
roles of the target fan from the observed roles of the other components. -/
theorem target_level_role_not_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {ν : Fin m → ℕ} (R : ι → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (i : Fin (R target)) (hi : i ∈ levelFanBadClass (slot target) ℓ) :
    levelFanRole (slot target) ℓ hν i ∉ multiLevelOutsideRoles R slot target ℓ hν := by
  classical
  intro hm
  obtain ⟨c,hc,hm⟩ := mem_biUnion.mp hm
  obtain ⟨j,hj,he⟩ := mem_image.mp hm
  have hs : slot c j=slot target i := by
    rw [level_fan_role_match (slot c) ℓ hν j hj,
      level_fan_role_match (slot target) ℓ hν i hi,he]
  have hp : (⟨c,j⟩ : (c : ι) × Fin (R c))=⟨target,i⟩ := hinj hs
  exact (mem_erase.mp hc).1 (congrArg Sigma.fst hp)

/-- The number of revealed outside roles is bounded by the actual
other-component load in the chosen level, with no charge for unused slots. -/
theorem multi_level_outside_roles_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} {ν : Fin m → ℕ} (R : ι → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) :
    (multiLevelOutsideRoles R slot target ℓ hν).card ≤
      ∑ c ∈ univ.erase target, (levelFanBadClass (slot c) ℓ).card := by
  classical
  exact (card_biUnion_le).trans (sum_le_sum (fun c _ => card_image_le))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConditionalPoolAverage -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma permutationAverage_comm {m n : ℕ}
    (f : Equiv.Perm (Fin m) → Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => permutationAverage (f π)) =
      permutationAverage (fun ρ => permutationAverage (fun π => f π ρ)) := by
  unfold permutationAverage
  rw [←mul_sum,←mul_sum,sum_comm]
  ring

lemma permutationAverage_perm_left {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => f (ρ*π)) = permutationAverage f := by
  unfold permutationAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft ρ) f

/-- Conditional finite symmetrization. An internal sampling kernel may
vary with the observed boundary data C, provided every internal permutation
preserves that data. Averaging this conditional kernel leaves the entire
uniform outer role prior unchanged. No measurability or independence of
policy decisions is assumed, and the internal permutation maps need not
be injective or group homomorphisms. -/
theorem permutationAverage_conditional_symmetrize {n : ℕ} {β : Type*} [Fintype β]
    [DecidableEq β] (C : Equiv.Perm (Fin n) → β) (p : β → ℕ)
    (twist : ∀ c, Equiv.Perm (Fin (p c)) → Equiv.Perm (Fin n))
    (hC : ∀ c ρ π, C (twist c ρ*π)=C π) (f : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (p (C π))) => f (twist (C π) ρ*π))) = permutationAverage f := by
  classical
  have hsplit (π : Equiv.Perm (Fin n)) :
      (∑ c : β, permutationAverage (fun ρ : Equiv.Perm (Fin (p c)) =>
        if C π=c then f (twist c ρ*π) else 0)) =
      permutationAverage (fun ρ : Equiv.Perm (Fin (p (C π))) => f (twist (C π) ρ*π)) := by
    rw [sum_eq_single (C π)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have hslice (c : β) :
      permutationAverage (fun π => permutationAverage (fun ρ : Equiv.Perm (Fin (p c)) =>
        if C π=c then f (twist c ρ*π) else 0)) =
      permutationAverage (fun π => if C π=c then f π else 0) := by
    rw [permutationAverage_comm]
    have hperm (ρ : Equiv.Perm (Fin (p c))) :
        permutationAverage (fun π => if C π=c then f (twist c ρ*π) else 0) =
        permutationAverage (fun π => if C π=c then f π else 0) := by
      have hh := permutationAverage_perm_left (twist c ρ) (fun π => if C π=c then f π else 0)
      simpa only [hC] using hh
    simp_rw [hperm]
    exact permutationAverage_const _ _
  calc
    _ = permutationAverage (fun π => ∑ c : β, permutationAverage
        (fun ρ : Equiv.Perm (Fin (p c)) => if C π=c then f (twist c ρ*π) else 0)) := by
      congr 1
      funext π
      exact (hsplit π).symm
    _ = ∑ c : β, permutationAverage (fun π => permutationAverage
        (fun ρ : Equiv.Perm (Fin (p c)) => if C π=c then f (twist c ρ*π) else 0)) :=
      permutationAverage_sum _ _
    _ = ∑ c : β, permutationAverage (fun π => if C π=c then f π else 0) := by
      apply sum_congr rfl
      intro c _
      exact hslice c
    _ = permutationAverage (fun π => ∑ c : β, if C π=c then f π else 0) :=
      (permutationAverage_sum _ _).symm
    _ = permutationAverage f := by simp

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ConditionalCarrierAverage -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma permutationAverage_perm_right {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (f : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => f (π*ρ)) = permutationAverage f := by
  unfold permutationAverage
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight ρ) f

/-- Conditional carrier-slot symmetrization. The permutation kernel can
depend on fixed outside-role observations, and only preservation of the
corresponding observation fiber is required. This is the averaging identity
needed to place local remaining-carrier estimates into a complete prior.
It assumes no fan estimate and no measurability of policy decisions. -/
theorem permutationAverage_conditional_right {n : ℕ} {β : Type*} [Fintype β]
    [DecidableEq β] (C : Equiv.Perm (Fin n) → β) (p : β → ℕ)
    (twist : ∀ c, Equiv.Perm (Fin (p c)) → Equiv.Perm (Fin n))
    (hC : ∀ c ρ π, C (π*twist c ρ)=c ↔ C π=c) (f : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (p (C π))) => f (π*twist (C π) ρ))) = permutationAverage f := by
  classical
  have hsplit (π : Equiv.Perm (Fin n)) :
      (∑ c : β, permutationAverage (fun ρ : Equiv.Perm (Fin (p c)) =>
        if C π=c then f (π*twist c ρ) else 0)) =
      permutationAverage (fun ρ : Equiv.Perm (Fin (p (C π))) => f (π*twist (C π) ρ)) := by
    rw [sum_eq_single (C π)]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  have hslice (c : β) :
      permutationAverage (fun π => permutationAverage (fun ρ : Equiv.Perm (Fin (p c)) =>
        if C π=c then f (π*twist c ρ) else 0)) =
      permutationAverage (fun π => if C π=c then f π else 0) := by
    rw [permutationAverage_comm]
    have hperm (ρ : Equiv.Perm (Fin (p c))) :
        permutationAverage (fun π => if C π=c then f (π*twist c ρ) else 0) =
        permutationAverage (fun π => if C π=c then f π else 0) := by
      have hh := permutationAverage_perm_right (twist c ρ) (fun π => if C π=c then f π else 0)
      simpa only [hC] using hh
    simp_rw [hperm]
    exact permutationAverage_const _ _
  calc
    _ = permutationAverage (fun π => ∑ c : β, permutationAverage
        (fun ρ : Equiv.Perm (Fin (p c)) => if C π=c then f (π*twist c ρ) else 0)) := by
      congr 1
      funext π
      exact (hsplit π).symm
    _ = ∑ c : β, permutationAverage (fun π => permutationAverage
        (fun ρ : Equiv.Perm (Fin (p c)) => if C π=c then f (π*twist c ρ) else 0)) :=
      permutationAverage_sum _ _
    _ = ∑ c : β, permutationAverage (fun π => if C π=c then f π else 0) := by
      apply sum_congr rfl
      intro c _
      exact hslice c
    _ = permutationAverage (fun π => ∑ c : β, if C π=c then f π else 0) :=
      (permutationAverage_sum _ _).symm
    _ = permutationAverage f := by simp


end SubmodularSecretary.FanBound
end

/-! ## FanBound.OutsideRoleConditioning -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Carrier slots occupied by the outside roles that are held fixed when
conditioning on a class. The type is finite, including when no roles are
held fixed. -/
def outsideRoleSlots {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N)) :
    {r : Fin N // r ∈ O} → Fin N := fun r => π.symm r.val

/-- A carrier-slot permutation fixing the observed outside slots preserves
exactly that conditioning fiber, in both directions. -/
theorem outside_role_fiber {N : ℕ} (O : Finset (Fin N))
    (c : {r : Fin N // r ∈ O} → Fin N) (ρ π : Equiv.Perm (Fin N))
    (hfix : ∀ r, ρ (c r)=c r) :
    outsideRoleSlots O (π*ρ)=c ↔ outsideRoleSlots O π=c := by
  constructor
  · intro h
    funext r
    change π.symm r.val=c r
    have hh := congrFun h r
    change ρ.symm (π.symm r.val)=c r at hh
    have hh' := congrArg ρ hh
    simpa only [Equiv.apply_symm_apply,hfix] using hh'
  · intro h
    funext r
    have hh := congrFun h r
    change π.symm r.val=c r at hh
    change ρ.symm (π.symm r.val)=c r
    rw [hh]
    calc
      _ = ρ.symm (ρ (c r)) := congrArg ρ.symm (hfix r).symm
      _ = c r := ρ.symm_apply_apply _

/-- Averaging an arbitrary finite conditional permutation kernel on the
remaining carrier slots preserves the complete uniform role prior. The
kernel population may vary with outside-role observations. This supplies
the exact conditioning identity needed by the local class estimates. -/
theorem outside_role_prior_average {N : ℕ} (O : Finset (Fin N))
    (p : ({r : Fin N // r ∈ O} → Fin N) → ℕ)
    (twist : ∀ c, Equiv.Perm (Fin (p c)) → Equiv.Perm (Fin N))
    (hfix : ∀ c ρ r, twist c ρ (c r)=c r) (f : Equiv.Perm (Fin N) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (p (outsideRoleSlots O π))) =>
        f (π*twist (outsideRoleSlots O π) ρ))) = permutationAverage f := by
  classical
  exact permutationAverage_conditional_right (outsideRoleSlots O) p twist
    (fun c ρ π => outside_role_fiber O c (twist c ρ) π (hfix c ρ)) f

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmbeddedCarrierPrior -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Extend a remaining-carrier permutation by the identity on excluded
slots. The embedding can list remaining slots in chronological order. -/
noncomputable def embeddedCarrierPerm {ν N : ℕ} (inc : Fin ν ↪ Fin N)
    (ρ : Equiv.Perm (Fin ν)) : Equiv.Perm (Fin N) := ρ.viaEmbedding inc

lemma embeddedCarrierPerm_apply {ν N : ℕ} (inc : Fin ν ↪ Fin N)
    (ρ : Equiv.Perm (Fin ν)) (i : Fin ν) : embeddedCarrierPerm inc ρ (inc i)=inc (ρ i) :=
  ρ.viaEmbedding_apply inc i

lemma embeddedCarrierPerm_symm_apply {ν N : ℕ} (inc : Fin ν ↪ Fin N)
    (ρ : Equiv.Perm (Fin ν)) (i : Fin ν) : (embeddedCarrierPerm inc ρ).symm (inc i)=inc (ρ.symm i) := by
  apply (embeddedCarrierPerm inc ρ).injective
  rw [Equiv.apply_symm_apply,embeddedCarrierPerm_apply,ρ.apply_symm_apply]

/-- Exact local-role formula under an embedded remaining-slot shuffle. -/
theorem embedded_carrier_reindex {ν N : ℕ} (inc : Fin ν ↪ Fin N)
    (ρ : Equiv.Perm (Fin ν)) (π : Equiv.Perm (Fin N)) (r : Fin N) (i : Fin ν)
    (hi : π.symm r=inc i) :
    (π*embeddedCarrierPerm inc ρ).symm r=inc (ρ.symm i) := by
  change (embeddedCarrierPerm inc ρ).symm (π.symm r)=_
  rw [hi,embeddedCarrierPerm_symm_apply]

/-- Concrete outside-role conditioning by embedded permutations of the
remaining slots. Unlike an abstract conditional-expectation assumption,
this proves the uniform-prior identity for the actual permutation action.
No independence or measurability of policy decisions is needed. -/
theorem embedded_carrier_prior_average {N : ℕ} (O : Finset (Fin N))
    (p : ({r : Fin N // r ∈ O} → Fin N) → ℕ)
    (inc : ∀ c, Fin (p c) ↪ Fin N)
    (hexclude : ∀ c r i, inc c i ≠ c r) (f : Equiv.Perm (Fin N) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (p (outsideRoleSlots O π))) =>
        f (π*embeddedCarrierPerm (inc (outsideRoleSlots O π)) ρ))) = permutationAverage f := by
  apply outside_role_prior_average O p (fun c ρ => embeddedCarrierPerm (inc c) ρ) _ f
  intro c ρ r
  exact ρ.viaEmbedding_apply_of_notMem (inc c) (c r)
    (by rintro ⟨i,hi⟩; exact hexclude c r i hi)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RemainingCarrierSlots -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Carrier slots not occupied by the observed outside roles. -/
noncomputable def remainingCarrierSlots {N : ℕ} {O : Finset (Fin N)}
    (c : {r : Fin N // r ∈ O} → Fin N) : Finset (Fin N) := by
  classical
  exact univ\univ.image c

/-- Canonical increasing enumeration of the remaining slots. -/
noncomputable def remainingCarrierEmbedding {N : ℕ} {O : Finset (Fin N)}
    (c : {r : Fin N // r ∈ O} → Fin N) : Fin (remainingCarrierSlots c).card ↪ Fin N :=
  ((remainingCarrierSlots c).orderEmbOfFin rfl).toEmbedding

lemma remaining_carrier_excludes {N : ℕ} {O : Finset (Fin N)}
    (c : {r : Fin N // r ∈ O} → Fin N) (r : {r : Fin N // r ∈ O})
    (i : Fin (remainingCarrierSlots c).card) : remainingCarrierEmbedding c i ≠ c r := by
  classical
  have hi := (remainingCarrierSlots c).orderEmbOfFin_mem rfl i
  have hn := (mem_sdiff.mp hi).2
  intro he
  apply hn
  exact he ▸ mem_image.mpr ⟨r,mem_univ _,rfl⟩

/-- Valid outside-role observations exclude exactly one slot per outside
role; the remaining population is N-|O|, independent of the full prior. -/
theorem remaining_carrier_card {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N)) :
    (remainingCarrierSlots (outsideRoleSlots O π)).card=N-O.card := by
  classical
  have hinj : Function.Injective (outsideRoleSlots O π) := by
    intro x y h
    exact Subtype.ext (π.symm.injective h)
  unfold remainingCarrierSlots
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
    card_image_of_injective _ hinj,card_univ,Fintype.card_coe]

lemma outside_role_remaining {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N))
    (r : Fin N) (hr : r ∉ O) : π.symm r ∈ remainingCarrierSlots (outsideRoleSlots O π) := by
  classical
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro hmem
  obtain ⟨i,hi,he⟩ := mem_image.mp hmem
  apply hr
  have he' : i.val=r := π.symm.injective he
  exact he' ▸ i.property

/-- Position of a nonoutside role in the ordered remaining carrier list. -/
noncomputable def remainingRoleIndex {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N))
    (r : Fin N) (hr : r ∉ O) : Fin (remainingCarrierSlots (outsideRoleSlots O π)).card :=
  ((remainingCarrierSlots (outsideRoleSlots O π)).orderIsoOfFin rfl).symm
    ⟨π.symm r,outside_role_remaining O π r hr⟩

lemma remaining_role_index_apply {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N))
    (r : Fin N) (hr : r ∉ O) :
    remainingCarrierEmbedding (outsideRoleSlots O π) (remainingRoleIndex O π r hr)=π.symm r := by
  exact congrArg Subtype.val (((remainingCarrierSlots (outsideRoleSlots O π)).orderIsoOfFin rfl).apply_symm_apply
    ⟨π.symm r,outside_role_remaining O π r hr⟩)

/-- Globally ordered carrier clocks remain strictly ordered after fixing
and excluding outside-role slots. -/
theorem remaining_carrier_strictMono {N : ℕ} {O : Finset (Fin N)}
    (c : {r : Fin N // r ∈ O} → Fin N) (a : Fin N → ℝ) (ha : StrictMono a) :
    StrictMono (fun i => a (remainingCarrierEmbedding c i)) :=
  ha.comp ((remainingCarrierSlots c).orderEmbOfFin rfl).strictMono

/-- Complete uniform-prior identity for the canonical ordered remaining
carrier population. This both constructs the conditional carrier kernel and
proves its averaging law. -/
theorem remaining_carrier_prior_average {N : ℕ} (O : Finset (Fin N))
    (f : Equiv.Perm (Fin N) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card) =>
        f (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ))) =
      permutationAverage f :=
  embedded_carrier_prior_average O (fun c => (remainingCarrierSlots c).card)
    remainingCarrierEmbedding remaining_carrier_excludes f

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RemainingFanRoles -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The local carrier representation under an embedded shuffle is exactly
the partial-class fan oracle. This is an identity of carrier maps, so it
preserves all value queries and private-state transitions, not just counts. -/
theorem partial_carrier_embedded_reindex {R g ν N : ℕ}
    (base : FanEdge R → Fin g) (fullItem : Fin N → Fin g)
    (B : Finset (Fin R)) (globalRole : Fin R → Fin N) (π : Equiv.Perm (Fin N))
    (inc : Fin ν ↪ Fin N) (localRole : Fin R → Fin ν)
    (hmatch : ∀ i ∈ B, π.symm (globalRole i)=inc (localRole i))
    (ρ : Equiv.Perm (Fin ν)) :
    fanPartialRoleCarrier base fullItem B globalRole (π*embeddedCarrierPerm inc ρ) =
      fanPartialRoleCarrier (fanPartialRoleCarrier base fullItem B globalRole π)
        (fun i => fullItem (inc i)) B localRole ρ := by
  classical
  funext x
  cases x with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ B
    · simp only [fanPartialRoleCarrier,Sum.elim_inr,if_pos hi]
      rw [embedded_carrier_reindex inc ρ π (globalRole i) (localRole i) (hmatch i hi)]
    · simp only [fanPartialRoleCarrier,Sum.elim_inr,if_neg hi]

/-- Injectivity of role labels on the target class is inherited by their
indices in an embedded remaining carrier population. -/
theorem remaining_role_injOn {R ν N : ℕ} (B : Finset (Fin R))
    (globalRole : Fin R → Fin N) (hinj : Set.InjOn globalRole (B : Set _))
    (π : Equiv.Perm (Fin N)) (inc : Fin ν ↪ Fin N) (localRole : Fin R → Fin ν)
    (hmatch : ∀ i ∈ B, π.symm (globalRole i)=inc (localRole i)) :
    Set.InjOn localRole (B : Set _) := by
  intro i hi j hj he
  apply hinj hi hj
  apply π.symm.injective
  rw [hmatch i hi,hmatch j hj,he]

/-- Construct a total local role map on the canonical ordered remaining
slots. Only its values on the target class matter. The positivity premise
is exactly the nonempty remaining-population requirement in the local
hazard and joint-credit estimates. -/
theorem exists_remaining_fan_roles {R N : ℕ} (O : Finset (Fin N))
    (B : Finset (Fin R)) (globalRole : Fin R → Fin N)
    (hinj : Set.InjOn globalRole (B : Set _)) (hout : ∀ i ∈ B, globalRole i ∉ O)
    (π : Equiv.Perm (Fin N)) (hN : O.card < N) :
    ∃ localRole : Fin R → Fin (remainingCarrierSlots (outsideRoleSlots O π)).card,
      Set.InjOn localRole (B : Set _) ∧
      ∀ i ∈ B, π.symm (globalRole i)=remainingCarrierEmbedding (outsideRoleSlots O π) (localRole i) := by
  classical
  have hν : 0 < (remainingCarrierSlots (outsideRoleSlots O π)).card := by
    rw [remaining_carrier_card]
    omega
  let localRole := fun i => if hi : i ∈ B then remainingRoleIndex O π (globalRole i) (hout i hi)
    else (⟨0,hν⟩ : Fin (remainingCarrierSlots (outsideRoleSlots O π)).card)
  have hmatch (i : Fin R) (hi : i ∈ B) :
      π.symm (globalRole i)=remainingCarrierEmbedding (outsideRoleSlots O π) (localRole i) := by
    dsimp only [localRole]
    rw [dif_pos hi,remaining_role_index_apply]
  exact ⟨localRole,remaining_role_injOn B globalRole hinj π
    (remainingCarrierEmbedding (outsideRoleSlots O π)) localRole hmatch,hmatch⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RemainingFanOracle -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma remaining_outside_roles_fixed {N : ℕ} (O : Finset (Fin N)) (π : Equiv.Perm (Fin N))
    (ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card)) :
    outsideRoleSlots O (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)=
      outsideRoleSlots O π := by
  apply (outside_role_fiber O (outsideRoleSlots O π)
    (embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ) π ?_).mpr rfl
  intro r
  exact ρ.viaEmbedding_apply_of_notMem (remainingCarrierEmbedding (outsideRoleSlots O π))
    (outsideRoleSlots O π r) (by rintro ⟨i,hi⟩; exact remaining_carrier_excludes _ r i hi)

/-- Exact complete-oracle equality for a fan class and any other components
whose carrier assignments depend only on the observed outside-role slots.
This contains no expected-value premise: every query set has equal value
under the full-prior shuffle and the local partial-class representation. -/
theorem remaining_fan_objective_reindex {R g N : ℕ} (O : Finset (Fin N))
    (base : FanEdge R → Fin g) (fullItem : Fin N → Fin g)
    (B : Finset (Fin R)) (globalRole : Fin R → Fin N) (π : Equiv.Perm (Fin N))
    (localRole : Fin R → Fin (remainingCarrierSlots (outsideRoleSlots O π)).card)
    (hmatch : ∀ i ∈ B, π.symm (globalRole i)=remainingCarrierEmbedding (outsideRoleSlots O π) (localRole i))
    (other : ({r : Fin N // r ∈ O} → Fin N) → Objective g) (w : ℝ)
    (ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card)) :
    (fun S => other (outsideRoleSlots O
      (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)) S+
      w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base fullItem B globalRole
        (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)) S)) =
    (fun S => other (outsideRoleSlots O π) S+w*fanValue (fanCarriedAtoms
      (fanPartialRoleCarrier (fanPartialRoleCarrier base fullItem B globalRole π)
        (fun i => fullItem (remainingCarrierEmbedding (outsideRoleSlots O π) i)) B localRole ρ) S)) := by
  rw [remaining_outside_roles_fixed,partial_carrier_embedded_reindex base fullItem B globalRole π
    (remainingCarrierEmbedding (outsideRoleSlots O π)) localRole hmatch ρ]

/-- The carrier/oracle reindexing preserves the full actual policy run,
including its private state, on every chosen history. -/
theorem remaining_fan_run_reindex {Ω : Type} {R g N : ℕ} (O : Finset (Fin N))
    (base : FanEdge R → Fin g) (fullItem : Fin N → Fin g)
    (B : Finset (Fin R)) (globalRole : Fin R → Fin N) (π : Equiv.Perm (Fin N))
    (localRole : Fin R → Fin (remainingCarrierSlots (outsideRoleSlots O π)).card)
    (hmatch : ∀ i ∈ B, π.symm (globalRole i)=remainingCarrierEmbedding (outsideRoleSlots O π) (localRole i))
    (other : ({r : Fin N // r ∈ O} → Fin N) → Objective g) (w : ℝ)
    (ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card))
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ) (history : List (Fin g)) :
    timedRunList policy cap (fun S => other (outsideRoleSlots O
      (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)) S+
      w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base fullItem B globalRole
        (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)) S)) seed times history =
    timedRunList policy cap (fun S => other (outsideRoleSlots O π) S+w*fanValue (fanCarriedAtoms
      (fanPartialRoleCarrier (fanPartialRoleCarrier base fullItem B globalRole π)
        (fun i => fullItem (remainingCarrierEmbedding (outsideRoleSlots O π) i)) B localRole ρ) S)) seed times history := by
  rw [remaining_fan_objective_reindex O base fullItem B globalRole π localRole hmatch other w ρ]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OutsideRoleOracle -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Carrier map for a component whose moving roles are all among the
observed outside roles. This definition uses only the observed slots. -/
noncomputable def outsideObservedFanCarrier {R g N : ℕ} (O : Finset (Fin N))
    (base : FanEdge R → Fin g) (item : Fin N → Fin g)
    (B : Finset (Fin R)) (role : Fin R → Fin N)
    (hout : ∀ i ∈ B, role i ∈ O) (obs : {r : Fin N // r ∈ O} → Fin N) : FanEdge R → Fin g := by
  classical
  exact Sum.elim (fun i => base (.inl i)) (fun i =>
    if hi : i ∈ B then item (obs ⟨role i,hout i hi⟩) else base (.inr i))

/-- Revealing outside-role slots determines every oracle contribution
whose roles lie outside the target class. This is an equality of complete
carrier maps, so it applies to every query and every execution history. -/
theorem outside_observed_fan_carrier_eq {R g N : ℕ} (O : Finset (Fin N))
    (base : FanEdge R → Fin g) (item : Fin N → Fin g)
    (B : Finset (Fin R)) (role : Fin R → Fin N) (hout : ∀ i ∈ B, role i ∈ O)
    (π : Equiv.Perm (Fin N)) :
    outsideObservedFanCarrier O base item B role hout (outsideRoleSlots O π) =
      fanPartialRoleCarrier base item B role π := by
  classical
  funext x
  cases x with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ B <;>
      simp [outsideObservedFanCarrier,fanPartialRoleCarrier,outsideRoleSlots,hi]

/-- The entire sum of other component objectives factors explicitly
through the outside-role observations. Component values are arbitrary
functions of their carried atom sets, so pair gadgets as well as fans can
use this oracle identity; no probabilistic fan estimate is assumed. -/
theorem outside_role_sum_oracle {ι : Type*} [Fintype ι] {g N : ℕ}
    (R : ι → ℕ) (O : Finset (Fin N))
    (base : ∀ c, FanEdge (R c) → Fin g) (item : Fin N → Fin g)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin N)
    (hout : ∀ c i, i ∈ B c → role c i ∈ O)
    (value : ∀ c, Finset (FanEdge (R c)) → ℝ) (w : ι → ℝ)
    (fixed : Objective g) (π : Equiv.Perm (Fin N)) :
    (fun X => fixed X+∑ c, w c*value c
      (fanCarriedAtoms (fanPartialRoleCarrier (base c) item (B c) (role c) π) X)) =
    (fun X => fixed X+∑ c, w c*value c
      (fanCarriedAtoms (outsideObservedFanCarrier O (base c) item (B c) (role c) (hout c)
        (outsideRoleSlots O π)) X)) := by
  simp_rw [outside_observed_fan_carrier_eq]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.MultiLevelFanObjective -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- An explicit sum of carried component objectives on one common level
role prior. Values are arbitrary atom-set functions; weights are explicit. -/
noncomputable def multiLevelFanObjective {ι : Type*} [Fintype ι] {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (value : ∀ c, Finset (FanEdge (R c)) → ℝ) (w : ι → ℝ) (fixed : Objective g)
    (π : ∀ j, Equiv.Perm (Fin (ν j))) : Objective g := fun X =>
  fixed X+∑ c, w c*value c (fanCarriedAtoms (multiLevelFanCarrier ν (good c) item (slot c) π) X)

/-- The complete other-component oracle after revealing exactly the
outside occupied roles of a chosen level. -/
noncomputable def multiLevelOtherOracle {ι : Type*} [Fintype ι] [DecidableEq ι] {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (value : ∀ c, Finset (FanEdge (R c)) → ℝ) (w : ι → ℝ) (fixed : Objective g)
    (target : ι) (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (obs : {r : Fin (ν ℓ) // r ∈ multiLevelOutsideRoles R slot target ℓ hν} → Fin (ν ℓ)) :
    Objective g := fun X => fixed X+∑ c, if hc : c=target then 0 else
      w c*value c (fanCarriedAtoms (outsideObservedFanCarrier
        (multiLevelOutsideRoles R slot target ℓ hν) (multiLevelFanCarrier ν (good c) item (slot c) π)
        (fun j => item ⟨ℓ,j⟩) (levelFanBadClass (slot c) ℓ) (levelFanRole (slot c) ℓ hν)
        (other_level_role_mem R slot target ℓ hν c hc) obs) X)

/-- Exact complete-oracle decomposition on one coordinate of the common
product prior. The other oracle is constructed above, not assumed to exist.
Together with the outside-role separation and load bound, this supplies
the family form required by the full-prior actual hazard and credit lemmas. -/
theorem multi_level_objective_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (value : ∀ c, Finset (FanEdge (R c)) → ℝ) (w : ι → ℝ) (fixed : Objective g)
    (target : ι) (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (ρ : Equiv.Perm (Fin (ν ℓ))) :
    multiLevelFanObjective R ν good item slot value w fixed (Function.update π ℓ ρ) =
      (fun X => multiLevelOtherOracle R ν good item slot value w fixed target π ℓ hν
        (outsideRoleSlots (multiLevelOutsideRoles R slot target ℓ hν) ρ) X+
      w target*value target (fanCarriedAtoms
        (fanPartialRoleCarrier (multiLevelFanCarrier ν (good target) item (slot target) π)
          (fun j => item ⟨ℓ,j⟩) (levelFanBadClass (slot target) ℓ) (levelFanRole (slot target) ℓ hν) ρ) X)) := by
  classical
  funext X
  let C := fun c => w c*value c
    (fanCarriedAtoms (multiLevelFanCarrier ν (good c) item (slot c) (Function.update π ℓ ρ)) X)
  have he (c : ι) (hc : c ≠ target) :
      outsideObservedFanCarrier (multiLevelOutsideRoles R slot target ℓ hν)
        (multiLevelFanCarrier ν (good c) item (slot c) π) (fun j => item ⟨ℓ,j⟩)
        (levelFanBadClass (slot c) ℓ) (levelFanRole (slot c) ℓ hν)
        (other_level_role_mem R slot target ℓ hν c hc)
        (outsideRoleSlots (multiLevelOutsideRoles R slot target ℓ hν) ρ) =
      multiLevelFanCarrier ν (good c) item (slot c) (Function.update π ℓ ρ) := by
    rw [outside_observed_fan_carrier_eq]
    exact (multi_level_carrier_coordinate ν (good c) item (slot c) π ℓ hν ρ).symm
  have hsum : (∑ c, if c=target then 0 else C c)+C target=∑ c, C c := by
    calc
      _ = (∑ c, if c=target then 0 else C c)+(∑ c, if c=target then C c else 0) := by simp
      _ = ∑ c, ((if c=target then 0 else C c)+(if c=target then C c else 0)) := sum_add_distrib.symm
      _ = _ := by
        apply sum_congr rfl
        intro c _
        by_cases hc : c=target <;> simp [hc]
  unfold multiLevelFanObjective multiLevelOtherOracle
  rw [←multi_level_carrier_coordinate ν (good target) item (slot target) π ℓ hν ρ]
  have hterms : (∑ c, if hc : c=target then (0 : ℝ) else w c*value c
      (fanCarriedAtoms (outsideObservedFanCarrier (multiLevelOutsideRoles R slot target ℓ hν)
        (multiLevelFanCarrier ν (good c) item (slot c) π) (fun j => item ⟨ℓ,j⟩)
        (levelFanBadClass (slot c) ℓ) (levelFanRole (slot c) ℓ hν)
        (other_level_role_mem R slot target ℓ hν c hc)
        (outsideRoleSlots (multiLevelOutsideRoles R slot target ℓ hν) ρ)) X)) =
      ∑ c, if c=target then 0 else C c := by
    apply sum_congr rfl
    intro c _
    by_cases hc : c=target
    · simp [hc]
    · simp only [dif_neg hc,if_neg hc,he c hc,C]
  rw [hterms]
  change fixed X+(∑ c, C c)=fixed X+(∑ c, if c=target then 0 else C c)+C target
  rw [add_assoc,hsum]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedLevelFamilyModel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exact static data for the grouped fan part of a common transfer family.
These fields describe finite sizes, injections, component values/weights,
and harmonic block classes. They contain no online, probabilistic, or
expected-value conclusion. Existence and objective validity remain separate
construction obligations; the fan analysis proves consequences of this data. -/
structure GroupedLevelFamily (m N q r g : ℕ) where
  size : Fin m → ℕ
  size_pos : ∀ j, 0 < size j
  blocks : Fin r → ℕ
  component : Fin m → Fin r
  component_injective : Function.Injective component
  item : ((j : Fin m) × Fin (size j)) → Fin g
  item_injective : Function.Injective item
  slot : ∀ c, Fin (12*(blocks c+1)) → (j : Fin m) × Fin (size j)
  slot_injective : Function.Injective (fun x : (c : Fin r) × Fin (12*(blocks c+1)) => slot x.1 x.2)
  good : (∀ j, Equiv.Perm (Fin (size j*q))) → ∀ c, Fin (12*(blocks c+1)) → Fin g
  value : ∀ c, Finset (FanEdge (12*(blocks c+1))) → ℝ
  weight : Fin r → ℝ
  fixed : Objective g
  fan_blocks : ∀ j, N ≤ j.val → blocks (component j)+1=size j*q
  fan_value : ∀ j, N ≤ j.val → value (component j)=fanValue
  fan_weight : ∀ j, N ≤ j.val → weight (component j)=1/(24*(size j*q : ℝ))
  fan_good : ∀ τ j (hj : N ≤ j.val) i,
    good τ (component j) i=item ⟨j,spokeOwner (τ j) (Fin.cast (fan_blocks j hj) (groupOf i))⟩
  classes : ∀ j, Fin N → Finset (Fin (size j*q))
  classes_disjoint : ∀ j, N ≤ j.val → Pairwise (fun d e => Disjoint (classes j d) (classes j e))
  classes_cover : ∀ j, N ≤ j.val → ∀ p : Fin (size j*q), ∃ d, p ∈ classes j d
  classes_fraction : ∀ j, N ≤ j.val → ∀ d,
    (((classes j d).card : ℝ)/(size j*q : ℕ))=harmonicWeight N d
  classes_slots : ∀ j (hj : N ≤ j.val) (d : Fin N),
    levelFanBadClass (slot (component j)) (cyclicPrevious j (d.val+1))=
      groupVertices (univ.filter (fun p => Fin.cast (fan_blocks j hj) p ∈ classes j d))
  outside_lt : ∀ j (hj : N ≤ j.val) (d : Fin N),
    (multiLevelOutsideRoles (fun c => 12*(blocks c+1)) slot (component j)
      (cyclicPrevious j (d.val+1)) (size_pos _)).card < size (cyclicPrevious j (d.val+1))

namespace GroupedLevelFamily

abbrev TokenPrior {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) :=
  ∀ j, Equiv.Perm (Fin (D.size j*q))

abbrev RolePrior {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) :=
  ∀ j, Equiv.Perm (Fin (D.size j))

noncomputable abbrev objective {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) : Objective g :=
  multiLevelFanObjective (fun c => 12*(D.blocks c+1)) D.size (D.good τ) D.item D.slot
    D.value D.weight D.fixed π

noncomputable abbrev owner {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (j : Fin m) (a : Fin (D.size j)) : Fin g := D.item ⟨j,a⟩

noncomputable abbrev carrier {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) : FanEdge (12*(D.blocks (D.component j)+1)) → Fin g :=
  multiLevelFanCarrier D.size (D.good τ (D.component j)) D.item (D.slot (D.component j)) π

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.MultiLevelCarrierSeparation -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- A bad carrier assigned to another level cannot be an item of the
resampled level. This holds on every common-prior outcome. -/
theorem multi_level_bad_other_level {m R g : ℕ} (ν : Fin m → ℕ)
    (good : Fin R → Fin g) (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (hi : Function.Injective item) (slot : Fin R → (j : Fin m) × Fin (ν j))
    (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m)
    (i : Fin R) (hb : i ∉ levelFanBadClass slot ℓ) (j : Fin (ν ℓ)) :
    multiLevelFanCarrier ν good item slot π (.inr i) ≠ item ⟨ℓ,j⟩ := by
  intro he
  have hs := congrArg Sigma.fst (hi he)
  apply hb
  exact mem_filter.mpr ⟨mem_univ _,hs⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHarmonic -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma harmonicMass_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicMass N := by
  unfold harmonicMass
  apply sum_pos
  · intro d _
    positivity
  · exact ⟨⟨0,by omega⟩,mem_univ _⟩

lemma harmonicWeight_nonneg (N : ℕ) (d : Fin N) : 0 ≤ harmonicWeight N d := by
  have hN : 1 ≤ N := by have h := d.isLt; omega
  have hH := harmonicMass_pos hN
  unfold harmonicWeight
  positivity

lemma harmonicWeight_sum {N : ℕ} (hN : 1 ≤ N) : ∑ d : Fin N, harmonicWeight N d = 1 := by
  have hH := harmonicMass_pos hN
  have he (d : Fin N) : harmonicWeight N d = (1/harmonicMass N)*(1/((d.val : ℝ)+1)) := by
    unfold harmonicWeight
    field_simp
  simp_rw [he]
  rw [← mul_sum]
  change (1/harmonicMass N)*harmonicMass N = 1
  exact one_div_mul_cancel hH.ne'

lemma arrivalStepPath_bounds {L : ℕ} (w τ : Fin L → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hterm : (∑ i, w i) ≤ 1) (t : ℝ) :
    0 ≤ arrivalStepPath w τ t ∧ arrivalStepPath w τ t ≤ 1 := by
  constructor
  · exact sum_nonneg (fun i _ => by split_ifs <;> linarith [hw i])
  · apply le_trans _ hterm
    exact sum_le_sum (fun i _ => by split_ifs <;> linarith [hw i])

lemma arrivalInteraction_bounds {m N : ℕ} (hN : 1 ≤ N) (L : Fin m → ℕ)
    (w τ : ∀ j, Fin (L j) → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    (hterm : ∀ j, (∑ i, w j i) ≤ 1) (j : Fin m) :
    0 ≤ arrivalInteraction N L w τ j ∧ arrivalInteraction N L w τ j ≤ 1 := by
  have hk (t : ℝ) : 0 ≤ levelKernel N (fun j => arrivalStepPath (w j) (τ j)) j t ∧
      levelKernel N (fun j => arrivalStepPath (w j) (τ j)) j t ≤ 1 := by
    constructor
    · exact sum_nonneg (fun d _ => mul_nonneg (harmonicWeight_nonneg N d)
        (arrivalStepPath_bounds _ _ (hw _) (hterm _) t).1)
    · calc
        _ ≤ ∑ d : Fin N, harmonicWeight N d := sum_le_sum (fun d _ =>
          mul_le_of_le_one_right (harmonicWeight_nonneg N d)
            (arrivalStepPath_bounds _ _ (hw _) (hterm _) t).2)
        _ = 1 := harmonicWeight_sum hN
  constructor
  · exact sum_nonneg (fun i _ => mul_nonneg (hw j i) (hk (τ j i)).1)
  · apply le_trans _ (hterm j)
    exact sum_le_sum (fun i _ => mul_le_of_le_one_right (hw j i) (hk (τ j i)).2)

/-- On every retained level j≥N, the cyclic predecessor is the ordinary
noncyclic predecessor, so the conclusion counts exactly j-d, d=1,...,N. -/
lemma cyclicPrevious_tail {m N : ℕ} (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val) (d : Fin N) :
    (cyclicPrevious j (d.val+1)).val = j.val-(d.val+1) := by
  have hd : d.val+1 < m := by omega
  have hdj : d.val+1 ≤ j.val := by omega
  dsimp [cyclicPrevious]
  rw [Nat.mod_eq_of_lt hd]
  rw [show j.val+m-(d.val+1) = (j.val-(d.val+1))+m by omega,
    Nat.add_mod,Nat.mod_self,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

/-- `bu3:harm` for finite rejection steps, conditional on the exact generic
control input from Transfer. Removing the first N rows costs at most N. -/
theorem grouped_harmonic (hcontrol : TransferStepControl) : GroupedHarmonic := by
  intro m N hN hm L w τ hw hτ hterm η hη hinc
  have hc := hcontrol m N hN hm L w τ hw hτ hterm (2*η) hinc
  have hrow (j : Fin m) : (∑ i, w j i*(1-levelKernel N
      (fun j => arrivalStepPath (w j) (τ j)) j (τ j i))) =
      (∑ i, w j i)-arrivalInteraction N L w τ j := by
    simp only [arrivalInteraction,mul_sub,mul_one,sum_sub_distrib]
  simp_rw [hrow] at hc
  rw [sum_sub_distrib] at hc
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscaled := (div_le_iff₀ hmpos).mp hc
  have htermId : (∑ j, ∑ i, w j i) = (m : ℝ)*arrivalTerminalMean L w := by
    unfold arrivalTerminalMean
    rw [mul_div_cancel₀ _ hmpos.ne']
  rw [htermId] at hscaled
  have hbound (j : Fin m) := arrivalInteraction_bounds hN L w τ hw hterm j
  have hdrop : (∑ j : Fin m, arrivalInteraction N L w τ j) ≤
      (∑ j : Fin m, if N ≤ j.val then arrivalInteraction N L w τ j else 0)+N := by
    have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => show
        arrivalInteraction N L w τ j ≤
          (if N ≤ j.val then arrivalInteraction N L w τ j else 0)+
          (if j.val < N then (1 : ℝ) else 0) from by
      by_cases hj : N ≤ j.val
      · simp [hj,not_lt.mpr hj]
      · simp only [hj,ite_false,not_le.mp hj,ite_true,zero_add]
        exact (hbound j).2)
    rw [sum_add_distrib] at hh
    have hcard : ((univ.filter (fun j : Fin m => j.val < N)).card : ℝ) ≤ N := by
      have h := boundary_count_margins m N 0
      simpa using (show ((univ.filter (fun j : Fin m => ¬(N ≤ j.val ∧ j.val+0 < m))).card : ℝ) ≤ N+0 by exact_mod_cast h)
    simp only [sum_boole] at hh
    linarith
  have he : (m : ℝ)*(9/(8*harmonicMass N)) = 9*m/(8*harmonicMass N) := by ring
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedLevelFamily -/
section
namespace SubmodularSecretary.FanBound
open Finset
namespace GroupedLevelFamily

lemma owner_injective {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (j : Fin m) :
    Function.Injective (D.owner j) := by
  intro a b he
  exact eq_of_heq (Sigma.mk.inj (D.item_injective he)).2

lemma component_slot_injective {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (c : Fin r) :
    Function.Injective (D.slot c) := by
  intro a b he
  exact eq_of_heq (Sigma.mk.inj (D.slot_injective (show D.slot c a=D.slot c b from he))).2

lemma bad_carrier_injective {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) :
    Function.Injective (fun i => D.carrier τ π j (.inr i)) :=
  multi_level_bad_carrier_injective D.size (D.good τ (D.component j)) D.item
    (D.slot (D.component j)) D.item_injective (D.component_slot_injective _) π

/-- Covering harmonic block classes force every active fan's bad slot
strictly below its owner level. This separation is a consequence of the
static class assignment, not an additional stochastic assumption. -/
theorem bad_slot_lower_level {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (12*(D.blocks (D.component j)+1))) :
    (D.slot (D.component j) i).1.val < j.val := by
  obtain ⟨d,hd⟩ := D.classes_cover j hj (Fin.cast (D.fan_blocks j hj) (groupOf i))
  have hi : i ∈ levelFanBadClass (D.slot (D.component j)) (cyclicPrevious j (d.val+1)) := by
    rw [D.classes_slots j hj d]
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have he := (mem_filter.mp hi).2
  rw [he,cyclicPrevious_tail hm j hj d]
  have hdN := d.isLt
  omega

lemma owner_bad_disjoint {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) (hj : N ≤ j.val)
    (a : Fin (D.size j)) (i : Fin (12*(D.blocks (D.component j)+1))) :
    D.owner j a ≠ D.carrier τ π j (.inr i) := by
  intro he
  apply multi_level_bad_other_level D.size (D.good τ (D.component j)) D.item D.item_injective
    (D.slot (D.component j)) π j i _ a he.symm
  intro hi
  have hsame := (mem_filter.mp hi).2
  have hlt := D.bad_slot_lower_level hm j hj i
  rw [hsame] at hlt
  exact (lt_irrefl _ hlt)

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.UniformFailureCharge -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- A simultaneous high-probability estimate admits a measurable error
majorant that works for every index, including a nonmeasurably chosen one.
Only the fixed-index quantities and the common failure event are measured. -/
theorem uniform_failure_charge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (e C ζ : ℝ) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hbound : ∀ i ω, f i ω-g i ω ≤ C)
    (hp : 1-ζ ≤ μ.real {ω | ∀ i, f i ω-e ≤ g i ω}) :
    ∃ err : Ω → ℝ, Measurable err ∧ Integrable err μ ∧
      (∀ ω, 0 ≤ err ω) ∧ (∀ i ω, f i ω-g i ω ≤ err ω) ∧
      (∫ ω, err ω ∂μ) ≤ e+C*ζ := by
  classical
  let G := {ω | ∀ i, f i ω-e ≤ g i ω}
  have hG : MeasurableSet G := by
    have hs : G=⋂ i, {ω | f i ω-e ≤ g i ω} := by ext ω; simp [G]
    rw [hs]
    exact MeasurableSet.iInter (fun i => measurableSet_le ((hf i).sub_const e) (hg i))
  let err := fun ω => e+Gᶜ.indicator (fun _ => C) ω
  have hi : Integrable (Gᶜ.indicator (fun _ => C)) μ := (integrable_const C).indicator hG.compl
  have hm : Measurable err := measurable_const.add (measurable_const.indicator hG.compl)
  refine ⟨err,hm,(integrable_const e).add hi,?_,?_,?_⟩
  · intro ω
    dsimp only [err]
    exact add_nonneg he (indicator_nonneg (fun _ _ => hC) _)
  · intro i ω
    by_cases hω : ω ∈ G
    · simp only [err,indicator_of_notMem (notMem_compl_iff.mpr hω),add_zero]
      have hh := hω i
      linarith
    · rw [show err ω=e+C by simp only [err,indicator_of_mem (show ω ∈ Gᶜ from hω)]]
      linarith [hbound i ω]
  · have hbad : μ.real Gᶜ ≤ ζ := by
      rw [probReal_compl_eq_one_sub hG]
      linarith
    dsimp only [err]
    rw [integral_add (integrable_const e) hi,integral_const,probReal_univ,one_smul,
      integral_indicator hG.compl,integral_const,measureReal_restrict_apply MeasurableSet.univ,
      univ_inter,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hbad hC]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FiniteDeficit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma finiteDeficit_nonneg {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → Ω → ℝ) (ω : Ω) : 0 ≤ finiteDeficit f g ω := by
  classical
  let i : ι := Classical.choice inferInstance
  exact (le_max_right _ _).trans (le_sup' (fun i => max (f i ω-g i ω) 0) (mem_univ i))

lemma le_finiteDeficit {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → Ω → ℝ) (i : ι) (ω : Ω) : f i ω-g i ω ≤ finiteDeficit f g ω :=
  (le_max_left _ _).trans (le_sup' (fun i => max (f i ω-g i ω) 0) (mem_univ i))

lemma finiteDeficit_le {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    (f g : ι → Ω → ℝ) (ω : Ω) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, f i ω-g i ω ≤ C) : finiteDeficit f g ω ≤ C :=
  sup'_le univ_nonempty _ (fun i _ => max_le (h i) hC)

lemma finiteDeficit_measurable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (f g : ι → Ω → ℝ) (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i)) :
    Measurable (finiteDeficit f g) := by
  have hh := Finset.measurable_sup' (s := (univ : Finset ι)) univ_nonempty
    (f := fun i ω => max (f i ω-g i ω) 0) (fun i _ => ((hf i).sub (hg i)).max measurable_const)
  convert hh using 1
  funext ω
  exact (Finset.sup'_apply univ_nonempty (fun i ω => max (f i ω-g i ω) 0) ω).symm

lemma finiteDeficit_integrable {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : ι → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ω, f i ω-g i ω ≤ C) :
    Integrable (finiteDeficit f g) μ :=
  Integrable.of_mem_Icc 0 C (finiteDeficit_measurable f g hf hg).aemeasurable
    (Filter.Eventually.of_forall (fun ω => ⟨finiteDeficit_nonneg f g ω,
      finiteDeficit_le f g ω C hC (fun i => h i ω)⟩))

end SubmodularSecretary.FanBound
end


/-! ## FanBound.GroupedCreditMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set
attribute [local instance] Classical.propDecidable

lemma sum_upper_with_margins (R A B : ℕ) (f : Fin R → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ i, f i ≤ 1) (hi : ∀ i, A ≤ i.val → i.val+B < R → f i ≤ b) :
    (∑ i, f i) ≤ R*b+(A+B) := by
  have hh := sum_lower_with_margins R A B (fun i => 1-f i) (1-b)
    (by linarith) (fun i => by linarith [hf i]) (fun i h1 h2 => by linarith [hi i h1 h2])
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  linarith

lemma boundary_center_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1+u^2)/2-theta u := by
  rw [← uniform_boundary_section_integral hu]
  apply integral_nonneg_of_ae
  exact (ae_restrict_mem measurableSet_Icc).mono (fun s hs => (boundarySection_bounds u hs hs hs).1)

noncomputable def selectedBoundaryCenter {n : ℕ} [NeZero n] (t : Fin n → FanTime)
    (Z : Finset (Fin n)) : ℝ :=
  ∫ a : Fin n, if a ∈ Z then (1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t else 0
    ∂finiteUniform (Fin n)

lemma selectedBoundaryCenter_nonneg {n : ℕ} [NeZero n] (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    0 ≤ selectedBoundaryCenter t Z := by
  apply integral_nonneg
  intro a
  dsimp only
  split_ifs
  · have hb := boundary_center_nonneg (t a).property
    have he := (empirical_error_cdf (NeZero.pos n) t).1
    positivity
  · rfl

lemma integral_unit_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∫ x, f x ∂μ) ∧ (∫ x, f x ∂μ) ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hf x).1]
      exact (hf x).2))
  simp only [probReal_univ,mul_one,Real.norm_eq_abs] at h
  exact ⟨integral_nonneg (fun x => (hf x).1),(le_abs_self _).trans h⟩

lemma boundary_cost_sum_mean {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    (∑ p : Fin (n*q), ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z,
      boundaryRightCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) +
    (∑ p : Fin (n*q), ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z,
      boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤
      2*(n*q : ℕ)*selectedBoundaryCenter t Z+22 := by
  have hb : 0 ≤ selectedBoundaryCenter t Z+8/(n*q : ℕ) := by
    have h := selectedBoundaryCenter_nonneg t Z
    positivity
  have hr (p : Fin (n*q)) :
      (∫ τ : Equiv.Perm (Fin (n*q)), ∫ z, boundaryRightCost t Z (spokeOwner τ) z p
        ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤ 1 := by
    exact (integral_unit_bounds _ _ (fun τ => integral_unit_bounds _ _
      (fun z => boundaryRightCost_bounds t Z (spokeOwner τ) z p))).2
  have hl (p : Fin (n*q)) :
      (∫ τ : Equiv.Perm (Fin (n*q)), ∫ z, boundaryLeftCost t Z (spokeOwner τ) z p
        ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))) ≤ 1 := by
    exact (integral_unit_bounds _ _ (fun τ => integral_unit_bounds _ _
      (fun z => boundaryLeftCost_bounds t Z (spokeOwner τ) z p))).2
  have h1 := sum_upper_with_margins (n*q) 2 1 _ _ hb hr (fun p hp hn => boundaryRightCost_mean t Z p hp hn)
  have h2 := sum_upper_with_margins (n*q) 2 1 _ _ hb hl (fun p hp hn => boundaryLeftCost_mean t Z p hp hn)
  have hM : ((n*q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne q)
  have hc : ((n*q : ℕ) : ℝ)*(8/(n*q : ℕ)) = 8 := mul_div_cancel₀ _ hM
  norm_num only [Nat.cast_ofNat] at h1 h2
  nlinarith

noncomputable def groupedCreditConditionalCost {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) : ℝ :=
  ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z, groupedCreditCost t Z (spokeOwner τ) z
    ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))

lemma grouped_credit_conditional_cost_split {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    groupedCreditConditionalCost (q := q) t Z =
    q*(∑ a, if a ∈ Z then 11*(t a : ℝ) else 0) +
    (∑ p : Fin (n*q), ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z,
      boundaryRightCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) +
    (∑ p : Fin (n*q), ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z,
      boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))
      ∂finiteUniform (Equiv.Perm (Fin (n*q)))) := by
  have he (τ : Equiv.Perm (Fin (n*q))) (p : Fin (n*q)) :
      Integrable (fun z => blockEarlyCost t Z (spokeOwner τ) z p) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 11 (blockEarlyCost_measurable t Z (spokeOwner τ) p).aemeasurable
      (Filter.Eventually.of_forall (fun z => blockEarlyCost_bounds t Z (spokeOwner τ) z p))
  have hr (τ : Equiv.Perm (Fin (n*q))) (p : Fin (n*q)) :
      Integrable (fun z => boundaryRightCost t Z (spokeOwner τ) z p) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 1 (boundaryRightCost_measurable t Z (spokeOwner τ) p).aemeasurable
      (Filter.Eventually.of_forall (fun z => boundaryRightCost_bounds t Z (spokeOwner τ) z p))
  have hl (τ : Equiv.Perm (Fin (n*q))) (p : Fin (n*q)) :
      Integrable (fun z => boundaryLeftCost t Z (spokeOwner τ) z p) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 1 (boundaryLeftCost_measurable t Z (spokeOwner τ) p).aemeasurable
      (Filter.Eventually.of_forall (fun z => boundaryLeftCost_bounds t Z (spokeOwner τ) z p))
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, groupedCreditCost t Z (spokeOwner τ) z ∂uniformClocks (12*(n*q))) =
      q*(∑ a, if a ∈ Z then 11*(t a : ℝ) else 0) +
      (∑ p, ∫ z, boundaryRightCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) +
      (∑ p, ∫ z, boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) := by
    unfold groupedCreditCost groupedCreditCostAt
    rw [integral_finsetSum (f := fun p z => blockEarlyCost t Z (spokeOwner τ) z p +
      boundaryRightCost t Z (spokeOwner τ) z p + boundaryLeftCost t Z (spokeOwner τ) z p)
      _ (fun p _ => ((he τ p).add (hr τ p)).add (hl τ p))]
    have hx (p : Fin (n*q)) :
        (∫ z, blockEarlyCost t Z (spokeOwner τ) z p + boundaryRightCost t Z (spokeOwner τ) z p +
          boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) =
        (∫ z, blockEarlyCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) +
        (∫ z, boundaryRightCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) +
        (∫ z, boundaryLeftCost t Z (spokeOwner τ) z p ∂uniformClocks (12*(n*q))) := by
      rw [integral_add (f := fun z => blockEarlyCost t Z (spokeOwner τ) z p +
        boundaryRightCost t Z (spokeOwner τ) z p) (g := fun z => boundaryLeftCost t Z (spokeOwner τ) z p)
        ((he τ p).add (hr τ p)) (hl τ p),
        integral_add (f := fun z => blockEarlyCost t Z (spokeOwner τ) z p)
          (g := fun z => boundaryRightCost t Z (spokeOwner τ) z p) (he τ p) (hr τ p)]
    simp_rw [hx,blockEarlyCost_mean]
    rw [sum_add_distrib,sum_add_distrib,owner_sum τ (fun a => if a ∈ Z then 11*(t a : ℝ) else 0)]
  unfold groupedCreditConditionalCost
  simp_rw [hτ]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite]
  simp only [integral_const,probReal_univ,one_smul]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_finsetSum _ (fun _ _ => Integrable.of_finite)]

/-- Uniform fixed-rejected-set mean of the local upper cost. The finite
correction 22 consists of 16 for four-token sampling and 6 for end boundaries. -/
theorem grouped_credit_cost_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    groupedCreditConditionalCost (q := q) t Z ≤
    q*(∑ a, if a ∈ Z then 11*(t a : ℝ) else 0)+2*(n*q : ℕ)*selectedBoundaryCenter t Z+22 := by
  rw [grouped_credit_conditional_cost_split]
  have h := boundary_cost_sum_mean (q := q) t Z
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditCenter -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
attribute [local instance] Classical.propDecidable

lemma groupVertices_card_real {M : ℕ} (S : Finset (Fin M)) :
    ((groupVertices S).card : ℝ) = 12*S.card := by
  rw [groupVertices,filter_card_sum_univ,sum_bad_by_blocks]
  simp only [mem_univ,true_and,blockEdge_group,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  simp

lemma rejectedBlocks_card_real {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (Z : Finset (Fin n)) :
    ((rejectedBlocks τ Z).card : ℝ) = q*Z.card := by
  rw [rejectedBlocks,filter_card_sum_univ]
  simp only [mem_univ,true_and]
  rw [owner_sum τ (fun a => if a ∈ Z then (1 : ℝ) else 0)]
  simp

lemma rejected_vertices_card {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (Z : Finset (Fin n)) :
    ((groupVertices (rejectedBlocks τ Z)).card : ℝ) = 12*q*Z.card := by
  rw [groupVertices_card_real,rejectedBlocks_card_real]
  ring

lemma grouped_credit_center_identity {n q : ℕ} [NeZero n]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    q*(∑ a, if a ∈ Z then 11*(t a : ℝ) else 0)+2*(n*q : ℕ)*selectedBoundaryCenter t Z =
      12*q*Z.card-12*(n*q : ℕ)*groupedGammaCredit t Z+4*q*Z.card*empiricalError t := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hs : (∑ a ∈ Z, 11*(t a : ℝ)) +
      2*(∑ a ∈ Z, ((1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t)) =
      12*Z.card-12*(∑ a ∈ Z, gammaBlock (t a))+4*Z.card*empiricalError t := by
    calc
      _ = ∑ a ∈ Z, (11*(t a : ℝ)+2*((1+(t a : ℝ)^2)/2-theta (t a)+2*empiricalError t)) := by
        simp only [sum_add_distrib,mul_sum,mul_add]
      _ = ∑ a ∈ Z, (12*(1-gammaBlock (t a))+4*empiricalError t) :=
        sum_congr rfl (fun a _ => block_credit_center (t a) (empiricalError t))
      _ = _ := by
        simp only [mul_sub,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
        ring
  unfold selectedBoundaryCenter groupedGammaCredit
  rw [finiteUniform_integral,integral_rejectionMeasure]
  simp only [Fintype.card_fin]
  simp only [sum_ite_mem,univ_inter]
  push_cast
  have hc (x : ℝ) : (n : ℝ)*q*((n : ℝ)⁻¹*x) = q*x := by field_simp
  have hc' (x : ℝ) : (n : ℝ)*q*((1/(n : ℝ))*x) = q*x := by field_simp
  have hc2 (x : ℝ) : 2*((n : ℝ)*q)*((n : ℝ)⁻¹*x) = 2*q*x := by
    rw [mul_assoc 2,hc]
    ring
  have hc12 (x : ℝ) : 12*((n : ℝ)*q)*((1/(n : ℝ))*x) = 12*q*x := by
    rw [mul_assoc 12,hc']
    ring
  rw [hc2,hc12]
  nlinarith only [congrArg (fun x : ℝ => (q : ℝ)*x) hs]

/-- The local cost's mean leaves the desired gamma credit after subtracting
4M times the empirical owner-time discrepancy and the finite correction 22. -/
theorem grouped_credit_centered_mean {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    groupedCreditConditionalCost (q := q) t Z ≤
      12*q*Z.card-12*(n*q : ℕ)*groupedGammaCredit t Z+4*(n*q : ℕ)*empiricalError t+22 := by
  have h := grouped_credit_cost_mean_bound (q := q) t Z
  rw [grouped_credit_center_identity] at h
  have hZ : (Z.card : ℝ) ≤ n := by exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have hε := (empirical_error_cdf (NeZero.pos n) t).1
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have he := mul_le_mul_of_nonneg_right hZ (show 0 ≤ 4*(q : ℝ)*empiricalError t by positivity)
  push_cast at h ⊢
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedLocality -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Swapping two owner tokens affects at most four adjacent boundaries. -/
theorem shared_count_swap_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) (a b : Fin (n*q)) :
    |(sharedLocalCount (fun k => t (spokeOwner (τ * Equiv.swap a b) k)) z
        (rejectedBlocks (τ * Equiv.swap a b) Z) : ℝ)-
      sharedLocalCount (fun k => t (spokeOwner τ k)) z (rejectedBlocks τ Z)| ≤ 4 := by
  classical
  let A := intervalCenters (n*q) 1 0 a ∪ intervalCenters (n*q) 1 0 b
  have hh : |(sharedLocalCount (fun k => t (spokeOwner (τ * Equiv.swap a b) k)) z
        (rejectedBlocks (τ * Equiv.swap a b) Z) : ℝ)-
      sharedLocalCount (fun k => t (spokeOwner τ k)) z (rejectedBlocks τ Z)| ≤ A.card := by
    unfold sharedLocalCount
    apply filter_card_change_le
    intro p _ hpA
    by_cases hp : 0 < p.val
    · have ho (k : Fin (n*q)) (h1 : p.val ≤ k.val+1) (h2 : k.val ≤ p.val) :
          spokeOwner (τ * Equiv.swap a b) k = spokeOwner τ k := by
        have hka : k ≠ a := by
          intro he
          subst k
          exact hpA (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h1,by omega⟩))
        have hkb : k ≠ b := by
          intro he
          subst k
          exact hpA (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1,by omega⟩))
        simp only [spokeOwner,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hka hkb]
      have h0 := ho p (by omega) le_rfl
      have h1 := ho (previousBlock p) (by dsimp [previousBlock]; omega) (by dsimp [previousBlock]; omega)
      simp only [SharedBoundaryAt,rejectedBlocks,mem_filter,mem_univ,true_and,h0,h1]
    · simp only [SharedBoundaryAt,hp,false_and]
  have hc : (A.card : ℝ) ≤ 4 := by
    have h := (card_union_le (intervalCenters (n*q) 1 0 a) (intervalCenters (n*q) 1 0 b)).trans
      (Nat.add_le_add (interval_centers_card (n*q) 1 0 a) (interval_centers_card (n*q) 1 0 b))
    exact_mod_cast h
  exact hh.trans hc

/-- Changing the carrier-clock vector of one block affects at most its own
boundary and the next boundary, since all blocks have twelve vertices. -/
theorem shared_count_update_change {M : ℕ} (u : Fin M → ℝ) (S : Finset (Fin M))
    (z : Fin M → Fin 12 → ℝ) (k : Fin M) (v : Fin 12 → ℝ) :
    |(sharedLocalCount u (flattenBlockCarriers (Function.update z k v)) S : ℝ)-
      sharedLocalCount u (flattenBlockCarriers z) S| ≤ 2 := by
  classical
  have hh : |(sharedLocalCount u (flattenBlockCarriers (Function.update z k v)) S : ℝ)-
      sharedLocalCount u (flattenBlockCarriers z) S| ≤ (intervalCenters M 1 0 k).card := by
    unfold sharedLocalCount
    apply filter_card_change_le
    intro p _ hpA
    by_cases hp : 0 < p.val
    · have h0 : p ≠ k := by
        intro h
        subst p
        exact hpA (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
      have h1 : previousBlock p ≠ k := by
        intro h
        have he := congrArg Fin.val h
        dsimp [previousBlock] at he
        exact hpA (mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩)
      have he : sharedCarrierClocks (flattenBlockCarriers (Function.update z k v)) p =
          sharedCarrierClocks (flattenBlockCarriers z) p := by
        simp only [sharedCarrierClocks,flattenBlockCarriers,boundary_vertex_group,
          previous_vertex_group p hp,right_internal_vertex_group,Function.update_of_ne h0,
          Function.update_of_ne h1]
      simp only [SharedBoundaryAt,he]
    · simp only [SharedBoundaryAt,hp,false_and]
  have hc : ((intervalCenters M 1 0 k).card : ℝ) ≤ 2 := by
    exact_mod_cast interval_centers_card M 1 0 k
  exact hh.trans hc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditLocality -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma bounded_sum_change {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ℝ) (A : Finset α) (C : ℝ) (hb : ∀ i, |f i-g i| ≤ C)
    (he : ∀ i, i ∉ A → f i = g i) :
    |(∑ i, f i)-(∑ i, g i)| ≤ A.card*C := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |f i-g i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, if i ∈ A then C else 0 := by
      apply sum_le_sum
      intro i _
      by_cases hi : i ∈ A
      · simpa only [hi,ite_true] using hb i
      · simp [hi,he i hi]
    _ = A.card*C := by simp

/-- A token swap changes at most eight summands, each in [0,13]. -/
theorem grouped_credit_cost_swap_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (z : Fin (12*(n*q)) → ℝ)
    (a b : Fin (n*q)) :
    |groupedCreditCost t Z (spokeOwner (τ * Equiv.swap a b)) z -
      groupedCreditCost t Z (spokeOwner τ) z| ≤ 104 := by
  let A := intervalCenters (n*q) 2 1 a ∪ intervalCenters (n*q) 2 1 b
  have hh : |groupedCreditCost t Z (spokeOwner (τ * Equiv.swap a b)) z -
      groupedCreditCost t Z (spokeOwner τ) z| ≤ A.card*13 := by
    apply bounded_sum_change
    · intro p
      have h1 := groupedCreditCostAt_bounds t Z (spokeOwner (τ * Equiv.swap a b)) z p
      have h2 := groupedCreditCostAt_bounds t Z (spokeOwner τ) z p
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro p hpA
      apply groupedCreditCostAt_congr
      · intro k h1 h2
        have hka : k ≠ a := by
          intro he
          subst k
          exact hpA (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩))
        have hkb : k ≠ b := by
          intro he
          subst k
          exact hpA (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩))
        simp only [spokeOwner,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hka hkb]
      · intros; rfl
  have hc : (A.card : ℝ) ≤ 8 := by
    have h := (card_union_le (intervalCenters (n*q) 2 1 a) (intervalCenters (n*q) 2 1 b)).trans
      (Nat.add_le_add (interval_centers_card (n*q) 2 1 a) (interval_centers_card (n*q) 2 1 b))
    exact_mod_cast h
  linarith

/-- Changing one twelve-clock carrier vector affects at most four cost
summands. The bound is independent of all owner and carrier times. -/
theorem grouped_credit_cost_update_change {M n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (o : Fin M → Fin n) (z : Fin M → Fin 12 → ℝ)
    (k : Fin M) (v : Fin 12 → ℝ) :
    |groupedCreditCost t Z o (flattenBlockCarriers (Function.update z k v)) -
      groupedCreditCost t Z o (flattenBlockCarriers z)| ≤ 52 := by
  let A := intervalCenters M 2 1 k
  have hh : |groupedCreditCost t Z o (flattenBlockCarriers (Function.update z k v)) -
      groupedCreditCost t Z o (flattenBlockCarriers z)| ≤ A.card*13 := by
    apply bounded_sum_change
    · intro p
      have h1 := groupedCreditCostAt_bounds t Z o (flattenBlockCarriers (Function.update z k v)) p
      have h2 := groupedCreditCostAt_bounds t Z o (flattenBlockCarriers z) p
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · intro p hpA
      apply groupedCreditCostAt_congr
      · intros; rfl
      · intro i h1 h2
        have hik : groupOf i ≠ k := by
          intro he
          rw [he] at h1 h2
          exact hpA (mem_filter.mpr ⟨mem_univ _,h1,h2⟩)
        simp only [flattenBlockCarriers,Function.update_of_ne hik]
  have hc : (A.card : ℝ) ≤ 4 := by exact_mod_cast interval_centers_card M 2 1 k
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PolynomialCertificate -/
section
/-! A small executable representation of rational polynomials, with a proved
bridge from exact rational evaluation/integration to real interval integrals.
Repeated degrees are allowed; no unverified symbolic algebra is trusted. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory
abbrev Terms := List (ℕ × ℚ)

def evalQ (p : Terms) (x : ℚ) : ℚ := (p.map (fun t => t.2*x^t.1)).sum
noncomputable def evalR (p : Terms) (x : ℝ) : ℝ := (p.map (fun t => (t.2 : ℝ)*x^t.1)).sum
def shift (n : ℕ) (a : ℚ) (p : Terms) : Terms := p.map (fun t => (n+t.1,a*t.2))
def times : Terms → Terms → Terms
  | [], _ => []
  | (n,a)::p, q => shift n a q ++ times p q
def primitive (p : Terms) : Terms := p.map (fun t => (t.1+1,t.2/(t.1+1)))
def integralQ (p : Terms) (x : ℚ) : ℚ := evalQ (primitive p) x

lemma evalR_nil (x : ℝ) : evalR [] x = 0 := rfl
lemma evalR_cons (t : ℕ × ℚ) (p : Terms) (x : ℝ) :
    evalR (t::p) x = (t.2 : ℝ)*x^t.1+evalR p x := rfl
lemma evalR_append (p q : Terms) (x : ℝ) : evalR (p++q) x = evalR p x+evalR q x := by
  simp [evalR]
lemma evalR_shift (n : ℕ) (a : ℚ) (p : Terms) (x : ℝ) :
    evalR (shift n a p) x = (a : ℝ)*x^n*evalR p x := by
  induction p with
  | nil => simp [shift, evalR]
  | cons t p ih =>
    simp only [shift, List.map_cons, evalR_cons] at *
    rw [ih]
    push_cast
    rw [pow_add]
    ring
lemma evalR_times (p q : Terms) (x : ℝ) : evalR (times p q) x = evalR p x*evalR q x := by
  induction p with
  | nil => simp [times, evalR]
  | cons t p ih =>
    rcases t with ⟨n,a⟩
    rw [times, evalR_append, evalR_shift, ih, evalR_cons]
    ring
lemma evalR_cast (p : Terms) (x : ℚ) : evalR p (x : ℝ) = (evalQ p x : ℝ) := by
  induction p with
  | nil => simp [evalR,evalQ]
  | cons t p ih => simpa [evalR,evalQ] using congrArg (fun z : ℝ => (t.2 : ℝ)*(x : ℝ)^t.1+z) ih

lemma evalR_continuous (p : Terms) : Continuous (evalR p) := by
  induction p with
  | nil => exact continuous_const
  | cons t p ih =>
    change Continuous (fun x : ℝ => (t.2 : ℝ)*x^t.1+evalR p x)
    exact ((continuous_id.pow t.1).const_mul _).add ih

lemma evalR_integral_real (p : Terms) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, evalR p t) = evalR (primitive p) x := by
  induction p with
  | nil => simp [evalR,primitive]
  | cons t p ih =>
    simp only [evalR_cons]
    rw [intervalIntegral.integral_add (f := fun s : ℝ => (t.2 : ℝ)*s^t.1)
      (by exact ((continuous_id.pow t.1).const_mul (t.2 : ℝ)).intervalIntegrable 0 x)
      ((evalR_continuous p).intervalIntegrable 0 x), intervalIntegral.integral_const_mul,
      integral_pow, ih]
    simp [primitive, evalR, pow_succ, div_eq_mul_inv]
    ring

lemma evalR_integral (p : Terms) (x : ℚ) :
    (∫ t in (0 : ℝ)..(x : ℝ), evalR p t) = (integralQ p x : ℝ) := by
  rw [evalR_integral_real, evalR_cast]
  rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanCertificates -/
section
namespace SubmodularSecretary.FanBound

def rhoTerms : Terms := (List.range 16).flatMap fun k =>
  [(3*k+1, (-1 : ℚ)^k), (3*k+2, (-1 : ℚ)^k)]
def psiZeroQ : ℚ := 604599788078073/10^15
def kappaQ : ℚ := 472799717437430/10^15
def psiTerms : Terms := [(0,psiZeroQ)] ++ shift 0 (-1) (primitive rhoTerms)
def omegaTerms : Terms := [(0,1)] ++ shift 0 (-1) (times rhoTerms rhoTerms) ++
  shift 0 (-1) (times psiTerms psiTerms)
def vTerms : Terms := omegaTerms ++ shift 2 (-2) (times psiTerms psiTerms)
def c1Q : ℚ := evalQ vTerms (1/24)
def c0Q : ℚ := kappaQ + integralQ vTerms (1/24) - c1Q/24
def fanErrorQ : ℚ := 1/10^12
def fanUpperQ : ℚ := (1-37/600)/2+(37/600)*(c0Q+fanErrorQ)+
  (37/600)^2*(c1Q+fanErrorQ)^2/(2*(1-37/600))
def fanLowerQ : ℚ := (1-37/600)/2+(37/600)*(c0Q-fanErrorQ)+
  (37/600)^2*(c1Q-fanErrorQ)^2/(2*(1-37/600))

/-- Closed exact rational checks, including conservative error buffers. The
analytic meaning of those buffers is proved separately in `FanApproximation`. -/
lemma fan_numeric_certificate :
    6323880534/10^10 < c1Q-fanErrorQ ∧ c1Q+fanErrorQ < 6323880535/10^10 ∧
    4728576461/10^10 < c0Q-fanErrorQ ∧ c0Q+fanErrorQ < 4728576462/10^10 ∧
    4991365873/10^10 < fanLowerQ ∧ fanUpperQ < 4991366/10^7 ∧
    1/25 < c1Q-fanErrorQ-(evalQ omegaTerms (1/2)+fanErrorQ) ∧
    1/25 < c0Q-fanErrorQ+(c1Q-fanErrorQ)/2-(kappaQ+fanErrorQ)-
      (integralQ omegaTerms (1/2)+fanErrorQ) := by native_decide

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanApproximation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma rhoTerms_identity (t : ℝ) :
    (1-t+t^2)*evalR rhoTerms t = t*(1-t^48) := by
  norm_num [rhoTerms, List.range_succ, evalR]
  ring

lemma rhoTerms_error {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    0 ≤ rho t-evalR rhoTerms t ∧ rho t-evalR rhoTerms t ≤ 1/10^14 := by
  have hq := ne_of_gt (denom_pos t)
  have hid : evalR rhoTerms t = rho t*(1-t^48) := by
    apply (mul_left_cancel₀ hq)
    rw [rhoTerms_identity]
    unfold rho
    field_simp
  have hr := rho_bounds (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
  have hp : 0 ≤ t^48 := pow_nonneg ht.1 _
  have hpu : t^48 ≤ (1/2 : ℝ)^48 := pow_le_pow_left₀ ht.1 ht.2 _
  rw [hid]
  constructor
  · nlinarith [mul_nonneg hr.1 hp]
  · have h := mul_le_mul hr.2 hpu hp (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h
    nlinarith

lemma rhoTerms_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    0 ≤ evalR rhoTerms t ∧ evalR rhoTerms t ≤ 1 := by
  have hr := rho_bounds (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
  have he := rhoTerms_error ht
  constructor
  · apply (mul_nonneg_iff_of_pos_left (denom_pos t)).mp
    rw [rhoTerms_identity]
    apply mul_nonneg ht.1
    have hp := pow_le_pow_left₀ ht.1 ht.2 48
    norm_num at hp
    linarith
  · linarith

lemma psiTerms_eval (t : ℝ) :
    evalR psiTerms t = (psiZeroQ : ℝ)-evalR (primitive rhoTerms) t := by
  rw [psiTerms, evalR_append, evalR_shift]
  simp [evalR, sub_eq_add_neg]

lemma psiTerms_error {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    0 ≤ evalR psiTerms t-psi t ∧ evalR psiTerms t-psi t ≤ 1/10^14 := by
  have hint := (rho_continuous.sub (evalR_continuous rhoTerms)).intervalIntegrable (μ := volume) 0 t
  have hlo := intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun s hs =>
    (rhoTerms_error (show s ∈ Set.Icc (0 : ℝ) (1/2) from ⟨hs.1,hs.2.trans ht.2⟩)).1)
  have hhi := intervalIntegral.integral_mono_on (μ := volume) ht.1 hint
    (intervalIntegrable_const (c := (1/10^14 : ℝ))) (fun s hs =>
      (rhoTerms_error (show s ∈ Set.Icc (0 : ℝ) (1/2) from ⟨hs.1,hs.2.trans ht.2⟩)).2)
  simp only [Pi.sub_apply] at hlo hhi
  rw [intervalIntegral.integral_sub (rho_continuous.intervalIntegrable 0 t)
    ((evalR_continuous rhoTerms).intervalIntegrable 0 t), evalR_integral_real] at hlo hhi
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hhi
  rw [psiTerms_eval, psi_split]
  have h0 := psi_zero_enclosure
  norm_num [psiZeroQ]
  constructor <;> linarith [ht.2]

lemma psiTerms_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    0 ≤ evalR psiTerms t ∧ evalR psiTerms t ≤ 1+1/10^14 := by
  have hp := psi_bounds (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht.1, by linarith [ht.2]⟩)
  have he := psiTerms_error ht
  constructor <;> linarith [ht.1]

lemma omegaTerms_eval (t : ℝ) :
    evalR omegaTerms t = 1-(evalR rhoTerms t)^2-(evalR psiTerms t)^2 := by
  simp only [omegaTerms, evalR_append, evalR_shift, evalR_times]
  norm_num [evalR_cons, evalR_nil]
  ring
lemma vTerms_eval (t : ℝ) :
    evalR vTerms t = evalR omegaTerms t-2*t^2*(evalR psiTerms t)^2 := by
  simp only [vTerms, evalR_append, evalR_shift, evalR_times]
  norm_num
  ring

lemma squared_errors {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    (0 ≤ rho t^2-(evalR rhoTerms t)^2 ∧ rho t^2-(evalR rhoTerms t)^2 ≤ 2/10^14) ∧
    (0 ≤ (evalR psiTerms t)^2-psi t^2 ∧ (evalR psiTerms t)^2-psi t^2 ≤ 3/10^14) := by
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hr0,hr1⟩ := rho_bounds ht1
  obtain ⟨ha0,ha1⟩ := rhoTerms_bounds ht
  obtain ⟨hp0,hp1⟩ := psi_bounds ht1
  obtain ⟨hb0,hb1⟩ := psiTerms_bounds ht
  obtain ⟨hrl,hru⟩ := rhoTerms_error ht
  obtain ⟨hpl,hpu⟩ := psiTerms_error ht
  have hrprod := mul_le_mul hru (show rho t+evalR rhoTerms t ≤ 2 by linarith)
    (by linarith : 0 ≤ rho t+evalR rhoTerms t) (by norm_num : (0 : ℝ) ≤ 1/10^14)
  have hpprod := mul_le_mul hpu (show evalR psiTerms t+psi t ≤ 3 by linarith [ht.1])
    (by linarith : 0 ≤ evalR psiTerms t+psi t) (by norm_num : (0 : ℝ) ≤ 1/10^14)
  constructor
  · constructor <;> nlinarith [mul_nonneg hrl (show 0 ≤ rho t+evalR rhoTerms t by linarith)]
  · constructor <;> nlinarith [mul_nonneg hpl (show 0 ≤ evalR psiTerms t+psi t by linarith)]

lemma omega_error {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    |omega t-evalR omegaTerms t| ≤ 1/10^13 := by
  have he := squared_errors ht
  rw [omegaTerms_eval]
  unfold omega
  apply abs_le.mpr
  constructor <;> linarith [he.1.1,he.1.2,he.2.1,he.2.2]

lemma v_error {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/2)) :
    |(omega t-2*t^2*psi t^2)-evalR vTerms t| ≤ 1/10^13 := by
  have he := squared_errors ht
  have ht2 : t^2 ≤ 1/4 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hm := mul_le_mul (show 1+2*t^2 ≤ (3/2 : ℝ) by linarith) he.2.2
    he.2.1 (by norm_num : (0 : ℝ) ≤ 3/2)
  rw [vTerms_eval,omegaTerms_eval]
  unfold omega
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (show 0 ≤ 1+2*t^2 by positivity) he.2.1, he.1.1,he.1.2]

lemma integral_error {f g : ℝ → ℝ} {x E : ℝ} (hx : 0 ≤ x)
    (hf : IntervalIntegrable f volume 0 x) (hg : IntervalIntegrable g volume 0 x)
    (he : ∀ t ∈ Set.Icc (0 : ℝ) x, |f t-g t| ≤ E) :
    |(∫ t in (0 : ℝ)..x, f t)-(∫ t in (0 : ℝ)..x, g t)| ≤ E*x := by
  rw [← intervalIntegral.integral_sub hf hg]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := E) (f := fun t => f t-g t) (fun t ht => by
      rw [Set.uIoc_of_le hx] at ht
      simpa only [Real.norm_eq_abs] using he t ⟨ht.1.le,ht.2⟩)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] using hh

lemma omega_continuous : Continuous omega := by
  unfold omega
  exact (continuous_const.sub (rho_continuous.pow 2)).sub (psi_continuous.pow 2)
lemma v_continuous : Continuous (fun t => omega t-2*t^2*psi t^2) := by
  exact omega_continuous.sub (((continuous_id.pow 2).const_mul 2).mul (psi_continuous.pow 2))

lemma omega_integral_error {x : ℚ} (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) (1/2)) :
    |(∫ t in (0 : ℝ)..(x : ℝ), omega t)-(integralQ omegaTerms x : ℝ)| ≤ 1/10^13 := by
  have hh := integral_error hx.1 (omega_continuous.intervalIntegrable 0 x)
    ((evalR_continuous omegaTerms).intervalIntegrable 0 x)
    (fun t ht => omega_error ⟨ht.1,ht.2.trans hx.2⟩)
  rw [evalR_integral] at hh
  linarith [hx.2]
lemma v_integral_error {x : ℚ} (hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) (1/2)) :
    |(∫ t in (0 : ℝ)..(x : ℝ), omega t-2*t^2*psi t^2)-(integralQ vTerms x : ℝ)| ≤ 1/10^13 := by
  have hh := integral_error hx.1 (v_continuous.intervalIntegrable 0 x)
    ((evalR_continuous vTerms).intervalIntegrable 0 x)
    (fun t ht => v_error ⟨ht.1,ht.2.trans hx.2⟩)
  rw [evalR_integral] at hh
  linarith [hx.2]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanBounds -/
section
namespace SubmodularSecretary.FanBound

lemma c1_error : |c1-(c1Q : ℝ)| ≤ 1/10^13 := by
  have h := v_error (t := 1/24) (by norm_num)
  have he : evalR vTerms (1/24) = (c1Q : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, c1Q] using evalR_cast vTerms (1/24)
  simpa only [he, c1] using h

lemma c0_error : |c0-(c0Q : ℝ)| ≤ (fanErrorQ : ℝ) := by
  have h1 := abs_le.mp c1_error
  have hv := abs_le.mp (v_integral_error (x := 1/24) (by norm_num))
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hv
  have hk := kappa_fine_enclosure
  have he : (c0Q : ℝ) = (kappaQ : ℝ)+(integralQ vTerms (1/24) : ℝ)-(c1Q : ℝ)/24 := by
    simp only [c0Q, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  rw [he]
  unfold c0 V
  norm_num only [kappaQ, fanErrorQ, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith

lemma coefficient_enclosures :
    6323880534/10^10 < c1 ∧ c1 < 6323880535/10^10 ∧
    4728576461/10^10 < c0 ∧ c0 < 4728576462/10^10 := by
  obtain ⟨h1,h2,h3,h4,rest⟩ := fan_numeric_certificate
  have h1' := (Rat.cast_lt (K := ℝ)).2 h1
  have h2' := (Rat.cast_lt (K := ℝ)).2 h2
  have h3' := (Rat.cast_lt (K := ℝ)).2 h3
  have h4' := (Rat.cast_lt (K := ℝ)).2 h4
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add,
    fanErrorQ] at h1' h2' h3' h4'
  have he1 := abs_le.mp c1_error
  have he0 := abs_le.mp c0_error
  norm_num [fanErrorQ] at he0
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma fan_constant_enclosure : 4991365873/10^10 < Cfan ∧ Cfan < 4991366/10^7 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,rest⟩ := fan_numeric_certificate
  have hl := (Rat.cast_lt (K := ℝ)).2 h5
  have hu := (Rat.cast_lt (K := ℝ)).2 h6
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at hl hu
  have he0 := abs_le.mp c0_error
  have he1 := abs_le.mp c1_error
  have hc1 := coefficient_enclosures.1
  have hq1 := (Rat.cast_lt (K := ℝ)).2 h1
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, fanErrorQ] at hq1
  have he : (fanErrorQ : ℝ) = 1/10^12 := by norm_num [fanErrorQ]
  have hlow : (c1Q : ℝ)-(fanErrorQ : ℝ) ≤ c1 := by rw [he]; linarith
  have hupp : c1 ≤ (c1Q : ℝ)+(fanErrorQ : ℝ) := by rw [he]; linarith
  have hslo := pow_le_pow_left₀ (show 0 ≤ (c1Q : ℝ)-(fanErrorQ : ℝ) by rw [he]; linarith) hlow 2
  have hshi := pow_le_pow_left₀ (show 0 ≤ c1 by linarith) hupp 2
  have hfl : (fanLowerQ : ℝ) ≤ Cfan := by
    unfold fanLowerQ Cfan delta
    push_cast
    apply add_le_add
    · apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left (show (c0Q : ℝ)-(fanErrorQ : ℝ) ≤ c0 by linarith)
      norm_num
    · apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left hslo (by positivity)
      · norm_num
  have hfu : Cfan ≤ (fanUpperQ : ℝ) := by
    unfold fanUpperQ Cfan delta
    push_cast
    apply add_le_add
    · apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left (show c0 ≤ (c0Q : ℝ)+(fanErrorQ : ℝ) by linarith)
      norm_num
    · apply div_le_div_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left hshi (by positivity)
      · norm_num
  constructor <;> linarith only [hl,hu,hfl,hfu]

/-- All fan enclosures in target 1, on the actual integrals. -/
theorem fan_enclosures : FanEnclosures :=
  ⟨kappa_enclosure.1,kappa_enclosure.2,coefficient_enclosures.1,
    coefficient_enclosures.2.1,coefficient_enclosures.2.2.1,
    coefficient_enclosures.2.2.2,fan_constant_enclosure⟩

/-- Both margins in `bh:scalar`(e) exceed 0.04. -/
theorem scalar_margins : ScalarMargins := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := fan_numeric_certificate
  have h7' := (Rat.cast_lt (K := ℝ)).2 h7
  have h8' := (Rat.cast_lt (K := ℝ)).2 h8
  norm_num only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_add] at h7' h8'
  have he0 := abs_le.mp c0_error
  have he1 := abs_le.mp c1_error
  have hw := abs_le.mp (omega_error (t := 1/2) (by norm_num))
  have hi := abs_le.mp (omega_integral_error (x := 1/2) (by norm_num))
  have hev : evalR omegaTerms (1/2) = (evalQ omegaTerms (1/2) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using evalR_cast omegaTerms (1/2)
  rw [hev] at hw
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hi
  have hk := kappa_fine_enclosure.2
  norm_num only [fanErrorQ, kappaQ, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] at he0 h7' h8'
  unfold ScalarMargins
  constructor <;> linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScalarAnalysis -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma rho_deriv (t : ℝ) : HasDerivAt rho (rhoPrime t) t := by
  have hd := (hasDerivAt_id t).div
    (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).pow 2))
    (ne_of_gt (denom_pos t))
  convert hd using 1
  · rfl
  dsimp [rhoPrime]
  ring

lemma rhoPrime_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t)*(1+t) ≤ rhoPrime t ∧ rhoPrime t ≤ 16/9 := by
  have hq0 := denom_pos t
  have hqlo : (3/4 : ℝ) ≤ 1-t+t^2 := by nlinarith [sq_nonneg (t-1/2)]
  have hqhi : 1-t+t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hn : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hq2 : (1-t+t^2)^2 ≤ 1 := by nlinarith
  have hq2lo : (9/16 : ℝ) ≤ (1-t+t^2)^2 := by nlinarith
  unfold rhoPrime
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hq0)).2
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hq2)]
  · apply (div_le_iff₀ (sq_pos_of_pos hq0)).2
    nlinarith [sq_nonneg t]

lemma rhoPrime_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ rhoPrime t :=
  (mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1])).trans (rhoPrime_bounds ht).1

lemma rho_monotone : MonotoneOn rho (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) rho_continuous.continuousOn
    (fun t _ => (rho_deriv t).hasDerivWithinAt)
  intro t ht
  exact rhoPrime_nonneg (interior_subset ht)

lemma psi_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1-t)*rho t ≤ psi t := by
  have h := intervalIntegral.integral_mono_on (μ := volume) ht.2
    (intervalIntegrable_const (c := rho t)) (rho_continuous.intervalIntegrable t 1)
    (fun s hs => rho_monotone ht ⟨ht.1.trans hs.1,hs.2⟩ hs.1)
  simpa [psi, smul_eq_mul] using h

lemma psi_deriv (t : ℝ) : HasDerivAt psi (-rho t) t := by
  convert (rho_continuous.integral_hasStrictDerivAt 1 t).hasDerivAt.neg using 1
  funext s
  exact intervalIntegral.integral_symm _ _

lemma omega_deriv (t : ℝ) : HasDerivAt omega (omegaPrime t) t := by
  convert ((hasDerivAt_const t 1).sub ((rho_deriv t).pow 2)).sub ((psi_deriv t).pow 2) using 1
  · rfl
  dsimp [omegaPrime]
  ring

lemma omegaPrime_nonpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : omegaPrime t ≤ 0 := by
  have hr := rho_bounds ht
  have hp := psi_bounds ht
  have hd := rhoPrime_bounds ht
  have hdiff : 0 ≤ rhoPrime t-psi t := by
    nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  unfold omegaPrime
  nlinarith [mul_nonneg hr.1 hdiff]

lemma omega_antitone : AntitoneOn omega (Icc (0 : ℝ) 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) omega_continuous.continuousOn
    (fun t _ => (omega_deriv t).hasDerivWithinAt)
  intro t ht
  exact omegaPrime_nonpos (interior_subset ht)

lemma psi2_deriv (t : ℝ) : HasDerivAt psi2 (psi2Prime t) t := by
  convert (hasDerivAt_id t).mul ((psi_deriv t).pow 2) using 1
  · rfl
  dsimp [psi2Prime]
  ring

lemma g_deriv (t y : ℝ) : HasDerivAt (g t) (-omegaPrime t+2*psi2Prime t*y) y := by
  convert ((hasDerivAt_id y).const_mul (-omegaPrime t)).add
    (((hasDerivAt_id y).pow 2).const_mul (psi2Prime t)) using 1
  · rfl
  dsimp
  ring

lemma g_deriv_bounds {t y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) (1/2)) :
    0 ≤ -omegaPrime t+2*psi2Prime t*y ∧ |-omegaPrime t+2*psi2Prime t*y| ≤ 6 := by
  have hr := rho_bounds ht
  have hp := psi_bounds ht
  have hd := rhoPrime_bounds ht
  have ho := omegaPrime_nonpos ht
  have hmain : 0 ≤ -omegaPrime t+psi2Prime t := by
    have hdif : 0 ≤ rhoPrime t-(1+t)*psi t := by
      nlinarith [mul_nonneg (show 0 ≤ 1+t by linarith [ht.1]) (sub_nonneg.mpr hp.2)]
    unfold omegaPrime psi2Prime
    nlinarith [mul_nonneg hr.1 hdif, sq_nonneg (psi t)]
  have hnonneg : 0 ≤ -omegaPrime t+2*psi2Prime t*y := by
    by_cases hsign : 0 ≤ psi2Prime t
    · nlinarith [mul_nonneg hsign hy.1]
    · have hprod := mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hsign)
      nlinarith
  have homega : -omegaPrime t ≤ 32/9 := by
    have hdiff : rhoPrime t-psi t ≤ 16/9 := by linarith
    have hdiff0 : 0 ≤ rhoPrime t-psi t := by
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    have hm := mul_le_mul hr.2 hdiff hdiff0 (by norm_num : (0 : ℝ) ≤ 1)
    unfold omegaPrime
    nlinarith
  have hp2 : psi2Prime t ≤ 1 := by
    unfold psi2Prime
    have hp1 : psi t ≤ 1 := by linarith [ht.1]
    nlinarith [mul_nonneg (mul_nonneg ht.1 hp.1) hr.1,
      mul_nonneg hp.1 (sub_nonneg.mpr hp1)]
  have hu : 2*psi2Prime t*y ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hp2 hy.1
    nlinarith [hy.2]
  exact ⟨hnonneg, by rw [abs_of_nonneg hnonneg]; linarith⟩

/-- Part (a) of `bh:scalar`. -/
theorem scalar_a : ScalarA := by
  refine ⟨rho_monotone, by norm_num [rho], by norm_num [rho], ?_⟩
  intro t ht
  exact ⟨rho_deriv t, (rhoPrime_bounds ht).1, psi_lower ht, (psi_bounds ht).2⟩
/-- Part (b) of `bh:scalar`. -/
theorem scalar_b : ScalarB := by
  refine ⟨by norm_num [omega,rho,psi], ?_⟩
  intro t ht
  exact ⟨omega_deriv t,omegaPrime_nonpos ht,by unfold omega; nlinarith [sq_nonneg (rho t),sq_nonneg (psi t)]⟩
/-- Part (c) of `bh:scalar`. -/
theorem scalar_c : ScalarC := by
  intro t ht
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1/2))
      (show ContinuousOn (g t) (Icc 0 (1/2)) from by unfold g; fun_prop)
      (fun y _ => (g_deriv t y).hasDerivWithinAt)
    intro y hy
    exact (g_deriv_bounds ht (interior_subset hy)).1
  · intro y hy
    rw [(g_deriv t y).deriv]
    exact (g_deriv_bounds ht hy).2

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScalarConcavity -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma V_deriv (t : ℝ) : HasDerivAt V (vPrime t) t := by
  exact (v_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add kappa
lemma V_continuous : Continuous V :=
  continuous_iff_continuousAt.mpr (fun t => (V_deriv t).continuousAt)
lemma c1_is_derivative : deriv V (1/24) = c1 := (V_deriv (1/24)).deriv

lemma vPrime_deriv (t : ℝ) : HasDerivAt vPrime (vSecond t) t := by
  convert (omega_deriv t).sub
    ((((hasDerivAt_id t).pow 2).const_mul 2).mul ((psi_deriv t).pow 2)) using 1
  · rfl
  dsimp [vSecond]
  ring

lemma vSecond_nonpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/2)) : vSecond t ≤ 0 := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have hr := rho_bounds ht1
  have hp := psi_bounds ht1
  have hl := psi_lower ht1
  have ho := omegaPrime_nonpos ht1
  have hd : 0 ≤ psi t-t*rho t := by
    nlinarith [mul_nonneg (show 0 ≤ 1-2*t by linarith [ht.2]) hr.1]
  unfold vSecond
  nlinarith [mul_nonneg (mul_nonneg ht.1 hp.1) hd]

/-- Part (d) of `bh:scalar`. -/
theorem scalar_d : ScalarD := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 (1/2)) V_continuous.continuousOn
    (fun t _ => (V_deriv t).hasDerivWithinAt)
    (fun t _ => (vPrime_deriv t).hasDerivWithinAt)
  intro t ht
  exact vSecond_nonpos (interior_subset ht)

lemma tangent_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) : V x ≤ c0+c1*x := by
  have h0 : (1/24 : ℝ) ∈ Icc (0 : ℝ) (1/2) := by norm_num
  have hd : HasDerivAt V c1 (1/24) := V_deriv (1/24)
  have hc : ConcaveOn ℝ (Icc (0 : ℝ) (1/2)) V := scalar_d
  rcases lt_trichotomy x (1/24) with hl | he | hg
  · have h := hc.le_slope_of_hasDerivAt hx h0 hl hd
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hl)).mp h
    unfold c0
    nlinarith
  · rw [he]
    unfold c0
    linarith
  · have h := hc.slope_le_of_hasDerivAt h0 hx hg hd
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hg)).mp h
    unfold c0
    nlinarith

private noncomputable def tailGap (x : ℝ) : ℝ :=
  c0+c1*x-kappa-(∫ t in (0 : ℝ)..x, omega t)
lemma tailGap_deriv (x : ℝ) : HasDerivAt tailGap (c1-omega x) x := by
  convert ((((hasDerivAt_id x).const_mul c1).const_add c0).sub_const kappa).sub
    ((omega_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt) using 1
  · rfl
  ring

/-- Part (e) of `bh:scalar`, including both certified strict margins. -/
theorem scalar_e : ScalarE := by
  refine ⟨fun _ hx => tangent_bound hx, ?_⟩
  have hm : MonotoneOn tailGap (Icc (1/2 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (1/2) 1)
      ((continuous_iff_continuousAt.mpr (fun x => (tailGap_deriv x).continuousAt)).continuousOn)
      (fun x _ => (tailGap_deriv x).hasDerivWithinAt)
    intro x hx
    have hx' : x ∈ Icc (1/2 : ℝ) 1 := interior_subset hx
    have ho := omega_antitone (by norm_num : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1)
      (show x ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx'.1],hx'.2⟩) hx'.1
    have hmargin := scalar_margins.1
    linarith
  intro x hx
  have h := hm (by norm_num : (1/2 : ℝ) ∈ Icc (1/2 : ℝ) 1) hx hx.1
  have hmargin := scalar_margins.2
  unfold tailGap at h
  linarith

/-- All parts of `bh:scalar`, with no analytic or certificate hypotheses. -/
theorem scalar_lemma : ScalarLemma := ⟨scalar_a,scalar_b,scalar_c,scalar_d,scalar_e⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProfileIntegration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Continuous tail integration against any finite distribution of points in
[0,1]. This is the Fubini identity underlying `bh:profile`, with atoms allowed. -/
lemma integrate_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → ℝ) (hT : Measurable T) (hTr : ∀ a, T a ∈ Icc (0 : ℝ) 1)
    (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ a, (∫ t in T a..1, w t) ∂μ) =
      ∫ t in (0 : ℝ)..1, μ.real {a | T a ≤ t}*w t := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hwν : Integrable w ν := hw.integrableOn_Icc
  have hset : MeasurableSet {z : α × ℝ | T z.1 ≤ z.2} :=
    measurableSet_le (hT.comp measurable_fst) measurable_snd
  have hf := (hwν.comp_snd μ).indicator hset
  have hswap := integral_integral_swap (f := fun a t =>
    {z : α × ℝ | T z.1 ≤ z.2}.indicator (fun z => w z.2) (a,t)) hf
  have hleft (a : α) :
      (∫ t, {z : α × ℝ | T z.1 ≤ z.2}.indicator (fun z => w z.2) (a,t) ∂ν) =
        ∫ t in T a..1, w t := by
    have he : (fun t => {z : α × ℝ | T z.1 ≤ z.2}.indicator (fun z => w z.2) (a,t)) =
        (Ici (T a)).indicator w := by funext t; rfl
    rw [he, integral_indicator measurableSet_Ici]
    change (∫ t, w t ∂(volume.restrict (Icc (0 : ℝ) 1)).restrict (Ici (T a))) = _
    rw [Measure.restrict_restrict measurableSet_Ici]
    have hi : Ici (T a) ∩ Icc (0 : ℝ) 1 = Icc (T a) 1 := by
      ext t; constructor
      · rintro ⟨h1,h2,h3⟩; exact ⟨h1,h3⟩
      · rintro ⟨h1,h2⟩; exact ⟨h1,(hTr a).1.trans h1,h2⟩
    rw [hi, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (hTr a).2]
  have hright (t : ℝ) :
      (∫ a, {z : α × ℝ | T z.1 ≤ z.2}.indicator (fun z => w z.2) (a,t) ∂μ) =
        μ.real {a | T a ≤ t}*w t := by
    have he : (fun a => {z : α × ℝ | T z.1 ≤ z.2}.indicator (fun z => w z.2) (a,t)) =
        {a | T a ≤ t}.indicator (fun _ => w t) := by funext a; rfl
    rw [he, integral_indicator_const _ (measurableSet_le hT measurable_const)]
    rfl
  simp_rw [hleft,hright] at hswap
  change _ = ∫ t in Icc (0 : ℝ) 1, μ.real {a | T a ≤ t}*w t at hswap
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hswap
  exact hswap

lemma integrate_function {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : α → ℝ) (hT : Measurable T) (hTr : ∀ a, T a ∈ Icc (0 : ℝ) 1)
    (f f' : ℝ → ℝ) (hf' : Continuous f') (hd : ∀ t, HasDerivAt f (f' t) t)
    (h1 : f 1 = 0) :
    (∫ a, f (T a) ∂μ) = ∫ t in (0 : ℝ)..1, μ.real {a | T a ≤ t}*(-f' t) := by
  have hpoint (a : α) : (∫ t in T a..1, -f' t) = f (T a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hd t).neg) (hf'.neg.intervalIntegrable (T a) 1)]
    simp [h1]
  simpa only [hpoint] using integrate_tail μ T hT hTr (fun t => -f' t) hf'.neg

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProfileScalar -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

lemma rhoPrime_continuous : Continuous rhoPrime := by
  unfold rhoPrime
  exact (continuous_const.sub (continuous_id.pow 2)).div
    (by fun_prop) (fun t => pow_ne_zero 2 (ne_of_gt (denom_pos t)))
lemma omegaPrime_continuous : Continuous omegaPrime := by
  unfold omegaPrime
  exact (rho_continuous.const_mul (-2)).mul (rhoPrime_continuous.sub psi_continuous)
lemma psi2Prime_continuous : Continuous psi2Prime := by
  unfold psi2Prime
  exact (psi_continuous.pow 2).sub
    ((((continuous_id.const_mul 2).mul psi_continuous).mul rho_continuous))
lemma g_comp_continuous (D : ℝ → ℝ) (hD : Continuous D) : Continuous (fun t => g t (D t)) := by
  unfold g
  exact (omegaPrime_continuous.neg.mul hD).add (psi2Prime_continuous.mul (hD.pow 2))

private noncomputable def diagPrimitive (t : ℝ) : ℝ := V t-t*omega t+t^2*psi2 t
lemma diagPrimitive_deriv (t : ℝ) : HasDerivAt diagPrimitive (g t t) t := by
  convert ((V_deriv t).sub ((hasDerivAt_id t).mul (omega_deriv t))).add
    (((hasDerivAt_id t).pow 2).mul (psi2_deriv t)) using 1
  · rfl
  dsimp [g,vPrime,psi2]
  ring
lemma constantProfile_deriv (x t : ℝ) :
    HasDerivAt (fun s => -x*omega s+x^2*psi2 s) (g t x) t := by
  convert ((omega_deriv t).const_mul (-x)).add ((psi2_deriv t).const_mul (x^2)) using 1
  dsimp [g]
  ring

lemma min_profile_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, g t (min t x)) = V x-kappa := by
  have hc := g_comp_continuous (fun t => min t x) (continuous_id.min continuous_const)
  have ha : (∫ t in (0 : ℝ)..x, g t (min t x)) = ∫ t in (0 : ℝ)..x, g t t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    dsimp
    rw [min_eq_left ht.2]
  have hb : (∫ t in x..1, g t (min t x)) = ∫ t in x..1, g t x := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    dsimp
    rw [min_eq_right ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),ha,hb]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => diagPrimitive_deriv t)
    ((g_comp_continuous id continuous_id).intervalIntegrable 0 x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => constantProfile_deriv x t)
    ((g_comp_continuous (fun _ => x) continuous_const).intervalIntegrable x 1)]
  have hV : V 0 = kappa := by simp [V]
  have hp : psi2 1 = 0 := by simp [psi2,psi]
  simp only [diagPrimitive,hV,hp,scalar_b.1,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero]
  ring

lemma g_increment {t y z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) (1/2)) (hz : z ∈ Icc (0 : ℝ) (1/2)) (hyz : y ≤ z) :
    g t z-g t y ≤ 6*(z-y) := by
  have hm : (y+z)/2 ∈ Icc (0 : ℝ) (1/2) := by constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  have hd := (abs_le.mp (g_deriv_bounds ht hm).2).2
  have hp := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hyz)
  unfold g
  nlinarith

lemma profile_pointwise_small {t x e d : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) (1/2)) (he : 0 ≤ e)
    (hd : 0 ≤ d ∧ d ≤ x ∧ d ≤ t+e) :
    g t d ≤ g t (min t x)+6*e := by
  have hy : min t x ∈ Icc (0 : ℝ) (1/2) :=
    ⟨le_min ht.1 hx.1, (min_le_right t x).trans hx.2⟩
  have hz : d ∈ Icc (0 : ℝ) (1/2) := ⟨hd.1,hd.2.1.trans hx.2⟩
  by_cases h : d ≤ min t x
  · have hm := (scalar_c t ht).1 hz hy h
    linarith
  · have hm := g_increment ht hy hz (le_of_not_ge h)
    have he' : d-min t x ≤ e := by
      rcases le_total t x with htx | hxt
      · rw [min_eq_left htx]; linarith [hd.2.2]
      · rw [min_eq_right hxt]; linarith [hd.2.1]
    linarith

/-- The small-mass CDF inequality used in `bh:profile`; its only analytic
premise is integrability of the displayed integrand. -/
lemma profile_cdf_small (D : ℝ → ℝ) {x e : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2))
    (he : 0 ≤ e) (hD : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ D t ∧ D t ≤ x ∧ D t ≤ t+e)
    (hi : IntervalIntegrable (fun t => g t (D t)) volume 0 1) :
    kappa+(∫ t in (0 : ℝ)..1, g t (D t)) ≤ c0+c1*x+6*e := by
  have hc := g_comp_continuous (fun t => min t x) (continuous_id.min continuous_const)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi
    ((hc.add continuous_const).intervalIntegrable 0 1)
    (fun t ht => profile_pointwise_small ht hx he (hD t ht))
  change (∫ t in (0 : ℝ)..1, g t (D t)) ≤ ∫ t in (0 : ℝ)..1, g t (min t x)+6*e at hm
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 1) intervalIntegrable_const,
    min_profile_integral ⟨hx.1,by linarith [hx.2]⟩] at hm
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hm
  have hh := scalar_e.1 x hx
  linarith

lemma linear_min_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, min t x*(-omegaPrime t)) = ∫ t in (0 : ℝ)..x, omega t := by
  have hc : Continuous (fun t => min t x*(-omegaPrime t)) :=
    (continuous_id.min continuous_const).mul omegaPrime_continuous.neg
  have ha : (∫ t in (0 : ℝ)..x, min t x*(-omegaPrime t)) =
      ∫ t in (0 : ℝ)..x, t*(-omegaPrime t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    dsimp; rw [min_eq_left ht.2]
  have hb : (∫ t in x..1, min t x*(-omegaPrime t)) =
      ∫ t in x..1, x*(-omegaPrime t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    dsimp; rw [min_eq_right ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),ha,hb]
  have hd (t : ℝ) : HasDerivAt (fun s => (∫ u in (0 : ℝ)..s, omega u)-s*omega s)
      (t*(-omegaPrime t)) t := by
    convert ((omega_continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).sub
      ((hasDerivAt_id t).mul (omega_deriv t)) using 1
    · rfl
    dsimp
    ring
  have hd' (t : ℝ) : HasDerivAt (fun s => -x*omega s) (x*(-omegaPrime t)) t := by
    convert (omega_deriv t).const_mul (-x) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((continuous_id.mul omegaPrime_continuous.neg).intervalIntegrable 0 x)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd' t)
    ((omegaPrime_continuous.neg.const_mul x).intervalIntegrable x 1)]
  simp [scalar_b.1]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProfileMeasure -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

noncomputable def profileCDF (μ : Measure FanTime) (t : ℝ) : ℝ := μ.real {u | (u : ℝ) ≤ t}
lemma profileCDF_mono (μ : Measure FanTime) [IsFiniteMeasure μ] : Monotone (profileCDF μ) := by
  intro s t hst
  exact measureReal_mono (fun u hu => hu.trans hst)
lemma profileCDF_bounds (μ : Measure FanTime) [IsFiniteMeasure μ] (t : ℝ) :
    0 ≤ profileCDF μ t ∧ profileCDF μ t ≤ μ.real univ :=
  ⟨measureReal_nonneg,measureReal_mono (subset_univ _)⟩

lemma cdf_weight_integrable (μ : Measure FanTime) [IsFiniteMeasure μ]
    (w : ℝ → ℝ) (hw : Continuous w) (n : ℕ) :
    IntervalIntegrable (fun t => (profileCDF μ t)^n*w t) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
  apply hw.integrableOn_Icc.bdd_mul (((profileCDF_mono μ).measurable.pow_const n).aestronglyMeasurable)
  filter_upwards [] with t
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (profileCDF_bounds μ t).1 n)]
  exact pow_le_pow_left₀ (profileCDF_bounds μ t).1 (profileCDF_bounds μ t).2 n

lemma omega_cdf_identity (μ : Measure FanTime) [IsFiniteMeasure μ] :
    (∫ u, omega (u : ℝ) ∂μ) = ∫ t in (0 : ℝ)..1, profileCDF μ t*(-omegaPrime t) :=
  integrate_function μ (fun u => (u : ℝ)) measurable_subtype_coe (fun u => u.property)
    omega omegaPrime omegaPrime_continuous omega_deriv scalar_b.1

lemma psi2_continuous : Continuous psi2 := continuous_id.mul (psi_continuous.pow 2)

lemma double_cdf_identity (μ : Measure FanTime) [IsFiniteMeasure μ] :
    (∫ u, ∫ v, psi2 (max (u : ℝ) v) ∂μ ∂μ) =
      ∫ t in (0 : ℝ)..1, (profileCDF μ t)^2*(-psi2Prime t) := by
  have hc : Continuous (fun p : FanTime × FanTime => psi2 (max (p.1 : ℝ) p.2)) :=
    psi2_continuous.comp ((continuous_subtype_val.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd))
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  rw [← integral_prod _ hi]
  have h := integrate_function (μ.prod μ) (fun p : FanTime × FanTime => max (p.1 : ℝ) p.2)
    ((measurable_subtype_coe.comp measurable_fst).max (measurable_subtype_coe.comp measurable_snd))
    (fun p => ⟨(p.1.property.1).trans (le_max_left _ _),max_le p.1.property.2 p.2.property.2⟩)
    psi2 psi2Prime psi2Prime_continuous psi2_deriv (by simp [psi2,psi])
  have he (t : ℝ) : (μ.prod μ).real {p : FanTime × FanTime | max (p.1 : ℝ) p.2 ≤ t} =
      (profileCDF μ t)^2 := by
    have hset : {p : FanTime × FanTime | max (p.1 : ℝ) p.2 ≤ t} =
        {u : FanTime | (u : ℝ) ≤ t} ×ˢ {u : FanTime | (u : ℝ) ≤ t} := by
      ext p; simp only [mem_ofPred_eq,mem_prod,max_le_iff]
    rw [hset,measureReal_prod_prod]
    simp [profileCDF,pow_two]
  simpa only [he] using h

lemma profile_cdf_integrable (μ : Measure FanTime) [IsFiniteMeasure μ] :
    IntervalIntegrable (fun t => g t (profileCDF μ t)) volume 0 1 := by
  have h1 := cdf_weight_integrable μ (fun t => -omegaPrime t) omegaPrime_continuous.neg 1
  have h2 := cdf_weight_integrable μ psi2Prime psi2Prime_continuous 2
  convert h1.add h2 using 1
  funext t
  simp [g,pow_one,mul_comm]

lemma profile_cdf_identity (μ : Measure FanTime) [IsFiniteMeasure μ] :
    profileValue μ = kappa+(∫ t in (0 : ℝ)..1, g t (profileCDF μ t)) := by
  unfold profileValue
  rw [omega_cdf_identity,double_cdf_identity]
  have h1 := cdf_weight_integrable μ (fun t => -omegaPrime t) omegaPrime_continuous.neg 1
  simp only [pow_one] at h1
  have h2 := cdf_weight_integrable μ (fun t => -psi2Prime t) psi2Prime_continuous.neg 2
  rw [add_sub_assoc, ← intervalIntegral.integral_sub h1 h2]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp [g]
  ring

lemma profile_linear_upper (μ : Measure FanTime) [IsFiniteMeasure μ] :
    profileValue μ ≤ kappa+(∫ t in (0 : ℝ)..1, profileCDF μ t*(-omegaPrime t)) := by
  have hnonneg : 0 ≤ ∫ u, ∫ v, psi2 (max (u : ℝ) v) ∂μ ∂μ := by
    apply integral_nonneg
    intro u
    apply integral_nonneg
    intro v
    unfold psi2
    exact mul_nonneg ((u.property.1).trans (le_max_left _ _)) (sq_nonneg _)
  unfold profileValue
  rw [omega_cdf_identity]
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedAnalytic -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Set

/-- Expected local shared-boundary retention for independent rejected owners,
with a subprobability measure recording their arrival times. -/
noncomputable def sharedPairValue (μ : Measure FanTime) : ℝ :=
  ∫ u, ∫ v, max (u : ℝ) v-(max (u : ℝ) v)^2/2 ∂μ ∂μ

/-- CDF identity in `bu3:shared`, valid for atoms and repeated owner times. -/
theorem shared_pair_cdf_identity (μ : Measure FanTime) [IsFiniteMeasure μ] :
    sharedPairValue μ = (μ.real univ)^2/2-
      ∫ t in (0 : ℝ)..1, (profileCDF μ t)^2*(1-t) := by
  have hc : Continuous (fun p : FanTime × FanTime => max (p.1 : ℝ) p.2-(max (p.1 : ℝ) p.2)^2/2) := by
    fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => s-s^2/2-1/2) (1-t) t := by
    convert ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).sub_const (1/2) using 1
    · rfl
    · dsimp
      ring
  have h := integrate_function (μ.prod μ) (fun p : FanTime × FanTime => max (p.1 : ℝ) p.2)
    ((measurable_subtype_coe.comp measurable_fst).max (measurable_subtype_coe.comp measurable_snd))
    (fun p => ⟨(p.1.property.1).trans (le_max_left _ _),max_le p.1.property.2 p.2.property.2⟩)
    (fun s => s-s^2/2-1/2) (fun s => 1-s) (by fun_prop) hd (by norm_num)
  have he (t : ℝ) : (μ.prod μ).real {p : FanTime × FanTime | max (p.1 : ℝ) p.2 ≤ t} =
      (profileCDF μ t)^2 := by
    have hs : {p : FanTime × FanTime | max (p.1 : ℝ) p.2 ≤ t} =
        {u : FanTime | (u : ℝ) ≤ t} ×ˢ {u : FanTime | (u : ℝ) ≤ t} := by
      ext p
      simp only [mem_ofPred_eq,mem_prod,max_le_iff]
    rw [hs,measureReal_prod_prod]
    simp [profileCDF,pow_two]
  simp only [he] at h
  have hmass : (μ.prod μ).real univ = μ.real univ * μ.real univ := by
    rw [show (univ : Set (FanTime × FanTime)) = univ ×ˢ univ by ext p; simp]
    exact measureReal_prod_prod _ _
  rw [integral_sub hi (integrable_const (1/2 : ℝ)),integral_const,
    hmass,smul_eq_mul,integral_prod _ hi] at h
  have hn : (∫ t in (0 : ℝ)..1, (profileCDF μ t)^2*(-(1-t))) =
      -(∫ t in (0 : ℝ)..1, (profileCDF μ t)^2*(1-t)) := by
    simp only [mul_neg,intervalIntegral.integral_neg]
  rw [hn] at h
  unfold sharedPairValue
  nlinarith

/-- The extremal CDF min(s,x) gives exactly sigma(x) in the shared-boundary
calculation. -/
lemma shared_min_integral {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x^2/2-(∫ t in (0 : ℝ)..1, (min t x)^2*(1-t)) = sigma x := by
  have hc : Continuous (fun t : ℝ => (min t x)^2*(1-t)) := by fun_prop
  have ha : (∫ t in (0 : ℝ)..x, (min t x)^2*(1-t)) =
      ∫ t in (0 : ℝ)..x, t^2*(1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    dsimp only
    rw [min_eq_left ht.2]
  have hb : (∫ t in x..1, (min t x)^2*(1-t)) =
      ∫ t in x..1, x^2*(1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.2] at ht
    dsimp only
    rw [min_eq_right ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x 1),ha,hb]
  have hp : (∫ t in (0 : ℝ)..x, t^2*(1-t)) = x^3/3-x^4/4 := by
    have hf (t : ℝ) : t^2*(1-t)=t^2-t^3 := by ring
    simp_rw [hf]
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t^2) (g := fun t : ℝ => t^3) ((continuous_id.pow 2).intervalIntegrable 0 x) ((continuous_id.pow 3).intervalIntegrable 0 x)]
    norm_num
  have hq : (∫ t in x..1, x^2*(1-t)) = x^2*(1/2-x+x^2/2) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun t : ℝ => t) intervalIntegrable_const
      (continuous_id.intervalIntegrable x 1)]
    norm_num
    ring_nf <;> simp
  rw [hp,hq]
  unfold sigma
  ring

/-- Analytic shared-boundary estimate in `bu3:shared`. No absence of atoms
is assumed: only total mass ≤1 and the empirical-CDF upper envelope. -/
theorem shared_pair_lower (μ : Measure FanTime) [IsFiniteMeasure μ] {e : ℝ}
    (he : 0 ≤ e) (hm : μ.real univ ≤ 1)
    (hCDF : ∀ t ∈ Icc (0 : ℝ) 1, profileCDF μ t ≤ t+e) :
    sigma (μ.real univ)-2*e ≤ sharedPairValue μ := by
  let x := μ.real univ
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg,hm⟩
  have hc : Continuous (fun t : ℝ => (min t x)^2*(1-t)) := by fun_prop
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (profileCDF μ t)^2*(1-t) ≤ (min t x)^2*(1-t)+2*e := by
    have hg := profileCDF_bounds μ t
    have henv := hCDF t ht
    have hmin : 0 ≤ min t x := le_min ht.1 hx.1
    have hdiff : profileCDF μ t-min t x ≤ e := by
      rcases le_total t x with htx|hxt
      · rw [min_eq_left htx]; linarith
      · rw [min_eq_right hxt]; dsimp [x]; linarith
    have hsum : profileCDF μ t+min t x ≤ 2 := by
      have hmx := min_le_right t x
      dsimp [x] at hmx
      linarith
    have hsq : (profileCDF μ t)^2-(min t x)^2 ≤ 2*e := by
      by_cases h : profileCDF μ t ≤ min t x
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_right hdiff (show 0 ≤ profileCDF μ t+min t x from add_nonneg hg.1 hmin),
          mul_le_mul_of_nonneg_left hsum he]
    nlinarith [mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr ht.2),mul_nonneg he ht.1]
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (cdf_weight_integrable μ (fun t => 1-t) (by fun_prop) 2)
    ((hc.add continuous_const).intervalIntegrable 0 1) hd
  change (∫ t in (0 : ℝ)..1, (profileCDF μ t)^2*(1-t)) ≤
    ∫ t in (0 : ℝ)..1, (min t x)^2*(1-t)+2*e at hh
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 1) intervalIntegrable_const] at hh
  simp only [intervalIntegral.integral_const,sub_zero,one_smul] at hh
  rw [shared_pair_cdf_identity]
  have h := shared_min_integral hx
  dsimp [x] at h
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedEmpirical -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

instance rejectionMeasure_finite {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    IsFiniteMeasure (rejectionMeasure t Z) := by
  unfold rejectionMeasure
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma rejection_measure_mass {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    (rejectionMeasure t Z).real univ = (Z.card : ℝ)/n := by
  have h := integral_rejectionMeasure t Z (fun _ => (1 : ℝ))
  simpa only [integral_const,smul_eq_mul,mul_one,sum_const,nsmul_eq_mul,one_div,mul_comm,div_eq_mul_inv,one_mul] using h

lemma rejection_cdf_formula {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) (s : ℝ) :
    profileCDF (rejectionMeasure t Z) s = ((Z.filter (fun a => (t a : ℝ) ≤ s)).card : ℝ)/n := by
  classical
  have hE : MeasurableSet {u : FanTime | (u : ℝ) ≤ s} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have h := integral_rejectionMeasure t Z ({u : FanTime | (u : ℝ) ≤ s}.indicator (1 : FanTime → ℝ))
  rw [integral_indicator_one hE] at h
  simpa only [profileCDF,Set.indicator,Set.mem_ofPred_eq,Pi.one_apply,sum_boole,
    one_div,mul_comm,div_eq_mul_inv,mul_one] using h

lemma rejection_cdf_le_owner {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) (s : ℝ) :
    profileCDF (rejectionMeasure t Z) s ≤ ownerCDF t s := by
  classical
  rw [rejection_cdf_formula]
  unfold ownerCDF
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (show Z.filter (fun a => (t a : ℝ) ≤ s) ⊆
    univ.filter (fun a => (t a : ℝ) ≤ s) from fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩)

/-- Conditional empirical-owner form of the analytic shared-boundary lower
bound. It holds simultaneously for every rejected set, including sets selected
adaptively, because the conclusion is deterministic in the owner-time vector. -/
theorem shared_empirical_lower {n : ℕ} (hn : 0 < n) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) :
    sigma ((Z.card : ℝ)/n)-2*empiricalError t ≤ sharedPairValue (rejectionMeasure t Z) := by
  have he := empirical_error_cdf hn t
  have hm : (rejectionMeasure t Z).real univ ≤ 1 := by
    rw [rejection_measure_mass]
    apply (div_le_one (show (0 : ℝ) < n by exact_mod_cast hn)).mpr
    exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have h := shared_pair_lower (rejectionMeasure t Z) he.1 hm (by
    intro s hs
    have hCDF := (abs_le.mp (he.2.2 s hs)).2
    exact (rejection_cdf_le_owner t Z s).trans (by linarith))
  simpa only [rejection_measure_mass] using h

/-- Independent owner-pair averaging is exactly the shared retention kernel
averaged over the rejected owner labels. -/
theorem shared_pair_finite_sum {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    sharedPairValue (rejectionMeasure t Z) = (1/(n : ℝ))^2*
      ∑ a ∈ Z, ∑ b ∈ Z, (max (t a : ℝ) (t b)-(max (t a : ℝ) (t b))^2/2) := by
  unfold sharedPairValue
  simp_rw [integral_rejectionMeasure]
  rw [← mul_sum]
  ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedPairSampling -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

noncomputable def sharedKernel (t u : ℝ) : ℝ := max t u-(max t u)^2/2

lemma sharedKernel_bounds {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 ≤ sharedKernel t u ∧ sharedKernel t u ≤ 1 := by
  have hw : max t u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans (le_max_left _ _),max_le ht.2 hu.2⟩
  unfold sharedKernel
  have hsq := mul_nonneg hw.1 (sub_nonneg.mpr hw.2)
  constructor <;> nlinarith [sq_nonneg (max t u)]

/-- Comparing the two owners of any distinct blocks with independent owner
labels loses at most 2/M in the shared-boundary retention kernel. -/
theorem shared_owner_pair_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (a b : Fin (n*q)) (hab : a ≠ b) :
    sharedPairValue (rejectionMeasure t Z)-2/(n*q : ℕ) ≤
      ∫ τ : Equiv.Perm (Fin (n*q)),
        if spokeOwner τ a ∈ Z ∧ spokeOwner τ b ∈ Z then
          sharedKernel (t (spokeOwner τ a)) (t (spokeOwner τ b)) else 0
        ∂finiteUniform (Equiv.Perm (Fin (n*q))) := by
  classical
  let pos : Fin 2 → Fin (n*q) := fun i => if i=0 then a else b
  have hpos : Function.Injective pos := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pos]
  let H : (Fin 2 → Fin n) → ℝ := fun v => if v 0 ∈ Z ∧ v 1 ∈ Z then
    sharedKernel (t (v 0)) (t (v 1)) else 0
  have hH : ∀ v, 0 ≤ H v ∧ H v ≤ 1 := by
    intro v
    dsimp [H]
    split_ifs
    · exact sharedKernel_bounds (t (v 0)).property (t (v 1)).property
    · norm_num
  have hs := owner_sampling_index_bound n q pos hpos H hH
  have hhead : MeasurePreserving (fun x : Fin 2 → Fin n => (x 0,x 1))
      (finiteUniform (Fin 2 → Fin n)) (finiteUniform (Fin n × Fin n)) := by
    rw [finiteUniform_pi,finiteUniform_prod]
    exact measurePreserving_piFinTwo (fun _ : Fin 2 => finiteUniform (Fin n))
  have hid : (∫ v, H v ∂finiteUniform (Fin 2 → Fin n)) = sharedPairValue (rejectionMeasure t Z) := by
    have h : (∫ v, H v ∂finiteUniform (Fin 2 → Fin n)) =
        ∫ ab : Fin n × Fin n, if ab.1 ∈ Z ∧ ab.2 ∈ Z then sharedKernel (t ab.1) (t ab.2) else 0
          ∂finiteUniform (Fin n × Fin n) := by
      rw [← hhead.map_eq,integral_map hhead.measurable.aemeasurable
        (measurable_of_finite (fun ab : Fin n × Fin n =>
          if ab.1 ∈ Z ∧ ab.2 ∈ Z then sharedKernel (t ab.1) (t ab.2) else 0)).aestronglyMeasurable]
    rw [h]
    exact rejection_double_integral_uniform t Z (fun u v => sharedKernel u v)
  rw [hid] at hs
  have hh := (abs_le.mp hs).1
  simp only [H,pos,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,Fintype.card_fin] at hh
  norm_num at hh
  push_cast
  ring_nf at hh ⊢
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedCarrierLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

def sharedBadSource {M : ℕ} (p : Fin M) (i : Fin 3) : Fin (12*M) :=
  if i=0 then blockBoundary p else if i=1 then boundaryLeftInternal p else boundaryRightInternal p

lemma sharedBadSource_injective {M : ℕ} (p : Fin M) (hp : 0 < p.val) :
    Function.Injective (sharedBadSource p) := by
  intro a b hab
  have hv := congrArg Fin.val hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | (norm_num [sharedBadSource,blockBoundary,boundaryLeftInternal,boundaryRightInternal] at hv <;> omega)

/-- The three local carrier clocks at an interior boundary are independent
uniform clocks under the actual finite fan law. -/
theorem shared_carrier_law {M : ℕ} (p : Fin M) (hp : 0 < p.val) :
    MeasurePreserving (fun z : Fin (12*M) → ℝ => sharedCarrierClocks z p)
      (uniformClocks (12*M)) (clockLaw.prod (clockLaw.prod clockLaw)) := by
  have hs : MeasurePreserving (fun z : Fin (12*M) → ℝ => fun i => z (sharedBadSource p i))
      (uniformLaw (Fin (12*M))) (uniformLaw (Fin 3)) :=
    ⟨by fun_prop,uniform_selection_law _ (sharedBadSource_injective p hp)⟩
  have hd : MeasurePreserving (fun z : Fin 3 → ℝ => (z 0,(z 1,z 2)))
      (uniformLaw (Fin 3)) (clockLaw.prod (clockLaw.prod clockLaw)) := by
    exact ((MeasurePreserving.id clockLaw).prod
      (measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw))).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => clockLaw) 0)
  exact hd.comp hs

lemma shared_carrier_measurable {M : ℕ} (p : Fin M) :
    Measurable (fun z : Fin (12*M) → ℝ => sharedCarrierClocks z p) := by
  unfold sharedCarrierClocks
  fun_prop

theorem shared_carrier_probability {M : ℕ} (p : Fin M) (hp : 0 < p.val)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    (uniformClocks (12*M)).real {z | sharedCarrierClocks z p ∈ localRetention t u} = sharedKernel t u := by
  have h := congrArg ENNReal.toReal ((shared_carrier_law p hp).measure_preimage
    (localRetention_measurable t u).nullMeasurableSet)
  calc
    _ = (clockLaw.prod (clockLaw.prod clockLaw)).real (localRetention t u) := h
    _ = _ := boundary_retention_probability ht hu

lemma sharedBoundaryAt_measurable {M : ℕ} (u : Fin M → ℝ) (S : Finset (Fin M)) (p : Fin M) :
    MeasurableSet {z | SharedBoundaryAt u z S p} := by
  by_cases h : 0 < p.val ∧ p ∈ S ∧ previousBlock p ∈ S
  · have he : {z | SharedBoundaryAt u z S p} =
        (fun z => sharedCarrierClocks z p) ⁻¹' localRetention (u (previousBlock p)) (u p) := by
      ext z
      simp [SharedBoundaryAt,h.1,h.2.1,h.2.2]
    rw [he]
    exact (localRetention_measurable _ _).preimage (shared_carrier_measurable p)
  · have he : {z | SharedBoundaryAt u z S p} = ∅ := by
      ext z
      simp only [SharedBoundaryAt,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      tauto
    rw [he]
    exact MeasurableSet.empty

/-- Conditional mean of a local shared-boundary indicator for a fixed token
placement. -/
theorem shared_local_probability {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q)) (hp : 0 < p.val) :
    (uniformClocks (12*(n*q))).real
      {z | SharedBoundaryAt (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p} =
      if spokeOwner τ (previousBlock p) ∈ Z ∧ spokeOwner τ p ∈ Z then
        sharedKernel (t (spokeOwner τ (previousBlock p))) (t (spokeOwner τ p)) else 0 := by
  classical
  by_cases h : spokeOwner τ (previousBlock p) ∈ Z ∧ spokeOwner τ p ∈ Z
  · simp only [h,ite_true]
    have he : {z | SharedBoundaryAt (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p} =
        {z | sharedCarrierClocks z p ∈ localRetention (t (spokeOwner τ (previousBlock p)))
          (t (spokeOwner τ p))} := by
      ext z
      simp [SharedBoundaryAt,rejectedBlocks,h.1,h.2,hp]
    rw [he]
    exact shared_carrier_probability p hp (t _).property (t _).property
  · simp only [h,ite_false]
    have he : {z | SharedBoundaryAt (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p} = ∅ := by
      ext z
      simp only [SharedBoundaryAt,rejectedBlocks,Finset.mem_filter,Finset.mem_univ,true_and,
        mem_ofPred_eq,mem_empty_iff_false,iff_false]
      tauto
    rw [he,measureReal_empty]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def sharedSummandProbability {n q : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (p : Fin (n*q)) : ℝ :=
  ∫ τ : Equiv.Perm (Fin (n*q)), (uniformClocks (12*(n*q))).real
    {z | SharedBoundaryAt (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p}
    ∂finiteUniform (Equiv.Perm (Fin (n*q)))

noncomputable def sharedConditionalMean {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) : ℝ :=
  ∫ τ : Equiv.Perm (Fin (n*q)), ∫ z,
    (sharedLocalCount (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) : ℝ)
    ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q)))

lemma shared_conditional_mean_sum {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    sharedConditionalMean (q := q) t Z = ∑ p : Fin (n*q), sharedSummandProbability t Z p := by
  classical
  have hτ (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, (sharedLocalCount (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) : ℝ)
        ∂uniformClocks (12*(n*q))) =
      ∑ p : Fin (n*q), (uniformClocks (12*(n*q))).real
        {z | SharedBoundaryAt (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p} := by
    exact integral_filter_card _ univ (fun p z => SharedBoundaryAt
      (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) p)
      (fun p => sharedBoundaryAt_measurable _ _ p)
  unfold sharedConditionalMean sharedSummandProbability
  simp_rw [hτ]
  exact integral_finsetSum _ (fun _ _ => Integrable.of_finite)

theorem shared_summand_lower {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (p : Fin (n*q)) (hp : 0 < p.val) :
    sigma ((Z.card : ℝ)/n)-2*empiricalError t-2/(n*q : ℕ) ≤ sharedSummandProbability t Z p := by
  unfold sharedSummandProbability
  simp_rw [shared_local_probability _ t Z p hp]
  have hab : previousBlock p ≠ p := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [previousBlock] at hv
    omega
  have h := shared_owner_pair_bound t Z (previousBlock p) p hab
  have he := shared_empirical_lower (NeZero.pos n) t Z
  linarith

lemma shared_sigma_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : sigma x ≤ 1 := by
  have hp := pow_le_one₀ hx.1 hx.2 (n := 3)
  have hq := pow_nonneg hx.1 4
  unfold sigma
  linarith

/-- Full finite-fan conditional mean estimate for the shared-boundary
witness count J(S). Two-token sampling costs 2/M and the hub boundary costs
one, giving the displayed 3 after summing all blocks. -/
theorem shared_conditional_mean_bound {n q : ℕ} [NeZero n] [NeZero q]
    (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    (n*q : ℝ)*(sigma ((Z.card : ℝ)/n)-2*empiricalError t)-3 ≤ sharedConditionalMean (q := q) t Z := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hR : (0 : ℝ) < (n*q : ℕ) := by exact_mod_cast Nat.mul_pos (NeZero.pos n) (NeZero.pos q)
  let b := sigma ((Z.card : ℝ)/n)-2*empiricalError t-2/(n*q : ℕ)
  have hx : (Z.card : ℝ)/n ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity,(div_le_one hn).mpr ?_⟩
    exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have hb : b ≤ 1 := by
    have hs := shared_sigma_le_one hx
    have hε := (empirical_error_cdf (NeZero.pos n) t).1
    have hdiv : (0 : ℝ) ≤ 2/(n*q : ℕ) := by positivity
    dsimp [b]
    linarith
  have hp (p : Fin (n*q)) : 0 ≤ sharedSummandProbability t Z p :=
    integral_nonneg (fun _ => measureReal_nonneg)
  have h := sum_lower_with_margins (n*q) 1 0 (sharedSummandProbability t Z) b hb hp
    (fun p hp _ => shared_summand_lower t Z p (by omega))
  rw [← shared_conditional_mean_sum] at h
  have hc : ((n*q : ℕ) : ℝ)*(2/(n*q : ℕ)) = 2 := mul_div_cancel₀ _ hR.ne'
  dsimp [b] at h
  push_cast at h hc
  norm_num only [Nat.cast_one,Nat.cast_zero] at h
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditConcentration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def groupedCreditVectorCost {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → FanTime)
    (z : Fin (n*q) → Fin 12 → ℝ) (Z : Finset (Fin n)) : ℝ :=
  groupedCreditCost t Z (spokeOwner τ) (flattenBlockCarriers z)

lemma groupedCreditVectorCost_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : Finset (Fin n)) : Measurable (fun z => groupedCreditVectorCost τ t z Z) :=
  (groupedCreditCost_measurable _ _ _).comp (flattenBlockCarriers_measurable (n*q))

/-- Upper-tail concentration for the local grouped-credit cost, with c=104. -/
theorem grouped_credit_cost_concentration {n q : ℕ} (hR : 1 ≤ n*q) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (Δ : ℝ) (hΔ : 0 < Δ) :
    permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z =>
      permutationProductMean (n*q) (fun _ => clockCube 12)
        (fun τ z => groupedCreditVectorCost τ t z Z)+Δ ≤ groupedCreditVectorCost τ t z Z) ≤ Real.exp (-Δ^2/(4*(n*q : ℕ)*104^2)) := by
  have hh := fan_bounded_differences (Fin 12 → ℝ) inferInstance (n*q) hR (fun _ => clockCube 12)
    (fun _ => inferInstance) (fun τ z => groupedCreditVectorCost τ t z Z)
    (fun τ => groupedCreditVectorCost_measurable τ t Z) 104 (by norm_num)
    (fun τ a b z => grouped_credit_cost_swap_change τ t Z (flattenBlockCarriers z) a b)
    (fun τ k z v => (grouped_credit_cost_update_change t Z (spokeOwner τ) z k v).trans (by norm_num))
  exact (hh.2 Δ hΔ).2

/-- One upper-bound event controls the cost for every rejected owner set,
including a set chosen after observing the whole fan. -/
theorem grouped_credit_cost_uniform_concentration {n q : ℕ} (hR : 1 ≤ n*q)
    (t : Fin n → FanTime) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z =>
      ∀ Z : Finset (Fin n),
        groupedCreditVectorCost τ t z Z ≤ permutationProductMean (n*q) (fun _ => clockCube 12)
          (fun τ z => groupedCreditVectorCost τ t z Z)+inventoryDeviation (n*q) 26 (2^n) ζ) := by
  let Δ := inventoryDeviation (n*q) 26 (2^n) ζ
  let G (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) (z : Fin (n*q) → Fin 12 → ℝ) : Prop :=
    groupedCreditVectorCost τ t z Z ≤ permutationProductMean (n*q) (fun _ => clockCube 12)
      (fun τ z => groupedCreditVectorCost τ t z Z)+Δ
  have hpow : 1 ≤ 2^n := Nat.one_le_pow n 2 (by omega)
  have hΔ : 0 < Δ := inventory_deviation_pos (n*q) 26 (2^n) hR (by omega) hpow hζ hζ1
  have hG (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) : MeasurableSet {z | G Z τ z} :=
    measurableSet_le (groupedCreditVectorCost_measurable τ t Z) measurable_const
  have htail (Z : Finset (Fin n)) : permutationProductProbability (n*q) (fun _ => clockCube 12)
      (fun τ z => ¬G Z τ z) ≤ ζ/(2^n : ℕ) := by
    have hh := grouped_credit_cost_concentration hR t Z Δ hΔ
    have htail := inventory_deviation_tail (n*q) 26 (2^n) hR (by omega) hpow hζ hζ1
    norm_num only [Nat.cast_ofNat,show (4*(26 : ℝ))^2=10816 by norm_num] at htail
    dsimp [Δ] at hh
    norm_num only [show (104 : ℝ)^2=10816 by norm_num] at hh
    rw [htail] at hh
    apply le_trans _ hh
    apply permutation_probability_mono
    intro τ z hz
    exact le_of_lt (lt_of_not_ge hz)
  have hsum : (∑ Z : Finset (Fin n), permutationProductProbability (n*q) (fun _ => clockCube 12)
      (fun τ z => ¬G Z τ z)) ≤ ζ := by
    have hh := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) (fun Z _ => htail Z)
    have hp : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
    simpa only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hp] using hh
  have hh := permutation_probability_all_ge (n*q) (fun _ => clockCube 12) G hG
  change 1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z => ∀ Z, G Z τ z)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedConcentration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma sharedLocalCount_measurable {M : ℕ} (u : Fin M → ℝ) (S : Finset (Fin M)) :
    Measurable (fun z : Fin (12*M) → ℝ => (sharedLocalCount u z S : ℝ)) := by
  classical
  have hm : Measurable (fun z : Fin (12*M) → ℝ => univ.filter (SharedBoundaryAt u z S)) := by
    apply measurable_finset_iff.mpr
    intro p
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp (sharedBoundaryAt_measurable u S p)
  exact (measurable_of_finite (fun B : Finset (Fin M) => (B.card : ℝ))).comp hm

noncomputable def sharedVectorCount {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (z : Fin (n*q) → Fin 12 → ℝ) (Z : Finset (Fin n)) : ℝ :=
  sharedLocalCount (fun k => t (spokeOwner τ k)) (flattenBlockCarriers z) (rejectedBlocks τ Z)

lemma sharedVectorCount_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (Z : Finset (Fin n)) : Measurable (fun z => sharedVectorCount τ t z Z) :=
  (sharedLocalCount_measurable _ _).comp (flattenBlockCarriers_measurable (n*q))

/-- Fixed-set concentration with c=4, using each block's vector of twelve
independent carrier clocks as a single product coordinate. -/
theorem shared_count_concentration {n q : ℕ} (hR : 1 ≤ n*q) (t : Fin n → ℝ)
    (Z : Finset (Fin n)) (Δ : ℝ) (hΔ : 0 < Δ) :
    permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z =>
      sharedVectorCount τ t z Z ≤ permutationProductMean (n*q) (fun _ => clockCube 12)
        (fun τ z => sharedVectorCount τ t z Z)-Δ) ≤ Real.exp (-Δ^2/(4*(n*q : ℕ)*4^2)) := by
  have hh := fan_bounded_differences (Fin 12 → ℝ) inferInstance (n*q) hR (fun _ => clockCube 12)
    (fun _ => inferInstance) (fun τ z => sharedVectorCount τ t z Z)
    (fun τ => sharedVectorCount_measurable τ t Z) 4 (by norm_num)
    (fun τ a b z => shared_count_swap_change τ t (flattenBlockCarriers z) Z a b)
    (fun τ k z v => (shared_count_update_change (fun p => t (spokeOwner τ p))
      (rejectedBlocks τ Z) z k v).trans (by norm_num))
  exact (hh.2 Δ hΔ).1

/-- One concentration event controls J(S) for all 2^n rejected owner sets. -/
theorem shared_count_uniform_concentration {n q : ℕ} (hR : 1 ≤ n*q)
    (t : Fin n → ℝ) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z =>
      ∀ Z : Finset (Fin n),
        permutationProductMean (n*q) (fun _ => clockCube 12)
          (fun τ z => sharedVectorCount τ t z Z)-inventoryDeviation (n*q) 1 (2^n) ζ ≤
        sharedVectorCount τ t z Z) := by
  let Δ := inventoryDeviation (n*q) 1 (2^n) ζ
  let G (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) (z : Fin (n*q) → Fin 12 → ℝ) : Prop :=
    permutationProductMean (n*q) (fun _ => clockCube 12) (fun τ z => sharedVectorCount τ t z Z)-Δ ≤
      sharedVectorCount τ t z Z
  have hpow : 1 ≤ 2^n := Nat.one_le_pow n 2 (by omega)
  have hΔ : 0 < Δ := inventory_deviation_pos (n*q) 1 (2^n) hR (by omega) hpow hζ hζ1
  have hG (Z : Finset (Fin n)) (τ : Equiv.Perm (Fin (n*q))) : MeasurableSet {z | G Z τ z} :=
    measurableSet_le measurable_const (sharedVectorCount_measurable τ t Z)
  have htail (Z : Finset (Fin n)) : permutationProductProbability (n*q) (fun _ => clockCube 12)
      (fun τ z => ¬G Z τ z) ≤ ζ/(2^n : ℕ) := by
    have hh := shared_count_concentration hR t Z Δ hΔ
    have htail := inventory_deviation_tail (n*q) 1 (2^n) hR (by omega) hpow hζ hζ1
    norm_num only [Nat.cast_one,mul_one] at htail
    dsimp [Δ] at hh
    norm_num only [show (4 : ℝ)^2=16 by norm_num] at hh
    rw [htail] at hh
    apply le_trans _ hh
    apply permutation_probability_mono
    intro τ z hz
    exact le_of_lt (lt_of_not_ge hz)
  have hsum : (∑ Z : Finset (Fin n), permutationProductProbability (n*q) (fun _ => clockCube 12)
      (fun τ z => ¬G Z τ z)) ≤ ζ := by
    have hh := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) (fun Z _ => htail Z)
    have hp : ((2^n : ℕ) : ℝ) ≠ 0 := by positivity
    simpa only [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hp] using hh
  have hh := permutation_probability_all_ge (n*q) (fun _ => clockCube 12) G hG
  change 1-ζ ≤ permutationProductProbability (n*q) (fun _ => clockCube 12) (fun τ z => ∀ Z, G Z τ z)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Shared -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma shared_vector_mean {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    permutationProductMean (n*q) (fun _ => clockCube 12)
      (fun τ z => sharedVectorCount τ (fun a => t a) z Z) = sharedConditionalMean (q := q) t Z := by
  unfold sharedConditionalMean
  rw [finiteUniform_integral]
  unfold permutationProductMean
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [← (flatten_block_carriers_law (n*q)).map_eq,
    integral_map (flattenBlockCarriers_measurable (n*q)).aemeasurable
      (sharedLocalCount_measurable (fun k => (t (spokeOwner τ k) : ℝ)) (rejectedBlocks τ Z)).aestronglyMeasurable]
  rfl

lemma grouped_probability_vectors {n q : ℕ}
    (E : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → Prop)
    (hE : ∀ τ, MeasurableSet {z | E τ z}) :
    conditionalGroupedProbability n q E =
      permutationProductProbability (n*q) (fun _ => clockCube 12)
        (fun τ z => E τ (flattenBlockCarriers z)) := by
  unfold conditionalGroupedProbability permutationProductProbability
  congr 1
  apply sum_congr rfl
  intro τ _
  have h := congrArg ENNReal.toReal ((flatten_block_carriers_law (n*q)).measure_preimage
    (hE τ).nullMeasurableSet)
  exact h.symm

/-- Explicit finite simultaneous shared-boundary credit for the actual
random grouped fan. It applies to rejected sets chosen using the entire run. -/
theorem grouped_shared_finite : GroupedSharedFinite := by
  intro n q hn hq ζ hζ hζ1 t
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  have hR : 1 ≤ n*q := by have h := Nat.mul_pos (NeZero.pos n) (NeZero.pos q); omega
  have hRr : (0 : ℝ) < n*q := by exact_mod_cast Nat.mul_pos (NeZero.pos n) (NeZero.pos q)
  let Δ := inventoryDeviation (n*q) 1 (2^n) ζ
  let G (τ : Equiv.Perm (Fin (n*q))) (z : Fin (12*(n*q)) → ℝ) : Prop :=
    ∀ Z : Finset (Fin n),
      permutationProductMean (n*q) (fun _ => clockCube 12)
        (fun τ z => sharedVectorCount τ (fun a => t a) z Z)-Δ ≤
      (sharedLocalCount (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) : ℝ)
  have hG (τ : Equiv.Perm (Fin (n*q))) : MeasurableSet {z | G τ z} := by
    simp only [G,Set.ofPred_forall]
    exact MeasurableSet.iInter fun Z => measurableSet_le measurable_const
      (sharedLocalCount_measurable _ _)
  have hp : 1-ζ ≤ conditionalGroupedProbability n q G := by
    rw [grouped_probability_vectors G hG]
    exact shared_count_uniform_concentration hR (fun a => (t a : ℝ)) hζ hζ1
  have hdev := credit_deviation_eq (n*q) n 0 hR hζ
  norm_num only [zero_add,Nat.cast_zero,mul_zero] at hdev
  have hmono : conditionalGroupedProbability n q G ≤
      conditionalGroupedProbability n q (fun τ z => ∀ Z : Finset (Fin n),
        (n*q : ℝ)*(sigma ((Z.card : ℝ)/n)-2*empiricalError t-3/(n*q)-
          8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))) ≤ groupedSharedCount τ t z Z) := by
    unfold conditionalGroupedProbability
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro τ _
    apply measureReal_mono (μ := uniformClocks (12*(n*q))) (h₂ := measure_ne_top _ _)
    intro z hz Z
    have hg := hz Z
    have hm := shared_conditional_mean_bound (q := q) t Z
    rw [← shared_vector_mean] at hm
    have ha : (sharedLocalCount (fun k => (t (spokeOwner τ k) : ℝ)) z (rejectedBlocks τ Z) : ℝ) ≤
        groupedSharedCount τ t z Z := by exact_mod_cast shared_count_le_actual τ t z Z
    have hc : (n*q : ℝ)*(3/(n*q))=3 := mul_div_cancel₀ _ hRr.ne'
    change _-inventoryDeviation (n*q) 1 (2^n) ζ ≤ _ at hg
    rw [hdev] at hg
    push_cast at hg
    nlinarith
  exact hp.trans hmono

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCredit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma grouped_credit_vector_mean {n q : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    permutationProductMean (n*q) (fun _ => clockCube 12)
      (fun τ z => groupedCreditVectorCost τ t z Z) = groupedCreditConditionalCost (q := q) t Z := by
  unfold groupedCreditConditionalCost
  rw [finiteUniform_integral]
  unfold permutationProductMean
  congr 1
  apply sum_congr rfl
  intro τ _
  rw [← (flatten_block_carriers_law (n*q)).map_eq,
    integral_map (flattenBlockCarriers_measurable (n*q)).aemeasurable
      (groupedCreditCost_measurable t Z (spokeOwner τ)).aestronglyMeasurable]
  rfl

lemma grouped_credit_deviation_eq (M n : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    inventoryDeviation M 26 (2^n) ζ =
      208*Real.sqrt ((M : ℝ)*(n*Real.log 2+Real.log (1/ζ))) := by
  have hlog : Real.log (((2^n : ℕ) : ℝ)/ζ) =
      (n : ℝ)*Real.log 2+Real.log (1/ζ) := by
    push_cast
    rw [Real.log_div (by positivity) hζ.ne',Real.log_pow,one_div,Real.log_inv]
    ring
  unfold inventoryDeviation
  rw [hlog]
  norm_num

lemma grouped_credit_lower_of_cost {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n))
    (hne : ∀ i a, z i ≠ (t a : ℝ)) :
    12*q*Z.card-groupedCreditCost t Z (spokeOwner τ) z ≤ groupedRankCredit τ t z Z := by
  have h := grouped_credit_incidence_le_cost t Z (spokeOwner τ) z hne
  change ((internalSelected (retainedBad (groupedOwnedClocks τ (fun a => t a) z))
      (rejectedBlocks τ Z)).card : ℝ) +
      (rightBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card +
      (leftBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card ≤ _ at h
  dsimp only [groupedRankCredit]
  rw [rejected_vertices_card]
  linarith

/-- Conditional finite `bu3:credit` for the actual grouped fan, simultaneous
for all rejected owner sets. No predictability assumption is imposed on Z. -/
theorem grouped_credit_finite : GroupedCreditFinite := by
  intro n q hn hq ζ hζ hζ1 t
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero q := ⟨by omega⟩
  have hM : 1 ≤ n*q := by have h := Nat.mul_pos (NeZero.pos n) (NeZero.pos q); omega
  let Δ := inventoryDeviation (n*q) 26 (2^n) ζ
  let G (τ : Equiv.Perm (Fin (n*q))) (z : Fin (12*(n*q)) → ℝ) : Prop :=
    ∀ Z : Finset (Fin n), groupedCreditCost t Z (spokeOwner τ) z ≤
      permutationProductMean (n*q) (fun _ => clockCube 12)
        (fun τ z => groupedCreditVectorCost τ t z Z)+Δ
  have hG (τ : Equiv.Perm (Fin (n*q))) : MeasurableSet {z | G τ z} := by
    simp only [G,Set.ofPred_forall]
    exact MeasurableSet.iInter fun Z => measurableSet_le
      (groupedCreditCost_measurable t Z (spokeOwner τ)) measurable_const
  have hp : 1-ζ ≤ conditionalGroupedProbability n q G := by
    rw [grouped_probability_vectors G hG]
    exact grouped_credit_cost_uniform_concentration hM t hζ hζ1
  apply hp.trans
  unfold conditionalGroupedProbability
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro τ _
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hne : ∀ᵐ z ∂uniformClocks (12*(n*q)), ∀ i a, z i ≠ (t a : ℝ) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro a
    exact uniform_carrier_ae_ne _ i (t a)
  filter_upwards [hne] with z hz
  intro hg Z
  have hc := hg Z
  change groupedCreditCost t Z (spokeOwner τ) z ≤ _+inventoryDeviation (n*q) 26 (2^n) ζ at hc
  rw [grouped_credit_vector_mean,grouped_credit_deviation_eq (n*q) n hζ] at hc
  have hm := grouped_credit_centered_mean (q := q) t Z
  have ha := grouped_credit_lower_of_cost τ t z Z hz
  push_cast at hc hm ⊢
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedExpectation -/
section
set_option maxHeartbeats 800000

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma retainedBad_measurable (R : ℕ) :
    Measurable (retainedBad : (FanEdge R → ℝ) → Finset (Fin R)) := by
  apply measurable_finset_iff.mpr
  intro i
  apply measurableSet_setOfPred.mp
  have he : {a : FanEdge R → ℝ | i ∈ retainedBad a} = {a | i ∉ retainedBad a}ᶜ := by
    ext a
    simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_not]
  rw [he]
  exact (excluded_measurable R i).compl

lemma groupedSharedCount_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : (Fin (12*(n*q)) → ℝ) → Finset (Fin n))
    (hZ : Measurable Z) : Measurable (fun z => (groupedSharedCount (n := n) (q := q) τ t z (Z z) : ℝ)) := by
  have hc : Measurable (fun z : Fin (12*(n*q)) → ℝ => groupedOwnedClocks (n := n) (q := q) τ (fun a => (t a : ℝ)) z) := by
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  let F : Finset (Fin (12*(n*q))) × Finset (Fin n) → ℝ := fun v =>
    ((rightBoundary (M := n*q) v.1 (rejectedBlocks (n := n) (q := q) τ v.2) ∩
      leftBoundary (M := n*q) v.1 (rejectedBlocks (n := n) (q := q) τ v.2)).card : ℝ)
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable (fun z => retainedBad (groupedOwnedClocks (n := n) (q := q) τ
      (fun a => (t a : ℝ)) z)) := (retainedBad_measurable (12*(n*q))).comp hc
  have hpair : Measurable (fun z => (retainedBad (groupedOwnedClocks (n := n) (q := q) τ
      (fun a => (t a : ℝ)) z),Z z)) := hT.prodMk hZ
  have hh := hF.comp hpair
  change Measurable (fun z => F (retainedBad (groupedOwnedClocks (n := n) (q := q) τ
    (fun a => (t a : ℝ)) z),Z z))
  exact hh

lemma groupedSharedCount_le {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) :
    groupedSharedCount τ t z Z ≤ 12*(n*q) := by
  unfold groupedSharedCount
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

lemma shared_sigma_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ sigma x := by
  have h : 0 ≤ x^3*(2/3-x/4) := mul_nonneg (pow_nonneg hx.1 _) (by linarith [hx.2])
  unfold sigma
  nlinarith

lemma shared_mass_bounds {n : ℕ} (hn : 1 ≤ n) (Z : Finset (Fin n)) :
    (Z.card : ℝ)/n ∈ Set.Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨by positivity,(div_le_one hn').mpr ?_⟩
  exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)

lemma conditional_grouped_mean_integral {n q : ℕ}
    (X : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hX : Integrable (fun ω => X ω.1 ω.2)
      ((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q))))) :
    conditionalGroupedMean n q X =
      ∫ ω, X ω.1 ω.2 ∂((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))) := by
  rw [integral_prod _ hX,finiteUniform_integral]
  rfl

/-- Expected shared credit for any measurable, fully adaptive rejected set.
No independence of this set from the permutation or clocks is required. -/
theorem grouped_shared_mean_finite : GroupedSharedMeanFinite := by
  intro n q hn hq ζ hζ hζ1 t Z hZ
  let μ := (finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))
  let M : ℝ := n*q
  have hM : 0 < M := by dsimp [M]; positivity
  let f := fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) =>
    sigma (((Z ω.1 ω.2).card : ℝ)/n)
  let g := fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) =>
    (groupedSharedCount ω.1 t ω.2 (Z ω.1 ω.2) : ℝ)
  let e := 2*empiricalError t+3/M+8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/M)
  have hmf : Measurable f := measurable_from_prod_countable_right fun τ =>
    (measurable_of_finite (fun S : Finset (Fin n) => sigma ((S.card : ℝ)/n))).comp (hZ τ)
  have hmg : Measurable g := measurable_from_prod_countable_right fun τ =>
    groupedSharedCount_measurable τ t (Z τ) (hZ τ)
  have hf0 (ω) : 0 ≤ f ω := shared_sigma_nonneg (shared_mass_bounds hn _)
  have hf1 (ω) : f ω ≤ 1 := shared_sigma_le_one (shared_mass_bounds hn _)
  have hg0 (ω) : 0 ≤ g ω := by dsimp [g]; positivity
  have hgC (ω) : g ω ≤ 12*M := by
    dsimp [g,M]
    exact_mod_cast groupedSharedCount_le ω.1 t ω.2 (Z ω.1 ω.2)
  have hf : Integrable f μ := Integrable.of_mem_Icc 0 1 hmf.aemeasurable
    (Filter.Eventually.of_forall (fun ω => ⟨hf0 ω,hf1 ω⟩))
  have hg : Integrable g μ := Integrable.of_mem_Icc 0 (12*M) hmg.aemeasurable
    (Filter.Eventually.of_forall (fun ω => ⟨hg0 ω,hgC ω⟩))
  have he : 0 ≤ e := by
    have hε := (empirical_error_cdf (by omega : 0 < n) t).1
    dsimp [e]
    positivity
  have hp : 1-ζ ≤ μ.real {ω | M*f ω-M*e ≤ g ω} := by
    dsimp only [μ]
    rw [probability_fibers _ _ _ (measurableSet_le
      (f := fun ω => M*f ω-M*e) (g := g)
      ((measurable_const.mul hmf).sub_const (M*e)) hmg),finiteUniform_integral]
    apply (grouped_shared_finite n q hn hq ζ hζ hζ1 t).trans
    unfold conditionalGroupedProbability
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro τ _
    apply measureReal_mono (μ := uniformClocks (12*(n*q))) (h₂ := measure_ne_top _ _)
    intro z hz
    have hh := hz (Z τ z)
    change M*f (τ,z)-M*e ≤ g (τ,z)
    dsimp [M,f,g,e] at *
    nlinarith
  have hh := expectation_of_probability μ (hf.const_mul M) hg
    (measurable_const.mul hmf) hmg hM.le (mul_nonneg hM.le he)
    (fun ω => mul_le_of_le_one_right hM.le (hf1 ω)) hg0 hp
  rw [integral_const_mul] at hh
  rw [conditional_grouped_mean_integral _ hf,conditional_grouped_mean_integral _ hg]
  change M*((∫ ω, f ω ∂μ)-2*empiricalError t-3/M-
    8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/M)-ζ) ≤ ∫ ω, g ω ∂μ
  dsimp [e] at hh
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditExpectation -/
section
set_option maxHeartbeats 800000

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma groupedRankCredit_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (Z : (Fin (12*(n*q)) → ℝ) → Finset (Fin n))
    (hZ : Measurable Z) : Measurable (fun z => groupedRankCredit τ t z (Z z)) := by
  have hc : Measurable (fun z : Fin (12*(n*q)) → ℝ => groupedOwnedClocks (n := n) (q := q) τ (fun a => (t a : ℝ)) z) := by
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  let F : Finset (Fin (12*(n*q))) × Finset (Fin n) → ℝ := fun v =>
    ((groupVertices (rejectedBlocks τ v.2)).card : ℝ) -
      (internalSelected v.1 (rejectedBlocks τ v.2)).card-
      (rightBoundary v.1 (rejectedBlocks τ v.2)).card-
      (leftBoundary v.1 (rejectedBlocks τ v.2)).card
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable (fun z : Fin (12*(n*q)) → ℝ => retainedBad
      (groupedOwnedClocks (n := n) (q := q) τ (fun a => (t a : ℝ)) z)) :=
    (retainedBad_measurable (12*(n*q))).comp hc
  have hpair : Measurable (fun z : Fin (12*(n*q)) → ℝ =>
      (retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (t a : ℝ)) z),Z z)) := hT.prodMk hZ
  have hh := hF.comp hpair
  change Measurable (fun z : Fin (12*(n*q)) → ℝ => F
    (retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (t a : ℝ)) z),Z z))
  exact hh

lemma groupedRankCredit_bounds {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) (Z : Finset (Fin n)) :
    -36*(n*q : ℕ) ≤ groupedRankCredit τ t z Z ∧ groupedRankCredit τ t z Z ≤ 12*(n*q : ℕ) := by
  have hb (S : Finset (Fin (12*(n*q)))) : (S.card : ℝ) ≤ 12*(n*q : ℕ) := by
    exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  dsimp only [groupedRankCredit]
  constructor
  · have h1 := hb (internalSelected (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z))
    have h2 := hb (rightBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z))
    have h3 := hb (leftBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z))
    have h0 : (0 : ℝ) ≤ (groupVertices (rejectedBlocks τ Z)).card := Nat.cast_nonneg _
    linarith
  · have h0 := hb (groupVertices (rejectedBlocks τ Z))
    have h1 : (0 : ℝ) ≤ (internalSelected (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (rightBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ (leftBoundary (retainedBad (groupedOwnedClocks τ (fun a => t a) z)) (rejectedBlocks τ Z)).card := Nat.cast_nonneg _
    linarith

lemma gammaBlock_le_one (u : FanTime) : gammaBlock u ≤ 1 := by
  have hb := boundary_center_nonneg u.property
  have he := block_credit_center (u : ℝ) 0
  have ht := u.property.1
  nlinarith

lemma groupedGammaCredit_le_one {n : ℕ} (hn : 1 ≤ n) (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    groupedGammaCredit t Z ≤ 1 := by
  unfold groupedGammaCredit
  rw [integral_rejectionMeasure]
  have hs : (∑ a ∈ Z, gammaBlock (t a)) ≤ Z.card := by
    simpa using sum_le_sum (s := Z) (fun a _ => gammaBlock_le_one (t a))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard : (Z.card : ℝ) ≤ n := by exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have h := mul_le_mul_of_nonneg_left (hs.trans hcard) (show 0 ≤ 1/(n : ℝ) by positivity)
  simpa [hn'.ne'] using h

/-- Expected finite rejected-block credit for an arbitrary measurable rule,
including a rule depending on the complete placement and carrier run. -/
theorem grouped_credit_mean_finite : GroupedCreditMeanFinite := by
  intro n q hn hq ζ hζ hζ1 t Z hZ
  let μ := (finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))
  let M : ℝ := n*q
  have hM : 0 < M := by dsimp [M]; positivity
  let f := fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) => groupedGammaCredit t (Z ω.1 ω.2)
  let g := fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) => groupedRankCredit ω.1 t ω.2 (Z ω.1 ω.2)
  let e := 4*M*empiricalError t+22+208*Real.sqrt (M*(n*Real.log 2+Real.log (1/ζ)))
  have hmf : Measurable f := measurable_from_prod_countable_right fun τ =>
    (measurable_of_finite (fun S : Finset (Fin n) => groupedGammaCredit t S)).comp (hZ τ)
  have hmg : Measurable g := measurable_from_prod_countable_right fun τ =>
    groupedRankCredit_measurable τ t (Z τ) (hZ τ)
  have hf : Integrable f μ := by
    obtain ⟨C,hC⟩ := (Set.finite_range (fun S : Finset (Fin n) => |groupedGammaCredit t S|)).bddAbove
    apply Integrable.mono' (integrable_const C) hmf.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs]
      exact hC (Set.mem_range_self (Z ω.1 ω.2)))
  have hgb (ω) : -36*M ≤ g ω ∧ g ω ≤ 12*M := by
    dsimp [g,M]
    simpa only [Nat.cast_mul] using groupedRankCredit_bounds ω.1 t ω.2 (Z ω.1 ω.2)
  have hg : Integrable g μ := Integrable.of_mem_Icc (-36*M) (12*M) hmg.aemeasurable
    (Filter.Eventually.of_forall hgb)
  have he : 0 ≤ e := by
    have hε := (empirical_error_cdf (by omega : 0 < n) t).1
    dsimp [e]
    positivity
  have hmf' : Measurable (fun ω => 12*M*f ω+36*M) := (measurable_const.mul hmf).add_const _
  have hmg' : Measurable (fun ω => g ω+36*M) := hmg.add_const _
  have hp : 1-ζ ≤ μ.real {ω | (12*M*f ω+36*M)-e ≤ g ω+36*M} := by
    dsimp only [μ]
    rw [probability_fibers _ _ _ (measurableSet_le (hmf'.sub_const e) hmg'),finiteUniform_integral]
    apply (grouped_credit_finite n q hn hq ζ hζ hζ1 t).trans
    unfold conditionalGroupedProbability
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro τ _
    apply measureReal_mono (μ := uniformClocks (12*(n*q))) (h₂ := measure_ne_top _ _)
    intro z hz
    have hh := hz (Z τ z)
    change (12*M*f (τ,z)+36*M)-e ≤ g (τ,z)+36*M
    dsimp [M,f,g,e] at *
    linarith
  have hh := expectation_of_probability μ ((hf.const_mul (12*M)).add (integrable_const (36*M)))
    (hg.add (integrable_const (36*M))) hmf' hmg' (by positivity : 0 ≤ 48*M) he
    (fun ω => by have h := groupedGammaCredit_le_one hn t (Z ω.1 ω.2); dsimp [f]; nlinarith)
    (fun ω => by change 0 ≤ g ω+36*M; have h := (hgb ω).1; linarith) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add (f := fun ω => 12*M*f ω) (g := fun _ => 36*M)
      (hf.const_mul _) (integrable_const _),
    integral_add (f := g) (g := fun _ => 36*M) hg (integrable_const _),integral_const_mul] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  rw [conditional_grouped_mean_integral _ hf,conditional_grouped_mean_integral _ hg]
  change 12*M*(∫ ω, f ω ∂μ)-4*M*empiricalError t-22-
    208*Real.sqrt (M*(n*Real.log 2+Real.log (1/ζ)))-48*M*ζ ≤ ∫ ω, g ω ∂μ
  dsimp [e] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedUniformClockErrors -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
set_option maxHeartbeats 800000

/-- A clock-only error for `bu3:shared`, simultaneously valid for every
rejected owner set. It can therefore be used for an arbitrary actual policy
without any assumption that the rejected-set map is measurable. -/
theorem grouped_shared_uniform_error (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (t : Fin n → FanTime) :
    ∃ err : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ,
      Measurable (fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) => err ω.1 ω.2) ∧
      Integrable (fun ω => err ω.1 ω.2)
        ((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))) ∧
      (∀ τ z, 0 ≤ err τ z) ∧
      (∀ τ z Z, (n*q : ℝ)*sigma ((Z.card : ℝ)/n)-(groupedSharedCount τ t z Z : ℝ) ≤ err τ z) ∧
      conditionalGroupedMean n q err ≤
        (n*q : ℝ)*(2*empiricalError t+3/(n*q)+
          8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q)))+(n*q : ℝ)*ζ := by
  let μ := (finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))
  let M : ℝ := n*q
  let e := M*(2*empiricalError t+3/M+8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/M))
  let f := fun (Z : Finset (Fin n)) (_ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ)) =>
    M*sigma ((Z.card : ℝ)/n)
  let g := fun (Z : Finset (Fin n)) (ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ)) =>
    (groupedSharedCount ω.1 t ω.2 Z : ℝ)
  have hf (Z) : Measurable (f Z) := measurable_const
  have hg (Z) : Measurable (g Z) := measurable_from_prod_countable_right
    (fun τ => groupedSharedCount_measurable τ t (fun _ => Z) measurable_const)
  have he : 0 ≤ e := by
    have hε := (empirical_error_cdf (by omega : 0 < n) t).1
    dsimp [e,M]
    positivity
  have hb (Z) (ω) : f Z ω-g Z ω ≤ M := by
    have hh := shared_sigma_le_one (shared_mass_bounds hn Z)
    have hg0 : 0 ≤ g Z ω := by dsimp [g]; positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    dsimp [f]
    nlinarith [mul_le_mul_of_nonneg_left hh hM]
  have hG : MeasurableSet {ω | ∀ Z, f Z ω-e ≤ g Z ω} := by
    have hs : {ω | ∀ Z, f Z ω-e ≤ g Z ω}=⋂ Z, {ω | f Z ω-e ≤ g Z ω} := by ext ω; simp
    rw [hs]
    exact MeasurableSet.iInter (fun Z => measurableSet_le ((hf Z).sub_const e) (hg Z))
  have hp : 1-ζ ≤ μ.real {ω | ∀ Z, f Z ω-e ≤ g Z ω} := by
    dsimp only [μ]
    rw [probability_fibers _ _ _ hG,finiteUniform_integral]
    apply (grouped_shared_finite n q hn hq ζ hζ hζ1 t).trans
    unfold conditionalGroupedProbability
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro τ _
    apply measureReal_mono (μ := uniformClocks (12*(n*q))) (h₂ := measure_ne_top _ _)
    intro z hz Z
    have hh := hz Z
    dsimp [f,g,e,M]
    nlinarith
  obtain ⟨err,hm,hi,h0,hbound,hmean⟩ := uniform_failure_charge μ f g hf hg e M ζ he
    (by dsimp [M]; positivity) hb hp
  refine ⟨fun τ z => err (τ,z),hm,hi,fun τ z => h0 (τ,z),?_,?_⟩
  · intro τ z Z
    exact hbound Z (τ,z)
  · rw [conditional_grouped_mean_integral _ hi]
    exact hmean

/-- A clock-only error for `bu3:credit`, simultaneously valid for every
rejected owner set. The finite expectation charge is the same conservative
48Mζ as the measurable-selection helper, but here no selected set is
integrated or required to be measurable. -/
theorem grouped_credit_uniform_error (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (t : Fin n → FanTime) :
    ∃ err : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ,
      Measurable (fun ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ) => err ω.1 ω.2) ∧
      Integrable (fun ω => err ω.1 ω.2)
        ((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))) ∧
      (∀ τ z, 0 ≤ err τ z) ∧
      (∀ τ z Z, 12*(n*q : ℝ)*groupedGammaCredit t Z-groupedRankCredit τ t z Z ≤ err τ z) ∧
      conditionalGroupedMean n q err ≤ 4*(n*q : ℝ)*empiricalError t+22+
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ := by
  let μ := (finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))
  let M : ℝ := n*q
  let e := 4*M*empiricalError t+22+208*Real.sqrt (M*(n*Real.log 2+Real.log (1/ζ)))
  let f := fun (Z : Finset (Fin n)) (_ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ)) =>
    12*M*groupedGammaCredit t Z
  let g := fun (Z : Finset (Fin n)) (ω : Equiv.Perm (Fin (n*q)) × (Fin (12*(n*q)) → ℝ)) =>
    groupedRankCredit ω.1 t ω.2 Z
  have hf (Z) : Measurable (f Z) := measurable_const
  have hg (Z) : Measurable (g Z) := measurable_from_prod_countable_right
    (fun τ => groupedRankCredit_measurable τ t (fun _ => Z) measurable_const)
  have he : 0 ≤ e := by
    have hε := (empirical_error_cdf (by omega : 0 < n) t).1
    dsimp [e,M]
    positivity
  have hb (Z) (ω) : f Z ω-g Z ω ≤ 48*M := by
    have hh := groupedGammaCredit_le_one hn t Z
    have hh' := (groupedRankCredit_bounds ω.1 t ω.2 Z).1
    have hM : 0 ≤ M := by dsimp [M]; positivity
    dsimp [f,g,M] at *
    push_cast at hh'
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 12*(n*q : ℝ) by positivity)]
  have hG : MeasurableSet {ω | ∀ Z, f Z ω-e ≤ g Z ω} := by
    have hs : {ω | ∀ Z, f Z ω-e ≤ g Z ω}=⋂ Z, {ω | f Z ω-e ≤ g Z ω} := by ext ω; simp
    rw [hs]
    exact MeasurableSet.iInter (fun Z => measurableSet_le ((hf Z).sub_const e) (hg Z))
  have hp : 1-ζ ≤ μ.real {ω | ∀ Z, f Z ω-e ≤ g Z ω} := by
    dsimp only [μ]
    rw [probability_fibers _ _ _ hG,finiteUniform_integral]
    apply (grouped_credit_finite n q hn hq ζ hζ hζ1 t).trans
    unfold conditionalGroupedProbability
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro τ _
    apply measureReal_mono (μ := uniformClocks (12*(n*q))) (h₂ := measure_ne_top _ _)
    intro z hz Z
    have hh := hz Z
    dsimp [f,g,e,M]
    linarith
  obtain ⟨err,hm,hi,h0,hbound,hmean⟩ := uniform_failure_charge μ f g hf hg e (48*M) ζ he
    (by dsimp [M]; positivity) hb hp
  refine ⟨fun τ z => err (τ,z),hm,hi,fun τ z => h0 (τ,z),?_,?_⟩
  · intro τ z Z
    exact hbound Z (τ,z)
  · rw [conditional_grouped_mean_integral _ hi]
    exact hmean

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SharedExpected -/
section
set_option maxHeartbeats 800000

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma conditional_grouped_mean_bounds {n q : ℕ}
    (X : Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    {a b : ℝ} (hX : ∀ τ, Integrable (X τ) (uniformClocks (12*(n*q))))
    (hb : ∀ τ z, X τ z ∈ Set.Icc a b) :
    conditionalGroupedMean n q X ∈ Set.Icc a b := by
  have hh (τ) : (∫ z, X τ z ∂uniformClocks (12*(n*q))) ∈ Set.Icc a b := by
    constructor
    · simpa using integral_mono (integrable_const a) (hX τ) (fun z => (hb τ z).1)
    · simpa using integral_mono (hX τ) (integrable_const b) (fun z => (hb τ z).2)
  have hmean : conditionalGroupedMean n q X =
      ∫ τ, ∫ z, X τ z ∂uniformClocks (12*(n*q)) ∂finiteUniform (Equiv.Perm (Fin (n*q))) := by
    rw [finiteUniform_integral]; rfl
  rw [hmean]
  constructor
  · simpa using integral_mono (μ := finiteUniform (Equiv.Perm (Fin (n*q))))
      (integrable_const a) Integrable.of_finite (fun τ => (hh τ).1)
  · simpa using integral_mono (μ := finiteUniform (Equiv.Perm (Fin (n*q))))
      Integrable.of_finite (integrable_const b) (fun τ => (hh τ).2)

lemma conditional_grouped_mean_measurable {n q : ℕ}
    (X : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hX : ∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => X v.1 τ v.2)) :
    Measurable (fun t => conditionalGroupedMean n q (X t)) := by
  unfold conditionalGroupedMean
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro τ _
  exact (hX τ).stronglyMeasurable.integral_prod_right'.measurable

lemma groupedSharedCount_joint_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (Z : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) → Finset (Fin n))
    (hZ : Measurable Z) :
    Measurable (fun v => (groupedSharedCount (n := n) (q := q) τ v.1 v.2 (Z v) : ℝ)) := by
  have hc : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2) := by
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  let F : Finset (Fin (12*(n*q))) × Finset (Fin n) → ℝ := fun v =>
    ((rightBoundary (M := n*q) v.1 (rejectedBlocks (n := n) (q := q) τ v.2) ∩
      leftBoundary (M := n*q) v.1 (rejectedBlocks (n := n) (q := q) τ v.2)).card : ℝ)
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2)) :=
    (retainedBad_measurable (12*(n*q))).comp hc
  have hpair : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      (retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2),Z v)) :=
    hT.prodMk hZ
  have hh := hF.comp hpair
  unfold groupedSharedCount
  change Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => F (retainedBad (groupedOwnedClocks (n := n) (q := q) τ
    (fun a => (v.1 a : ℝ)) v.2),Z v))
  exact hh

/-- The expected finite shared-boundary bound, with arbitrary owner law. -/
theorem grouped_shared_expected_finite : GroupedSharedExpectedFinite := by
  intro n q hn hq μ hμ hE ζ hζ hζ1 Z hZ
  letI := hμ
  let f := fun t τ z => sigma (((Z t τ z).card : ℝ)/n)
  let g := fun t τ z => (groupedSharedCount τ t z (Z t τ z) : ℝ)
  have hmf (τ) : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 τ v.2) :=
    (measurable_of_finite (fun S : Finset (Fin n) => sigma ((S.card : ℝ)/n))).comp (hZ τ)
  have hmg (τ) : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => g v.1 τ v.2) :=
    groupedSharedCount_joint_measurable τ _ (hZ τ)
  have hfb (t τ z) : f t τ z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨shared_sigma_nonneg (shared_mass_bounds hn _),shared_sigma_le_one (shared_mass_bounds hn _)⟩
  have hgb (t τ z) : g t τ z ∈ Set.Icc (0 : ℝ) (12*(n*q)) := by
    constructor
    · dsimp [g]; positivity
    · dsimp [g]; exact_mod_cast groupedSharedCount_le τ t z (Z t τ z)
  have hfi (t τ) : Integrable (f t τ) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 1
      ((hmf τ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hfb t τ))
  have hgi (t τ) : Integrable (g t τ) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 (12*(n*q))
      ((hmg τ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hgb t τ))
  have hf : Integrable (fun t => conditionalGroupedMean n q (f t)) μ :=
    Integrable.of_mem_Icc 0 1 (conditional_grouped_mean_measurable f hmf).aemeasurable
      (Filter.Eventually.of_forall (fun t => conditional_grouped_mean_bounds (f t) (hfi t) (hfb t)))
  have hg : Integrable (fun t => conditionalGroupedMean n q (g t)) μ :=
    Integrable.of_mem_Icc 0 (12*(n*q)) (conditional_grouped_mean_measurable g hmg).aemeasurable
      (Filter.Eventually.of_forall (fun t => conditional_grouped_mean_bounds (g t) (hgi t) (hgb t)))
  let c := 3/(n*q : ℝ)+8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))+ζ
  have hleft : Integrable (fun t => (n*q : ℝ)*
      (conditionalGroupedMean n q (f t)-2*empiricalError t-c)) μ :=
    ((hf.sub (hE.const_mul 2)).sub (integrable_const c)).const_mul (n*q)
  have hh := integral_mono hleft hg (fun t => by
    have ht := grouped_shared_mean_finite n q hn hq ζ hζ hζ1 t (Z t)
      (fun τ => (hZ τ).comp (measurable_const.prodMk measurable_id))
    dsimp [c,f,g]
    convert ht using 1 <;> ring)
  rw [integral_const_mul,integral_sub (f := fun t => conditionalGroupedMean n q (f t)-2*empiricalError t)
      (g := fun _ => c) (hf.sub (hE.const_mul 2)) (integrable_const c),
    integral_sub (f := fun t => conditionalGroupedMean n q (f t))
      (g := fun t => 2*empiricalError t) hf (hE.const_mul 2),integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  change (n*q : ℝ)*((∫ t, conditionalGroupedMean n q (f t) ∂μ)-
    2*(∫ t, empiricalError t ∂μ)-3/(n*q)-
    8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))-ζ) ≤
      ∫ t, conditionalGroupedMean n q (g t) ∂μ
  dsimp [c] at hh
  linarith

/-- The concentration error is uniform in the number of owners n≥1. -/
lemma shared_error_uniform {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    3/(n*q : ℝ)+8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q)) ≤
      3/(q : ℝ)+8*Real.sqrt ((Real.log 2+Real.log (1/ζ))/q) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ Real.log (1/ζ) := Real.log_nonneg ((one_le_div hζ).mpr hζ1.le)
  have hratio : (n*Real.log 2+Real.log (1/ζ))/(n*q : ℝ) =
      (Real.log 2+Real.log (1/ζ)/n)/q := by field_simp <;> ring
  have hlog : (n*Real.log 2+Real.log (1/ζ))/(n*q : ℝ) ≤
      (Real.log 2+Real.log (1/ζ))/q := by
    rw [hratio]
    apply div_le_div_of_nonneg_right _ hqr.le
    linarith [div_le_self hl hnr]
  have hd : 3/(n*q : ℝ) ≤ 3/(q : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hqr (by nlinarith)
  have hs := Real.sqrt_le_sqrt hlog
  linarith

/-- Full asymptotic shared-boundary estimate, conditional only on the
transfer workstream's generic small expected empirical-arrival discrepancy.
Thresholds are uniform over n, owner-time laws, and adaptive rejection rules. -/
theorem grouped_shared_expected : GroupedSharedExpected := by
  intro ε hε
  let ζ := min (1/2 : ℝ) (ε/4)
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ ≤ ε/4 := min_le_right _ _
  have hlim : Filter.Tendsto
      (fun q : ℕ => 3/(q : ℝ)+8*Real.sqrt ((Real.log 2+Real.log (1/ζ))/q))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).add
      (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2+Real.log (1/ζ))).sqrt).const_mul 8)
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using h
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (show (0 : ℝ) < ε/2 by positivity))
  refine ⟨ε/8,by positivity,max 1 Q,le_max_left _ _,?_⟩
  intro n q hn hq μ hμ hE hsmall Z hZ
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  have htail := (shared_error_uniform hn hq1 hζ hζ1).trans
    (hQ q ((le_max_right _ _).trans hq)).le
  have hf := grouped_shared_expected_finite n q hn hq1 μ hμ hE ζ hζ hζ1 Z hZ
  apply le_trans _ hf
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- `bu3:shared`, conditional on the precise generic empirical-clock input.
Every fan-specific estimate and the limit in q are proved above. -/
theorem grouped_shared_of_empirical : GroupedSharedOfEmpirical := by
  intro μ hμ ε hε
  obtain ⟨δ,hδ,Q,hQ,h⟩ := grouped_shared_expected ε hε
  obtain ⟨N,hN,herr⟩ := hμ.2.2 δ hδ
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q hn hq Z hZ
  exact h n q (hN.trans hn) hq (μ n) (hμ.1 n) (hμ.2.1 n (hN.trans hn)) (herr n hn) Z hZ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditExpectedBounds -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

lemma gammaBlock_ge_neg_one (u : FanTime) : -1 ≤ gammaBlock u := by
  have ht : 0 ≤ theta u := by
    unfold theta
    apply add_nonneg
    · exact div_nonneg (pow_nonneg u.property.1 _) (by norm_num)
    · apply intervalIntegral.integral_nonneg u.property.2
      intro s hs
      exact mul_nonneg (sub_nonneg.mpr hs.2) (pow_nonneg (u.property.1.trans hs.1) _)
  have hsq := pow_le_one₀ u.property.1 u.property.2 (n := 2)
  have hu := u.property.2
  unfold gammaBlock
  linarith

lemma groupedGammaCredit_bounds {n : ℕ} (hn : 1 ≤ n) (t : Fin n → FanTime) (Z : Finset (Fin n)) :
    groupedGammaCredit t Z ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_,groupedGammaCredit_le_one hn t Z⟩
  unfold groupedGammaCredit
  rw [integral_rejectionMeasure]
  have hs : -(Z.card : ℝ) ≤ ∑ a ∈ Z, gammaBlock (t a) := by
    simpa using sum_le_sum (s := Z) (fun a _ => gammaBlock_ge_neg_one (t a))
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcard : (Z.card : ℝ) ≤ n := by exact_mod_cast (show Z.card ≤ n by simpa using card_le_univ Z)
  have h := mul_le_mul_of_nonneg_left ((neg_le_neg hcard).trans hs)
    (show 0 ≤ 1/(n : ℝ) by positivity)
  simpa [hn'.ne'] using h

lemma gammaBlock_continuous : Continuous (fun u : FanTime => gammaBlock u) := by
  unfold gammaBlock
  exact (((continuous_const.sub (continuous_const.mul continuous_subtype_val)).sub
    (continuous_subtype_val.pow 2)).add (continuous_const.mul (theta_continuous.comp continuous_subtype_val))).div_const 12

lemma groupedGammaCredit_fixed_measurable (n : ℕ) (S : Finset (Fin n)) :
    Measurable (fun t : Fin n → FanTime => groupedGammaCredit t S) := by
  have he : (fun t : Fin n → FanTime => groupedGammaCredit t S) =
      fun t => (1/(n : ℝ))*∑ a ∈ S, gammaBlock (t a) := by
    funext t
    exact integral_rejectionMeasure t S (fun u => gammaBlock u)
  rw [he]
  exact Measurable.const_mul (Finset.measurable_sum _ (fun a _ =>
    gammaBlock_continuous.measurable.comp (measurable_pi_apply a))) _

lemma groupedGammaCredit_measurable (n : ℕ) :
    Measurable (fun v : (Fin n → FanTime) × Finset (Fin n) => groupedGammaCredit v.1 v.2) := by
  exact measurable_from_prod_countable_left
    (f := fun v : (Fin n → FanTime) × Finset (Fin n) => groupedGammaCredit v.1 v.2)
    (groupedGammaCredit_fixed_measurable n)

lemma groupedRankCredit_joint_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (Z : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) → Finset (Fin n)) (hZ : Measurable Z) :
    Measurable (fun v => groupedRankCredit (n := n) (q := q) τ v.1 v.2 (Z v)) := by
  have hc : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2) := by
    apply Measurable.of_eval
    intro i
    cases i <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  let F : Finset (Fin (12*(n*q))) × Finset (Fin n) → ℝ := fun v =>
    ((groupVertices (rejectedBlocks τ v.2)).card : ℝ) -
      (internalSelected v.1 (rejectedBlocks τ v.2)).card-
      (rightBoundary v.1 (rejectedBlocks τ v.2)).card-
      (leftBoundary v.1 (rejectedBlocks τ v.2)).card
  have hF : Measurable F := measurable_of_finite F
  have hT : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2)) :=
    (retainedBad_measurable (12*(n*q))).comp hc
  have hpair : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      (retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2),Z v)) := hT.prodMk hZ
  have hh := hF.comp hpair
  change Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => F
    (retainedBad (groupedOwnedClocks (n := n) (q := q) τ (fun a => (v.1 a : ℝ)) v.2),Z v))
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma groupedSharedDeficit_bounds {n q : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) :
    groupedSharedDeficit τ t z ∈ Set.Icc (0 : ℝ) (n*q : ℝ) := by
  refine ⟨finiteDeficit_nonneg _ _ _,finiteDeficit_le _ _ _ _ (by positivity) ?_⟩
  intro Z
  have hh := mul_le_mul_of_nonneg_left (shared_sigma_le_one (shared_mass_bounds hn Z))
    (show 0 ≤ (n*q : ℝ) by positivity)
  have hc : (0 : ℝ) ≤ groupedSharedCount τ t z Z := by positivity
  linarith

lemma groupedCreditDeficit_bounds {n q : ℕ} (hn : 1 ≤ n) (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ) :
    groupedCreditDeficit τ t z ∈ Set.Icc (0 : ℝ) (48*(n*q : ℝ)) := by
  refine ⟨finiteDeficit_nonneg _ _ _,finiteDeficit_le _ _ _ _ (by positivity) ?_⟩
  intro Z
  have hh := mul_le_mul_of_nonneg_left (groupedGammaCredit_le_one hn t Z)
    (show 0 ≤ 12*(n*q : ℝ) by positivity)
  have hc := (groupedRankCredit_bounds τ t z Z).1
  push_cast at hc
  linarith

lemma groupedSharedDeficit_joint_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) :
    Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => groupedSharedDeficit τ v.1 v.2) := by
  change Measurable (finiteDeficit
    (fun (Z : Finset (Fin n)) (_v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ)) =>
      (n*q : ℝ)*sigma ((Z.card : ℝ)/n))
    (fun Z v => (groupedSharedCount τ v.1 v.2 Z : ℝ)))
  exact finiteDeficit_measurable _ _ (fun _ => measurable_const)
    (fun Z => groupedSharedCount_joint_measurable τ (fun _ => Z) measurable_const)

lemma groupedCreditDeficit_joint_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) :
    Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => groupedCreditDeficit τ v.1 v.2) := by
  change Measurable (finiteDeficit
    (fun (Z : Finset (Fin n)) (v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ)) =>
      12*(n*q : ℝ)*groupedGammaCredit v.1 Z)
    (fun Z v => groupedRankCredit τ v.1 v.2 Z))
  exact finiteDeficit_measurable _ _
    (fun Z => ((groupedGammaCredit_fixed_measurable n Z).comp measurable_fst).const_mul _)
    (fun Z => groupedRankCredit_joint_measurable τ (fun _ => Z) measurable_const)

/-- The canonical shared-boundary deficit has the same expected finite
error as the simultaneous concentration event. It is jointly measurable
in owner and carrier clocks, without a policy-selection premise. -/
theorem grouped_shared_deficit_mean (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (t : Fin n → FanTime) :
    conditionalGroupedMean n q (fun τ z => groupedSharedDeficit τ t z) ≤
      (n*q : ℝ)*(2*empiricalError t+3/(n*q)+
        8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q)))+(n*q : ℝ)*ζ := by
  obtain ⟨err,hm,hi,h0,hbound,hmean⟩ := grouped_shared_uniform_error n q hn hq ζ hζ hζ1 t
  have hd : Integrable (fun ω => groupedSharedDeficit ω.1 t ω.2)
      ((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))) :=
    Integrable.of_mem_Icc 0 (n*q : ℝ)
      (measurable_from_prod_countable_right (fun τ =>
        (groupedSharedDeficit_joint_measurable τ).comp (measurable_const.prodMk measurable_id))).aemeasurable
      (Filter.Eventually.of_forall (fun ω => groupedSharedDeficit_bounds hn ω.1 t ω.2))
  have hh := integral_mono hd hi (fun ω => finiteDeficit_le _ _ _ (err ω.1 ω.2)
    (h0 ω.1 ω.2) (fun Z => hbound ω.1 ω.2 Z))
  rw [conditional_grouped_mean_integral _ hd]
  rw [conditional_grouped_mean_integral _ hi] at hmean
  exact hh.trans hmean

/-- Canonical rank-credit deficit, with the same explicit finite error
and joint clock measurability as the shared-boundary deficit. -/
theorem grouped_credit_deficit_mean (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (t : Fin n → FanTime) :
    conditionalGroupedMean n q (fun τ z => groupedCreditDeficit τ t z) ≤
      4*(n*q : ℝ)*empiricalError t+22+
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ := by
  obtain ⟨err,hm,hi,h0,hbound,hmean⟩ := grouped_credit_uniform_error n q hn hq ζ hζ hζ1 t
  have hd : Integrable (fun ω => groupedCreditDeficit ω.1 t ω.2)
      ((finiteUniform (Equiv.Perm (Fin (n*q)))).prod (uniformClocks (12*(n*q)))) :=
    Integrable.of_mem_Icc 0 (48*(n*q : ℝ))
      (measurable_from_prod_countable_right (fun τ =>
        (groupedCreditDeficit_joint_measurable τ).comp (measurable_const.prodMk measurable_id))).aemeasurable
      (Filter.Eventually.of_forall (fun ω => groupedCreditDeficit_bounds hn ω.1 t ω.2))
  have hh := integral_mono hd hi (fun ω => finiteDeficit_le _ _ _ (err ω.1 ω.2)
    (h0 ω.1 ω.2) (fun Z => hbound ω.1 ω.2 Z))
  rw [conditional_grouped_mean_integral _ hd]
  rw [conditional_grouped_mean_integral _ hi] at hmean
  exact hh.trans hmean

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScheduledSampling -/
section
/-! Extend the strict-prefix centering argument to a different predetermined
eligible set at every slot. The one-row proof follows Transfer's
`predictable_centered_step`, using only the audited round-1 sampling lemmas. -/
namespace SubmodularSecretary.FanBound
open Finset

theorem scheduled_centered_step {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∑ i, z i = 0) (j : Fin n) (D : List (Fin n) → ℝ)
    (hD : ∀ l, 0 ≤ D l ∧ D l ≤ 1) :
    permutationAverage (fun π => z (π j) * D (arrivalPrefix π j.val)) ≤
      Real.sqrt (((n-j.val : ℕ) : ℝ)/(n : ℝ)*(∑ i, (z i)^2)) / (n-j.val : ℕ) := by
  have h := permutation_next_average j (fun l i => z i * D l)
  have he (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ arrivalRemaining π j.val, z i * D (arrivalPrefix π j.val)) =
        remainingSum z π j.val * D (arrivalPrefix π j.val) := by
    rw [← sum_mul]; rfl
  simp_rw [he] at h
  have hb : permutationAverage (fun π => remainingSum z π j.val * D (arrivalPrefix π j.val)) ≤
      permutationAverage (fun π => |remainingSum z π j.val|) := by
    apply permutationAverage_mono
    intro π
    obtain ⟨h0,h1⟩ := hD (arrivalPrefix π j.val)
    by_cases hp : 0 ≤ remainingSum z π j.val
    · rw [abs_of_nonneg hp]
      nlinarith
    · rw [abs_of_neg (lt_of_not_ge hp)]
      nlinarith
  have hmoment := remaining_absolute_moment hn z hz j.val j.isLt
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < n-j.val by omega))).mpr
  rw [mul_comm, h]
  exact hb.trans hmoment

noncomputable def scheduledCenteredIndicator {n : ℕ} (W : Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ W then 1 else 0) - (W.card : ℝ)/n

theorem scheduledCenteredIndicator_sum {n : ℕ} (hn : 0 < n) (W : Finset (Fin n)) :
    (∑ i, scheduledCenteredIndicator W i) = 0 := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [scheduledCenteredIndicator, sum_sub_distrib]
  field_simp
  ring

theorem scheduledCenteredIndicator_energy {n : ℕ} (hn : 0 < n) (W : Finset (Fin n)) :
    (∑ i, (scheduledCenteredIndicator W i)^2) ≤ (W.card : ℝ) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he (i : Fin n) : (scheduledCenteredIndicator W i)^2 =
      (if i ∈ W then (1 : ℝ) else 0) * (1-2*(W.card : ℝ)/n) + ((W.card : ℝ)/n)^2 := by
    by_cases hi : i ∈ W <;> simp [scheduledCenteredIndicator, hi] <;> ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = (W.card : ℝ) - (W.card : ℝ)^2 / n := by field_simp; ring
    _ ≤ _ := sub_le_self _ (by positivity)


/-- A row-dependent centered population has the same fluctuation bound
when each row's squared energy is bounded by w. -/
lemma scheduled_centered_sum {ν : ℕ} (hν : 0 < ν) (z : Fin ν → Fin ν → ℝ)
    (hz : ∀ j, ∑ i, z j i = 0) (w : ℝ) (hw : 0 ≤ w)
    (henergy : ∀ j, (∑ i, (z j i)^2) ≤ w)
    (D : Fin ν → List (Fin ν) → ℝ) (hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) :
    permutationAverage (fun π => ∑ j : Fin ν, z j (π j)*D j (arrivalPrefix π j.val)) ≤
      2*Real.sqrt w := by
  have hnR : (0 : ℝ) < ν := by exact_mod_cast hν
  have hfactor (j : Fin ν) :
      Real.sqrt (((ν-j.val : ℕ) : ℝ)/(ν : ℝ)*w)/(ν-j.val : ℕ) =
        Real.sqrt (w/(ν : ℝ))/Real.sqrt (ν-j.val : ℕ) := by
    have hr : (0 : ℝ) < (ν-j.val : ℕ) := by exact_mod_cast (show 0 < ν-j.val by omega)
    have hsr : 0 < Real.sqrt (ν-j.val : ℕ) := Real.sqrt_pos.mpr hr
    rw [show ((ν-j.val : ℕ) : ℝ)/(ν : ℝ)*w = ((ν-j.val : ℕ) : ℝ)*(w/(ν : ℝ)) by ring]
    rw [Real.sqrt_mul hr.le]
    apply (div_eq_div_iff hr.ne' hsr.ne').mpr
    calc
      _ = Real.sqrt (w/(ν : ℝ))*(Real.sqrt (ν-j.val : ℕ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hr.le]
  rw [permutationAverage_sum]
  calc
    _ ≤ ∑ j : Fin ν, Real.sqrt (w/(ν : ℝ))/Real.sqrt (ν-j.val : ℕ) := by
      apply sum_le_sum
      intro j _
      apply (scheduled_centered_step hν (z j) (hz j) j (D j) (hD j)).trans
      rw [← hfactor]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (henergy j) (by positivity)
    _ = Real.sqrt (w/(ν : ℝ)) * ∑ j : Fin ν, 1/Real.sqrt (ν-j.val : ℕ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ Real.sqrt (w/(ν : ℝ))*(2*Real.sqrt (ν : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverse_sqrt_remaining_sum ν) (Real.sqrt_nonneg _)
    _ = 2*Real.sqrt w := by
      rw [Real.sqrt_div hw]
      have hs : Real.sqrt (ν : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
      field_simp

/-- Predetermined eligible sets may vary at every slot. This avoids a
spurious 1/(1-t) loss when applying invisible-role sampling to grouped fans. -/
theorem scheduled_eligible_sampling : ScheduledEligibleSampling := by
  intro ν hν E w hw hE D hD
  classical
  have h := scheduled_centered_sum hν (fun j => scheduledCenteredIndicator (E j))
    (fun j => scheduledCenteredIndicator_sum hν (E j)) w hw
    (fun j => (scheduledCenteredIndicator_energy hν (E j)).trans (hE j)) D hD
  have he (π : Equiv.Perm (Fin ν)) :
      (∑ j : Fin ν, if π j ∈ E j then D j (arrivalPrefix π j.val) else 0) =
      (∑ j : Fin ν, ((E j).card : ℝ)/ν * D j (arrivalPrefix π j.val)) +
      ∑ j : Fin ν, scheduledCenteredIndicator (E j) (π j)*D j (arrivalPrefix π j.val) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold scheduledCenteredIndicator
    split_ifs <;> ring
  simp_rw [he]
  rw [permutationAverage_add]
  linarith

end SubmodularSecretary.FanBound
end
