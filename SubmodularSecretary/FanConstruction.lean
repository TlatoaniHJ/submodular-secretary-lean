import SubmodularSecretary.Block
import SubmodularSecretary.Cardinality
import SubmodularSecretary.FanAnalysis
import SubmodularSecretary.FanModel
import SubmodularSecretary.Model
import SubmodularSecretary.Pricing

/-! ## FanBound.SubsetSamplingMoment -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Reindex a prescribed subset of permutation positions as a remaining
suffix. This lets the round-1 without-replacement moment estimate apply to
an owner's fixed set of tokens. -/
theorem permutation_subset_absolute_moment {n : ℕ} (hn : 0 < n)
    (I : Finset (Fin n)) (z : Fin n → ℝ) (hz : ∑ i, z i = 0) :
    permutationAverage (fun π => |∑ i ∈ I, z (π i)|) ≤
      Real.sqrt ((I.card : ℝ)/n*(∑ i, (z i)^2)) := by
  classical
  by_cases hI : I.Nonempty
  · have hIn : I.card ≤ n := by simpa using card_le_univ I
    let j := n-I.card
    have hj : j < n := by have := hI.card_pos; dsimp [j]; omega
    let J := arrivalRemaining (1 : Equiv.Perm (Fin n)) j
    have hc : J.card = I.card := by rw [arrivalRemaining_card]; dsimp [j]; omega
    let e : J ≃ I := Fintype.equivOfCardEq (by simpa using hc)
    let ρ := e.extendSubtype
    have hρ (i : Fin n) : i ∈ J ↔ ρ i ∈ I := by
      constructor
      · exact e.extendSubtype_mem i
      · intro hi
        by_contra hn
        exact e.extendSubtype_not_mem i hn hi
    have he (π : Equiv.Perm (Fin n)) : (∑ i ∈ I, z (π i)) = remainingSum z (π*ρ) j := by
      have h₁ : (∑ i ∈ J, z (π (ρ i))) = ∑ i ∈ I, z (π i) :=
        sum_equiv ρ hρ (fun _ _ => rfl)
      rw [← h₁]
      unfold remainingSum
      apply sum_equiv (π*ρ)
      · intro i
        simp only [J,mem_arrivalRemaining]
        change j ≤ i.val ↔ j ≤ ((π*ρ).symm ((π*ρ) i)).val
        rw [Equiv.symm_apply_apply]
      · intro i _
        rfl
    have hperm : permutationAverage (fun π => |remainingSum z (π*ρ) j|) =
        permutationAverage (fun π => |remainingSum z π j|) := by
      unfold permutationAverage
      congr 1
      exact Equiv.sum_comp (Equiv.mulRight ρ) (fun π => |remainingSum z π j|)
    simp_rw [he]
    rw [hperm]
    have hh := remaining_absolute_moment hn z hz j hj
    have hnj : n-j = I.card := by dsimp [j]; omega
    rwa [hnj] at hh
  · have hIe : I = ∅ := not_nonempty_iff_eq_empty.mp hI
    simp [hIe]

/-- A prescribed sample of k positions has expected absolute error at most
√k when counting membership in any fixed population subset. This bound
allows subsequent adaptive selection of the owner and needs no union bound. -/
theorem permutation_subset_count_error {n : ℕ} (hn : 0 < n)
    (I S : Finset (Fin n)) :
    permutationAverage (fun π => |((I.filter (fun i => π i ∈ S)).card : ℝ)-I.card*((S.card : ℝ)/n)|) ≤
      Real.sqrt I.card := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := permutation_subset_absolute_moment hn I (scheduledCenteredIndicator S)
    (scheduledCenteredIndicator_sum hn S)
  have he (π : Equiv.Perm (Fin n)) :
      (∑ i ∈ I, scheduledCenteredIndicator S (π i)) =
        ((I.filter (fun i => π i ∈ S)).card : ℝ)-I.card*((S.card : ℝ)/n) := by
    simp [scheduledCenteredIndicator,sum_sub_distrib]
  simp_rw [he] at hh
  apply hh.trans
  apply Real.sqrt_le_sqrt
  have henergy : (∑ i : Fin n, (scheduledCenteredIndicator S i)^2) ≤ n :=
    (scheduledCenteredIndicator_energy hn S).trans (by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S))
  have hscale := mul_le_mul_of_nonneg_left henergy (show 0 ≤ (I.card : ℝ)/n by positivity)
  simpa [div_mul_cancel₀ _ hnr.ne'] using hscale

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerClassSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma permutationAverage_symm {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) :
    permutationAverage (fun π => X π.symm) = permutationAverage X := by
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨Equiv.symm,Equiv.symm,Equiv.symm_symm,Equiv.symm_symm⟩
  unfold permutationAverage
  congr 1
  exact Equiv.sum_comp e X

/-- A fixed owner's blocks in any predetermined class obey the
without-replacement √q absolute deviation bound. This is the first random
placement estimate used in `bu3:joint`; the class need not be an interval. -/
theorem owner_class_count_error {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (a : Fin n) (S : Finset (Fin (n*q))) :
    permutationAverage (fun τ => |((S.filter (fun p => spokeOwner τ p=a)).card : ℝ)-
      q*((S.card : ℝ)/(n*q : ℕ))|) ≤ Real.sqrt q := by
  classical
  let I := univ.filter (fun i : Fin (n*q) => spokeOwner (1 : Equiv.Perm (Fin (n*q))) i=a)
  have hc : I.card = q := owner_fiber_card 1 a
  have he (τ : Equiv.Perm (Fin (n*q))) :
      (S.filter (fun p => spokeOwner τ p=a)).card = (I.filter (fun i => τ.symm i ∈ S)).card := by
    apply card_equiv τ
    intro i
    simp only [mem_filter,I,mem_univ,true_and,Equiv.symm_apply_apply]
    have ho : spokeOwner (1 : Equiv.Perm (Fin (n*q))) (τ i) = spokeOwner τ i := rfl
    rw [ho]
    exact and_comm
  have hh := permutation_subset_count_error (Nat.mul_pos hn hq) I S
  rw [hc] at hh
  have havg : permutationAverage (fun τ : Equiv.Perm (Fin (n*q)) =>
      |((I.filter (fun i => τ.symm i ∈ S)).card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|) =
      permutationAverage (fun τ : Equiv.Perm (Fin (n*q)) =>
      |((I.filter (fun i => τ i ∈ S)).card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|) :=
    permutationAverage_symm (fun τ : Equiv.Perm (Fin (n*q)) =>
      |((I.filter (fun i => τ i ∈ S)).card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|)
  simp_rw [he]
  rw [havg]
  exact hh

/-- Exact mean number of blocks of a fixed owner in any predetermined
class. End-block omissions therefore cost at most 2/n in expectation. -/
theorem owner_class_count_mean {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (a : Fin n) (S : Finset (Fin (n*q))) :
    permutationAverage (fun τ => ((S.filter (fun p => spokeOwner τ p=a)).card : ℝ)) =
      (S.card : ℝ)/n := by
  classical
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  let z : Fin (n*q) → ℝ := fun i => if spokeOwner (1 : Equiv.Perm (Fin (n*q))) i=a then 1 else 0
  have hz : (∑ i, z i) = q := by
    simpa [z] using congrArg (fun k : ℕ => (k : ℝ)) (owner_fiber_card (1 : Equiv.Perm (Fin (n*q))) a)
  have he (τ : Equiv.Perm (Fin (n*q))) : ((S.filter (fun p => spokeOwner τ p=a)).card : ℝ) =
      ∑ i ∈ S, z (τ i) := by
    simp only [z,spokeOwner,Equiv.Perm.one_apply]
    simp
  simp_rw [he]
  rw [permutationAverage_sum]
  simp_rw [permutation_coordinate_average (Nat.mul_pos hn hq),hz]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]
  field_simp

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerClassExclusions -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Removing a fixed set E of end blocks costs only |E|/n in expected
absolute error, rather than |E| per owner. The selected class S is arbitrary. -/
theorem owner_class_count_error_exclusions {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (a : Fin n) (S E : Finset (Fin (n*q))) :
    permutationAverage (fun τ => |(((S\E).filter (fun p => spokeOwner τ p=a)).card : ℝ)-
      q*((S.card : ℝ)/(n*q : ℕ))|) ≤ Real.sqrt q+(E.card : ℝ)/n := by
  classical
  have hpoint (τ : Equiv.Perm (Fin (n*q))) :
      |(((S\E).filter (fun p => spokeOwner τ p=a)).card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))| ≤
      |((S.filter (fun p => spokeOwner τ p=a)).card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|+
        (E.filter (fun p => spokeOwner τ p=a)).card := by
    let A := (S\E).filter (fun p => spokeOwner τ p=a)
    let B := S.filter (fun p => spokeOwner τ p=a)
    let C := E.filter (fun p => spokeOwner τ p=a)
    have hAB : A ⊆ B := filter_subset_filter _ sdiff_subset
    have hBC : B ⊆ A ∪ C := by
      intro p hp
      obtain ⟨hpS,hpa⟩ := mem_filter.mp hp
      by_cases hpE : p ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨hpE,hpa⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpS,hpE⟩,hpa⟩)
    have h₁ : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hAB
    have h₂ : (B.card : ℝ) ≤ A.card+C.card := by
      exact_mod_cast (card_le_card hBC).trans (card_union_le _ _)
    change |(A.card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))| ≤
      |(B.card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|+C.card
    calc
      _ = |((B.card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ)))-(B.card-A.card)| := by congr 1; ring
      _ ≤ |(B.card : ℝ)-q*((S.card : ℝ)/(n*q : ℕ))|+|(B.card : ℝ)-A.card| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add,owner_class_count_mean hn hq a E] at hh
  have he := owner_class_count_error hn hq a S
  linarith

/-- Adaptive rejection of the owner does not enlarge the placement-error
charge. The decision may inspect the entire token placement. -/
theorem owner_class_selected_deficit {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (a : Fin n) (S E : Finset (Fin (n*q))) (select : Equiv.Perm (Fin (n*q)) → ℝ)
    (hselect : ∀ τ, 0 ≤ select τ ∧ select τ ≤ 1) :
    permutationAverage (fun τ => select τ*(q*((S.card : ℝ)/(n*q : ℕ))-
      (((S\E).filter (fun p => spokeOwner τ p=a)).card : ℝ))) ≤ Real.sqrt q+(E.card : ℝ)/n := by
  apply (permutationAverage_mono ?_).trans (owner_class_count_error_exclusions hn hq a S E)
  intro τ
  have hh := hselect τ
  let x := q*((S.card : ℝ)/(n*q : ℕ))-(((S\E).filter (fun p => spokeOwner τ p=a)).card : ℝ)
  have h₁ : x ≤ |x| := le_abs_self x
  have h₂ : 0 ≤ |x| := abs_nonneg x
  have hm := mul_le_mul_of_nonneg_left h₁ hh.1
  have hm' := mul_le_mul_of_nonneg_right hh.2 h₂
  change select τ*x ≤ _
  rw [abs_sub_comm]
  exact hm.trans (by simpa [x] using hm')

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedPool -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma ownerInteriorPool_card {n q M : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)) :
    (ownerInteriorPool τ a S e).card =
      ((S\{e (Fin.last M)}).filter (fun p => spokeOwner τ p=a)).card := by
  classical
  apply card_nbij (fun p => e p.castSucc)
  · intro p hp
    have hh := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh.1,by
      simp only [mem_singleton]
      intro h
      have hv := congrArg Fin.val (e.injective h)
      dsimp at hv
      omega⟩,hh.2⟩
  · intro p hp r hr h
    exact Fin.castSucc_injective M (e.injective h)
  · intro i hi
    obtain ⟨hiSE,hia⟩ := mem_filter.mp hi
    obtain ⟨hiS,hiE⟩ := mem_sdiff.mp hiSE
    have hne : e.symm i ≠ Fin.last M := by
      intro h
      apply hiE
      simp only [mem_singleton]
      simpa using congrArg e h
    have hlt : (e.symm i).val < M := by
      have hv := (e.symm i).isLt
      have hnv : (e.symm i).val ≠ M := by intro h; exact hne (Fin.ext h)
      omega
    let p : Fin M := ⟨(e.symm i).val,hlt⟩
    have he : e p.castSucc=i := by
      have hh : p.castSucc=e.symm i := Fin.ext rfl
      rw [hh,e.apply_symm_apply]
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,by rw [he]; exact ⟨hiS,hia⟩⟩,he⟩

lemma ownerInteriorPool_card_le {n q M : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)) :
    (ownerInteriorPool τ a S e).card ≤ q := by
  classical
  rw [ownerInteriorPool_card]
  calc
    _ ≤ (univ.filter (fun p => spokeOwner τ p=a)).card :=
      card_le_card (filter_subset_filter _ (subset_univ _))
    _ = q := owner_fiber_card τ a

/-- Expected placement error for the candidate pool before exposing its
boundary clocks. Only the final block needs omission for our deterministic
isolation proof; this improves the paper's two-end correction to 1/n. -/
theorem owner_interior_pool_error {n q M : ℕ} (hn : 0 < n) (hq : 0 < q)
    (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)) :
    permutationAverage (fun τ => |((ownerInteriorPool τ a S e).card : ℝ)-
      q*((S.card : ℝ)/(n*q : ℕ))|) ≤ Real.sqrt q+1/(n : ℝ) := by
  simp_rw [ownerInteriorPool_card]
  simpa only [card_singleton,Nat.cast_one] using
    owner_class_count_error_exclusions hn hq a S {e (Fin.last M)}

/-- The isolated-pool clock error, already integrated over the random token
placement, is uniform in the fixed owner time and the target class. -/
theorem owner_isolated_pool_clock_error : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M : ℕ, Q ≤ q → ∀ (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)),
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      permutationAverage (fun τ => ∫ z,
        |((isolatedFanPool (ownerInteriorPool τ a S e) s z).card : ℝ)-
          (ownerInteriorPool τ a S e).card*(1-s)^2| ∂uniformClocks (12*(M+1))) ≤ q*ε := by
  intro ε hε
  obtain ⟨Q,hQ,hh⟩ := isolated_fan_pool_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M hq a S e s hs
  apply le_trans (permutationAverage_mono (fun τ => hh q hq M
    (ownerInteriorPool τ a S e) (ownerInteriorPool_card_le τ a S e) s hs))
  rw [permutationAverage_const]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedPopulation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma isolatedFanPool_abs_integrable {M : ℕ} (P : Finset (Fin M)) (s b : ℝ) :
    Integrable (fun z => |((isolatedFanPool P s z).card : ℝ)-b|) (uniformClocks (12*(M+1))) := by
  have hc : Measurable (fun z : Fin (12*(M+1)) → ℝ => ((isolatedFanPool P s z).card : ℝ)) :=
    by
      have hh := (latePairCount_measurable P s).comp (block_boundary_clock_law (M+1)).measurable
      change Measurable (fun z : Fin (12*(M+1)) → ℝ =>
        (latePairCount P s (fun p => z (blockBoundary p)) : ℝ))
      exact hh
  have hm : Measurable (fun z => |((isolatedFanPool P s z).card : ℝ)-b|) := (hc.sub measurable_const).abs
  apply Integrable.mono' (integrable_const ((P.card : ℝ)+|b|)) hm.aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_abs]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (latePairCount_bounds P s (fun p => z (blockBoundary p))).2 le_rfl

/-- Combined owner-placement and boundary-clock error for the actual
isolated pool. This proves the population approximation in the first
paragraph of `bu3:joint`, with uniform vanishing error in place of its
sharper finite variance constant. -/
theorem owner_isolated_pool_population : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M : ℕ, 0 < n → Q ≤ q →
    ∀ (a : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)),
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
      permutationAverage (fun τ => ∫ z,
        |((isolatedFanPool (ownerInteriorPool τ a S e) s z).card : ℝ)-
          q*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2| ∂uniformClocks (12*(M+1))) ≤
        q*ε+Real.sqrt q+1/(n : ℝ) := by
  intro ε hε
  obtain ⟨Q,hQ,hclock⟩ := owner_isolated_pool_clock_error ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M hn hq a S e s hs
  have hq0 : 0 < q := by omega
  let b := (q : ℝ)*((S.card : ℝ)/(n*q : ℕ))
  let c := (1-s)^2
  have hc : 0 ≤ c ∧ c ≤ 1 := ⟨sq_nonneg _,by dsimp [c]; nlinarith [hs.1,hs.2]⟩
  have hpoint (τ : Equiv.Perm (Fin (n*q))) :
      (∫ z, |((isolatedFanPool (ownerInteriorPool τ a S e) s z).card : ℝ)-b*c| ∂uniformClocks (12*(M+1))) ≤
      (∫ z, |((isolatedFanPool (ownerInteriorPool τ a S e) s z).card : ℝ)-
        (ownerInteriorPool τ a S e).card*c| ∂uniformClocks (12*(M+1)))+
        |((ownerInteriorPool τ a S e).card : ℝ)-b| := by
    let P := ownerInteriorPool τ a S e
    have hh := integral_mono (isolatedFanPool_abs_integrable P s (b*c))
      ((isolatedFanPool_abs_integrable P s (P.card*c)).add (integrable_const |(P.card : ℝ)-b|))
      (show ∀ z, |((isolatedFanPool P s z).card : ℝ)-b*c| ≤
        |((isolatedFanPool P s z).card : ℝ)-P.card*c|+|(P.card : ℝ)-b| from by
        intro z
        calc
          _ = |(((isolatedFanPool P s z).card : ℝ)-P.card*c)+((P.card : ℝ)-b)*c| := by congr 1; ring
          _ ≤ |((isolatedFanPool P s z).card : ℝ)-P.card*c|+|((P.card : ℝ)-b)*c| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul,abs_of_nonneg hc.1]; nlinarith [abs_nonneg ((P.card : ℝ)-b)])
    simp only [Pi.add_apply] at hh
    rw [integral_add (f := fun z => |((isolatedFanPool P s z).card : ℝ)-P.card*c|)
      (g := fun _ => |(P.card : ℝ)-b|) (isolatedFanPool_abs_integrable P s (P.card*c)) (integrable_const _),
      integral_const,probReal_univ,one_smul] at hh
    exact hh
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add] at hh
  have hcmean := hclock n q M hq a S e s hs
  have hplace := owner_interior_pool_error hn hq0 a S e
  dsimp [b,c] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedExpected -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The full owner isolated-pool population approximation from `bu3:joint`:
its expected absolute error is o(q), uniformly in n≥1, the class, the owner,
and its fixed timestamp. This statement concerns actual random fan clocks
and token permutations; it makes no assumption about a later rejection rule. -/
theorem owner_isolated_pool_expected : GroupedIsolatedPopulation := by
  intro ε hε
  obtain ⟨Q,hQ,hh⟩ := owner_isolated_pool_population (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_ge (max (9/ε^2) (3/ε))
  refine ⟨max Q K,hQ.trans (le_max_left _ _),?_⟩
  intro n q M hn hq a S e s hs
  have hqQ : Q ≤ q := (le_max_left _ _).trans hq
  have hqK : (K : ℝ) ≤ q := by exact_mod_cast (le_max_right _ _).trans hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlarge := hK.trans hqK
  have hsq : 9 ≤ (q : ℝ)*ε^2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp ((le_max_left _ _).trans hlarge)
  have hlin : 3 ≤ (q : ℝ)*ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hlarge)
  have hsqrt : Real.sqrt q ≤ (q : ℝ)*ε/3 := by
    have hr := Real.sqrt_nonneg (q : ℝ)
    have he := Real.sq_sqrt hqr.le
    have hp : 3 ≤ Real.sqrt q*ε := by nlinarith [mul_nonneg hr hε.le]
    have hm := mul_le_mul_of_nonneg_right hp hr
    nlinarith
  have hinv : 1/(n : ℝ) ≤ 1 := (div_le_one (by linarith : (0 : ℝ) < n)).mpr hnr
  have hbound := hh n q M (by omega) hqQ a S e s hs
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedRoleClockLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- An injective role placement into independent carrier clocks gives the
exact independent bad-edge clock law, for every outer role permutation. -/
theorem bad_role_clock_law {R ν : ℕ} (role : Fin R → Fin ν)
    (hinj : Function.Injective role) (π : Equiv.Perm (Fin ν)) :
    MeasurePreserving (fun a : Fin ν → ℝ => fun i => a (π.symm (role i)))
      (uniformClocks ν) (uniformClocks R) :=
  ⟨by fun_prop,clock_sampling_law (fun i => π.symm (role i)) (π.symm.injective.comp hinj)⟩

/-- Pushforward identity for every measurable function of the actual pool
size. This is independent of all policy decisions. -/
theorem isolated_role_pool_integral {M ν : ℕ} (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Function.Injective role) (π : Equiv.Perm (Fin ν))
    (P : Finset (Fin M)) (s : ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ a, F ((isolatedFanPool P s (fun i => a (π.symm (role i)))).card : ℝ) ∂uniformClocks ν) =
      ∫ z, F ((isolatedFanPool P s z).card : ℝ) ∂uniformClocks (12*(M+1)) := by
  have hp := bad_role_clock_law role hinj π
  have hc : Measurable (fun z : Fin (12*(M+1)) → ℝ => ((isolatedFanPool P s z).card : ℝ)) := by
    have hh := (latePairCount_measurable P s).comp (block_boundary_clock_law (M+1)).measurable
    change Measurable (fun z : Fin (12*(M+1)) → ℝ => (latePairCount P s (fun p => z (blockBoundary p)) : ℝ))
    exact hh
  have hm : Measurable (fun z : Fin (12*(M+1)) → ℝ => F ((isolatedFanPool P s z).card : ℝ)) := hF.comp hc
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]

/-- The explicit centered-credit error is integrable under independent
bad-edge clocks; intermediate policy decisions do not occur in this bound. -/
lemma isolated_role_error_integrable {M : ℕ} (P : Finset (Fin M)) (s A δ : ℝ) (hδ : 0 ≤ δ) :
    Integrable (fun z => |11*((isolatedFanPool P s z).card : ℝ)-A|+
      Real.sqrt (11*(isolatedFanPool P s z).card)+11*(isolatedFanPool P s z).card*δ)
      (uniformClocks (12*(M+1))) := by
  have hc : Measurable (fun z : Fin (12*(M+1)) → ℝ => ((isolatedFanPool P s z).card : ℝ)) := by
    have hh := (latePairCount_measurable P s).comp (block_boundary_clock_law (M+1)).measurable
    change Measurable (fun z : Fin (12*(M+1)) → ℝ => (latePairCount P s (fun p => z (blockBoundary p)) : ℝ))
    exact hh
  have hm : Measurable (fun z : Fin (12*(M+1)) → ℝ => |11*((isolatedFanPool P s z).card : ℝ)-A|+
      Real.sqrt (11*(isolatedFanPool P s z).card)+11*(isolatedFanPool P s z).card*δ) :=
    (((hc.const_mul 11).sub measurable_const).abs.add (hc.const_mul 11).sqrt).add
      ((hc.const_mul 11).mul_const δ)
  apply Integrable.mono' (integrable_const (11*P.card+|A|+Real.sqrt (11*P.card)+11*P.card*δ)) hm.aestronglyMeasurable
  filter_upwards [] with z
  have hsize : ((isolatedFanPool P s z).card : ℝ) ≤ P.card := by
    exact_mod_cast card_le_card (filter_subset _ P)
  have hn : (0 : ℝ) ≤ (isolatedFanPool P s z).card := Nat.cast_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have habs := abs_sub (11*((isolatedFanPool P s z).card : ℝ)) A
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 11*(isolatedFanPool P s z).card)] at habs
  have hsqrt := Real.sqrt_le_sqrt (show (11*(isolatedFanPool P s z).card : ℝ) ≤ 11*P.card by linarith)
  have hmul := mul_le_mul_of_nonneg_right hsize hδ
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialRoleClockLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Finset

/-- Distinct coordinates of a finite independent uniform family, allowing
an arbitrary finite coordinate type for product-clock selection. -/
lemma finite_clock_sampling_law {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : κ → ι) (hf : Function.Injective f) :
    (Measure.pi (fun _ : ι => clockLaw)).map (fun z i => z (f i)) =
      Measure.pi (fun _ : κ => clockLaw) := by
  classical
  have hind : iIndepFun (fun i : ι => fun z : ι → ℝ => z i) (Measure.pi (fun _ : ι => clockLaw)) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hsub := iIndepFun.precomp hf hind
  have hm := iIndepFun.map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable) hsub
  have he (i : κ) : (Measure.pi (fun _ : ι => clockLaw)).map (fun z : ι → ℝ => z (f i))=clockLaw :=
    (measurePreserving_eval (fun _ : ι => clockLaw) (f i)).map_eq
  refine hm.trans ?_
  congr 1
  funext i
  exact he i

/-- Class-restricted placement preserves independent bad-edge clocks when
both its carrier coordinates and the fixed outside-class bad clocks are
sampled independently. Only injectivity on the target class is required. -/
theorem partial_bad_role_clock_law {R ν : ℕ} (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set _)) (π : Equiv.Perm (Fin ν)) :
    MeasurePreserving (fun z : (Fin ν → ℝ) × (Fin R → ℝ) =>
      fun i => if i ∈ B then z.1 (π.symm (role i)) else z.2 i)
      ((uniformClocks ν).prod (uniformClocks R)) (uniformClocks R) := by
  classical
  let f : Fin R → Fin ν ⊕ Fin R := fun i => if i ∈ B then .inl (π.symm (role i)) else .inr i
  have hf : Function.Injective f := by
    intro i j h
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
    · simp only [f,if_pos hi,if_pos hj] at h
      exact hinj hi hj (π.symm.injective (Sum.inl.inj h))
    · simp only [f,if_pos hi,if_neg hj] at h
      cases h
    · simp only [f,if_neg hi,if_pos hj] at h
      cases h
    · simp only [f,if_neg hi,if_neg hj] at h
      exact Sum.inr.inj h
  have hsum : MeasurePreserving (fun z : (Fin ν → ℝ) × (Fin R → ℝ) => Sum.elim z.1 z.2)
      ((uniformClocks ν).prod (uniformClocks R)) (Measure.pi (fun _ : Fin ν ⊕ Fin R => clockLaw)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin ν ⊕ Fin R => clockLaw)
  have hsel : MeasurePreserving (fun z : (Fin ν ⊕ Fin R) → ℝ => fun i => z (f i))
      (Measure.pi (fun _ : Fin ν ⊕ Fin R => clockLaw)) (uniformClocks R) :=
    ⟨by fun_prop,finite_clock_sampling_law f hf⟩
  convert hsel.comp hsum using 1
  funext z i
  by_cases hi : i ∈ B <;> simp [Function.comp_apply,f,hi]

/-- Exact pushforward identity for the pool error under partial-class
resampling and independent outside-class clocks. -/
theorem partial_isolated_pool_integral {M ν : ℕ} (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (π : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (s : ℝ)
    (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z : (Fin ν → ℝ) × (Fin (12*(M+1)) → ℝ),
      F ((isolatedFanPool P s (fun i => if i ∈ B then z.1 (π.symm (role i)) else z.2 i)).card : ℝ)
      ∂((uniformClocks ν).prod (uniformClocks (12*(M+1))))) =
      ∫ z, F ((isolatedFanPool P s z).card : ℝ) ∂uniformClocks (12*(M+1)) := by
  have hp := partial_bad_role_clock_law B role hinj π
  have hc : Measurable (fun z : Fin (12*(M+1)) → ℝ => ((isolatedFanPool P s z).card : ℝ)) := by
    have hh := (latePairCount_measurable P s).comp (block_boundary_clock_law (M+1)).measurable
    change Measurable (fun z : Fin (12*(M+1)) → ℝ => (latePairCount P s (fun p => z (blockBoundary p)) : ℝ))
    exact hh
  have hm : Measurable (fun z : Fin (12*(M+1)) → ℝ => F ((isolatedFanPool P s z).card : ℝ)) := hF.comp hc
  conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  all_goals rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GlobalFanClockLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Distinct owner items and distinct bad carriers, disjoint from each
other, inherit independent uniform clock vectors from a single global
arrival-clock sample. This is the joint law needed by the local grouped
fan estimates inside the transfer construction. -/
theorem owner_bad_clock_law {n R g : ℕ} (ownerItem : Fin n → Fin g) (badItem : Fin R → Fin g)
    (ho : Function.Injective ownerItem) (hb : Function.Injective badItem)
    (hd : ∀ a i, ownerItem a ≠ badItem i) :
    MeasurePreserving (fun times : Fin g → ℝ => ((fun a => times (ownerItem a)),fun i => times (badItem i)))
      (uniformClocks g) ((uniformClocks n).prod (uniformClocks R)) := by
  let select : Fin n ⊕ Fin R → Fin g := Sum.elim ownerItem badItem
  have hs : Function.Injective select := by
    intro x y he
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (ho he)
      | inr i => exact False.elim (hd a i he)
    | inr i =>
      cases y with
      | inl a => exact False.elim (hd a i he.symm)
      | inr j => exact congrArg Sum.inr (hb he)
  have hp : MeasurePreserving (fun times : Fin g → ℝ => fun x => times (select x))
      (uniformClocks g) (Measure.pi (fun _ : Fin n ⊕ Fin R => clockLaw)) :=
    ⟨by fun_prop,finite_clock_sampling_law select hs⟩
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin R => clockLaw)).comp hp

/-- Exact integration identity for a measurable statistic of one fan's
owner and bad-edge clocks, sampled from the full ground set. -/
theorem owner_bad_clock_integral {n R g : ℕ} (ownerItem : Fin n → Fin g) (badItem : Fin R → Fin g)
    (ho : Function.Injective ownerItem) (hb : Function.Injective badItem)
    (hd : ∀ a i, ownerItem a ≠ badItem i)
    (F : (Fin n → ℝ) × (Fin R → ℝ) → ℝ) (hF : Measurable F) :
    (∫ times, F ((fun a => times (ownerItem a)),fun i => times (badItem i)) ∂uniformClocks g) =
      ∫ z, F z ∂((uniformClocks n).prod (uniformClocks R)) := by
  have hp := owner_bad_clock_law ownerItem badItem ho hb hd
  conv_rhs => rw [←hp.map_eq,integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable]

/-- `bu3:baseline` after embedding every owner and bad edge into one global
clock sample. The carrier injections can vary with the token permutation;
only their pointwise injectivity and owner/bad disjointness are needed. -/
theorem grouped_global_baseline_finite (n q g L : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) (hL : 1 ≤ L)
    (ownerItem : Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ τ, Function.Injective (ownerItem τ)) (hb : ∀ τ, Function.Injective (badItem τ))
    (hd : ∀ τ a i, ownerItem τ a ≠ badItem τ i) :
    permutationAverage (fun τ => ∫ times,
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ
        (fun a => times (ownerItem τ a)) (fun i => times (badItem τ i)))).card ∂uniformClocks g) ≤
      (12*(n*q) : ℝ)*(beta+2*(1/13 : ℝ)^L+(2*L+1 : ℝ)^2/n)+24*(L+1) := by
  have hm (τ : Equiv.Perm (Fin (n*q))) : Measurable (fun z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) =>
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ z.1 z.2)).card) := by
    have hc : Measurable (fun z : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) => groupedOwnedClocks τ z.1 z.2) := by
      apply Measurable.of_eval
      intro x
      cases x <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
    exact (measurable_of_finite (fun T : Finset (Fin (12*(n*q))) => (12*(n*q) : ℝ)-T.card)).comp
      ((retainedBad_measurable _).comp hc)
  have he (τ : Equiv.Perm (Fin (n*q))) := owner_bad_clock_integral (ownerItem τ) (badItem τ)
    (ho τ) (hb τ) (hd τ) _ (hm τ)
  simp_rw [he]
  exact grouped_baseline_finite n q L hn hq hL

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanOwnerClockLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- A measurable total representative for an owner arrival in [0,1].
It agrees with the actual real clock on the probability-one clock support. -/
noncomputable def fanClock (s : ℝ) : FanTime := Set.projIcc 0 1 (by norm_num) s

lemma fanClock_measurable : Measurable fanClock := by
  unfold fanClock
  exact continuous_projIcc.measurable

lemma fanClock_coe_of_mem (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (fanClock s : ℝ)=s := by
  unfold fanClock
  rw [Set.projIcc_of_mem _ hs]

noncomputable def fanOwnerClockLaw (n : ℕ) : Measure (Fin n → FanTime) :=
  (uniformClocks n).map (fun t => fun a => fanClock (t a))

instance fanOwnerClockLaw_probability (n : ℕ) : IsProbabilityMeasure (fanOwnerClockLaw n) := by
  unfold fanOwnerClockLaw
  infer_instance

lemma fan_owner_clock_law (n : ℕ) :
    MeasurePreserving (fun t : Fin n → ℝ => fun a => fanClock (t a))
      (uniformClocks n) (fanOwnerClockLaw n) :=
  ⟨Measurable.of_eval (fun a => fanClock_measurable.comp (measurable_pi_apply a)),rfl⟩

/-- Actual global owner clocks, represented in the subtype, remain
independent of the distinct bad-carrier clocks. -/
theorem fan_owner_bad_clock_law {n R g : ℕ} (ownerItem : Fin n → Fin g) (badItem : Fin R → Fin g)
    (ho : Function.Injective ownerItem) (hb : Function.Injective badItem)
    (hd : ∀ a i, ownerItem a ≠ badItem i) :
    MeasurePreserving (fun times : Fin g → ℝ =>
      ((fun a => fanClock (times (ownerItem a))),fun i => times (badItem i)))
      (uniformClocks g) ((fanOwnerClockLaw n).prod (uniformClocks R)) :=
  ((fan_owner_clock_law n).prod (MeasurePreserving.id (uniformClocks R))).comp
    (owner_bad_clock_law ownerItem badItem ho hb hd)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyRowModel -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

noncomputable def ownerTimes {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (times : Fin g → ℝ) (j : Fin m) : Fin (D.size j) → FanTime :=
  fun a => fanClock (times (D.owner j a))

noncomputable def rejected {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (out : Finset (Fin g)) (j : Fin m) : Finset (Fin (D.size j)) := by
  classical
  exact univ.filter (fun a => D.owner j a ∉ out)

noncomputable def baseline {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) : ℝ :=
  ((12*(D.blocks (D.component j)+1) : ℝ)-(retainedBad (fun x => times (D.carrier τ π j x))).card)/
    (12*(D.size j*q : ℝ))

/-- The normalized deterministic fan row. Its baseline is still random;
all rejection terms refer to the same actual selected set out. -/
noncomputable def rowCore {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (out : Finset (Fin g)) (j : Fin m) : ℝ :=
  D.baseline τ π times j/2+
    (∑ d : Fin N, harmonicWeight N d*(∫ u : FanTime, chiBlock u
      ∂rejectionMeasure (D.ownerTimes times (cyclicPrevious j (d.val+1)))
        (D.rejected out (cyclicPrevious j (d.val+1)))))/2-
    groupedGammaCredit (D.ownerTimes times j) (D.rejected out j)/2-
    sigma (∑ i, rejectionStepWeights (D.rejected out j) i)/24-
    (11/24 : ℝ)*isolationInteraction N D.size (D.ownerTimes times) (D.rejected out) j

noncomputable def canonicalDeficit {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val) : ℝ :=
  let z := fun i : Fin (12*(D.size j*q)) => times (D.carrier τ π j
    (.inr (Fin.cast (congrArg (fun k => 12*k) (D.fan_blocks j hj).symm) i)))
  (groupedCreditDeficit (τ j) (D.ownerTimes times j) z+
    groupedSharedDeficit (τ j) (D.ownerTimes times j) z)/(24*(D.size j*q : ℝ))

noncomputable def outside {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (j : Fin m) (d : Fin N) : Finset (Fin (D.size (cyclicPrevious j (d.val+1)))) :=
  multiLevelOutsideRoles (fun c => 12*(D.blocks c+1)) D.slot (D.component j)
    (cyclicPrevious j (d.val+1)) (D.size_pos _)

noncomputable def poolCenter {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (times : Fin g → ℝ) (j : Fin m) (a : Fin (D.size j)) (d : Fin N) : ℝ :=
  11*(q : ℝ)*(((D.classes j d).card : ℝ)/(D.size j*q : ℕ))*(1-times (D.owner j a))^2

noncomputable def jointClockError {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val) : ℝ :=
  (∑ a : Fin (D.size j), ∑ d : Fin N,
    let ℓ := cyclicPrevious j (d.val+1)
    let pool := isolatedFanPool (ownerInteriorPool (τ j) a (D.classes j d) (finCongr (D.fan_blocks j hj)))
      (times (D.owner j a)) (fun i => times (D.carrier τ π j (.inr i)))
    let B := levelFanBadClass (D.slot (D.component j)) ℓ
    |(11*pool.card : ℝ)-D.poolCenter times j a d|+Real.sqrt (11*pool.card)+
      (11*pool.card : ℝ)*((B.card : ℝ)/(D.size ℓ-(D.outside j d).card : ℕ))+
      D.poolCenter times j a d*(((D.outside j d).card : ℝ)/D.size ℓ))/(24*(D.size j*q : ℝ))

noncomputable def hazardClockError {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (times : Fin g → ℝ) (j : Fin m) : ℝ :=
  (∑ d : Fin N,
    let ℓ := cyclicPrevious j (d.val+1)
    let w : ℝ := 12*(D.classes j d).card
    w/(D.size ℓ-(D.outside j d).card : ℕ)*w+2*Real.sqrt w+
      ((D.size ℓ : ℝ)/(D.size ℓ-(D.outside j d).card : ℕ))*groupedHazardExcess (τ j)
        (fun a => D.ownerTimes times j a) (D.classes j d) (fun a => times (D.owner ℓ a))+
      w*(((D.outside j d).card : ℝ)/D.size ℓ))/(24*(D.size j*q : ℝ))

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductFluctuation -/
section
/-! Adapted from W2 Transfer/ProductFluctuation.lean, with namespace isolation.
 An elementary expected-deviation bound for bounded independent coordinates.
This supports a grid proof of empirical-arrival control without a union-bound
over the (potentially enormous) number of items. -/
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory ProbabilityTheory

theorem integral_abs_le_sqrt_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, (X ω)^2 ∂μ) := by
  have hv := variance_nonneg (fun ω => |X ω|) μ
  have he := variance_eq_sub hX.abs
  change variance (fun ω => |X ω|) μ = (∫ ω, |X ω|^2 ∂μ) - (∫ ω, |X ω| ∂μ)^2 at he
  rw [he] at hv
  simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at hv
  apply (Real.le_sqrt (integral_nonneg (fun _ => abs_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _))).mpr
  linarith

noncomputable def coordinateAverage (n : ℕ) (f : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f (x i)

theorem coordinateAverage_bounds {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) (x : Fin n → ℝ) :
    0 ≤ coordinateAverage n f x ∧ coordinateAverage n f x ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ => (hb _).1), ?_⟩
  have hs : (∑ i, f (x i)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => (hb _).2
      _ = _ := by simp
  unfold coordinateAverage
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (inv_mul_cancel₀ hnR.ne')

theorem coordinateAverage_measurable (n : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (coordinateAverage n f) := by
  unfold coordinateAverage
  fun_prop

theorem coordinateAverage_memLp {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    MemLp (coordinateAverage n f) 2 (Measure.pi (fun _ : Fin n => μ)) := by
  apply MemLp.of_bound (coordinateAverage_measurable n f hf).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (coordinateAverage_bounds hn f hb x).1]
    exact (coordinateAverage_bounds hn f hb x).2)

theorem coordinateAverage_mean {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ x, coordinateAverage n f x ∂Measure.pi (fun _ : Fin n => μ)) = ∫ t, f t ∂μ := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb t).1]; exact (hb t).2))
  have hi (i : Fin n) : Integrable (fun x : Fin n → ℝ => f (x i))
      (Measure.pi (fun _ : Fin n => μ)) :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).integrable_comp_of_integrable hfi
  have he (i : Fin n) : (∫ x : Fin n → ℝ, f (x i) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫ t, f t ∂μ := preserving_integral (measurePreserving_eval (fun _ : Fin n => μ) i)
        f hf.aestronglyMeasurable
  unfold coordinateAverage
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [he]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hnR]

theorem coordinateAverage_variance {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    variance (coordinateAverage n f) (Measure.pi (fun _ : Fin n => μ)) ≤ 1/(n : ℝ) := by
  have hfm : MemLp f 2 μ := memLp_of_bounded (Filter.Eventually.of_forall hb) hf.aestronglyMeasurable 2
  have hsum : variance (fun x : Fin n → ℝ => ∑ i, f (x i)) (Measure.pi (fun _ : Fin n => μ)) =
      (n : ℝ)*variance f μ := by
    have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hfm)
    have he : (∑ i : Fin n, fun x : Fin n → ℝ => f (x i)) =
        (fun x : Fin n → ℝ => ∑ i, f (x i)) := by ext x; simp only [Finset.sum_apply]
    rw [he] at h
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hv : variance f μ ≤ 1 := by
    have h := variance_le_sq_of_bounded (μ := μ) (Filter.Eventually.of_forall hb) hf.aemeasurable
    norm_num at h
    linarith
  unfold coordinateAverage
  rw [variance_const_mul, hsum]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ ≤ ((n : ℝ)⁻¹)^2 * ((n : ℝ)*1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by field_simp

/-- Expected absolute empirical-average deviation, uniform in the bounded
coordinate statistic and every positive population size. -/
theorem coordinateAverage_absolute_error {n : ℕ} (hn : 0 < n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ x, |coordinateAverage n f x-(∫ t, f t ∂μ)| ∂Measure.pi (fun _ : Fin n => μ)) ≤
      1/Real.sqrt (n : ℝ) := by
  let law := Measure.pi (fun _ : Fin n => μ)
  have hm := coordinateAverage_memLp hn f hf hb (μ := μ)
  have h := integral_abs_le_sqrt_second_moment
    (hm.sub (memLp_const (∫ x, coordinateAverage n f x ∂law)))
  have hv := variance_eq_integral hm.aemeasurable
  change variance (coordinateAverage n f) law =
    (∫ x, (coordinateAverage n f x-(∫ y, coordinateAverage n f y ∂law))^2 ∂law) at hv
  simp only [Pi.sub_apply] at h
  rw [← hv] at h
  have he := coordinateAverage_mean hn f hf hb (μ := μ)
  change (∫ x, coordinateAverage n f x ∂law) = _ at he
  rw [he] at h
  apply h.trans
  calc
    _ ≤ Real.sqrt (1/(n : ℝ)) := Real.sqrt_le_sqrt (coordinateAverage_variance hn f hf hb)
    _ = _ := by rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalClock -/
section
/-! Adapted from W2 Transfer/EmpiricalClock.lean; uses non-strict CDF.
 Expected pointwise error of the actual empirical arrival distribution. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def atIndicator (c t : ℝ) : ℝ := if t ≤ c then 1 else 0

theorem atIndicator_measurable (c : ℝ) : Measurable (atIndicator c) := by
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem atIndicator_bounds (c t : ℝ) : 0 ≤ atIndicator c t ∧ atIndicator c t ≤ 1 := by
  unfold atIndicator
  split <;> norm_num

theorem atIndicator_mean {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t, atIndicator c t ∂unitLaw) = c := by
  unfold atIndicator
  rw [uniform_binary_average c hc.1 hc.2 1 0]
  ring

noncomputable def empiricalAt {n : ℕ} (times : Fin n → ℝ) (c : ℝ) : ℝ :=
  coordinateAverage n (atIndicator c) times

theorem empiricalAt_monotone {n : ℕ} (times : Fin n → ℝ) : Monotone (empiricalAt times) := by
  intro u v huv
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro i _
  by_cases h : times i ≤ u
  · simp [atIndicator, h, h.trans huv]
  · simp only [atIndicator, h, ite_false]
    split <;> norm_num

theorem empiricalAt_error_integrable {n : ℕ} (hn : 0 < n) (c : ℝ) :
    Integrable (fun times : Fin n → ℝ => |empiricalAt times c-c|) (uniformClocks n) := by
  have h := (coordinateAverage_memLp hn (atIndicator c) (atIndicator_measurable c)
    (atIndicator_bounds c) (μ := unitLaw)).sub (memLp_const c)
  convert! MemLp.integrable (by norm_num : (1 : ENNReal) ≤ 2) h.abs using 1

/-- Uniform O(n^(-1/2)) error at every fixed grid point. -/
theorem empiricalAt_absolute_error {n : ℕ} (hn : 0 < n) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∫ times : Fin n → ℝ, |empiricalAt times c-c| ∂uniformClocks n) ≤
      1/Real.sqrt (n : ℝ) := by
  have h := coordinateAverage_absolute_error hn (atIndicator c)
    (atIndicator_measurable c) (atIndicator_bounds c) (μ := unitLaw)
  rw [atIndicator_mean hc] at h
  exact h

end SubmodularSecretary.FanBound
end

/-! ## FanBound.EmpiricalGrid -/
section
/-! Adapted from W2 Transfer/EmpiricalGrid.lean, with namespace isolation.
 A deterministic finite-grid bound for every monotone empirical path. -/
namespace SubmodularSecretary.FanBound
open Finset

noncomputable def gridDeviation (L : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (L+1), |F ((i.val : ℝ)/L)-(i.val : ℝ)/L|

theorem gridDeviation_nonnegative (L : ℕ) (F : ℝ → ℝ) : 0 ≤ gridDeviation L F := by
  exact sum_nonneg fun _ _ => abs_nonneg _

theorem gridDeviation_at (L : ℕ) (F : ℝ → ℝ) (i : Fin (L+1)) :
    |F ((i.val : ℝ)/L)-(i.val : ℝ)/L| ≤ gridDeviation L F := by
  unfold gridDeviation
  exact single_le_sum (f := fun j : Fin (L+1) => |F ((j.val : ℝ)/L)-(j.val : ℝ)/L|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

/-- Monotonicity upgrades grid-point control to uniform control. -/
theorem monotone_grid_error {L : ℕ} (hL : 0 < L) {F : ℝ → ℝ} (hm : Monotone F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |F t-t| ≤ gridDeviation L F + 1/(L : ℝ) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  by_cases ht1 : t = 1
  · subst t
    have h := gridDeviation_at L F ⟨L,by omega⟩
    simp only [div_self hLR.ne'] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  have htl : t < 1 := lt_of_le_of_ne ht.2 ht1
  let a := Nat.floor ((L : ℝ)*t)
  have ha0 : (0 : ℝ) ≤ (L : ℝ)*t := mul_nonneg hLR.le ht.1
  have haL : a < L := (Nat.floor_lt ha0).mpr (by nlinarith)
  have halo : (a : ℝ) ≤ (L : ℝ)*t := Nat.floor_le ha0
  have hahi : (L : ℝ)*t < (a : ℝ)+1 := Nat.lt_floor_add_one _
  have hlo : (a : ℝ)/L ≤ t := (div_le_iff₀ hLR).mpr (by nlinarith)
  have hhi : t ≤ ((a : ℝ)+1)/L := (le_div_iff₀ hLR).mpr (by nlinarith)
  have hgap : ((a : ℝ)+1)/L-(a : ℝ)/L = 1/(L : ℝ) := by ring
  have hl := abs_le.mp (gridDeviation_at L F ⟨a,by omega⟩)
  have hh := abs_le.mp (gridDeviation_at L F ⟨a+1,by omega⟩)
  simp only [Nat.cast_add, Nat.cast_one] at hh
  have hml := hm hlo
  have hmh := hm hhi
  apply abs_le.mpr
  constructor <;> linarith

/-- Two endpoint errors give the empirical increment estimate needed by the
infimum envelope. This is deterministic and uniform over all policies. -/
theorem grid_increment_bound {L : ℕ} (hL : 0 < L) {F A : ℝ → ℝ} (hm : Monotone F)
    (hinc : ∀ u v, u ≤ v → A v-A u ≤ F v-F u)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : u ≤ v) :
    A v-A u ≤ v-u+2*(gridDeviation L F+1/(L : ℝ)) := by
  have ha := abs_le.mp (monotone_grid_error hL hm hu)
  have hb := abs_le.mp (monotone_grid_error hL hm hv)
  linarith [hinc u v huv]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedIncidenceBounds -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma internalSelected_card_le {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    ((internalSelected T S).card : ℝ) ≤ 11*S.card := by
  classical
  rw [internal_selected_sum]
  calc
    _ ≤ ∑ p : Fin M, ∑ _ : Fin 11, if p ∈ S then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p _
      apply sum_le_sum
      intro r _
      by_cases hp : p ∈ S <;> by_cases hr : blockEdge p r.succ ∈ T <;> simp [hp,hr]
    _ = 11*S.card := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      rw [← mul_sum]
      simp

lemma rightBoundary_card_le {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    ((rightBoundary T S).card : ℝ) ≤ S.card := by
  classical
  rw [right_boundary_sum]
  calc
    _ ≤ ∑ p : Fin M, if p ∈ S then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro p _
      by_cases hp : p ∈ S <;> by_cases hr : blockBoundary p ∈ T <;> simp [hp,hr]
    _ = S.card := by simp

lemma leftBoundary_group {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M))
    (i : Fin (12*M)) (hi : i ∈ leftBoundary T S) :
    0 < (groupOf i).val ∧ previousBlock (groupOf i) ∈ S := by
  have hmod := (mem_filter.mp hi).2.1
  have he : blockBoundary (groupOf i) = i := by
    apply Fin.ext
    dsimp [blockBoundary,groupOf]
    omega
  apply (boundary_left_incident_iff (groupOf i) S).mp
  rw [he]
  exact (mem_filter.mp hi).2.2

/-- Every block has at most one boundary to its right, including at the
end of the finite fan. This bounds the number of left incidences by |S|. -/
lemma leftBoundary_card_le {M : ℕ} (T : Finset (Fin (12*M))) (S : Finset (Fin M)) :
    (leftBoundary T S).card ≤ S.card := by
  apply card_le_card_of_injOn (fun i => previousBlock (groupOf i))
  · intro i hi
    exact (leftBoundary_group T S i hi).2
  · intro i hi j hj he
    have hi0 := (leftBoundary_group T S i hi).1
    have hj0 := (leftBoundary_group T S j hj).1
    have himod := (mem_filter.mp hi).2.1
    have hjmod := (mem_filter.mp hj).2.1
    have hv := congrArg Fin.val he
    apply Fin.ext
    dsimp [previousBlock,groupOf] at hi0 hj0 hv
    omega

/-- All bad edges whose eligibility can change when the owners of blocks S
change clocks lie among their 12|S| right endpoints and at most |S| extra
left boundary incidences. -/
lemma grouped_owner_affected_card {M : ℕ} (S : Finset (Fin M)) :
    ((groupVertices S ∪ leftBoundary univ S).card : ℝ) ≤ 13*S.card := by
  have hu : ((groupVertices S ∪ leftBoundary univ S).card : ℝ) ≤
      (groupVertices S).card+(leftBoundary univ S).card := by exact_mod_cast card_union_le _ _
  have hl : ((leftBoundary (univ : Finset (Fin (12*M))) S).card : ℝ) ≤ S.card := by
    exact_mod_cast leftBoundary_card_le univ S
  rw [groupVertices_card_real] at hu
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedEligibility -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Every retained grouped-fan edge is eligible at its carrier time.
This is deterministic apart from the stated owner/carrier no ties. -/
theorem retained_grouped_eligible {M : ℕ} (U : Fin M → ℝ) (z : Fin (12*M) → ℝ)
    (i : Fin (12*M)) (hne : ∀ p, z i ≠ U p)
    (hi : i ∈ retainedBad (blockClocks U z)) : GroupedEligible U (z i) i := by
  classical
  by_cases hlate : z i < U (groupOf i)
  · exact Or.inl hlate
  have hearly : U (groupOf i) < z i := lt_of_le_of_ne (le_of_not_gt hlate) (Ne.symm (hne _))
  by_cases hmod : i.val % 12 = 0
  · have he : blockBoundary (groupOf i) = i := by
      apply Fin.ext
      dsimp [blockBoundary,groupOf]
      omega
    by_cases hp : 0 < (groupOf i).val
    · have hprev := boundary_eligibility (12*M) (blockClocks U z) i
        (boundaryLeftInternal (groupOf i)) i (by
          apply Fin.ext
          dsimp [boundaryLeftInternal,groupOf] at hp ⊢
          omega) rfl
        (by change z i ≠ U (groupOf (boundaryLeftInternal (groupOf i)))
            rw [previous_vertex_group _ hp]; exact hne _)
        (hne _) hi
      change z i < U (groupOf (boundaryLeftInternal (groupOf i))) ∨ z i < U (groupOf i) at hprev
      rw [previous_vertex_group _ hp] at hprev
      exact Or.inr ⟨hmod,hp,hprev.resolve_right hlate⟩
    · have hi0 : i.val = 0 := by dsimp [groupOf] at hp; omega
      have hv : i.castSucc = 0 := by apply Fin.ext; simpa using hi0
      have hconn := spoke_reachable (blockClocks U z) i (z i) hearly
      rw [← hv] at hconn
      have hnot : ¬(graphBefore (blockClocks U z) (z i)).Reachable i.castSucc i.succ := by
        exact (Finset.mem_filter.mp hi).2
      exact False.elim (hnot hconn)
  · let a : Fin (12*M) := ⟨i.val-1,by omega⟩
    have ha : a.succ = i.castSucc := by apply Fin.ext; dsimp [a]; omega
    have hg : groupOf a = groupOf i := by apply Fin.ext; dsimp [a,groupOf]; omega
    exact False.elim (both_spokes_exclude (blockClocks U z) i a i ha rfl
      (by change U (groupOf a) < z i; rw [hg]; exact hearly) hearly hi)

lemma groupedEligibleCount_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (B : Finset (Fin (12*(n*q)))) (s : ℝ) : Measurable (fun t => (groupedEligibleCount τ t B s : ℝ)) := by
  classical
  have hm : Measurable (fun t : Fin n → ℝ => B.filter (GroupedEligible (fun p => t (spokeOwner τ p)) s)) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_filter]
    apply measurableSet_setOfPred.mp
    apply (MeasurableSet.const (i ∈ B)).inter
    exact (measurableSet_lt measurable_const (measurable_pi_apply _)).union
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _))))
  exact (measurable_of_finite (fun S : Finset (Fin (12*(n*q))) => (S.card : ℝ))).comp hm

/-- One owner's clock can affect at most thirteen edges per owned block,
for any target subset B. No independence or distinct-owner assumption is used. -/
theorem grouped_eligibility_owner_change {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (B : Finset (Fin (12*(n*q)))) (s : ℝ) (a : Fin n) (u : ℝ) :
    |(groupedEligibleCount τ (Function.update t a u) B s : ℝ)-groupedEligibleCount τ t B s| ≤ 13*q := by
  classical
  let S := univ.filter (fun p : Fin (n*q) => spokeOwner τ p = a)
  let A := groupVertices S ∪ leftBoundary univ S
  have hh : |(groupedEligibleCount τ (Function.update t a u) B s : ℝ)-groupedEligibleCount τ t B s| ≤ A.card := by
    apply filter_card_change_le
    intro i _ hiA
    have h0 : spokeOwner τ (groupOf i) ≠ a := by
      intro h
      apply hiA
      apply mem_union_left
      simp [groupVertices,S,h]
    dsimp only [GroupedEligible]
    rw [Function.update_of_ne h0]
    by_cases hmod : i.val % 12 = 0
    · by_cases hp : 0 < (groupOf i).val
      · have h1 : spokeOwner τ (previousBlock (groupOf i)) ≠ a := by
          intro h
          apply hiA
          apply mem_union_right
          have he : blockBoundary (groupOf i) = i := by
            apply Fin.ext
            dsimp [blockBoundary,groupOf]
            omega
          apply mem_filter.mpr
          refine ⟨mem_univ _,hmod,?_⟩
          rw [← he]
          apply (boundary_left_incident_iff (groupOf i) S).mpr
          exact ⟨hp,by simp [S,h]⟩
        dsimp only [previousBlock] at h1
        rw [Function.update_of_ne h1]
      · simp [hp]
    · simp [hmod]
  have hc := grouped_owner_affected_card S
  have hs : S.card = q := owner_fiber_card τ a
  change (A.card : ℝ) ≤ 13*S.card at hc
  rw [hs] at hc
  exact hh.trans hc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierEligibility -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def groupedEligibleRoles {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (e : Fin (12*(n*q)) → Fin ν)
    (s : ℝ) : Finset (Fin ν) := by
  classical
  exact ((groupVertices S).filter (GroupedEligible (fun p => t (spokeOwner τ p)) s)).image e

lemma groupedEligibleRoles_card {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (e : Fin (12*(n*q)) → Fin ν)
    (he : Set.InjOn e (groupVertices S : Set _)) (s : ℝ) :
    (groupedEligibleRoles τ t S e s).card = groupedEligibleCount τ t (groupVertices S) s := by
  classical
  exact card_image_of_injOn (he.mono (filter_subset _ _))

lemma groupedEligibleRoles_card_le {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (e : Fin (12*(n*q)) → Fin ν) (s : ℝ) :
    ((groupedEligibleRoles τ t S e s).card : ℝ) ≤ 12*S.card := by
  classical
  have hh : (groupedEligibleRoles τ t S e s).card ≤ (groupVertices S).card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  exact (by exact_mod_cast hh : ((groupedEligibleRoles τ t S e s).card : ℝ) ≤ (groupVertices S).card).trans_eq
    (groupVertices_card_real S)

/-- A retained target hit belongs to the predetermined eligible role set.
No assumption is made on the algorithm or on the other bad-edge clocks. -/
theorem grouped_carrier_hit_eligible {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (v : Fin (12*(n*q)) → ℝ) (S : Finset (Fin (n*q)))
    (e : Fin (12*(n*q)) → Fin ν) (a : Fin ν → ℝ) (π : Equiv.Perm (Fin ν)) (j : Fin ν)
    (hne : ∀ k : Fin n, a j ≠ t k)
    (hhit : ∃ i ∈ groupVertices S, e i=π j ∧ i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)) :
    π j ∈ groupedEligibleRoles τ t S e (a j) := by
  classical
  obtain ⟨i,hi,hei,hret⟩ := hhit
  let z := fun k => if k ∈ groupVertices S then a (π.symm (e k)) else v k
  have hz : z i = a j := by simp [z,hi,hei]
  have hc : stagedGroupedClocks τ t v S e a π = blockClocks (fun p => t (spokeOwner τ p)) z := rfl
  rw [hc] at hret
  have hg := retained_grouped_eligible (fun p => t (spokeOwner τ p)) z i
    (fun p => by rw [hz]; exact hne _) hret
  rw [hz] at hg
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hg⟩,hei⟩

lemma grouped_carrier_owner_ae_ne {n ν : ℕ} (a : Fin ν → ℝ) :
    ∀ᵐ t ∂uniformClocks n, ∀ j k, a j ≠ t k := by
  apply (ae_all_iff).mpr
  intro j
  apply (ae_all_iff).mpr
  intro k
  have hh := uniform_carrier_ae_ne n k (a j)
  filter_upwards [hh] with t ht
  exact Ne.symm ht

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedEligibilityMean -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

lemma uniform_late_probability {n : ℕ} (a : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (uniformClocks n).real {t | s < t a} = 1-s := by
  have h := congrArg ENNReal.toReal ((measurePreserving_eval (fun _ : Fin n => clockLaw) a).measure_preimage
    (s := Ioi s) measurableSet_Ioi.nullMeasurableSet)
  change (uniformClocks n).real {t | s < t a} = clockLaw.real (Ioi s) at h
  rw [h,clockLaw_Ioi hs]

lemma clockLaw_Iic {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clockLaw.real (Iic s) = s := by
  have he : Iic s = (Ioi s)ᶜ := by ext x; simp
  rw [he,probReal_compl_eq_one_sub measurableSet_Ioi,clockLaw_Ioi hs]
  ring

/-- At a boundary, repeated owners reduce eligibility. Thus the upper
bound 1-s² holds for every fixed placement, including owner collisions. -/
theorem uniform_late_pair_probability_le {n : ℕ} (a b : Fin n)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (uniformClocks n).real {t | s < t a ∨ s < t b} ≤ 1-s^2 := by
  by_cases hab : a=b
  · subst b
    simp only [or_self,uniform_late_probability a hs]
    nlinarith [hs.1,hs.2]
  · let f : Fin 2 → Fin n := fun i => if i=0 then a else b
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have hselect : MeasurePreserving (fun t : Fin n → ℝ => fun i => t (f i))
        (uniformClocks n) (clockCube 2) := ⟨by fun_prop,clock_sampling_law f hf⟩
    have hpair : MeasurePreserving (fun t : Fin n → ℝ => (t a,t b))
        (uniformClocks n) (clockLaw.prod clockLaw) := by
      simpa [Function.comp_def,f] using (measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw)).comp hselect
    let E : Set (ℝ × ℝ) := {v | s < v.1 ∨ s < v.2}
    have hE : MeasurableSet E :=
      (measurableSet_lt measurable_const measurable_fst).union
        (measurableSet_lt measurable_const measurable_snd)
    have he : E = (Iic s ×ˢ Iic s)ᶜ := by
      ext v
      simp only [E,Set.mem_setOf_eq,Set.mem_compl_iff,Set.mem_prod,Set.mem_Iic,not_and_or,not_le]
    have hm := congrArg ENNReal.toReal (hpair.measure_preimage hE.nullMeasurableSet)
    change (uniformClocks n).real {t | s < t a ∨ s < t b} = (clockLaw.prod clockLaw).real E at hm
    rw [hm,he,probReal_compl_eq_one_sub (measurableSet_Iic.prod measurableSet_Iic),
      measureReal_prod_prod,clockLaw_Iic hs]
    nlinarith

lemma groupedEligible_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) (s : ℝ)
    (i : Fin (12*(n*q))) : MeasurableSet {t : Fin n → ℝ | GroupedEligible (fun p => t (spokeOwner τ p)) s i} := by
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).union
    ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_lt measurable_const (measurable_pi_apply _))))

lemma grouped_internal_eligibility_mean {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) (r : Fin 11) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (uniformClocks n).real {t | GroupedEligible (fun p => t (spokeOwner τ p)) s (blockEdge p r.succ)} = 1-s := by
  simp only [GroupedEligible,blockEdge_group,blockEdge_mod,Fin.val_succ,Nat.add_one_ne_zero,false_and,or_false]
  exact uniform_late_probability _ hs

lemma grouped_boundary_eligibility_mean {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (p : Fin (n*q)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (uniformClocks n).real {t | GroupedEligible (fun p => t (spokeOwner τ p)) s (blockBoundary p)} ≤ 1-s^2 := by
  apply le_trans _ (uniform_late_pair_probability_le (spokeOwner τ p) (spokeOwner τ (previousBlock p)) hs)
  apply measureReal_mono (μ := uniformClocks n) (h₂ := measure_ne_top _ _)
  intro t ht
  simp only [GroupedEligible,boundary_vertex_group] at ht
  exact ht.elim Or.inl (fun h => Or.inr h.2.2)

/-- Expected eligible population in any union of complete twelve-edge
blocks. The mean bound is conditional on an arbitrary fixed token placement;
no owner-distinctness event is needed. -/
theorem grouped_eligibility_mean {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (S : Finset (Fin (n*q))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t, (groupedEligibleCount τ t (groupVertices S) s : ℝ) ∂uniformClocks n) ≤
      12*S.card*chiBlock s := by
  classical
  unfold groupedEligibleCount
  rw [integral_filter_card _ _ _ (fun i => groupedEligible_measurable τ s i)]
  unfold groupVertices
  rw [sum_filter,sum_bad_by_blocks]
  simp only [blockEdge_group]
  have hp (p : Fin (n*q)) :
      (∑ r : Fin 12, if p ∈ S then
        (uniformClocks n).real {t | GroupedEligible (fun p => t (spokeOwner τ p)) s (blockEdge p r)} else 0) ≤
      if p ∈ S then 12*chiBlock s else 0 := by
    by_cases hp : p ∈ S
    · simp only [hp,ite_true]
      rw [Fin.sum_univ_succ]
      simp_rw [grouped_internal_eligibility_mean τ _ _ hs]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      have hb := grouped_boundary_eligibility_mean τ p hs
      change (uniformClocks n).real {t | GroupedEligible (fun p => t (spokeOwner τ p)) s (blockBoundary p)} +
        11*(1-s) ≤ 12*chiBlock s
      unfold chiBlock
      linarith
    · simp [hp]
  have hh := sum_le_sum (s := (univ : Finset (Fin (n*q)))) (fun p _ => hp p)
  simpa [Finset.sum_ite_mem,mul_assoc,mul_left_comm,mul_comm] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedEligibilityConcentration -/
section
open scoped NNReal
namespace SubmodularSecretary.FanBound
open MeasureTheory ProbabilityTheory Finset Set

/-- Upper-tail bound for eligible population in a complete-block target
class, conditional on any token placement. The independent variables here
are the owner clocks, not the carrier roles. -/
theorem grouped_eligibility_concentration {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (S : Finset (Fin (n*q))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (uniformClocks n).real {t | 12*S.card*chiBlock s+Δ ≤ groupedEligibleCount τ t (groupVertices S) s} ≤
      Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) := by
  let C : ℝ≥0 := ⟨13*q,by positivity⟩
  have hsg := product_bounded_changes_subgaussian n (fun _ => clockLaw) (fun _ => inferInstance)
    (fun t => (groupedEligibleCount τ t (groupVertices S) s : ℝ))
    (groupedEligibleCount_measurable τ (groupVertices S) s) C
    (fun a t u => grouped_eligibility_owner_change τ t (groupVertices S) s a u)
  have hu := hsg.measure_ge_le hΔ
  have hm := grouped_eligibility_mean τ S hs
  have hh : (uniformClocks n).real {t | 12*S.card*chiBlock s+Δ ≤ groupedEligibleCount τ t (groupVertices S) s} ≤
      (uniformClocks n).real {t | Δ ≤ (groupedEligibleCount τ t (groupVertices S) s : ℝ)-
        ∫ v, (groupedEligibleCount τ v (groupVertices S) s : ℝ) ∂uniformClocks n} := by
    apply measureReal_mono (μ := uniformClocks n) (h₂ := measure_ne_top _ _)
    intro t ht
    change 12*S.card*chiBlock s+Δ ≤ (groupedEligibleCount τ t (groupVertices S) s : ℝ) at ht
    change Δ ≤ (groupedEligibleCount τ t (groupVertices S) s : ℝ)-
      ∫ v, (groupedEligibleCount τ v (groupVertices S) s : ℝ) ∂uniformClocks n
    linarith
  apply hh.trans
  convert hu using 1
  · rfl
  · push_cast
    rfl

/-- A bound on the expected positive excess, valid even when the eventual
rejection decision depends on all owner clocks. This is the population error
needed after scheduled invisible-role sampling. -/
theorem grouped_eligibility_excess {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (S : Finset (Fin (n*q))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (∫ t, max ((groupedEligibleCount τ t (groupVertices S) s : ℝ)-12*S.card*chiBlock s) 0
      ∂uniformClocks n) ≤
      Δ+12*S.card*Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) := by
  classical
  have hχ : 0 ≤ chiBlock s := (grouped_scalar.2.2 s hs).2.1
  have hp : 1-Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) ≤
      (uniformClocks n).real {t | (groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ 12*S.card*chiBlock s+Δ} := by
    have hm : MeasurableSet {t | (groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ 12*S.card*chiBlock s+Δ} :=
      measurableSet_le (groupedEligibleCount_measurable τ (groupVertices S) s) measurable_const
    have hbad : (uniformClocks n).real {t | ¬(groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ 12*S.card*chiBlock s+Δ} ≤
        Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) := by
      apply le_trans _ (grouped_eligibility_concentration τ S hs hΔ)
      apply measureReal_mono (μ := uniformClocks n) (h₂ := measure_ne_top _ _)
      intro t ht
      exact (lt_of_not_ge ht).le
    have hc := probReal_compl_eq_one_sub (μ := uniformClocks n) hm
    change (uniformClocks n).real {t | ¬(groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ 12*S.card*chiBlock s+Δ} = _ at hc
    linarith
  apply positive_excess_expectation (uniformClocks n) _ (groupedEligibleCount_measurable τ (groupVertices S) s)
    (by positivity) (by positivity) hΔ _ hp
  intro t
  have hh : (groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ (groupVertices S).card := by
    exact_mod_cast card_filter_le (groupVertices S) _
  rw [groupVertices_card_real] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedEligibilityExpected -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Uniform vanishing of the eligible-population error for every fixed
positive block-class density. This replaces the paper's variance calculation
by independent-owner bounded differences, with a less sharp finite constant. -/
theorem grouped_eligibility_expected : GroupedEligibilityExpected := by
  intro α ε hα hε
  let C := (12*α*ε)^2/338
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (2/(C*ε))
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  intro n q hn hq τ S hS s hs
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 N).trans hn
  have hscale := (div_le_iff₀ (mul_pos hC hε)).mp (hN.trans hNn)
  have hexp : Real.exp (-(C*n)) ≤ ε/2 := by
    rw [Real.exp_neg,← one_div]
    apply (div_le_iff₀ (Real.exp_pos (C*n))).mpr
    have he := Real.add_one_le_exp (C*n)
    nlinarith
  let w : ℝ := 12*S.card
  let Δ := w*ε/2
  have hw : 0 < w := by
    have hh : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity : 0 < α*(n*q : ℝ)) hS
    dsimp [w]
    positivity
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hden : 0 < 2*((n : ℝ)*(13*(q : ℝ)/2)^2) := by positivity
  have hwb : 12*α*(n*q : ℝ) ≤ w := by dsimp [w]; nlinarith
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 12*α*(n*q : ℝ)) hw.le).mpr hwb
  have hsq' := mul_le_mul_of_nonneg_right hsq (sq_nonneg ε)
  have hratio : C*n ≤ Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2)) := by
    apply (le_div_iff₀ hden).mpr
    dsimp [C,Δ]
    nlinarith
  have htail : Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) ≤ ε/2 := by
    apply le_trans _ hexp
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact neg_le_neg hratio
  have hh := grouped_eligibility_excess τ S hs hΔ
  change (∫ t, max ((groupedEligibleCount τ t (groupVertices S) s : ℝ)-w*chiBlock s) 0
    ∂uniformClocks n) ≤ Δ+w*Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) at hh
  apply hh.trans
  change Δ+w*Real.exp (-Δ^2/(2*((n : ℝ)*(13*(q : ℝ)/2)^2))) ≤ w*ε
  have h := mul_le_mul_of_nonneg_left htail hw.le
  dsimp [Δ]
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScheduledInvisible -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The exact changed-decision charge for predetermined eligible sets.
The eligibility weights stay outside the conditional prefix decisions. -/
theorem scheduled_invisible_sampling : ScheduledInvisibleSampling := by
  intro ν hν E w hw hE D hD R X b hX hchange
  have h := scheduled_eligible_sampling ν hν E w hw hE D hD
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  have hrow (π : Equiv.Perm (Fin ν)) :
      (∑ j : Fin ν, ((E j).card : ℝ)/ν * D j (arrivalPrefix π j.val)) ≤
      (∑ j : Fin ν, ((E j).card : ℝ)/ν * R π j)+w/ν*b := by
    have hh := sum_le_sum (s := (univ : Finset (Fin ν))) (fun j _ => show
        ((E j).card : ℝ)/ν * D j (arrivalPrefix π j.val) ≤
          ((E j).card : ℝ)/ν * R π j + w/ν*|D j (arrivalPrefix π j.val)-R π j| from by
      have ha := mul_le_mul_of_nonneg_left (le_abs_self (D j (arrivalPrefix π j.val)-R π j))
        (show 0 ≤ ((E j).card : ℝ)/ν by positivity)
      have hb := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hE j) hνr.le) (abs_nonneg (D j (arrivalPrefix π j.val)-R π j))
      nlinarith)
    rw [sum_add_distrib,← mul_sum] at hh
    have hc := mul_le_mul_of_nonneg_left (hchange π) (show 0 ≤ w/(ν : ℝ) by positivity)
    linarith
  have hh := permutationAverage_mono hrow
  rw [permutationAverage_add,permutationAverage_const] at hh
  have hx := permutationAverage_mono hX
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScheduledInvisibleExpectation -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Integrate scheduled invisible sampling over arbitrary auxiliary
randomness (in the fan application, owner clocks). The actual decisions may
correlate arbitrarily with it. Only the expected positive eligible-population
excess is charged; no independence of rejection decisions is assumed. -/
theorem scheduled_invisible_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : ℕ} (hν : 0 < ν)
    (E : Ω → Fin ν → Finset (Fin ν)) (χ : Fin ν → ℝ) (w b e : ℝ) (hw : 0 ≤ w)
    (hE : ∀ ω j, ((E ω j).card : ℝ) ≤ w)
    (D : Ω → Fin ν → List (Fin ν) → ℝ) (hD : ∀ ω j l, 0 ≤ D ω j l ∧ D ω j l ≤ 1)
    (R : Ω → Equiv.Perm (Fin ν) → Fin ν → ℝ) (hR : ∀ ω π j, 0 ≤ R ω π j ∧ R ω π j ≤ 1)
    (X : Ω → Equiv.Perm (Fin ν) → ℝ)
    (hdom : ∀ᵐ ω ∂μ, ∀ π, X ω π ≤ ∑ j : Fin ν,
      if π j ∈ E ω j then D ω j (arrivalPrefix π j.val) else 0)
    (hchange : ∀ᵐ ω ∂μ, ∀ π, (∑ j : Fin ν, |D ω j (arrivalPrefix π j.val)-R ω π j|) ≤ b)
    (hXi : Integrable (fun ω => permutationAverage (X ω)) μ)
    (hRi : Integrable (fun ω => permutationAverage (fun π => ∑ j : Fin ν, χ j*R ω π j)) μ)
    (hEi : ∀ j, Integrable (fun ω => max (((E ω j).card : ℝ)-w*χ j) 0) μ)
    (hEx : ∀ j, (∫ ω, max (((E ω j).card : ℝ)-w*χ j) 0 ∂μ) ≤ e) :
    (∫ ω, permutationAverage (X ω) ∂μ) ≤
      w/ν*(∫ ω, permutationAverage (fun π => ∑ j : Fin ν, χ j*R ω π j) ∂μ)+
      w/ν*b+2*Real.sqrt w+e := by
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  let H := fun ω => (1/(ν : ℝ))*∑ j : Fin ν, max (((E ω j).card : ℝ)-w*χ j) 0
  let G := fun ω => permutationAverage (fun π => ∑ j : Fin ν, χ j*R ω π j)
  let c := w/ν*b+2*Real.sqrt w
  have hHi : Integrable H μ := (integrable_finsetSum _ (fun j _ => hEi j)).const_mul (1/(ν : ℝ))
  have hH : (∫ ω, H ω ∂μ) ≤ e := by
    unfold H
    rw [integral_const_mul,integral_finsetSum _ (fun j _ => hEi j)]
    have hh := sum_le_sum (s := (univ : Finset (Fin ν))) (fun j _ => hEx j)
    have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/(ν : ℝ) by positivity)
    simpa [hνr.ne'] using hscaled
  have hp : ∀ᵐ ω ∂μ, permutationAverage (X ω) ≤ w/ν*G ω+H ω+c := by
    filter_upwards [hdom,hchange] with ω hd hc
    have hsample := scheduled_invisible_sampling ν hν (E ω) w hw (hE ω) (D ω) (hD ω) (R ω) (X ω) b hd hc
    have hpoint (π : Equiv.Perm (Fin ν)) :
        (∑ j : Fin ν, ((E ω j).card : ℝ)/ν*R ω π j) ≤
          w/ν*(∑ j : Fin ν, χ j*R ω π j)+H ω := by
      unfold H
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have hunit := hR ω π j
      have hx : (((E ω j).card : ℝ)-w*χ j)*R ω π j ≤ max (((E ω j).card : ℝ)-w*χ j) 0 := by
        by_cases hnonneg : 0 ≤ ((E ω j).card : ℝ)-w*χ j
        · rw [max_eq_left hnonneg]
          exact mul_le_of_le_one_right hnonneg hunit.2
        · rw [max_eq_right (le_of_not_ge hnonneg)]
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnonneg) hunit.1
      apply (le_of_mul_le_mul_left (a := (ν : ℝ)) ?_ hνr)
      field_simp
      nlinarith
    have hh := permutationAverage_mono hpoint
    rw [permutationAverage_add,permutationAverage_mul,permutationAverage_const] at hh
    dsimp [G,c]
    linarith
  have hupper : Integrable (fun ω => w/ν*G ω+H ω+c) μ :=
    ((hRi.const_mul (w/ν)).add hHi).add (integrable_const c)
  have hh := integral_mono_ae hXi hupper hp
  rw [integral_add (f := fun ω => w/ν*G ω+H ω) (g := fun _ => c)
      ((hRi.const_mul _).add hHi) (integrable_const c),
    integral_add (f := fun ω => w/ν*G ω) (g := H) (hRi.const_mul _) hHi,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  dsimp [G,c] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierHazard -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma grouped_eligibility_excess_integrable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (S : Finset (Fin (n*q))) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun t => max ((groupedEligibleCount τ t (groupVertices S) s : ℝ)-12*S.card*chiBlock s) 0)
      (uniformClocks n) := by
  classical
  have hm : Measurable (fun t => max ((groupedEligibleCount τ t (groupVertices S) s : ℝ)-12*S.card*chiBlock s) 0) :=
    ((groupedEligibleCount_measurable τ (groupVertices S) s).sub measurable_const).max measurable_const
  apply Integrable.mono' (integrable_const (12*S.card : ℝ)) hm.aestronglyMeasurable
  filter_upwards [] with t
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  apply max_le _ (by positivity)
  have hc : (groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ 12*S.card := by
    have hh := card_le_card (filter_subset (GroupedEligible (fun p => t (spokeOwner τ p)) s) (groupVertices S))
    have hr : (groupedEligibleCount τ t (groupVertices S) s : ℝ) ≤ (groupVertices S).card := by exact_mod_cast hh
    rw [groupVertices_card_real S] at hr
    exact hr
  have hχ : 0 ≤ chiBlock s := (grouped_scalar.2.2 s hs).2.1
  nlinarith

/-- Actual retained-hit form of `bu3:hazard`, with the explicit transfer
oracle agreement and decision-change inputs. All fan-specific population and
sampling estimates are proved here, uniformly over the token placement. -/
theorem grouped_carrier_hazard : GroupedCarrierHazard := by
  classical
  intro α ε hα hε
  obtain ⟨N,hN,hpop⟩ := grouped_eligibility_expected α ε hα hε
  refine ⟨N,hN,?_⟩
  intro n q ν hn hq hν τ S hS e he v a ha D R hD hR hagree b hchange hXi hRi
  let E := fun t j => groupedEligibleRoles τ t S e (a j)
  let X := groupedCarrierHitCount τ v S e a R
  have hdom : ∀ᵐ t ∂uniformClocks n, ∀ π, X t π ≤ ∑ j : Fin ν,
      if π j ∈ E t j then D t j (arrivalPrefix π j.val) else 0 := by
    filter_upwards [grouped_carrier_owner_ae_ne (n := n) a] with t ht
    intro π
    unfold X groupedCarrierHitCount
    apply sum_le_sum
    intro j _
    by_cases hh : ∃ i ∈ groupVertices S, e i=π j ∧
        i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)
    · have hel : π j ∈ E t j := grouped_carrier_hit_eligible τ t v S e a π j (ht j) hh
      rw [if_pos hh,if_pos hel,hagree t π j hh]
    · rw [if_neg hh]
      split
      · exact (hD _ _ _).1
      · exact le_rfl
  have hEi (j : Fin ν) : Integrable
      (fun t => max (((E t j).card : ℝ)-(12*S.card : ℝ)*chiBlock (a j)) 0) (uniformClocks n) := by
    simp only [E,groupedEligibleRoles_card τ _ S e he]
    exact grouped_eligibility_excess_integrable τ S (a j) (ha j)
  have hEx (j : Fin ν) : (∫ t, max (((E t j).card : ℝ)-(12*S.card : ℝ)*chiBlock (a j)) 0
      ∂uniformClocks n) ≤ (12*S.card : ℝ)*ε := by
    simp only [E,groupedEligibleRoles_card τ _ S e he]
    exact hpop n q hn hq τ S hS (a j) (ha j)
  exact scheduled_invisible_expectation (uniformClocks n) hν E (fun j => chiBlock (a j))
    (12*S.card) b (12*S.card*ε) (by positivity)
    (fun t j => groupedEligibleRoles_card_le τ t S e (a j)) D hD R hR X hdom
    (Filter.Eventually.of_forall hchange) hXi hRi hEi hEx

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHazardExcess -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma grouped_hazard_excess_nonneg {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin ν → ℝ) :
    0 ≤ groupedHazardExcess τ t S a := by
  unfold groupedHazardExcess
  exact mul_nonneg (by positivity) (sum_nonneg (fun j _ => le_max_right _ _))

lemma grouped_hazard_excess_integrable {n q ν : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (S : Finset (Fin (n*q))) (a : Fin ν → ℝ) (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun t => groupedHazardExcess τ t S a) (uniformClocks n) := by
  exact (integrable_finsetSum _ (fun j _ => grouped_eligibility_excess_integrable τ S (a j) (ha j))).const_mul _

/-- The integrated excess is small uniformly over all surrounding
conditioning, carrier times, class placements, and positive q. Only a
clock function is integrated here; actual decisions may be nonmeasurable. -/
theorem grouped_hazard_excess_expected : GroupedHazardExcessExpected := by
  intro α ε hα hε
  obtain ⟨N,hN,hpop⟩ := grouped_eligibility_expected α ε hα hε
  refine ⟨N,hN,?_⟩
  intro n q ν hn hq hν τ S hS a ha
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  unfold groupedHazardExcess
  rw [integral_const_mul,integral_finsetSum _
    (fun j _ => grouped_eligibility_excess_integrable τ S (a j) (ha j))]
  have hh := sum_le_sum (s := (univ : Finset (Fin ν)))
    (fun j _ => hpop n q hn hq τ S hS (a j) (ha j))
  have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/(ν : ℝ) by positivity)
  simpa [hνr.ne'] using hscaled

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHazardJointMeasurable -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma groupedEligibleCount_joint_measurable {X : Type*} [MeasurableSpace X] {n q : ℕ}
    (τ : Equiv.Perm (Fin (n*q))) (B : Finset (Fin (12*(n*q))))
    (t : X → Fin n → ℝ) (s : X → ℝ) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun x => (groupedEligibleCount τ (t x) B (s x) : ℝ)) := by
  classical
  have hm : Measurable (fun x => B.filter (GroupedEligible (fun p => t x (spokeOwner τ p)) (s x))) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [mem_filter]
    apply measurableSet_setOfPred.mp
    apply (MeasurableSet.const (i ∈ B)).inter
    exact (measurableSet_lt hs ((measurable_pi_apply _).comp ht)).union
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_lt hs ((measurable_pi_apply _).comp ht))))
  exact (measurable_of_finite (fun S : Finset (Fin (12*(n*q))) => (S.card : ℝ))).comp hm

lemma groupedHazardExcess_joint_measurable {X : Type*} [MeasurableSpace X] {n q N : ℕ}
    (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q)))
    (t : X → Fin n → ℝ) (a : X → Fin N → ℝ) (ht : Measurable t) (ha : Measurable a) :
    Measurable (fun x => groupedHazardExcess τ (t x) S (a x)) := by
  have hc (j : Fin N) := groupedEligibleCount_joint_measurable τ (groupVertices S) t (fun x => a x j)
    ht ((measurable_pi_apply j).comp ha)
  have hχ (j : Fin N) : Measurable (fun x => chiBlock (a x j)) := by
    unfold chiBlock
    fun_prop
  unfold groupedHazardExcess
  fun_prop

lemma groupedHazardExcess_bounds {n q N : ℕ} (hN : 0 < N) (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin N → ℝ)
    (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) :
    groupedHazardExcess τ t S a ∈ Set.Icc (0 : ℝ) (12*S.card) := by
  classical
  refine ⟨grouped_hazard_excess_nonneg τ t S a,?_⟩
  have hc (j : Fin N) : (groupedEligibleCount τ t (groupVertices S) (a j) : ℝ) ≤ 12*S.card := by
    have hh : (groupedEligibleCount τ t (groupVertices S) (a j) : ℝ) ≤ (groupVertices S).card := by
      exact_mod_cast card_le_card (filter_subset (GroupedEligible (fun p => t (spokeOwner τ p)) (a j)) (groupVertices S))
    rwa [groupVertices_card_real S] at hh
  have hh := sum_le_sum (s := (univ : Finset (Fin N))) (fun j _ =>
    show max ((groupedEligibleCount τ t (groupVertices S) (a j) : ℝ)-12*S.card*chiBlock (a j)) 0 ≤
      (12*S.card : ℝ) from max_le (by nlinarith [hc j,(grouped_scalar.2.2 (a j) (ha j)).2.1]) (by positivity))
  have hscaled := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1/(N : ℝ) by positivity)
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simpa [groupedHazardExcess,hNr] using hscaled

lemma uniformClocks_mem_Icc (N : ℕ) :
    ∀ᵐ a ∂uniformClocks N, ∀ j, a j ∈ Set.Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr
  intro j
  have hp := measurePreserving_eval (fun _ : Fin N => clockLaw) j
  exact hp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

lemma grouped_hazard_excess_joint_integrable {n q N : ℕ} (hN : 0 < N)
    (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))) :
    Integrable (fun v : (Fin n → ℝ) × (Fin N → ℝ) => groupedHazardExcess τ v.1 S v.2)
      ((uniformClocks n).prod (uniformClocks N)) := by
  apply Integrable.of_mem_Icc 0 (12*S.card)
    (groupedHazardExcess_joint_measurable τ S _ _ measurable_fst measurable_snd).aemeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := uniformClocks n)).ae (uniformClocks_mem_Icc N)] with v hv
  exact groupedHazardExcess_bounds hN τ v.1 S v.2 hv

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerEmpiricalGrid -/
section
/-! Grid integration adapted from W2 Transfer/EmpiricalSmoothing.lean.
 Uniform expected smoothing error for arbitrary accepted subsets. The
acceptance weights may depend on all randomness: only their pointwise bounds
are used. This avoids a high-probability event and a logarithmic size bound. -/
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

theorem empirical_grid_integrable {n : ℕ} (hn : 0 < n) (L : ℕ) :
    Integrable (fun times : Fin n → ℝ => gridDeviation L (empiricalAt times)) (uniformClocks n) := by
  unfold gridDeviation
  exact integrable_finsetSum univ (fun i _ => empiricalAt_error_integrable hn _)

theorem expected_empirical_grid {n L : ℕ} (hn : 0 < n) (hL : 0 < L) :
    (∫ times : Fin n → ℝ, gridDeviation L (empiricalAt times) ∂uniformClocks n) ≤
      (L+1 : ℝ)/Real.sqrt (n : ℝ) := by
  unfold gridDeviation
  rw [integral_finsetSum _ (fun i _ => empiricalAt_error_integrable hn _)]
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _i : Fin (L+1), 1/Real.sqrt (n : ℝ) := by
      apply sum_le_sum
      intro i _
      apply empiricalAt_absolute_error hn
      constructor
      · positivity
      · apply (div_le_iff₀ hLR).mpr
        have hi : i.val ≤ L := by omega
        simpa only [one_mul] using (show (i.val : ℝ) ≤ L by exact_mod_cast hi)
    _ = _ := by simp; ring

noncomputable def ownerGridError {n : ℕ} (L : ℕ) (t : Fin n → FanTime) : ℝ :=
  gridDeviation L (ownerCDF t)+1/(L : ℝ)

lemma ownerCDF_monotone {n : ℕ} (t : Fin n → FanTime) : Monotone (ownerCDF t) := by
  classical
  intro u v huv
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card ((show univ.filter (fun a => (t a : ℝ) ≤ u) ⊆ univ.filter (fun a => (t a : ℝ) ≤ v) from
    fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans huv⟩))

lemma empiricalError_le_ownerGridError {n L : ℕ} (hL : 0 < L) (t : Fin n → FanTime) :
    empiricalError t ≤ ownerGridError L t := by
  apply csSup_le
  · exact ⟨|ownerCDF t 0-0|,0,by norm_num,rfl⟩
  · rintro v ⟨s,hs,rfl⟩
    exact monotone_grid_error hL (ownerCDF_monotone t) hs

lemma ownerCDF_eq_empiricalAt {n : ℕ} (t : Fin n → FanTime) (c : ℝ) :
    ownerCDF t c = empiricalAt (fun a => (t a : ℝ)) c := by
  classical
  simp [ownerCDF, empiricalAt, coordinateAverage, atIndicator, div_eq_mul_inv, mul_comm]

lemma ownerGridError_measurable (n L : ℕ) : Measurable (ownerGridError (n := n) L) := by
  unfold ownerGridError gridDeviation
  simp_rw [ownerCDF_eq_empiricalAt]
  apply Measurable.add _ measurable_const
  apply Finset.measurable_sum
  intro i hi
  exact (((coordinateAverage_measurable n (atIndicator _) (atIndicator_measurable _)).comp
    (Measurable.of_eval (fun a => measurable_subtype_coe.comp (measurable_pi_apply a)))).sub measurable_const).abs

lemma ownerGridError_bounds {n : ℕ} (hn : 0 < n) (L : ℕ) (t : Fin n → FanTime) :
    ownerGridError L t ∈ Set.Icc (0 : ℝ) ((L+1 : ℝ)*(1+L)+1/L) := by
  have hlo := gridDeviation_nonnegative L (ownerCDF t)
  constructor
  · exact add_nonneg hlo (by positivity)
  · unfold ownerGridError gridDeviation
    apply add_le_add _ (le_refl _)
    calc
      _ ≤ ∑ _i : Fin (L+1), (1+(L : ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        have hb := ownerCDF_bounds hn t ((i.val : ℝ)/L)
        have hi : (i.val : ℝ)/L ≤ (L : ℝ) := by
          by_cases hL : L=0
          · simp [hL]
          have hLp : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
          apply (div_le_iff₀ (by linarith : (0 : ℝ)<L)).mpr
          have hiv : (i.val : ℝ) ≤ L := by exact_mod_cast (show i.val ≤ L by omega)
          nlinarith
        apply abs_le.mpr
        constructor <;> linarith [show (0 : ℝ) ≤ (i.val : ℝ)/L by positivity]
      _ = _ := by simp; ring

lemma ownerGridError_integrable {n : ℕ} (hn : 0 < n) (L : ℕ) :
    Integrable (ownerGridError (n := n) L) (fanOwnerClockLaw n) :=
  Integrable.of_mem_Icc _ _ (ownerGridError_measurable n L).aemeasurable
    (Filter.Eventually.of_forall (ownerGridError_bounds hn L))

/-- A measurable uniform empirical-discrepancy envelope for actual uniform
owner clocks; no measurability of the supremum defining empiricalError is assumed. -/
theorem ownerGridError_expected {n L : ℕ} (hn : 0 < n) (hL : 0 < L) :
    (∫ t, ownerGridError L t ∂fanOwnerClockLaw n) ≤
      (L+1 : ℝ)/Real.sqrt (n : ℝ)+1/(L : ℝ) := by
  rw [← preserving_integral (fan_owner_clock_law n) _ (ownerGridError_measurable n L).aestronglyMeasurable]
  have he : (fun t : Fin n → ℝ => ownerGridError L (fun a => fanClock (t a))) =ᵐ[uniformClocks n]
      (fun t => gridDeviation L (empiricalAt t)+1/(L : ℝ)) := by
    filter_upwards [uniformClocks_mem_Icc n] with t ht
    have ht' : (fun a => (fanClock (t a) : ℝ))=t := funext (fun a => fanClock_coe_of_mem _ (ht a))
    simp only [ownerGridError, gridDeviation, ownerCDF_eq_empiricalAt, ht']
  rw [integral_congr_ae he, integral_add (empirical_grid_integrable hn L) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  exact add_le_add (expected_empirical_grid hn hL) (le_refl _)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PermutationAverageIntegral -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma integrable_permutationAverage {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Equiv.Perm (Fin n) → X → ℝ) (hf : ∀ π, Integrable (f π) μ) :
    Integrable (fun x => permutationAverage (fun π => f π x)) μ :=
  (integrable_finsetSum _ (fun π _ => hf π)).const_mul _

lemma integral_permutationAverage {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Equiv.Perm (Fin n) → X → ℝ) (hf : ∀ π, Integrable (f π) μ) :
    (∫ x, permutationAverage (fun π => f π x) ∂μ) =
      permutationAverage (fun π => ∫ x, f π x ∂μ) := by
  unfold permutationAverage
  rw [integral_const_mul,integral_finsetSum _ (fun π _ => hf π)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GlobalGroupedClockStatistic -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- A bounded clock statistic has exactly the local grouped expectation when
its owner and bad-edge coordinates are taken from the same global sample.
Both injections may vary with the token permutation. No algorithmic
measurability assumption is involved. -/
theorem global_grouped_clock_statistic {n q g : ℕ}
    (ownerItem : Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ τ, Function.Injective (ownerItem τ)) (hb : ∀ τ, Function.Injective (badItem τ))
    (hd : ∀ τ a i, ownerItem τ a ≠ badItem τ i)
    (f : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 τ v.2))
    (C : ℝ) (hbound : ∀ t τ z, f t τ z ∈ Set.Icc (0 : ℝ) C) :
    (∫ times, permutationAverage (fun τ => f (fun a => fanClock (times (ownerItem τ a))) τ
      (fun i => times (badItem τ i))) ∂uniformClocks g) =
      sharedOwnerMean q (fanOwnerClockLaw n) f := by
  let F := fun τ (v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ)) => f v.1 τ v.2
  have hi τ : Integrable (F τ) ((fanOwnerClockLaw n).prod (uniformClocks (12*(n*q)))) :=
    Integrable.of_mem_Icc 0 C (hm τ).aemeasurable
      (Filter.Eventually.of_forall (fun v => hbound v.1 τ v.2))
  have hp τ := fan_owner_bad_clock_law (ownerItem τ) (badItem τ) (ho τ) (hb τ) (hd τ)
  have he τ := preserving_integral (hp τ) (F τ) (hm τ).aestronglyMeasurable
  have hg τ : Integrable (fun times : Fin g → ℝ => f (fun a => fanClock (times (ownerItem τ a))) τ
      (fun i => times (badItem τ i))) (uniformClocks g) :=
    (hp τ).integrable_comp_of_integrable (hi τ)
  rw [integral_permutationAverage _ _ hg]
  change permutationAverage (fun τ => ∫ times, F τ
    ((fun a => fanClock (times (ownerItem τ a))),fun i => times (badItem τ i)) ∂uniformClocks g) = _
  simp_rw [he]
  have hiter τ := integral_prod (F τ) (hi τ)
  simp_rw [hiter]
  unfold sharedOwnerMean
  change _ = ∫ t, permutationAverage (fun τ => ∫ z, f t τ z ∂uniformClocks (12*(n*q)))
    ∂fanOwnerClockLaw n
  rw [integral_permutationAverage _ _ (fun τ => (hi τ).integral_prod_left)]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCreditExpected -/
section
set_option maxHeartbeats 200000

namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The actual-fan finite expectation bound integrated over any probability
law of owner times, independently of the permutation and carrier clocks. -/
theorem grouped_credit_expected_finite : GroupedCreditExpectedFinite := by
  intro n q hn hq μ hμ hE ζ hζ hζ1 Z hZ
  letI := hμ
  let f := fun t τ z => groupedGammaCredit t (Z t τ z)
  let g := fun t τ z => groupedRankCredit τ t z (Z t τ z)
  have hmf (τ) : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 τ v.2) := by
    have hpair : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
        (v.1,Z v.1 τ v.2)) := measurable_fst.prodMk (hZ τ)
    have hh := (groupedGammaCredit_measurable n).comp hpair
    change Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) =>
      groupedGammaCredit v.1 (Z v.1 τ v.2))
    exact hh
  have hmg (τ) : Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => g v.1 τ v.2) :=
    groupedRankCredit_joint_measurable τ _ (hZ τ)
  have hfb (t τ z) : f t τ z ∈ Set.Icc (-1 : ℝ) 1 := groupedGammaCredit_bounds hn t _
  have hgb (t τ z) : g t τ z ∈ Set.Icc (-36*(n*q : ℝ)) (12*(n*q : ℝ)) := by
    simpa only [g,Set.mem_Icc,Nat.cast_mul] using groupedRankCredit_bounds τ t z (Z t τ z)
  have hfi (t τ) : Integrable (f t τ) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc (-1) 1
      ((hmf τ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hfb t τ))
  have hgi (t τ) : Integrable (g t τ) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc (-36*(n*q : ℝ)) (12*(n*q : ℝ))
      ((hmg τ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hgb t τ))
  have hf : Integrable (fun t => conditionalGroupedMean n q (f t)) μ :=
    Integrable.of_mem_Icc (-1) 1 (conditional_grouped_mean_measurable f hmf).aemeasurable
      (Filter.Eventually.of_forall (fun t => conditional_grouped_mean_bounds (f t) (hfi t) (hfb t)))
  have hg : Integrable (fun t => conditionalGroupedMean n q (g t)) μ :=
    Integrable.of_mem_Icc (-36*(n*q : ℝ)) (12*(n*q : ℝ))
      (conditional_grouped_mean_measurable g hmg).aemeasurable
      (Filter.Eventually.of_forall (fun t => conditional_grouped_mean_bounds (g t) (hgi t) (hgb t)))
  let c := 22+208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ
  have hleft : Integrable (fun t => 12*(n*q : ℝ)*conditionalGroupedMean n q (f t)-
      4*(n*q : ℝ)*empiricalError t-c) μ :=
    ((hf.const_mul _).sub (hE.const_mul _)).sub (integrable_const c)
  have hh := integral_mono hleft hg (fun t => by
    have ht := grouped_credit_mean_finite n q hn hq ζ hζ hζ1 t (Z t)
      (fun τ => (hZ τ).comp (measurable_const.prodMk measurable_id))
    dsimp [c,f,g]
    convert ht using 1 <;> ring)
  rw [integral_sub (f := fun t => 12*(n*q : ℝ)*conditionalGroupedMean n q (f t)-4*(n*q : ℝ)*empiricalError t)
      (g := fun _ => c) ((hf.const_mul _).sub (hE.const_mul _)) (integrable_const c),
    integral_sub (f := fun t => 12*(n*q : ℝ)*conditionalGroupedMean n q (f t))
      (g := fun t => 4*(n*q : ℝ)*empiricalError t) (hf.const_mul _) (hE.const_mul _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  change 12*(n*q : ℝ)*(∫ t, conditionalGroupedMean n q (f t) ∂μ)-
      4*(n*q : ℝ)*(∫ t, empiricalError t ∂μ)-22-
      208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))-48*(n*q : ℝ)*ζ ≤
    ∫ t, conditionalGroupedMean n q (g t) ∂μ
  dsimp [c] at hh
  linarith

lemma grouped_credit_error_uniform {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    22/(n*q : ℝ)+208*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q)) ≤
      22/(q : ℝ)+208*Real.sqrt ((Real.log 2+Real.log (1/ζ))/q) := by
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
  have hd : 22/(n*q : ℝ) ≤ 22/(q : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hqr (by nlinarith)
  have hs := Real.sqrt_le_sqrt hlog
  linarith

/-- Expected asymptotic `bu3:credit`, uniform in all owner-time laws and
measurable rejection rules with sufficiently small expected empirical error. -/
theorem grouped_credit_expected : GroupedCreditExpected := by
  intro ε hε
  let ζ := min (1/2 : ℝ) (ε/48)
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ ≤ ε/48 := min_le_right _ _
  have hlim : Filter.Tendsto
      (fun q : ℕ => 22/(q : ℝ)+208*Real.sqrt ((Real.log 2+Real.log (1/ζ))/q))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (22 : ℝ)).add
      (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2+Real.log (1/ζ))).sqrt).const_mul 208)
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using h
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨ε,hε,max 1 Q,le_max_left _ _,?_⟩
  intro n q hn hq μ hμ hE hsmall Z hZ
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  have htail := (grouped_credit_error_uniform hn hq1 hζ hζ1).trans
    (hQ q ((le_max_right _ _).trans hq)).le
  have hf := grouped_credit_expected_finite n q hn hq1 μ hμ hE ζ hζ hζ1 Z hZ
  apply le_trans _ hf
  have hM : (0 : ℝ) < n*q := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hs (A : ℝ) : Real.sqrt ((n*q : ℝ)*A) = (n*q : ℝ)*Real.sqrt (A/(n*q)) := by
    calc
      _ = Real.sqrt ((n*q : ℝ)^2*(A/(n*q))) := by congr 1; field_simp
      _ = Real.sqrt ((n*q : ℝ)^2)*Real.sqrt (A/(n*q)) := Real.sqrt_mul (sq_nonneg _) _
      _ = _ := by rw [Real.sqrt_sq hM.le]
  rw [hs]
  have hc : (n*q : ℝ)*(22/(n*q)) = 22 := mul_div_cancel₀ _ hM.ne'
  have ht := mul_le_mul_of_nonneg_left htail hM.le
  have he := mul_le_mul_of_nonneg_left hsmall hM.le
  have hz := mul_le_mul_of_nonneg_left hζε hM.le
  nlinarith

/-- `bu3:credit` with the generic transfer empirical-arrival dependency
named explicitly, using no unproved fan-specific assumption. -/
theorem grouped_credit_of_empirical : GroupedCreditOfEmpirical := by
  intro μ hμ ε hε
  obtain ⟨δ,hδ,Q,hQ,hmain⟩ := grouped_credit_expected ε hε
  obtain ⟨N,hN,hsmall⟩ := hμ.2.2 δ hδ
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q hn hq Z hZ
  exact hmain n q (hN.trans hn) hq (μ n) (hμ.1 n) (hμ.2.1 n (hN.trans hn))
    (hsmall n hn) Z hZ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficitEnvelope -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Integrate a bounded, jointly measurable clock statistic over an arbitrary
owner-time law, preserving its explicit empirical-discrepancy charge. -/
theorem conditional_grouped_clock_envelope_integral {n q : ℕ}
    (μ : Measure (Fin n → FanTime)) [IsProbabilityMeasure μ]
    (E : (Fin n → FanTime) → ℝ) (hE : Integrable E μ)
    (hdom : ∀ t, empiricalError t ≤ E t)
    (f : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 τ v.2))
    (C : ℝ) (hb : ∀ t τ z, f t τ z ∈ Set.Icc (0 : ℝ) C) (a b : ℝ) (ha : 0 ≤ a)
    (hp : ∀ t, conditionalGroupedMean n q (f t) ≤ a*empiricalError t+b) :
    sharedOwnerMean q μ f ≤ a*(∫ t, E t ∂μ)+b := by
  have hfi (t τ) : Integrable (f t τ) (uniformClocks (12*(n*q))) :=
    Integrable.of_mem_Icc 0 C ((hm τ).comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Filter.Eventually.of_forall (hb t τ))
  have hi : Integrable (fun t => conditionalGroupedMean n q (f t)) μ :=
    Integrable.of_mem_Icc 0 C (conditional_grouped_mean_measurable f hm).aemeasurable
      (Filter.Eventually.of_forall (fun t => conditional_grouped_mean_bounds (f t) (hfi t) (hb t)))
  have hh := integral_mono hi ((hE.const_mul a).add (integrable_const b)) (fun t => (hp t).trans (add_le_add (mul_le_mul_of_nonneg_left (hdom t) ha) (le_refl b)))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hE.const_mul a) (integrable_const b),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  exact hh

/-- Fully integrated finite `bu3:shared` deficit, with no policy or
rejected-set measurability premise. -/
theorem grouped_shared_deficit_envelope_finite (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (μ : Measure (Fin n → FanTime)) [IsProbabilityMeasure μ]
    (E : (Fin n → FanTime) → ℝ) (hE : Integrable E μ)
    (hdom : ∀ t, empiricalError t ≤ E t) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    sharedOwnerMean q μ (fun t τ z => groupedSharedDeficit τ t z) ≤
      (n*q : ℝ)*(2*(∫ t, E t ∂μ)+3/(n*q)+
        8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))+ζ) := by
  have hh := conditional_grouped_clock_envelope_integral μ E hE hdom
    (fun t τ z => groupedSharedDeficit τ t z) groupedSharedDeficit_joint_measurable
    (n*q : ℝ) (fun t τ z => groupedSharedDeficit_bounds hn τ t z) (2*(n*q : ℝ))
    ((n*q : ℝ)*(3/(n*q)+8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))+ζ))
    (by positivity)
    (fun t => by have h := grouped_shared_deficit_mean n q hn hq ζ hζ hζ1 t; nlinarith)
  nlinarith

/-- Fully integrated finite `bu3:credit` deficit, with no policy or
rejected-set measurability premise. -/
theorem grouped_credit_deficit_envelope_finite (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (μ : Measure (Fin n → FanTime)) [IsProbabilityMeasure μ]
    (E : (Fin n → FanTime) → ℝ) (hE : Integrable E μ)
    (hdom : ∀ t, empiricalError t ≤ E t) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    sharedOwnerMean q μ (fun t τ z => groupedCreditDeficit τ t z) ≤
      4*(n*q : ℝ)*(∫ t, E t ∂μ)+22+
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ := by
  have hh := conditional_grouped_clock_envelope_integral μ E hE hdom
    (fun t τ z => groupedCreditDeficit τ t z) groupedCreditDeficit_joint_measurable
    (48*(n*q : ℝ)) (fun t τ z => groupedCreditDeficit_bounds hn τ t z) (4*(n*q : ℝ))
    (22+208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ)
    (by positivity)
    (fun t => by have h := grouped_credit_deficit_mean n q hn hq ζ hζ hζ1 t; linarith)
  linarith

/-- Explicit finite shared-deficit expectation for genuine independent
uniform owner clocks, with all empirical-clock assumptions discharged. -/
theorem grouped_shared_deficit_uniform_finite (n q L : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    sharedOwnerMean q (fanOwnerClockLaw n) (fun t τ z => groupedSharedDeficit τ t z) ≤
      (n*q : ℝ)*(2*((L+1 : ℝ)/Real.sqrt n+1/(L : ℝ))+3/(n*q)+
        8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))+ζ) := by
  have hn0 : 0 < n := by omega
  apply (grouped_shared_deficit_envelope_finite n q hn hq (fanOwnerClockLaw n)
    (ownerGridError L) (ownerGridError_integrable hn0 L)
    (empiricalError_le_ownerGridError hL) ζ hζ hζ1).trans
  have he := ownerGridError_expected hn0 hL
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- Explicit finite rank-credit deficit for genuine uniform owner clocks. -/
theorem grouped_credit_deficit_uniform_finite (n q L : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    sharedOwnerMean q (fanOwnerClockLaw n) (fun t τ z => groupedCreditDeficit τ t z) ≤
      4*(n*q : ℝ)*((L+1 : ℝ)/Real.sqrt n+1/(L : ℝ))+22+
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ := by
  have hn0 : 0 < n := by omega
  apply (grouped_credit_deficit_envelope_finite n q hn hq (fanOwnerClockLaw n)
    (ownerGridError L) (ownerGridError_integrable hn0 L)
    (empiricalError_le_ownerGridError hL) ζ hζ hζ1).trans
  have he := mul_le_mul_of_nonneg_left (ownerGridError_expected hn0 hL)
    (show 0 ≤ 4*(n*q : ℝ) by positivity)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerEmpiricalAsymptotic -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- The explicit grid envelope has arbitrarily small mean for all
sufficiently many independent uniform owners. Grid size is chosen first. -/
theorem owner_grid_error_small (ε : ℝ) (hε : 0 < ε) :
    ∃ L N : ℕ, 0 < L ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (∫ t, ownerGridError L t ∂fanOwnerClockLaw n) ≤ ε := by
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  obtain ⟨L0,hL0⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (show (0 : ℝ)<ε/2 by positivity))
  let L := max 1 L0
  have hL : 0 < L := by dsimp [L]; omega
  have hsmallL := hL0 L (le_max_right _ _)
  have hlimN : Filter.Tendsto (fun n : ℕ => (L+1 : ℝ)/Real.sqrt n)
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (hlim.sqrt).const_mul (L+1 : ℝ)
    have he (n : ℕ) : (L+1 : ℝ)*Real.sqrt (1/(n : ℝ)) = (L+1 : ℝ)/Real.sqrt n := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),Real.sqrt_one]
      ring
    simpa only [he,Real.sqrt_zero,mul_zero] using h
  obtain ⟨N0,hN0⟩ := Filter.eventually_atTop.mp
    (hlimN.eventually_lt_const (show (0 : ℝ)<ε/2 by positivity))
  refine ⟨L,max 1 N0,hL,le_max_left _ _,?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  apply (ownerGridError_expected hn0 hL).trans
  have hsmallN := hN0 n ((le_max_right _ _).trans hn)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficitUniform -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Uniform o(M) expected shared deficit, conditional only on a small
expected empirical error in the owner clocks. All selections of rejected
sets, measurable or otherwise, satisfy the same pointwise error bound. -/
theorem grouped_shared_deficit_envelope_small : ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
    ∀ E : (Fin n → FanTime) → ℝ, Integrable E μ →
    (∀ t, empiricalError t ≤ E t) → (∫ t, E t ∂μ) ≤ δ →
    sharedOwnerMean q μ (fun t τ z => groupedSharedDeficit τ t z) ≤ (n*q : ℝ)*ε := by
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
  intro n q hn hq μ hμ E hE hdom hsmall
  letI := hμ
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  have htail := (shared_error_uniform hn hq1 hζ hζ1).trans
    (hQ q ((le_max_right _ _).trans hq)).le
  apply (grouped_shared_deficit_envelope_finite n q hn hq1 μ E hE hdom ζ hζ hζ1).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-- Uniform o(R) expected rank-credit deficit for R=12M, with the same
small empirical-clock input as the paper's asymptotic credit estimate. -/
theorem grouped_credit_deficit_envelope_small : ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∃ Q : ℕ, 1 ≤ Q ∧ ∀ n q : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (μ : Measure (Fin n → FanTime)), IsProbabilityMeasure μ →
    ∀ E : (Fin n → FanTime) → ℝ, Integrable E μ →
    (∀ t, empiricalError t ≤ E t) → (∫ t, E t ∂μ) ≤ δ →
    sharedOwnerMean q μ (fun t τ z => groupedCreditDeficit τ t z) ≤ 12*(n*q : ℝ)*ε := by
  intro ε hε
  let ζ := min (1/2 : ℝ) (ε/48)
  have hζ : 0 < ζ := lt_min (by norm_num) (by positivity)
  have hζ1 : ζ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hζε : ζ ≤ ε/48 := min_le_right _ _
  have hlim : Filter.Tendsto
      (fun q : ℕ => 22/(q : ℝ)+208*Real.sqrt ((Real.log 2+Real.log (1/ζ))/q))
      Filter.atTop (nhds (0 : ℝ)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (22 : ℝ)).add
      (((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2+Real.log (1/ζ))).sqrt).const_mul 208)
    simpa only [Real.sqrt_zero,mul_zero,add_zero] using h
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨ε,hε,max 1 Q,le_max_left _ _,?_⟩
  intro n q hn hq μ hμ E hE hdom hsmall
  letI := hμ
  have hq1 : 1 ≤ q := (le_max_left _ _).trans hq
  have htail := (grouped_credit_error_uniform hn hq1 hζ hζ1).trans
    (hQ q ((le_max_right _ _).trans hq)).le
  apply (grouped_credit_deficit_envelope_finite n q hn hq1 μ E hE hdom ζ hζ hζ1).trans
  have hM : (0 : ℝ) < n*q := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hs (A : ℝ) : Real.sqrt ((n*q : ℝ)*A) = (n*q : ℝ)*Real.sqrt (A/(n*q)) := by
    calc
      _ = Real.sqrt ((n*q : ℝ)^2*(A/(n*q))) := by congr 1; field_simp
      _ = Real.sqrt ((n*q : ℝ)^2)*Real.sqrt (A/(n*q)) := Real.sqrt_mul (sq_nonneg _) _
      _ = _ := by rw [Real.sqrt_sq hM.le]
  rw [hs]
  have hc : (n*q : ℝ)*(22/(n*q)) = 22 := mul_div_cancel₀ _ hM.ne'
  have ht := mul_le_mul_of_nonneg_left htail hM.le
  have he := mul_le_mul_of_nonneg_left hsmall hM.le
  have hz := mul_le_mul_of_nonneg_left hζε hM.le
  nlinarith

/-- Genuine uniform-clock `bu3:shared` deficit, uniform over all n ≥ N and
q ≥ Q. No empirical-discrepancy or decision-measurability hypothesis remains. -/
theorem grouped_shared_deficit_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧ ∀ n q : ℕ, N ≤ n → Q ≤ q →
      sharedOwnerMean q (fanOwnerClockLaw n) (fun t τ z => groupedSharedDeficit τ t z) ≤
        (n*q : ℝ)*ε := by
  obtain ⟨δ,hδ,Q,hQ,hbound⟩ := grouped_shared_deficit_envelope_small ε hε
  obtain ⟨L,N,hL,hN,hgrid⟩ := owner_grid_error_small δ hδ
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q hn hq
  have hn1 : 1 ≤ n := hN.trans hn
  exact hbound n q hn1 hq (fanOwnerClockLaw n) inferInstance (ownerGridError L)
    (ownerGridError_integrable (by omega) L) (empiricalError_le_ownerGridError hL) (hgrid n hn)

/-- Genuine uniform-clock `bu3:credit` deficit, uniform over all n ≥ N and
q ≥ Q. No empirical-discrepancy or decision-measurability hypothesis remains. -/
theorem grouped_credit_deficit_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧ ∀ n q : ℕ, N ≤ n → Q ≤ q →
      sharedOwnerMean q (fanOwnerClockLaw n) (fun t τ z => groupedCreditDeficit τ t z) ≤
        12*(n*q : ℝ)*ε := by
  obtain ⟨δ,hδ,Q,hQ,hbound⟩ := grouped_credit_deficit_envelope_small ε hε
  obtain ⟨L,N,hL,hN,hgrid⟩ := owner_grid_error_small δ hδ
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q hn hq
  have hn1 : 1 ≤ n := hN.trans hn
  exact hbound n q hn1 hq (fanOwnerClockLaw n) inferInstance (ownerGridError L)
    (ownerGridError_integrable (by omega) L) (empiricalError_le_ownerGridError hL) (hgrid n hn)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FinitePrior -/
section
/-! Generic finite-prior lemmas reproduced from W2 / Transfer/FinitePrior.lean
(read-only sibling workstream), with namespace and imports adapted.

 Finite product priors and permutation symmetrization. These identities
permit sampling arguments to condition on all other finite coordinates without
introducing a regular conditional probability construction. -/
namespace SubmodularSecretary.FanBound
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

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PriorResampling -/
section
/-! Generic finite-prior lemmas reproduced from W2 / Transfer/PriorResampling.lean
(read-only sibling workstream), with namespace and imports adapted.

 Lift bounds conditional on one finite coordinate to the full product
prior. This averaging is purely finite and applies pointwise in the clocks. -/
namespace SubmodularSecretary.FanBound
open Finset

 theorem piSplitAt_update {ι : Type*} [DecidableEq ι] (β : ι → Type*) (i : ι)
    (x y : β i) (rest : ∀ j : {j // j ≠ i}, β j) :
    Function.update ((Equiv.piSplitAt i β).symm (x,rest)) i y =
      (Equiv.piSplitAt i β).symm (y,rest) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Equiv.piSplitAt]
  · simp [Function.update_of_ne h, Equiv.piSplitAt, h]

 theorem uniformAverage_resample {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (i : ι) (f : (∀ j, β j) → ℝ) :
    uniformAverage (fun ρ => uniformAverage (fun x : β i => f (Function.update ρ i x))) =
      uniformAverage f := by
  rw [uniformAverage_pi_split β i]
  simp only [piSplitAt_update, uniformAverage_const]
  exact (uniformAverage_pi_split β i f).symm

 theorem uniformAverage_affine {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (q e : ℝ) :
    uniformAverage (fun x => q*f x+e) = q*uniformAverage f+e := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniformAverage, sum_add_distrib, mul_sum, hc, mul_add]
  ring

 theorem uniformAverage_div {α : Type*} [Fintype α] (f : α → ℝ) (a : ℝ) :
    uniformAverage (fun x => f x/a) = uniformAverage f/a := by
  unfold uniformAverage
  rw [← sum_div]
  ring

/-- Conditional bounds for every setting of the other coordinates imply the
same affine bound under the original full product prior. -/
theorem uniformAverage_conditional_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (i : ι) (f g : (∀ j, β j) → ℝ) (q e : ℝ)
    (h : ∀ ρ, uniformAverage (fun x : β i => f (Function.update ρ i x)) ≤
      q*uniformAverage (fun x : β i => g (Function.update ρ i x))+e) :
    uniformAverage f ≤ q*uniformAverage g+e := by
  have hh := uniformAverage_mono h
  rw [uniformAverage_resample, uniformAverage_affine, uniformAverage_resample] at hh
  exact hh

/-- Clock-order reindexing of a level permutation preserves its conditional
law, so a reindexed conditional bound also lifts to the full prior. -/
theorem uniformAverage_permutation_coordinate_bound {m : ℕ} (ν : Fin m → ℕ)
    (ℓ : Fin m) (κ : Equiv.Perm (Fin (ν ℓ)))
    (f g : (∀ j, Equiv.Perm (Fin (ν j))) → ℝ) (q e : ℝ)
    (h : ∀ ρ, permutationAverage (fun τ => f (Function.update ρ ℓ (τ*κ.symm))) ≤
      q*permutationAverage (fun τ => g (Function.update ρ ℓ (τ*κ.symm)))+e) :
    uniformAverage f ≤ q*uniformAverage g+e := by
  apply uniformAverage_conditional_bound (fun j => Equiv.Perm (Fin (ν j))) ℓ f g q e
  intro ρ
  have hh := h ρ
  change uniformAverage (fun τ => f (Function.update ρ ℓ (τ*κ.symm))) ≤
    q*uniformAverage (fun τ => g (Function.update ρ ℓ (τ*κ.symm)))+e at hh
  rw [uniformAverage_perm_right κ.symm (fun τ => f (Function.update ρ ℓ τ)),
    uniformAverage_perm_right κ.symm (fun τ => g (Function.update ρ ℓ τ))] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductPriorBound -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Generic algebra reproduced from W2's PriorAlgebra.lean. -/
lemma uniformAverage_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAverage (fun x => f x+g x) = uniformAverage f+uniformAverage g := by
  simp [uniformAverage,sum_add_distrib,mul_add]

lemma uniformAverage_mul {α : Type*} [Fintype α] (q : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => q*f x) = q*uniformAverage f := by
  simp only [uniformAverage,mul_sum]
  ring

lemma uniformAverage_sum {α ι : Type*} [Fintype α] (I : Finset ι) (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, uniformAverage (f i) := by
  unfold uniformAverage
  rw [sum_comm,mul_sum]

/-- A local role-prior bound with a clock-only error depending on the
whole prior lifts to the original product prior. The error is averaged
under exactly the same prior as the actual objective and score. -/
theorem product_prior_coordinate_bound {m : ℕ} (ν : Fin m → ℕ) (ℓ : Fin m)
    (f g err : (∀ j, Equiv.Perm (Fin (ν j))) → ℝ) (w : ℝ)
    (h : ∀ π, permutationAverage (fun ρ => f (Function.update π ℓ ρ)) ≤
      w*permutationAverage (fun ρ => g (Function.update π ℓ ρ))+
        permutationAverage (fun ρ => err (Function.update π ℓ ρ))) :
    uniformAverage f ≤ w*uniformAverage g+uniformAverage err := by
  have hh := uniformAverage_mono h
  change uniformAverage (fun π => uniformAverage (fun ρ => f (Function.update π ℓ ρ))) ≤
    uniformAverage (fun π => w*uniformAverage (fun ρ => g (Function.update π ℓ ρ))+
      uniformAverage (fun ρ => err (Function.update π ℓ ρ))) at hh
  rw [uniformAverage_add,uniformAverage_mul,uniformAverage_resample,
    uniformAverage_resample,uniformAverage_resample] at hh
  exact hh

/-- The same product-prior lifting after a fixed carrier-clock ordering. -/
theorem product_prior_ordered_coordinate_bound {m : ℕ} (ν : Fin m → ℕ) (ℓ : Fin m)
    (κ : Equiv.Perm (Fin (ν ℓ)))
    (f g err : (∀ j, Equiv.Perm (Fin (ν j))) → ℝ) (w : ℝ)
    (h : ∀ π, permutationAverage (fun ρ => f (Function.update π ℓ (ρ*κ.symm))) ≤
      w*permutationAverage (fun ρ => g (Function.update π ℓ (ρ*κ.symm)))+
        permutationAverage (fun ρ => err (Function.update π ℓ (ρ*κ.symm)))) :
    uniformAverage f ≤ w*uniformAverage g+uniformAverage err := by
  apply product_prior_coordinate_bound ν ℓ f g err w
  intro π
  have hh := h π
  change uniformAverage (fun ρ => f (Function.update π ℓ (ρ*κ.symm))) ≤
    w*uniformAverage (fun ρ => g (Function.update π ℓ (ρ*κ.symm)))+
      uniformAverage (fun ρ => err (Function.update π ℓ (ρ*κ.symm))) at hh
  rw [uniformAverage_perm_right κ.symm (fun ρ => f (Function.update π ℓ ρ)),
    uniformAverage_perm_right κ.symm (fun ρ => g (Function.update π ℓ ρ)),
    uniformAverage_perm_right κ.symm (fun ρ => err (Function.update π ℓ ρ))] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FinitePriorIntegral -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma integrable_uniformAverage {α X : Type*} [Fintype α] [MeasurableSpace X]
    (μ : Measure X) (f : α → X → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    Integrable (fun x => uniformAverage (fun a => f a x)) μ :=
  (integrable_finsetSum _ (fun a _ => hf a)).const_mul _

lemma integral_uniformAverage {α X : Type*} [Fintype α] [MeasurableSpace X]
    (μ : Measure X) (f : α → X → ℝ) (hf : ∀ a, Integrable (f a) μ) :
    (∫ x, uniformAverage (fun a => f a x) ∂μ) =
      uniformAverage (fun a => ∫ x, f a x ∂μ) := by
  unfold uniformAverage
  rw [integral_const_mul,integral_finsetSum _ (fun a _ => hf a)]

/-- A clock-error estimate uniform in additional finite construction
parameters remains valid when those parameters are also randomized. -/
theorem uniformAverage_clock_error_bound {α X : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace X] (μ : Measure X) (f : α → X → ℝ)
    (hf : ∀ a, Integrable (f a) μ) (C : ℝ) (hC : ∀ a, (∫ x, f a x ∂μ) ≤ C) :
    (∫ x, uniformAverage (fun a => f a x) ∂μ) ≤ C := by
  rw [integral_uniformAverage μ f hf]
  have hh := uniformAverage_mono hC
  rwa [uniformAverage_const] at hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GlobalGroupedDeficit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- The bounded-statistic clock identity also holds under any additional
finite construction prior. Injections can depend on both finite priors. -/
theorem global_grouped_clock_statistic_prior {n q g : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ a τ, Function.Injective (ownerItem a τ))
    (hb : ∀ a τ, Function.Injective (badItem a τ))
    (hd : ∀ a τ b i, ownerItem a τ b ≠ badItem a τ i)
    (f : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ τ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 τ v.2))
    (C : ℝ) (hbound : ∀ t τ z, f t τ z ∈ Set.Icc (0 : ℝ) C) :
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      f (fun b => fanClock (times (ownerItem a τ b))) τ (fun i => times (badItem a τ i))))
      ∂uniformClocks g) = sharedOwnerMean q (fanOwnerClockLaw n) f := by
  have hi a τ : Integrable (fun times : Fin g → ℝ =>
      f (fun b => fanClock (times (ownerItem a τ b))) τ (fun i => times (badItem a τ i)))
      (uniformClocks g) := by
    apply Integrable.of_mem_Icc 0 C
    · exact ((hm τ).comp (fan_owner_bad_clock_law (ownerItem a τ) (badItem a τ)
        (ho a τ) (hb a τ) (hd a τ)).measurable).aemeasurable
    · exact Filter.Eventually.of_forall (fun times => hbound _ τ _)
  rw [integral_uniformAverage _ _ (fun a => integrable_permutationAverage _ _ (hi a))]
  simp_rw [global_grouped_clock_statistic _ _ (ho _) (hb _) (hd _) f hm C hbound]
  exact uniformAverage_const _

/-- `bu3:shared` with an explicit finite error on the actual global clock
sample, uniformly over additional finite construction choices. -/
theorem grouped_global_shared_deficit_finite (n q g L : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ a τ, Function.Injective (ownerItem a τ))
    (hb : ∀ a τ, Function.Injective (badItem a τ))
    (hd : ∀ a τ b i, ownerItem a τ b ≠ badItem a τ i) :
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      groupedSharedDeficit τ (fun b => fanClock (times (ownerItem a τ b)))
        (fun i => times (badItem a τ i)))) ∂uniformClocks g) ≤
      (n*q : ℝ)*(2*((L+1 : ℝ)/Real.sqrt n+1/(L : ℝ))+3/(n*q)+
        8*Real.sqrt ((n*Real.log 2+Real.log (1/ζ))/(n*q))+ζ) := by
  rw [global_grouped_clock_statistic_prior ownerItem badItem ho hb hd
    (fun t τ z => groupedSharedDeficit τ t z) groupedSharedDeficit_joint_measurable
    (n*q : ℝ) (fun t τ z => groupedSharedDeficit_bounds hn τ t z)]
  exact grouped_shared_deficit_uniform_finite n q L hn hq hL ζ hζ hζ1

/-- `bu3:credit` with an explicit finite error on the same global sample.
The canonical maximum controls every rejected set, including choices for
which no separate decision-measurability premise is available. -/
theorem grouped_global_credit_deficit_finite (n q g L : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hL : 0 < L) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ a τ, Function.Injective (ownerItem a τ))
    (hb : ∀ a τ, Function.Injective (badItem a τ))
    (hd : ∀ a τ b i, ownerItem a τ b ≠ badItem a τ i) :
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      groupedCreditDeficit τ (fun b => fanClock (times (ownerItem a τ b)))
        (fun i => times (badItem a τ i)))) ∂uniformClocks g) ≤
      4*(n*q : ℝ)*((L+1 : ℝ)/Real.sqrt n+1/(L : ℝ))+22+
        208*Real.sqrt ((n*q : ℝ)*(n*Real.log 2+Real.log (1/ζ)))+48*(n*q : ℝ)*ζ := by
  rw [global_grouped_clock_statistic_prior ownerItem badItem ho hb hd
    (fun t τ z => groupedCreditDeficit τ t z) groupedCreditDeficit_joint_measurable
    (48*(n*q : ℝ)) (fun t τ z => groupedCreditDeficit_bounds hn τ t z)]
  exact grouped_credit_deficit_uniform_finite n q L hn hq hL ζ hζ hζ1

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GlobalGroupedDeficitUniform -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- `bu3:shared`: the canonical deficit is uniformly small under a single
actual global arrival sample and arbitrary finite construction priors.
All rejected sets obey its pointwise bound; no measurability of their
selection is assumed. -/
theorem grouped_global_shared_deficit_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧ ∀ n q g : ℕ, N ≤ n → Q ≤ q →
    ∀ (A : Type*) [Fintype A] [Nonempty A],
    ∀ (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
      (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g),
    (∀ a τ, Function.Injective (ownerItem a τ)) →
    (∀ a τ, Function.Injective (badItem a τ)) →
    (∀ a τ b i, ownerItem a τ b ≠ badItem a τ i) →
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      groupedSharedDeficit τ (fun b => fanClock (times (ownerItem a τ b)))
        (fun i => times (badItem a τ i)))) ∂uniformClocks g) ≤ (n*q : ℝ)*ε := by
  obtain ⟨N,Q,hN,hQ,hbound⟩ := grouped_shared_deficit_uniform_small ε hε
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q g hn hq A _ _ ownerItem badItem ho hb hd
  rw [global_grouped_clock_statistic_prior ownerItem badItem ho hb hd
    (fun t τ z => groupedSharedDeficit τ t z) groupedSharedDeficit_joint_measurable
    (n*q : ℝ) (fun t τ z => groupedSharedDeficit_bounds (hN.trans hn) τ t z)]
  exact hbound n q hn hq

/-- `bu3:credit`: the canonical deficit is uniformly small under a single
actual global arrival sample and arbitrary finite construction priors.
All rejected sets obey its pointwise bound; no measurability of their
selection is assumed. -/
theorem grouped_global_credit_deficit_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧ ∀ n q g : ℕ, N ≤ n → Q ≤ q →
    ∀ (A : Type*) [Fintype A] [Nonempty A],
    ∀ (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
      (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g),
    (∀ a τ, Function.Injective (ownerItem a τ)) →
    (∀ a τ, Function.Injective (badItem a τ)) →
    (∀ a τ b i, ownerItem a τ b ≠ badItem a τ i) →
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      groupedCreditDeficit τ (fun b => fanClock (times (ownerItem a τ b)))
        (fun i => times (badItem a τ i)))) ∂uniformClocks g) ≤ 12*(n*q : ℝ)*ε := by
  obtain ⟨N,Q,hN,hQ,hbound⟩ := grouped_credit_deficit_uniform_small ε hε
  refine ⟨N,Q,hN,hQ,?_⟩
  intro n q g hn hq A _ _ ownerItem badItem ho hb hd
  rw [global_grouped_clock_statistic_prior ownerItem badItem ho hb hd
    (fun t τ z => groupedCreditDeficit τ t z) groupedCreditDeficit_joint_measurable
    (48*(n*q : ℝ)) (fun t τ z => groupedCreditDeficit_bounds (hN.trans hn) τ t z)]
  exact hbound n q hn hq

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductTokenClockStatistic -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Re-sampling one token coordinate, then commuting the other finite
construction prior past it, preserves the full product prior exactly. -/
lemma uniformAverage_resample_with_prior {m : ℕ} (b : Fin m → ℕ) (j : Fin m)
    {A : Type*} [Fintype A]
    (f : (∀ k, Equiv.Perm (Fin (b k))) → A → ℝ) :
    uniformAverage (fun τ => uniformAverage (f τ)) =
      uniformAverage (fun z : (∀ k, Equiv.Perm (Fin (b k))) × A =>
        permutationAverage (fun σ => f (Function.update z.1 j σ) z.2)) := by
  rw [uniformAverage_prod]
  simp only [← uniformAverage_eq_permutationAverage]
  have he (τ : ∀ k, Equiv.Perm (Fin (b k))) := uniformAverage_comm
    (fun a σ => f (Function.update τ j σ) a)
  simp_rw [he]
  exact (uniformAverage_resample (fun k => Equiv.Perm (Fin (b k))) j
    (fun τ => uniformAverage (f τ))).symm

/-- Exact bounded-statistic expectation under the *whole* token product
prior and any finite carrier-role prior. The local statistic uses the
chosen fan's token coordinate; all coordinate embeddings can depend on the
entire construction. -/
theorem product_token_clock_statistic {m n q g : ℕ} (b : Fin m → ℕ)
    (target : Fin m) (hbtarget : b target=n*q)
    {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin n → Fin g)
    (badItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin (12*(n*q)) → Fin g)
    (ho : ∀ τ a, Function.Injective (ownerItem τ a))
    (hb : ∀ τ a, Function.Injective (badItem τ a))
    (hd : ∀ τ a j i, ownerItem τ a j ≠ badItem τ a i)
    (f : (Fin n → FanTime) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ σ, Measurable (fun v : (Fin n → FanTime) × (Fin (12*(n*q)) → ℝ) => f v.1 σ v.2))
    (C : ℝ) (hbound : ∀ t σ z, f t σ z ∈ Set.Icc (0 : ℝ) C) :
    (∫ times, uniformAverage (fun τ => uniformAverage (fun a =>
      f (fun j => fanClock (times (ownerItem τ a j)))
        ((finCongr hbtarget).symm.trans ((τ target).trans (finCongr hbtarget)))
        (fun i => times (badItem τ a i)))) ∂uniformClocks g) =
      sharedOwnerMean q (fanOwnerClockLaw n) f := by
  let castPerm : Equiv.Perm (Fin (b target)) ≃ Equiv.Perm (Fin (n*q)) :=
    Equiv.permCongr (finCongr hbtarget)
  have heval (σ : Equiv.Perm (Fin (b target))) : castPerm σ =
      (finCongr hbtarget).symm.trans (σ.trans (finCongr hbtarget)) := rfl
  let oi := fun (z : (∀ j, Equiv.Perm (Fin (b j))) × A) (σ : Equiv.Perm (Fin (n*q))) =>
    ownerItem (Function.update z.1 target (castPerm.symm σ)) z.2
  let bi := fun (z : (∀ j, Equiv.Perm (Fin (b j))) × A) (σ : Equiv.Perm (Fin (n*q))) =>
    badItem (Function.update z.1 target (castPerm.symm σ)) z.2
  have he (times : Fin g → ℝ) : uniformAverage (fun τ : ∀ j, Equiv.Perm (Fin (b j)) => uniformAverage (fun a =>
      f (fun j => fanClock (times (ownerItem τ a j))) (castPerm (τ target)) (fun i => times (badItem τ a i)))) =
      uniformAverage (fun z => permutationAverage (fun σ =>
        f (fun j => fanClock (times (oi z σ j))) σ (fun i => times (bi z σ i)))) := by
    rw [uniformAverage_resample_with_prior b target]
    apply congrArg uniformAverage
    funext z
    simp only [Function.update_self]
    change uniformAverage _ = uniformAverage _
    rw [← uniformAverage_equiv castPerm.symm]
    simp only [oi,bi,Equiv.apply_symm_apply]
  simp_rw [← heval]
  simp_rw [he]
  exact global_grouped_clock_statistic_prior oi bi
    (fun z σ => ho _ _) (fun z σ => hb _ _) (fun z σ => hd _ _) f hm C hbound

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductTokenDeficit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory
set_option maxHeartbeats 800000

/-- Uniformly small combined canonical deficit at the actual fan component
weight 1/(2R), under the entire product of token permutations and any finite
role prior. All embeddings can depend on both complete priors. -/
theorem product_token_deficits_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N Q : ℕ, 1 ≤ N ∧ 1 ≤ Q ∧ ∀ n q g m : ℕ, N ≤ n → Q ≤ q →
    ∀ (b : Fin m → ℕ) (target : Fin m) (hbtarget : b target=n*q),
    ∀ (A : Type*) [Fintype A] [Nonempty A],
    ∀ (ownerItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin n → Fin g)
      (badItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin (12*(n*q)) → Fin g),
    (∀ τ a, Function.Injective (ownerItem τ a)) →
    (∀ τ a, Function.Injective (badItem τ a)) →
    (∀ τ a j i, ownerItem τ a j ≠ badItem τ a i) →
    (∫ times : Fin g → ℝ, uniformAverage (fun τ : ∀ j, Equiv.Perm (Fin (b j)) => uniformAverage (fun a =>
      let σ := (finCongr hbtarget).symm.trans ((τ target).trans (finCongr hbtarget))
      let t := fun j => fanClock (times (ownerItem τ a j))
      let z := fun i => times (badItem τ a i)
      groupedCreditDeficit σ t z+groupedSharedDeficit σ t z))/(24*(n*q : ℝ))
      ∂uniformClocks g) ≤ ε := by
  obtain ⟨Ns,Qs,hNs,hQs,hs⟩ := grouped_shared_deficit_uniform_small ε hε
  obtain ⟨Nc,Qc,hNc,hQc,hc⟩ := grouped_credit_deficit_uniform_small ε hε
  refine ⟨max Ns Nc,max Qs Qc,hNs.trans (le_max_left _ _),hQs.trans (le_max_left _ _),?_⟩
  intro n q g m hn hq b target hbtarget A _ _ ownerItem badItem ho hb hd
  have hn1 : 1 ≤ n := hNs.trans ((le_max_left _ _).trans hn)
  have hq1 : 1 ≤ q := hQs.trans ((le_max_left _ _).trans hq)
  let σ := fun τ : ∀ j, Equiv.Perm (Fin (b j)) =>
    (finCongr hbtarget).symm.trans ((τ target).trans (finCongr hbtarget))
  let F := fun (isCredit : Bool) (times : Fin g → ℝ) => uniformAverage (fun τ => uniformAverage (fun a =>
    if isCredit then groupedCreditDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i))
    else groupedSharedDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i))))
  have hi (c : Bool) : Integrable (F c) (uniformClocks g) := by
    apply integrable_uniformAverage
    intro τ
    apply integrable_uniformAverage
    intro a
    have hp := fan_owner_bad_clock_law (ownerItem τ a) (badItem τ a) (ho τ a) (hb τ a) (hd τ a)
    cases c
    · exact Integrable.of_mem_Icc 0 (n*q : ℝ)
        ((groupedSharedDeficit_joint_measurable (σ τ)).comp hp.measurable).aemeasurable
        (Filter.Eventually.of_forall (fun times => groupedSharedDeficit_bounds hn1 (σ τ) _ _))
    · exact Integrable.of_mem_Icc 0 (48*(n*q : ℝ))
        ((groupedCreditDeficit_joint_measurable (σ τ)).comp hp.measurable).aemeasurable
        (Filter.Eventually.of_forall (fun times => groupedCreditDeficit_bounds hn1 (σ τ) _ _))
  have hshared : (∫ times, F false times ∂uniformClocks g) ≤ (n*q : ℝ)*ε := by
    rw [show (∫ times, F false times ∂uniformClocks g)=sharedOwnerMean q (fanOwnerClockLaw n)
      (fun t σ z => groupedSharedDeficit σ t z) from
        product_token_clock_statistic b target hbtarget ownerItem badItem ho hb hd
          (fun t σ z => groupedSharedDeficit σ t z) groupedSharedDeficit_joint_measurable (n*q : ℝ) (fun t σ z => groupedSharedDeficit_bounds hn1 σ t z)]
    exact hs n q ((le_max_left _ _).trans hn) ((le_max_left _ _).trans hq)
  have hcredit : (∫ times, F true times ∂uniformClocks g) ≤ 12*(n*q : ℝ)*ε := by
    rw [show (∫ times, F true times ∂uniformClocks g)=sharedOwnerMean q (fanOwnerClockLaw n)
      (fun t σ z => groupedCreditDeficit σ t z) from
        product_token_clock_statistic b target hbtarget ownerItem badItem ho hb hd
          (fun t σ z => groupedCreditDeficit σ t z) groupedCreditDeficit_joint_measurable (48*(n*q : ℝ)) (fun t σ z => groupedCreditDeficit_bounds hn1 σ t z)]
    exact hc n q ((le_max_right _ _).trans hn) ((le_max_right _ _).trans hq)
  have he (times : Fin g → ℝ) : uniformAverage (fun τ => uniformAverage (fun a =>
      groupedCreditDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i))+
      groupedSharedDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i)))) =
      F true times+F false times := by
    simp [uniformAverage_add,F]
  dsimp only
  change (∫ times : Fin g → ℝ, uniformAverage (fun τ : ∀ j, Equiv.Perm (Fin (b j)) => uniformAverage (fun a =>
      groupedCreditDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i))+
      groupedSharedDeficit (σ τ) (fun j => fanClock (times (ownerItem τ a j))) (fun i => times (badItem τ a i))))/(24*(n*q : ℝ))
      ∂uniformClocks g) ≤ ε
  simp_rw [he]
  rw [integral_div,integral_add (hi true) (hi false)]
  have hM : (0 : ℝ) < n*q := by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 24*(n*q))).mpr
  nlinarith

end SubmodularSecretary.FanBound
end


/-! ## FanBound.GroupedFamilyDeficit -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

noncomputable def canonicalBadCarrier {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) (hj : N ≤ j.val) : Fin (12*(D.size j*q)) → Fin g :=
  fun i => D.carrier τ π j (.inr (Fin.cast (congrArg (fun k => 12*k) (D.fan_blocks j hj).symm) i))

lemma canonical_bad_injective {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) (hj : N ≤ j.val) :
    Function.Injective (D.canonicalBadCarrier τ π j hj) :=
  (D.bad_carrier_injective τ π j).comp
    (finCongr (congrArg (fun k => 12*k) (D.fan_blocks j hj).symm)).injective

lemma canonical_deficit_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val) :
    Integrable (fun times : Fin g → ℝ => uniformAverage (fun τ => uniformAverage (fun π =>
      D.canonicalDeficit τ π times j hj))) (uniformClocks g) := by
  apply integrable_uniformAverage
  intro τ
  apply integrable_uniformAverage
  intro π
  have hp := fan_owner_bad_clock_law (D.owner j) (D.canonicalBadCarrier τ π j hj)
    (D.owner_injective j) (D.canonical_bad_injective τ π j hj)
    (fun a i => D.owner_bad_disjoint hm τ π j hj a _)
  have hn : 1 ≤ D.size j := by have := D.size_pos j; omega
  have hc : Integrable (fun times : Fin g → ℝ => groupedCreditDeficit (τ j)
      (D.ownerTimes times j) (fun i => times (D.canonicalBadCarrier τ π j hj i))) (uniformClocks g) :=
    Integrable.of_mem_Icc 0 (48*(D.size j*q : ℝ))
      ((groupedCreditDeficit_joint_measurable (τ j)).comp hp.measurable).aemeasurable
      (Filter.Eventually.of_forall (fun times => groupedCreditDeficit_bounds hn (τ j) _ _))
  have hs : Integrable (fun times : Fin g → ℝ => groupedSharedDeficit (τ j)
      (D.ownerTimes times j) (fun i => times (D.canonicalBadCarrier τ π j hj i))) (uniformClocks g) :=
    Integrable.of_mem_Icc 0 (D.size j*q : ℝ)
      ((groupedSharedDeficit_joint_measurable (τ j)).comp hp.measurable).aemeasurable
      (Filter.Eventually.of_forall (fun times => groupedSharedDeficit_bounds hn (τ j) _ _))
  exact (hc.add hs).div_const _

/-- The actual static family's normalized canonical error is uniformly
small. All token and role coordinates are averaged, with the physical
12(M+1) edge indices transported to the canonical 12nq indices exactly. -/
theorem canonical_deficit_small (ε : ℝ) (hε : 0 < ε) :
    ∃ K Q : ℕ, 1 ≤ K ∧ 1 ≤ Q ∧ ∀ m N q r g : ℕ, Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val, K ≤ D.size j →
    (∫ times : Fin g → ℝ, uniformAverage (fun τ => uniformAverage (fun π =>
      D.canonicalDeficit τ π times j hj)) ∂uniformClocks g) ≤ ε := by
  obtain ⟨K,Q,hK,hQ,hbound⟩ := product_token_deficits_small ε hε
  refine ⟨K,Q,hK,hQ,?_⟩
  intro m N q r g hq hm D j hj hn
  have hh := hbound (D.size j) q g m hn hq (fun k => D.size k*q) j rfl D.RolePrior
    (fun _τ _π => D.owner j) (fun τ π => D.canonicalBadCarrier τ π j hj)
    (fun _τ _π => D.owner_injective j) (fun τ π => D.canonical_bad_injective τ π j hj)
    (fun τ π a i => D.owner_bad_disjoint hm τ π j hj a _)
  unfold canonicalDeficit
  simp_rw [uniformAverage_div]
  exact hh

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanObjectiveRestriction -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Adding a bad edge cannot increase the fan component value. -/
theorem fanValue_insert_bad_le {R : ℕ} (S : Finset (FanEdge R)) (i : Fin R) :
    fanValue (insert (.inr i) S) ≤ fanValue S := by
  classical
  by_cases hi : Sum.inr i ∈ S
  · rw [insert_eq_of_mem hi]
  have hb : Sum.inr i ∈ allBad R := by simp [allBad]
  have hc : ((insert (Sum.inr i) S) ∩ allBad R).card = (S ∩ allBad R).card+1 := by
    rw [insert_inter_of_mem hb,card_insert_of_notMem]
    exact fun h => hi (mem_inter.mp h).1
  have hr : (fanRank (insert (.inr i) S) : ℝ) ≤ fanRank S+1 := by
    exact_mod_cast fanRank_insert_le S (.inr i)
  simp only [fanValue,hc,Nat.cast_add,Nat.cast_one]
  linarith

/-- Removing any collection of bad edges can only increase the fan value.
This deterministic inequality justifies discarding all nonretained bad
edges when bounding the value of a final accepted set. -/
theorem fanValue_bad_deletion_le {R : ℕ} (S : Finset (FanEdge R)) (D : Finset (Fin R)) :
    fanValue S ≤ fanValue (S\D.image Sum.inr) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    let T := S\D.image Sum.inr
    have he : S\(insert i D).image Sum.inr=T.erase (.inr i) := by
      ext x
      simp only [image_insert,mem_sdiff,mem_insert,mem_erase,T]
      tauto
    rw [he]
    apply ih.trans
    by_cases hiT : Sum.inr i ∈ T
    · have hh := fanValue_insert_bad_le (T.erase (.inr i)) i
      rwa [insert_erase hiT] at hh
    · rw [erase_eq_of_notMem hiT]

/-- For an arbitrary carrier map and selected item set, keep all selected
good edges and only the selected bad edges in T. There is no injectivity,
chronological, or policy-measurability premise. -/
theorem fan_carried_value_restriction {R n : ℕ} (carrier : FanEdge R → Fin n)
    (out : Finset (Fin n)) (T : Finset (Fin R)) :
    let G : Finset (FanEdge R) := (univ.filter (fun i => carrier (.inl i) ∈ out)).image Sum.inl
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    fanValue (fanCarriedAtoms carrier out) ≤ (fanRank (G ∪ A.image Sum.inr) : ℝ)-A.card := by
  classical
  dsimp only
  let G : Finset (FanEdge R) := (univ.filter (fun i => carrier (.inl i) ∈ out)).image Sum.inl
  let A := T.filter (fun i => carrier (.inr i) ∈ out)
  have he : fanCarriedAtoms carrier out\(univ\T).image Sum.inr = G ∪ A.image Sum.inr := by
    ext x
    cases x <;> simp [G,A,fanCarriedAtoms,and_comm]
  have hb : (G ∪ A.image Sum.inr) ∩ allBad R=A.image Sum.inr := by
    ext x
    cases x <;> simp [G,A,allBad]
  have hh := fanValue_bad_deletion_le (fanCarriedAtoms carrier out) (univ\T)
  rw [he] at hh
  simp only [fanValue,hb,card_image_of_injective _ Sum.inr_injective] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarriedValue -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The grouped forest estimate bounds the actual carried fan objective.
All selected good edges are exactly the spokes of accepted owners. Bad
edges outside an arbitrary retained set T may be dropped by the proved
value inequality. This is pointwise in the complete execution and requires
no measurability of the selected set. -/
theorem grouped_carried_value_bound {M n g : ℕ}
    (carrier : FanEdge (12*M) → Fin g) (ownerItem : Fin n → Fin g)
    (owner : Fin M → Fin n) (hgood : ∀ i, carrier (.inl i)=ownerItem (owner (groupOf i)))
    (out : Finset (Fin g)) (T : Finset (Fin (12*M))) :
    let Z := univ.filter (fun p => ownerItem (owner p) ∉ out)
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    fanValue (fanCarriedAtoms carrier out) ≤
      (12*M : ℝ)-T.card+(T\A).card-
      ((groupVertices Z).card-(internalSelected T Z).card-
        ((rightBoundary T Z).card+(leftBoundary T Z).card))-
      (rightBoundary T Z ∩ leftBoundary T Z).card-(internalSelected (T\A) Z).card := by
  classical
  dsimp only
  let Z := univ.filter (fun p => ownerItem (owner p) ∉ out)
  let A := T.filter (fun i => carrier (.inr i) ∈ out)
  have hG : (univ.filter (fun i => carrier (.inl i) ∈ out)).image Sum.inl =
      outsideVertexSpokes (groupVertices Z) := by
    unfold outsideVertexSpokes
    congr 1
    ext i
    simp [outsideVertexSpokes,groupVertices,Z,hgood]
  have hh := fan_carried_value_restriction carrier out T
  dsimp only at hh
  rw [hG] at hh
  exact hh.trans (grouped_forest M Z T A (filter_subset _ T))

/-- The actual retained-edge bound with a concrete, already checked credit
count. The count can be the sum of owner/class credits furnished by
`actual_joint_credit_count`; its subtraction is justified here directly
for the carried objective. -/
theorem grouped_carried_value_with_credit {M n g : ℕ}
    (carrier : FanEdge (12*M) → Fin g) (ownerItem : Fin n → Fin g)
    (owner : Fin M → Fin n) (hgood : ∀ i, carrier (.inl i)=ownerItem (owner (groupOf i)))
    (out : Finset (Fin g)) (T : Finset (Fin (12*M))) (credit : ℕ)
    (hc : credit ≤ (internalSelected (T\(T.filter (fun i => carrier (.inr i) ∈ out)))
      (univ.filter (fun p => ownerItem (owner p) ∉ out))).card) :
    let Z := univ.filter (fun p => ownerItem (owner p) ∉ out)
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    fanValue (fanCarriedAtoms carrier out) ≤
      (12*M : ℝ)-T.card+(T\A).card-
      ((groupVertices Z).card-(internalSelected T Z).card-
        ((rightBoundary T Z).card+(leftBoundary T Z).card))-
      (rightBoundary T Z ∩ leftBoundary T Z).card-credit := by
  have hh := grouped_carried_value_bound carrier ownerItem owner hgood out T
  dsimp only at hh ⊢
  have hcR : (credit : ℝ) ≤ (internalSelected (T\(T.filter (fun i => carrier (.inr i) ∈ out)))
      (univ.filter (fun p => ownerItem (owner p) ∉ out))).card := by exact_mod_cast hc
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFanPointwiseScore -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Pointwise grouped fan score for an actual carried objective. The
baseline, rejected retained bad edges, and internal joint credit remain
explicit. The rank-credit and shared-boundary shortfalls are bounded by
canonical clock-only statistics, valid for every output set simultaneously.
This estimate imposes no measurability on an algorithm's decisions. -/
theorem grouped_carried_value_with_deficits {n q g : ℕ}
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → FanTime) (z : Fin (12*(n*q)) → ℝ)
    (carrier : FanEdge (12*(n*q)) → Fin g) (ownerItem : Fin n → Fin g)
    (hgood : ∀ i, carrier (.inl i)=ownerItem (spokeOwner τ (groupOf i)))
    (out : Finset (Fin g)) :
    let Z := univ.filter (fun a => ownerItem a ∉ out)
    let T := retainedBad (groupedOwnedClocks τ (fun a => t a) z)
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    fanValue (fanCarriedAtoms carrier out) ≤
      (12*(n*q) : ℝ)-T.card+(T\A).card-
      12*(n*q : ℝ)*groupedGammaCredit t Z-(n*q : ℝ)*sigma ((Z.card : ℝ)/n)-
      (internalSelected (T\A) (rejectedBlocks τ Z)).card+
      groupedCreditDeficit τ t z+groupedSharedDeficit τ t z := by
  classical
  dsimp only
  let Z := univ.filter (fun a => ownerItem a ∉ out)
  let T := retainedBad (groupedOwnedClocks τ (fun a => t a) z)
  have hZ : univ.filter (fun p => ownerItem (spokeOwner τ p) ∉ out)=rejectedBlocks τ Z := by
    ext p
    simp only [rejectedBlocks,Z,mem_filter,mem_univ,true_and]
  have hh := grouped_carried_value_bound carrier ownerItem (spokeOwner τ) hgood out T
  dsimp only at hh
  rw [hZ] at hh
  have hγ : 12*(n*q : ℝ)*groupedGammaCredit t Z-groupedRankCredit τ t z Z ≤
      groupedCreditDeficit τ t z := by
        unfold groupedCreditDeficit
        exact le_finiteDeficit
          (fun Z (_ : Fin (12*(n*q)) → ℝ) => 12*(n*q : ℝ)*groupedGammaCredit t Z)
          (fun Z z => groupedRankCredit τ t z Z) Z z
  have hσ : (n*q : ℝ)*sigma ((Z.card : ℝ)/n)-(groupedSharedCount τ t z Z : ℝ) ≤
      groupedSharedDeficit τ t z := by
        unfold groupedSharedDeficit
        exact le_finiteDeficit
          (fun (Z : Finset (Fin n)) (_ : Fin (12*(n*q)) → ℝ) => (n*q : ℝ)*sigma ((Z.card : ℝ)/n))
          (fun Z z => (groupedSharedCount τ t z Z : ℝ)) Z z
  dsimp only [groupedRankCredit,groupedSharedCount] at hγ hσ
  dsimp only [T,Z] at hh hγ hσ
  push_cast at hh
  push_cast
  linarith

/-- Readable interface for the carried grouped-fan score. -/
theorem grouped_carried_score : GroupedCarriedScore := by
  intro n q g τ t z carrier ownerItem hgood out
  exact grouped_carried_value_with_deficits τ t z carrier ownerItem hgood out

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedDeficitIndexTransport -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Transport the canonical deficit score across a checked equality of
block counts. This connects the M+1 indexing used by isolated pools with
the n*q indexing of concentration, without changing block order or quietly
identifying different finite types. -/
theorem grouped_carried_deficit_score_transport {n q b g : ℕ} (hb : b=n*q)
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → FanTime) (z : Fin (12*b) → ℝ)
    (carrier : FanEdge (12*b) → Fin g) (ownerItem : Fin n → Fin g)
    (hgood : ∀ i, carrier (.inl i)=ownerItem (spokeOwner τ (Fin.cast hb (groupOf i))))
    (out : Finset (Fin g)) :
    let Z := univ.filter (fun a => ownerItem a ∉ out)
    let T := retainedBad (Sum.elim (fun i => (t (spokeOwner τ (Fin.cast hb (groupOf i))) : ℝ)) z)
    let A := T.filter (fun i => carrier (.inr i) ∈ out)
    let blocks := univ.filter (fun p => spokeOwner τ (Fin.cast hb p) ∈ Z)
    let z' := fun i : Fin (12*(n*q)) => z (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)
    fanValue (fanCarriedAtoms carrier out) ≤
      (12*b : ℝ)-T.card+(T\A).card-
      12*(n*q : ℝ)*groupedGammaCredit t Z-(n*q : ℝ)*sigma ((Z.card : ℝ)/n)-
      (internalSelected (T\A) blocks).card+
      groupedCreditDeficit τ t z'+groupedSharedDeficit τ t z' := by
  subst b
  simpa only [Fin.cast_refl,id_eq,Nat.cast_mul,groupedOwnedClocks,rejectedBlocks] using
    grouped_carried_value_with_deficits τ t z carrier ownerItem hgood out

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedBaselineTransport -/
section
namespace SubmodularSecretary.FanBound

/-- Exact baseline identity across physical M+1 and canonical nq block
indices, using the actual good-owner assignment on the same carrier map. -/
theorem grouped_baseline_transport {n q b g : ℕ} (hb : b=n*q)
    (τ : Equiv.Perm (Fin (n*q))) (carrier : FanEdge (12*b) → Fin g)
    (ownerItem : Fin n → Fin g) (times : Fin g → ℝ)
    (hgood : ∀ i, carrier (.inl i)=ownerItem (spokeOwner τ (Fin.cast hb (groupOf i)))) :
    (12*b : ℝ)-(retainedBad (fun x => times (carrier x))).card =
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ (fun a => times (ownerItem a))
        (fun i => times (carrier (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))))).card := by
  subst b
  simp only [Fin.cast_refl,id_eq] at hgood ⊢
  have he : (fun x => times (carrier x))=groupedOwnedClocks τ (fun a => times (ownerItem a))
      (fun i => times (carrier (.inr i))) := by
    funext x
    cases x with
    | inl i => exact congrArg times (hgood i)
    | inr i => rfl
  rw [he]
  push_cast
  rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GlobalGroupedBaseline -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Real-clock version of the exact local/global grouped expectation
identity, allowing arbitrary additional finite construction randomness. -/
theorem grouped_global_real_clock_statistic {n q g : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
    (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g)
    (ho : ∀ a τ, Function.Injective (ownerItem a τ))
    (hb : ∀ a τ, Function.Injective (badItem a τ))
    (hd : ∀ a τ b i, ownerItem a τ b ≠ badItem a τ i)
    (f : Equiv.Perm (Fin (n*q)) → (Fin n → ℝ) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ τ, Measurable (fun v : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) => f τ v.1 v.2))
    (C : ℝ) (hbound : ∀ τ t z, f τ t z ∈ Set.Icc (0 : ℝ) C) :
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      f τ (fun b => times (ownerItem a τ b)) (fun i => times (badItem a τ i))))
      ∂uniformClocks g) = groupedFanMean n q f := by
  have hi a τ : Integrable (fun times : Fin g → ℝ =>
      f τ (fun b => times (ownerItem a τ b)) (fun i => times (badItem a τ i))) (uniformClocks g) := by
    apply Integrable.of_mem_Icc 0 C
    · exact ((hm τ).comp (owner_bad_clock_law (ownerItem a τ) (badItem a τ)
        (ho a τ) (hb a τ) (hd a τ)).measurable).aemeasurable
    · exact Filter.Eventually.of_forall (fun times => hbound τ _ _)
  rw [integral_uniformAverage _ _ (fun a => integrable_permutationAverage _ _ (hi a))]
  simp_rw [integral_permutationAverage _ _ (hi _)]
  have he a τ := owner_bad_clock_integral (ownerItem a τ) (badItem a τ)
    (ho a τ) (hb a τ) (hd a τ) (fun v => f τ v.1 v.2) (hm τ)
  simp_rw [he]
  rw [uniformAverage_const]
  rfl

lemma grouped_baseline_statistic_measurable {n q : ℕ} (τ : Equiv.Perm (Fin (n*q))) :
    Measurable (fun v : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) =>
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ v.1 v.2)).card) := by
  have hc : Measurable (fun v : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) => groupedOwnedClocks τ v.1 v.2) := by
    apply Measurable.of_eval
    intro x
    cases x <;> simp only [groupedOwnedClocks,Sum.elim_inl,Sum.elim_inr] <;> fun_prop
  exact (measurable_of_finite (fun T : Finset (Fin (12*(n*q))) => (12*(n*q) : ℝ)-T.card)).comp
    ((retainedBad_measurable _).comp hc)

lemma grouped_baseline_statistic_bounds {n q : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (z : Fin (12*(n*q)) → ℝ) :
    (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ t z)).card ∈ Set.Icc (0 : ℝ) (12*(n*q)) := by
  have hc : ((retainedBad (groupedOwnedClocks τ t z)).card : ℝ) ≤ 12*(n*q) := by
    exact_mod_cast (show (retainedBad (groupedOwnedClocks τ t z)).card ≤ 12*(n*q) by
      simpa using card_le_univ (retainedBad (groupedOwnedClocks τ t z)))
  constructor <;> linarith [Nat.cast_nonneg (retainedBad (groupedOwnedClocks τ t z)).card (α := ℝ)]

/-- `bu3:baseline` on a single actual global clock sample, uniform in the
additional finite construction prior and in every positive token size q. -/
theorem grouped_global_baseline_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n q g : ℕ, N ≤ n → 1 ≤ q →
    ∀ (A : Type*) [Fintype A] [Nonempty A],
    ∀ (ownerItem : A → Equiv.Perm (Fin (n*q)) → Fin n → Fin g)
      (badItem : A → Equiv.Perm (Fin (n*q)) → Fin (12*(n*q)) → Fin g),
    (∀ a τ, Function.Injective (ownerItem a τ)) →
    (∀ a τ, Function.Injective (badItem a τ)) →
    (∀ a τ b i, ownerItem a τ b ≠ badItem a τ i) →
    (∫ times, uniformAverage (fun a => permutationAverage (fun τ =>
      (12*(n*q) : ℝ)-(retainedBad (groupedOwnedClocks τ
        (fun b => times (ownerItem a τ b)) (fun i => times (badItem a τ i)))).card))
      ∂uniformClocks g) ≤ (12*(n*q) : ℝ)*(beta+ε) := by
  obtain ⟨N,hN,hbound⟩ := grouped_baseline ε hε
  refine ⟨N,hN,?_⟩
  intro n q g hn hq A _ _ ownerItem badItem ho hb hd
  rw [grouped_global_real_clock_statistic ownerItem badItem ho hb hd _
    grouped_baseline_statistic_measurable (12*(n*q) : ℝ) grouped_baseline_statistic_bounds]
  exact hbound n q hn hq

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductTokenRealClock -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Exact bounded-statistic expectation under the *whole* token product
prior and any finite carrier-role prior. The local statistic uses the
chosen fan's token coordinate; all coordinate embeddings can depend on the
entire construction. -/
theorem product_token_real_clock_statistic {m n q g : ℕ} (b : Fin m → ℕ)
    (target : Fin m) (hbtarget : b target=n*q)
    {A : Type*} [Fintype A] [Nonempty A]
    (ownerItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin n → Fin g)
    (badItem : (∀ j, Equiv.Perm (Fin (b j))) → A → Fin (12*(n*q)) → Fin g)
    (ho : ∀ τ a, Function.Injective (ownerItem τ a))
    (hb : ∀ τ a, Function.Injective (badItem τ a))
    (hd : ∀ τ a j i, ownerItem τ a j ≠ badItem τ a i)
    (f : (Fin n → ℝ) → Equiv.Perm (Fin (n*q)) → (Fin (12*(n*q)) → ℝ) → ℝ)
    (hm : ∀ σ, Measurable (fun v : (Fin n → ℝ) × (Fin (12*(n*q)) → ℝ) => f v.1 σ v.2))
    (C : ℝ) (hbound : ∀ t σ z, f t σ z ∈ Set.Icc (0 : ℝ) C) :
    (∫ times, uniformAverage (fun τ => uniformAverage (fun a =>
      f (fun j => times (ownerItem τ a j))
        ((finCongr hbtarget).symm.trans ((τ target).trans (finCongr hbtarget)))
        (fun i => times (badItem τ a i)))) ∂uniformClocks g) =
      groupedFanMean n q (fun σ t z => f t σ z) := by
  let castPerm : Equiv.Perm (Fin (b target)) ≃ Equiv.Perm (Fin (n*q)) :=
    Equiv.permCongr (finCongr hbtarget)
  have heval (σ : Equiv.Perm (Fin (b target))) : castPerm σ =
      (finCongr hbtarget).symm.trans (σ.trans (finCongr hbtarget)) := rfl
  let oi := fun (z : (∀ j, Equiv.Perm (Fin (b j))) × A) (σ : Equiv.Perm (Fin (n*q))) =>
    ownerItem (Function.update z.1 target (castPerm.symm σ)) z.2
  let bi := fun (z : (∀ j, Equiv.Perm (Fin (b j))) × A) (σ : Equiv.Perm (Fin (n*q))) =>
    badItem (Function.update z.1 target (castPerm.symm σ)) z.2
  have he (times : Fin g → ℝ) : uniformAverage (fun τ : ∀ j, Equiv.Perm (Fin (b j)) => uniformAverage (fun a =>
      f (fun j => times (ownerItem τ a j)) (castPerm (τ target)) (fun i => times (badItem τ a i)))) =
      uniformAverage (fun z => permutationAverage (fun σ =>
        f (fun j => times (oi z σ j)) σ (fun i => times (bi z σ i)))) := by
    rw [uniformAverage_resample_with_prior b target]
    apply congrArg uniformAverage
    funext z
    simp only [Function.update_self]
    change uniformAverage _ = uniformAverage _
    rw [← uniformAverage_equiv castPerm.symm]
    simp only [oi,bi,Equiv.apply_symm_apply]
  simp_rw [← heval]
  simp_rw [he]
  exact grouped_global_real_clock_statistic oi bi
    (fun z σ => ho _ _) (fun z σ => hb _ _) (fun z σ => hd _ _) (fun σ t z => f t σ z) hm C (fun σ t z => hbound t σ z)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyBaseline -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory
namespace GroupedLevelFamily

lemma baseline_eq_canonical {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val) :
    D.baseline τ π times j =
      ((12*(D.size j*q) : ℝ)-(retainedBad (groupedOwnedClocks (τ j)
        (fun a => times (D.owner j a)) (fun i => times (D.canonicalBadCarrier τ π j hj i)))).card)/
        (12*(D.size j*q : ℝ)) := by
  unfold baseline
  congr 1
  simpa only [Nat.cast_add,Nat.cast_one,canonicalBadCarrier] using grouped_baseline_transport (D.fan_blocks j hj) (τ j) (D.carrier τ π j) (D.owner j) times
    (D.fan_good τ j hj)

/-- The retained-edge baseline of the actual grouped family is at most
β+ε after normalization by R. Uniformity includes every positive token
size and the full product of token and role priors. -/
theorem baseline_small (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m N q r g : ℕ, 1 ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val, K ≤ D.size j →
    (∫ times : Fin g → ℝ, uniformAverage (fun τ => uniformAverage (fun π =>
      D.baseline τ π times j)) ∂uniformClocks g) ≤ beta+ε := by
  obtain ⟨K,hK,hbound⟩ := grouped_baseline ε hε
  refine ⟨K,hK,?_⟩
  intro m N q r g hq hm D j hj hn
  let f := fun (t : Fin (D.size j) → ℝ) (σ : Equiv.Perm (Fin (D.size j*q)))
      (z : Fin (12*(D.size j*q)) → ℝ) =>
    (12*(D.size j*q) : ℝ)-(retainedBad (groupedOwnedClocks σ t z)).card
  have he := product_token_real_clock_statistic (fun k => D.size k*q) j rfl
    (fun (_τ : D.TokenPrior) (_π : D.RolePrior) => D.owner j)
    (fun τ π => D.canonicalBadCarrier τ π j hj)
    (fun _τ _π => D.owner_injective j) (fun τ π => D.canonical_bad_injective τ π j hj)
    (fun τ π a i => D.owner_bad_disjoint hm τ π j hj a _)
    f grouped_baseline_statistic_measurable (12*(D.size j*q) : ℝ)
    (fun t σ z => grouped_baseline_statistic_bounds σ t z)
  have hid : (∫ times : Fin g → ℝ, uniformAverage (fun τ => uniformAverage (fun π =>
      D.baseline τ π times j)) ∂uniformClocks g) =
      groupedFanMean (D.size j) q (fun σ t z => f t σ z)/(12*(D.size j*q : ℝ)) := by
    simp_rw [D.baseline_eq_canonical _ _ _ j hj,uniformAverage_div]
    rw [integral_div]
    exact congrArg (fun x : ℝ => x/(12*(D.size j*q : ℝ))) he
  rw [hid]
  have hR : (0 : ℝ) < 12*(D.size j*q) := by
    have : (0 : ℝ) < D.size j := by exact_mod_cast D.size_pos j
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  apply (div_le_iff₀ hR).mpr
  have hh := hbound (D.size j) q hn hq
  push_cast at hh
  dsimp only [f]
  nlinarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.JointPriorAggregation -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma uniformAverage_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAverage (fun x => f x-g x)=uniformAverage f-uniformAverage g := by
  simp [uniformAverage,sum_sub_distrib,mul_sub]

lemma selected_indicator_sum {n : ℕ} (Z : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ a : Fin n, (if a ∈ Z then (1 : ℝ) else 0)*f a)=∑ a ∈ Z, f a := by
  classical
  simp only [ite_mul,one_mul,zero_mul]
  have he : univ.filter (fun a => a ∈ Z)=Z := by ext a; simp
  rw [←sum_filter,he]

/-- Assemble selected-owner/class lower-credit estimates on one finite
prior. The no-overcount hypothesis is the deterministic actual-credit
count proved separately; local inequalities can depend on the complete
run. No measurable selected set is assumed or integrated. -/
theorem joint_prior_credit_aggregation {α : Type*} [Fintype α] {n L : ℕ}
    (Z : α → Finset (Fin n)) (K err : Fin n → Fin L → α → ℝ)
    (D : Fin n → Fin L → α → ℕ) (I : α → ℕ)
    (hcount : ∀ π, (∑ a ∈ Z π, ∑ d : Fin L, D a d π) ≤ I π)
    (hlocal : ∀ a d, uniformAverage (fun π => (if a ∈ Z π then (1 : ℝ) else 0)*
      (K a d π-(D a d π : ℝ))) ≤ uniformAverage (err a d)) :
    uniformAverage (fun π => ∑ a ∈ Z π, ∑ d : Fin L, K a d π)-
      uniformAverage (fun π => (I π : ℝ)) ≤
      ∑ a : Fin n, ∑ d : Fin L, uniformAverage (err a d) := by
  classical
  have he (π : α) : (∑ a : Fin n, ∑ d : Fin L,
      (if a ∈ Z π then (1 : ℝ) else 0)*(K a d π-(D a d π : ℝ))) =
      (∑ a ∈ Z π, ∑ d : Fin L, K a d π)-(∑ a ∈ Z π, ∑ d : Fin L, (D a d π : ℝ)) := by
    simp_rw [mul_sub,sum_sub_distrib,←mul_sum]
    rw [selected_indicator_sum,selected_indicator_sum]
  have hpoint (π : α) : (∑ a ∈ Z π, ∑ d : Fin L, K a d π)-(I π : ℝ) ≤
      ∑ a : Fin n, ∑ d : Fin L, (if a ∈ Z π then (1 : ℝ) else 0)*(K a d π-(D a d π : ℝ)) := by
    have hd : (∑ a ∈ Z π, ∑ d : Fin L, (D a d π : ℝ)) ≤ I π := by exact_mod_cast hcount π
    rw [he]
    linarith
  have hh := uniformAverage_mono hpoint
  rw [uniformAverage_sub] at hh
  simp_rw [uniformAverage_sum] at hh
  exact hh.trans (sum_le_sum (fun a _ => sum_le_sum (fun d _ => hlocal a d)))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedRoleHistory -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma fanCarriedAtoms_sdiff_congr {R n : ℕ} (c c' : FanEdge R → Fin n)
    (B : Finset (FanEdge R)) (hc : ∀ e, e ∉ B → c e = c' e) (S : Finset (Fin n)) :
    fanCarriedAtoms c S \ B = fanCarriedAtoms c' S \ B := by
  classical
  ext e
  by_cases he : e ∈ B
  · simp [he]
  · simp [fanCarriedAtoms,he,hc e he]

lemma fanCarriedAtoms_before {R n : ℕ} (c : FanEdge R → Fin n)
    (times : Fin n → ℝ) (s : ℝ) (S : Finset (Fin n))
    (hS : ∀ e ∈ S, times e < s) :
    fanCarriedAtoms c S ⊆ arrivedEdges (fun e => times (c e)) s := by
  classical
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,hS _ (mem_filter.mp he).2⟩

lemma fanRoleCarrier_fixed {R n ν : ℕ} (good : Fin R → Fin n)
    (item : Fin ν → Fin n) (role : Fin R → Fin ν) (π ρ : Equiv.Perm (Fin ν))
    (i : Fin R) (hfix : ρ (role i)=role i) :
    fanRoleCarrier good item role (ρ*π) (.inr i) = fanRoleCarrier good item role π (.inr i) := by
  have hh : ρ.symm (role i)=role i := by
    calc ρ.symm (role i)=ρ.symm (ρ (role i)) := congrArg ρ.symm hfix.symm
         _=role i := ρ.symm_apply_apply _
  change item (π.symm (ρ.symm (role i)))=item (π.symm (role i))
  rw [hh]

lemma pool_internal_not_boundary {M : ℕ} (P : Finset (Fin M)) (p : Fin (M+1)) :
    blockBoundary p ∉ poolInternalEdges P := by
  intro h
  obtain ⟨_,_,_,hm⟩ := pool_internal_edges_group P _ h
  apply hm
  simp [blockBoundary]

lemma isolatedFanPool_boundary_congr {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z z' : Fin (12*(M+1)) → ℝ)
    (hz : ∀ p : Fin (M+1), z (blockBoundary p)=z' (blockBoundary p)) :
    isolatedFanPool P s z = isolatedFanPool P s z' := by
  classical
  ext p
  change (p ∈ P.filter (fun p => s < z (blockBoundary p.castSucc) ∧ s < z (blockBoundary p.succ))) ↔
    p ∈ P.filter (fun p => s < z' (blockBoundary p.castSucc) ∧ s < z' (blockBoundary p.succ))
  simp only [mem_filter,hz]

/-- Exact actual-policy invariance under permutations of the isolated pool
and dummy roles. All other bad roles are fixed. The pool is computed from
the outer placement's boundary clocks, and these clocks remain unchanged.
The history is any prefix strictly before the pool owners; no stochastic
independence or measurability of policy decisions is assumed. -/
theorem isolated_role_history {Ω : Type} {M n ν : ℕ} (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (good : Fin (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Function.Injective role)
    (π ρ : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (s : ℝ)
    (U : Fin (M+1) → ℝ) (hgood : ∀ i, times (good i)=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ isolatedFanPool P s (fun i => times (item (π.symm (role i)))), s ≤ U p.castSucc)
    (hfix : ∀ r ∈ (univ.image role) \
      (poolInternalEdges (isolatedFanPool P s (fun i => times (item (π.symm (role i)))))).image role,
      ρ r=r) (w : ℝ) (other : Objective n) :
    timedRunList policy cap (fun S => other S+w*fanValue (fanCarriedAtoms
      (fanRoleCarrier good item role (ρ*π)) S)) seed times history =
    timedRunList policy cap (fun S => other S+w*fanValue (fanCarriedAtoms
      (fanRoleCarrier good item role π) S)) seed times history := by
  classical
  let z : Fin (12*(M+1)) → ℝ := fun i => times (item (π.symm (role i)))
  let z' : Fin (12*(M+1)) → ℝ := fun i => times (item ((ρ*π).symm (role i)))
  let B := poolInternalEdges (isolatedFanPool P s z)
  have hfixed (i : Fin (12*(M+1))) (hi : i ∉ B) : ρ (role i)=role i := by
    apply hfix
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    simpa only [mem_image,hinj.eq_iff,exists_eq_right] using hi
  have hcar (i : Fin (12*(M+1))) (hi : i ∉ B) :=
    fanRoleCarrier_fixed good item role π ρ i (hfixed i hi)
  have hz (i : Fin (12*(M+1))) (hi : i ∉ B) : z' i=z i := congrArg times (hcar i hi)
  have hpool : isolatedFanPool P s z'=isolatedFanPool P s z :=
    isolatedFanPool_boundary_congr P s z' z (fun p => hz _ (pool_internal_not_boundary _ p))
  have hc (e : FanEdge (12*(M+1))) (he : e ∉ B.image Sum.inr) :
      fanRoleCarrier good item role (ρ*π) e = fanRoleCarrier good item role π e := by
    cases e with
    | inl i => rfl
    | inr i => exact hcar i (by simpa using he)
  have ht : (fun e => times (fanRoleCarrier good item role π e))=blockClocks U z := by
    funext e
    cases e with
    | inl i => exact hgood i
    | inr i => rfl
  have ht' : (fun e => times (fanRoleCarrier good item role (ρ*π) e))=blockClocks U z' := by
    funext e
    cases e with
    | inl i => exact hgood i
    | inr i => rfl
  apply timedRunList_congr_on
  intro S hS
  have hSbefore : ∀ e ∈ S, times e < s := fun e he => hpast e (hS he)
  have hp := fanCarriedAtoms_before (fanRoleCarrier good item role π) times s S hSbefore
  have hp' := fanCarriedAtoms_before (fanRoleCarrier good item role (ρ*π)) times s S hSbefore
  rw [ht] at hp
  rw [ht'] at hp'
  have hval := isolated_pool_query_invariant P s z' z U
    (by simpa only [hpool] using hU) hU B
    (by simpa only [hpool] using pool_internal_edges_group (isolatedFanPool P s z))
    (pool_internal_edges_group (isolatedFanPool P s z)) _ _ hp' hp
    (fanCarriedAtoms_sdiff_congr _ _ _ hc S)
  rw [hval]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedRoleHistory -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma poolInternalEdges_mono {M : ℕ} {P P' : Finset (Fin M)} (h : P ⊆ P') :
    poolInternalEdges P ⊆ poolInternalEdges P' := by
  intro i hi
  obtain ⟨p,hp,r,hr⟩ := (poolInternalEdges_mem P i).mp hi
  exact (poolInternalEdges_mem P' i).mpr ⟨p,h hp,r,hr⟩

/-- Class-restricted version of the isolated-pool history theorem. Only bad
roles in B are reassigned; all other fan carriers are fixed. The candidate
blocks' internal edges lie in B, while their boundary edges may be inside
or outside B. This covers class endpoints without silently randomizing
outside-class carriers. -/
theorem partial_isolated_role_history {Ω : Type} {M n ν : ℕ} (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Set.InjOn role (B : Set _)) (π ρ : Equiv.Perm (Fin ν))
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (s : ℝ)
    (U : Fin (M+1) → ℝ) (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))),
      s ≤ U p.castSucc)
    (hfix : ∀ r ∈ B.image role \
      (poolInternalEdges (isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))))).image role,
      ρ r=r) (w : ℝ) (other : Objective n) :
    timedRunList policy cap (fun S => other S+w*fanValue (fanCarriedAtoms
      (fanPartialRoleCarrier base item B role (ρ*π)) S)) seed times history =
    timedRunList policy cap (fun S => other S+w*fanValue (fanCarriedAtoms
      (fanPartialRoleCarrier base item B role π) S)) seed times history := by
  classical
  let z := fun i => times (fanPartialRoleCarrier base item B role π (.inr i))
  let z' := fun i => times (fanPartialRoleCarrier base item B role (ρ*π) (.inr i))
  let Q := poolInternalEdges (isolatedFanPool P s z)
  have hQB : Q ⊆ B := (poolInternalEdges_mono (filter_subset _ P)).trans hPB
  have hcar (i : Fin (12*(M+1))) (hi : i ∉ Q) :
      fanPartialRoleCarrier base item B role (ρ*π) (.inr i)=fanPartialRoleCarrier base item B role π (.inr i) := by
    by_cases hiB : i ∈ B
    · have hf : ρ (role i)=role i := by
        apply hfix
        refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,hiB,rfl⟩,?_⟩
        intro h
        obtain ⟨k,hk,he⟩ := mem_image.mp h
        have hki : k=i := hinj (hQB hk) hiB he
        exact hi (hki ▸ hk)
      have hh : ρ.symm (role i)=role i := by
        calc _=ρ.symm (ρ (role i)) := congrArg ρ.symm hf.symm
             _=role i := ρ.symm_apply_apply _
      simp only [fanPartialRoleCarrier,Sum.elim_inr,if_pos hiB]
      change item (π.symm (ρ.symm (role i)))=item (π.symm (role i))
      rw [hh]
    · simp [fanPartialRoleCarrier,hiB]
  have hz (i : Fin (12*(M+1))) (hi : i ∉ Q) : z' i=z i := congrArg times (hcar i hi)
  have hpool : isolatedFanPool P s z'=isolatedFanPool P s z :=
    isolatedFanPool_boundary_congr P s z' z (fun p => hz _ (pool_internal_not_boundary _ p))
  have hc (e : FanEdge (12*(M+1))) (he : e ∉ Q.image Sum.inr) :
      fanPartialRoleCarrier base item B role (ρ*π) e=fanPartialRoleCarrier base item B role π e := by
    cases e with
    | inl i => rfl
    | inr i => exact hcar i (by simpa using he)
  have ht : (fun e => times (fanPartialRoleCarrier base item B role π e))=blockClocks U z := by
    funext e
    cases e with
    | inl i => exact hgood i
    | inr i => rfl
  have ht' : (fun e => times (fanPartialRoleCarrier base item B role (ρ*π) e))=blockClocks U z' := by
    funext e
    cases e with
    | inl i => exact hgood i
    | inr i => rfl
  apply timedRunList_congr_on
  intro S hS
  have hSbefore : ∀ e ∈ S, times e < s := fun e he => hpast e (hS he)
  have hp := fanCarriedAtoms_before (fanPartialRoleCarrier base item B role π) times s S hSbefore
  have hp' := fanCarriedAtoms_before (fanPartialRoleCarrier base item B role (ρ*π)) times s S hSbefore
  rw [ht] at hp
  rw [ht'] at hp'
  have hval := isolated_pool_query_invariant P s z' z U
    (by simpa only [hpool] using hU) hU Q
    (by simpa only [hpool] using pool_internal_edges_group (isolatedFanPool P s z))
    (pool_internal_edges_group (isolatedFanPool P s z)) _ _ hp' hp
    (fanCarriedAtoms_sdiff_congr _ _ _ hc S)
  rw [hval]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanDecisionPrefixes -/
section
/-! Generic timestamp-history facts reproduced from W2's DecisionPrefixes,
ClockPrefixes, and StrictPrefixDecisions, with namespace and rejection
indicator names changed. All imports are existing round-1 modules or this
workstream's proof-free model, so independent builds remain possible. -/
namespace SubmodularSecretary.FanBound
open Finset

/-- Processing a suffix in which e never occurs preserves its membership. -/
theorem timedFold_membership_absent {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (e : Fin n) (l : List (Fin n))
    (he : e ∉ l) (s : TimedState P) :
    e ∈ (l.foldl (timedAdvance P k f times) s).accepted ↔ e ∈ s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    have heb : e ≠ b := fun h => he (by simp [h])
    have hel : e ∉ l := fun h => he (by simp [h])
    rw [List.foldl_cons, ih hel]
    constructor
    · intro h
      exact (mem_insert.mp (timedAdvance_no_recall P k f times s b h)).resolve_left heb
    · exact fun h => timedAdvance_irrevocable P k f times s b h

theorem timedRunList_membership_append {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (e : Fin n)
    (l tail : List (Fin n)) (he : e ∉ tail) :
    e ∈ (timedRunList P k f seed times (l ++ tail)).accepted ↔
      e ∈ (timedRunList P k f seed times l).accepted := by
  unfold timedRunList
  rw [List.foldl_append]
  exact timedFold_membership_absent P k f times e tail he _

/-- The actual chronological prefix through the current item's decision. -/
def historyThrough {n : ℕ} (l : List (Fin n)) (e : Fin n) : List (Fin n) :=
  l.take (l.idxOf e+1)

theorem mem_historyThrough {n : ℕ} (l : List (Fin n)) (e : Fin n) (he : e ∈ l) :
    e ∈ historyThrough l e := by
  exact (List.mem_take_iff_idxOf_lt he).mpr (Nat.lt_succ_self _)

theorem not_mem_after_history {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (e : Fin n) (he : e ∈ l) : e ∉ l.drop (l.idxOf e+1) := by
  have hd := List.disjoint_take_drop hl (le_rfl : l.idxOf e+1 ≤ l.idxOf e+1)
  exact List.disjoint_left.mp hd (mem_historyThrough l e he)

/-- The prefix decision is exactly the item's final rejection indicator. -/
theorem rejection_historyThrough {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (e : Fin n) (he : e ∈ l) :
    fanTimedRejection P k f seed times (historyThrough l e) e =
      if e ∈ (timedRunList P k f seed times l).accepted then (0 : ℝ) else 1 := by
  have h := timedRunList_membership_append P k f seed times e (historyThrough l e)
    (l.drop (l.idxOf e+1)) (not_mem_after_history l hl e he)
  have heq : historyThrough l e ++ l.drop (l.idxOf e+1) = l := List.take_append_drop _ _
  rw [heq] at h
  unfold fanTimedRejection
  simp only [h]

/-- No later item in the same level occurs in the current observed prefix. -/
theorem historyThrough_no_future {n ν : ℕ} (l : List (Fin n)) (item : Fin ν → Fin n)
    (horder : StrictMono (fun i => l.idxOf (item i))) (j i : Fin ν)
    (hi : item i ∈ historyThrough l (item j)) : i ≤ j := by
  have hmem : item i ∈ l := List.mem_of_mem_take hi
  have hindex := (List.mem_take_iff_idxOf_lt hmem).mp hi
  exact horder.le_iff_le.mp (Nat.lt_succ_iff.mp hindex)

/-- Specialization to the actual timestamp runner and its final output. -/
theorem rejection_timestamp_prefix {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (e : Fin n) :
    fanTimedRejection P k f seed times (historyThrough (timedArrivals univ times) e) e =
      if e ∈ timedOutput P k f seed times then (0 : ℝ) else 1 := by
  exact rejection_historyThrough P k f seed times (timedArrivals univ times)
    (timedArrivals_nodup univ times) e (by simp)

 theorem timedArrivals_idxOf {n : ℕ} (times : Fin n → ℝ) (e : Fin n) :
    (timedArrivals univ times).idxOf e = ((arrivalEquiv times).symm e).val := by
  have hn : (List.ofFn (arrivalEquiv times)).Nodup := by
    rw [arrivalEquiv_ofFn]
    exact timedArrivals_nodup univ times
  have h := hn.idxOf_getElem ((arrivalEquiv times).symm e).val
    (by simpa using ((arrivalEquiv times).symm e).isLt)
  simp only [List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply] at h
  simpa only [arrivalEquiv_ofFn] using h

 def historyBefore {n : ℕ} (l : List (Fin n)) (e : Fin n) : List (Fin n) := l.take (l.idxOf e)

 theorem not_mem_historyBefore {n : ℕ} (l : List (Fin n)) (e : Fin n) : e ∉ historyBefore l e := by
  intro h
  have he := List.mem_of_mem_take h
  exact Nat.lt_irrefl _ ((List.mem_take_iff_idxOf_lt he).mp h)

 theorem timedFold_accepted_subset {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState P) :
    (l.foldl (timedAdvance P k f times) s).accepted ⊆ s.accepted ∪ l.toFinset := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    intro a ha
    have h := ih (timedAdvance P k f times s e) ha
    rcases mem_union.mp h with h | h
    · rcases mem_insert.mp (timedAdvance_no_recall P k f times s e h) with h | h
      · subst a; simp
      · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr (by simp [h]))

 theorem timedRunList_accepted_in_history {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) :
    (timedRunList P k f seed times l).accepted ⊆ l.toFinset := by
  simpa only [timedRunList, empty_union] using timedFold_accepted_subset P k f times l
    (⟨P.initial seed (f ∅),∅,∅⟩ : TimedState P)

 theorem timedRunList_take_accepted {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (i : ℕ) :
    (timedRunList P k f seed times (l.take i)).accepted =
      (timedRunList P k f seed times l).accepted ∩ (l.take i).toFinset := by
  ext e
  rw [mem_inter]
  have hprefix := timedRunList_accepted_in_history P k f seed times (l.take i)
  have hmem (he : e ∈ (l.take i).toFinset) :
      e ∈ (timedRunList P k f seed times l).accepted ↔
        e ∈ (timedRunList P k f seed times (l.take i)).accepted := by
    have hn : e ∉ l.drop i := List.disjoint_left.mp (List.disjoint_take_drop hl le_rfl)
      (List.mem_toFinset.mp he)
    have h := timedRunList_membership_append P k f seed times e (l.take i) (l.drop i) hn
    rwa [List.take_append_drop] at h
  constructor
  · intro he
    exact ⟨(hmem (hprefix he)).mpr he,hprefix he⟩
  · rintro ⟨he,hp⟩
    exact (hmem hp).mp he

 theorem mem_historyBefore_clocks {n : ℕ} (times : Fin n → ℝ) (ht : Function.Injective times)
    (e b : Fin n) : b ∈ historyBefore (timedArrivals univ times) e ↔ times b < times e := by
  have hm : b ∈ timedArrivals univ times := by simp
  rw [historyBefore, List.mem_take_iff_idxOf_lt hm, timedArrivals_idxOf, timedArrivals_idxOf]
  have hmono : StrictMono (fun i => times (arrivalEquiv times i)) :=
    (arrivalEquiv_monotone times).strictMono_of_injective (ht.comp (arrivalEquiv times).injective)
  have h := hmono.lt_iff_lt (a := (arrivalEquiv times).symm b) (b := (arrivalEquiv times).symm e)
  simpa only [Equiv.apply_symm_apply, Fin.lt_def] using h.symm

/-- The strict prefix needed by the pair law is exactly the strict accepted
step process used by the analytic control theorem. -/
theorem timed_before_accepted {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (ht : Function.Injective times) (e : Fin n) :
    (timedRunList P k f seed times (historyBefore (timedArrivals univ times) e)).accepted =
      (timedOutput P k f seed times).filter (fun b => times b < times e) := by
  rw [historyBefore, timedRunList_take_accepted P k f seed times _ (timedArrivals_nodup univ times)]
  ext b
  simp only [mem_inter, List.mem_toFinset, mem_filter]
  exact and_congr_right (fun _ => mem_historyBefore_clocks times ht e b)


/-- Every element in the actual inclusive chronological prefix arrives no
later than the current item. This also holds when timestamps tie. -/
theorem historyThrough_clock_le {n : ℕ} (times : Fin n → ℝ) (e b : Fin n)
    (hb : b ∈ historyThrough (timedArrivals univ times) e) : times b ≤ times e := by
  have hm : b ∈ timedArrivals univ times := by simp
  have hi := (List.mem_take_iff_idxOf_lt hm).mp hb
  have hidx := Nat.lt_succ_iff.mp hi
  rw [timedArrivals_idxOf,timedArrivals_idxOf] at hidx
  have hle : (arrivalEquiv times).symm b ≤ (arrivalEquiv times).symm e := hidx
  simpa only [Equiv.apply_symm_apply] using arrivalEquiv_monotone times hle

/-- Actual strict-prefix rejected slots are exactly the final rejections
restricted to earlier timestamps. This supplies the policy-to-strict-CDF
identification for isolated-pool credit. -/
theorem fan_prefix_rejected_before {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (ht : Function.Injective times) (item : Fin ν → Fin n) (e : Fin n) :
    fanPrefixRejectedSlots P cap seed times (historyBefore (timedArrivals univ times) e) item f =
      univ.filter (fun i => times (item i) < times e ∧ item i ∉ timedOutput P cap f seed times) := by
  classical
  ext i
  simp only [fanPrefixRejectedSlots,mem_filter,mem_univ,true_and,List.mem_toFinset,
    mem_historyBefore_clocks times ht,timed_before_accepted P cap f seed times ht e,mem_filter]
  tauto

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedCreditSet -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The candidate blocks of an actual owner/class pair have all their
internal roles in the corresponding complete-block class. -/
theorem owner_internal_pool_in_class {n q M : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q)) :
    poolInternalEdges (ownerInteriorPool τ owner S e) ⊆
      groupVertices (univ.filter (fun p => e p ∈ S)) := by
  classical
  intro i hi
  obtain ⟨p,hp,hgroup,hmod⟩ := pool_internal_edges_group _ i hi
  have hclass : e p.castSucc ∈ S := (mem_filter.mp hp).2.1
  apply mem_filter.mpr
  refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rwa [hgroup]

/-- The sampled early-rejection count is exactly an actual final-output
credit set in the partial-class fan. The timestamp runner supplies the
strict-prefix/final-output identity. -/
theorem partial_pool_credit_set_eq_final {Ω : Type} {M n ν : ℕ}
    (policy : TimedPolicy Ω n) (cap : ℕ) (f : Objective n) (seed : Ω)
    (times : Fin n → ℝ) (ht : Function.Injective times)
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν)
    (π : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B)
    (owner : Fin n) :
    let pool := isolatedFanPool P (times owner)
      (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    (poolInternalEdges pool).filter (fun i => π.symm (role i) ∈
      fanPrefixRejectedSlots policy cap seed times (historyBefore (timedArrivals univ times) owner) item f) =
    (poolInternalEdges pool).filter (fun i =>
      times (fanPartialRoleCarrier base item B role π (.inr i)) < times owner ∧
      fanPartialRoleCarrier base item B role π (.inr i) ∉ timedOutput policy cap f seed times) := by
  classical
  dsimp only
  rw [fan_prefix_rejected_before policy cap f seed times ht item owner]
  ext i
  by_cases hi : i ∈ poolInternalEdges (isolatedFanPool P (times owner)
      (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))))
  · have hiB := hPB (poolInternalEdges_mono (filter_subset _ P) hi)
    simp only [mem_filter,mem_univ,true_and,hi]
    simp [fanPartialRoleCarrier,hiB]
  · simp only [mem_filter,hi,false_and]

/-- Every credited final-output edge is retained in the actual fan clocks,
internal, and rejected by its actual carrier. Thus it supplies the concrete
incidence premise of the owner/class no-overcount theorem. -/
theorem partial_final_pool_credit_retained {Ω : Type} {M n ν : ℕ}
    (policy : TimedPolicy Ω n) (cap : ℕ) (f : Objective n) (seed : Ω)
    (times : Fin n → ℝ) (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν)
    (π : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hU : ∀ p ∈ P, U p.castSucc=s) (i : Fin (12*(M+1)))
    (hi : i ∈ (poolInternalEdges (isolatedFanPool P s
      (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))))).filter (fun i =>
        times (fanPartialRoleCarrier base item B role π (.inr i)) < s ∧
        fanPartialRoleCarrier base item B role π (.inr i) ∉ timedOutput policy cap f seed times)) :
    i ∈ retainedBad (fun e => times (fanPartialRoleCarrier base item B role π e)) ∧
      fanPartialRoleCarrier base item B role π (.inr i) ∉ timedOutput policy cap f seed times ∧
      i.val%12 ≠ 0 ∧ ∃ p ∈ P, groupOf i=p.castSucc := by
  classical
  let z := fun i => times (fanPartialRoleCarrier base item B role π (.inr i))
  have hiQ := (mem_filter.mp hi).1
  have hrej := (mem_filter.mp hi).2
  have htclock : (fun e => times (fanPartialRoleCarrier base item B role π e))=blockClocks U z := by
    funext e
    cases e with
    | inl i => exact hgood i
    | inr i => rfl
  have hr := pool_internal_edges_retained P s z U (fun p hp => hU p (mem_filter.mp hp).1) i hiQ hrej.1
  rw [←htclock] at hr
  obtain ⟨p,hp,hgroup,hmod⟩ := pool_internal_edges_group _ i hiQ
  exact ⟨hr,hrej.2,hmod,p,(mem_filter.mp hp).1,hgroup⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedJointCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Disjoint owner/class credits do not overcount the actual internal-edge
subtraction in `bu3:joint`. The counted sets may depend on the whole run;
only their concrete retained/rejected incidence is required. -/
theorem grouped_joint_credit_count {n q L : ℕ} (τ : Equiv.Perm (Fin (n*q)))
    (Z : Finset (Fin n)) (S : Fin L → Finset (Fin (n*q)))
    (hS : Pairwise (fun d e => Disjoint (S d) (S e)))
    (T A : Finset (Fin (12*(n*q)))) (D : Fin n → Fin L → Finset (Fin (12*(n*q))))
    (hD : ∀ a ∈ Z, ∀ d, ∀ i ∈ D a d,
      i ∈ T\A ∧ i.val%12 ≠ 0 ∧ groupOf i ∈ S d ∧ spokeOwner τ (groupOf i)=a) :
    (∑ a ∈ Z, ∑ d : Fin L, (D a d).card) ≤
      (internalSelected (T\A) (rejectedBlocks τ Z)).card := by
  classical
  let J := Z ×ˢ (univ : Finset (Fin L))
  let F := fun ad : Fin n × Fin L => D ad.1 ad.2
  have hdis : (J : Set (Fin n × Fin L)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro i hix hiy
    have hxZ : x.1 ∈ Z := (mem_product.mp hx).1
    have hyZ : y.1 ∈ Z := (mem_product.mp hy).1
    have h₁ := hD x.1 hxZ x.2 i hix
    have h₂ := hD y.1 hyZ y.2 i hiy
    have ha : x.1=y.1 := h₁.2.2.2.symm.trans h₂.2.2.2
    have hd : x.2 ≠ y.2 := by intro h; exact hxy (Prod.ext ha h)
    exact disjoint_left.mp (hS hd) h₁.2.2.1 h₂.2.2.1
  have hsub : J.biUnion F ⊆ internalSelected (T\A) (rejectedBlocks τ Z) := by
    intro i hi
    obtain ⟨ad,had,hiD⟩ := mem_biUnion.mp hi
    have ha : ad.1 ∈ Z := (mem_product.mp had).1
    have hh := hD ad.1 ha ad.2 i hiD
    apply mem_filter.mpr
    refine ⟨hh.1,hh.2.1,?_⟩
    simp only [rejectedBlocks,mem_filter,mem_univ,true_and]
    rw [hh.2.2.2]
    exact ha
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  simpa only [J,F,sum_product] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ActualJointCreditCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Concrete isolated-pool credits from a final policy output do not
overcount the retained internal edges with rejected carriers and rejected
owners. The block-index equivalence is explicit, so the last omitted block
and arbitrary owner/class placement are handled without identifying sizes
by an unchecked cast. -/
theorem actual_joint_credit_count {Ω : Type} {n q M g L : ℕ}
    (policy : TimedPolicy Ω g) (cap : ℕ) (f : Objective g) (seed : Ω)
    (times : Fin g → ℝ) (carrier : FanEdge (12*(M+1)) → Fin g)
    (ownerItem : Fin n → Fin g) (τ : Equiv.Perm (Fin (n*q)))
    (e : Fin (M+1) ≃ Fin (n*q)) (S : Fin L → Finset (Fin (n*q)))
    (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hgood : ∀ i, times (carrier (.inl i))=times (ownerItem (spokeOwner τ (e (groupOf i))))) :
    let out := timedOutput policy cap f seed times
    let Z := univ.filter (fun a => ownerItem a ∉ out)
    let z := fun i => times (carrier (.inr i))
    let D := fun a d => (poolInternalEdges (isolatedFanPool
      (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) z)).filter
      (fun i => z i < times (ownerItem a) ∧ carrier (.inr i) ∉ out)
    let T := retainedBad (fun x => times (carrier x))
    let A := univ.filter (fun i => carrier (.inr i) ∈ out)
    let blocks := univ.filter (fun p => spokeOwner τ (e p) ∈ Z)
    (∑ a ∈ Z, ∑ d : Fin L, (D a d).card) ≤
      (internalSelected (T\A) blocks).card := by
  classical
  dsimp only
  let out := timedOutput policy cap f seed times
  let Z := univ.filter (fun a => ownerItem a ∉ out)
  let z := fun i => times (carrier (.inr i))
  let D := fun a d => (poolInternalEdges (isolatedFanPool
    (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) z)).filter
      (fun i => z i < times (ownerItem a) ∧ carrier (.inr i) ∉ out)
  let T := retainedBad (fun x => times (carrier x))
  let A := univ.filter (fun i => carrier (.inr i) ∈ out)
  let blocks := univ.filter (fun p => spokeOwner τ (e p) ∈ Z)
  have hD (a : Fin n) (d : Fin L) (i : Fin (12*(M+1))) (hi : i ∈ D a d) :
      i ∈ T\A ∧ i.val%12 ≠ 0 ∧ e (groupOf i) ∈ S d ∧ spokeOwner τ (e (groupOf i))=a := by
    have hiQ := (mem_filter.mp hi).1
    have hrej := (mem_filter.mp hi).2
    obtain ⟨p,hp,hgroup,hmod⟩ := pool_internal_edges_group _ i hiQ
    have hpc := (mem_filter.mp (mem_filter.mp hp).1).2
    have hclock : (fun x => times (carrier x))=
        blockClocks (fun p => times (ownerItem (spokeOwner τ (e p)))) z := by
      funext x
      cases x with
      | inl j => exact hgood j
      | inr j => rfl
    have hU : ∀ p ∈ isolatedFanPool (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) z,
        times (ownerItem (spokeOwner τ (e p.castSucc)))=times (ownerItem a) := by
      intro p hp
      rw [(mem_filter.mp (mem_filter.mp hp).1).2.2]
    have hr := pool_internal_edges_retained (ownerInteriorPool τ a (S d) e)
      (times (ownerItem a)) z (fun p => times (ownerItem (spokeOwner τ (e p)))) hU i hiQ hrej.1
    rw [←hclock] at hr
    refine ⟨mem_sdiff.mpr ⟨hr,?_⟩,hmod,?_,?_⟩
    · simpa only [A,mem_filter,mem_univ,true_and] using hrej.2
    · rw [hgroup]; exact hpc.1
    · rw [hgroup]; exact hpc.2
  let J := Z ×ˢ (univ : Finset (Fin L))
  let F := fun ad : Fin n × Fin L => D ad.1 ad.2
  have hdis : (J : Set (Fin n × Fin L)).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro i hix hiy
    have h₁ := hD x.1 x.2 i hix
    have h₂ := hD y.1 y.2 i hiy
    have ha : x.1=y.1 := h₁.2.2.2.symm.trans h₂.2.2.2
    have hd : x.2 ≠ y.2 := by intro h; exact hxy (Prod.ext ha h)
    exact disjoint_left.mp (hS hd) h₁.2.2.1 h₂.2.2.1
  have hsub : J.biUnion F ⊆ internalSelected (T\A) blocks := by
    intro i hi
    obtain ⟨ad,had,hiD⟩ := mem_biUnion.mp hi
    have ha : ad.1 ∈ Z := (mem_product.mp had).1
    have hh := hD ad.1 ad.2 i hiD
    apply mem_filter.mpr
    refine ⟨hh.1,hh.2.1,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,hh.2.2.2 ▸ ha⟩
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  simpa only [J,F,sum_product] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ActualJointPriorAggregation -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Common-prior assembly for the actual internal joint-credit count.
Every local lower-credit inequality refers to the same complete family,
carrier map, policy run and final output. No-overcount is proved by the
actual grouped geometry, not assumed as an additional stochastic bound. -/
theorem actual_joint_prior_aggregation {α : Type*} [Fintype α] {Ω : Type} {n q M g L : ℕ}
    (policy : TimedPolicy Ω g) (cap : ℕ) (f : α → Objective g) (seed : Ω)
    (times : Fin g → ℝ) (carrier : α → FanEdge (12*(M+1)) → Fin g)
    (ownerItem : Fin n → Fin g) (τ : Equiv.Perm (Fin (n*q)))
    (e : Fin (M+1) ≃ Fin (n*q)) (S : Fin L → Finset (Fin (n*q)))
    (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hgood : ∀ π i, times (carrier π (.inl i))=times (ownerItem (spokeOwner τ (e (groupOf i)))))
    (K err : Fin n → Fin L → α → ℝ) :
    let out := fun π => timedOutput policy cap (f π) seed times
    let Z := fun π => univ.filter (fun a => ownerItem a ∉ out π)
    let D := fun a d π => (poolInternalEdges (isolatedFanPool
      (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) (fun i => times (carrier π (.inr i))))).filter
      (fun i => times (carrier π (.inr i)) < times (ownerItem a) ∧ carrier π (.inr i) ∉ out π)
    let T := fun π => retainedBad (fun x => times (carrier π x))
    let A := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
    let blocks := fun π => univ.filter (fun p => spokeOwner τ (e p) ∈ Z π)
    (∀ a d, uniformAverage (fun π => (if ownerItem a ∈ out π then (0 : ℝ) else 1)*
      (K a d π-((D a d π).card : ℝ))) ≤ uniformAverage (err a d)) →
    uniformAverage (fun π => ∑ a ∈ Z π, ∑ d : Fin L, K a d π)-
      uniformAverage (fun π => ((internalSelected (T π\A π) (blocks π)).card : ℝ)) ≤
      ∑ a : Fin n, ∑ d : Fin L, uniformAverage (err a d) := by
  classical
  dsimp only
  intro hlocal
  let out := fun π => timedOutput policy cap (f π) seed times
  let Z := fun π => univ.filter (fun a => ownerItem a ∉ out π)
  let D := fun a d π => (poolInternalEdges (isolatedFanPool
    (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) (fun i => times (carrier π (.inr i))))).filter
    (fun i => times (carrier π (.inr i)) < times (ownerItem a) ∧ carrier π (.inr i) ∉ out π)
  let T := fun π => retainedBad (fun x => times (carrier π x))
  let A := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
  let blocks := fun π => univ.filter (fun p => spokeOwner τ (e p) ∈ Z π)
  let I := fun π => (internalSelected (T π\A π) (blocks π)).card
  apply joint_prior_credit_aggregation Z K err (fun a d π => (D a d π).card) I
  · intro π
    exact actual_joint_credit_count policy cap (f π) seed times (carrier π) ownerItem τ e S hS (hgood π)
  · intro a d
    have hh := hlocal a d
    simpa only [Z,mem_filter,mem_univ,true_and,ite_not] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ActualFanPriorDeficitScore -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- One actual fan score after both joint-credit assembly and canonical
rank-credit/shared-deficit substitution. The block-count equality is explicit,
and all remaining additive deficits depend only on clocks and finite priors.
No measurable adaptive decisions are required. -/
theorem actual_fan_prior_deficit_score {α : Type*} [Fintype α] {Ω : Type} {n q M g L : ℕ}
    (policy : TimedPolicy Ω g) (cap : ℕ) (f : α → Objective g) (seed : Ω)
    (times : Fin g → ℝ) (carrier : α → FanEdge (12*(M+1)) → Fin g)
    (ownerItem : Fin n → Fin g) (hb : M+1=n*q)
    (t : Fin n → FanTime) (htime : ∀ a, (t a : ℝ)=times (ownerItem a)) (τ : Equiv.Perm (Fin (n*q)))
    (e : Fin (M+1) ≃ Fin (n*q)) (he : e=finCongr hb) (S : Fin L → Finset (Fin (n*q)))
    (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hgood : ∀ π i, carrier π (.inl i)=ownerItem (spokeOwner τ (e (groupOf i))))
    (K err : Fin n → Fin L → α → ℝ) :
    let out := fun π => timedOutput policy cap (f π) seed times
    let Z := fun π => univ.filter (fun a => ownerItem a ∉ out π)
    let D := fun a d π => (poolInternalEdges (isolatedFanPool
      (ownerInteriorPool τ a (S d) e) (times (ownerItem a)) (fun i => times (carrier π (.inr i))))).filter
      (fun i => times (carrier π (.inr i)) < times (ownerItem a) ∧ carrier π (.inr i) ∉ out π)
    let T := fun π => retainedBad (fun x => times (carrier π x))
    let A := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
    let blocks := fun π => univ.filter (fun p => spokeOwner τ (finCongr hb p) ∈ Z π)
    let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
    (∀ a d, uniformAverage (fun π => (if ownerItem a ∈ out π then (0 : ℝ) else 1)*
      (K a d π-((D a d π).card : ℝ))) ≤ uniformAverage (err a d)) →
    uniformAverage (fun π => fanValue (fanCarriedAtoms (carrier π) (out π))) ≤
      uniformAverage (fun π => (12*(M+1) : ℝ)-(T π).card+(T π\A π).card-
        12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)+
        groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π))-
      uniformAverage (fun π => ∑ a ∈ Z π, ∑ d : Fin L, K a d π)+
      ∑ a : Fin n, ∑ d : Fin L, uniformAverage (err a d) := by
  classical
  dsimp only
  intro hlocal
  subst e
  let out := fun π => timedOutput policy cap (f π) seed times
  let Z := fun π => univ.filter (fun a => ownerItem a ∉ out π)
  let T := fun π => retainedBad (fun x => times (carrier π x))
  let A := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
  let blocks := fun π => univ.filter (fun p => spokeOwner τ (finCongr hb p) ∈ Z π)
  let I := fun π => (internalSelected (T π\A π) (blocks π)).card
  let V := fun π => fanValue (fanCarriedAtoms (carrier π) (out π))
  let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
  let B := fun π => (12*(M+1) : ℝ)-(T π).card+(T π\A π).card-
    12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)+
    groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π)
  have hj := actual_joint_prior_aggregation policy cap f seed times carrier ownerItem τ (finCongr hb) S hS
    (fun π i => congrArg times (hgood π i)) K err hlocal
  change uniformAverage (fun π => ∑ a ∈ Z π, ∑ d : Fin L, K a d π)-
    uniformAverage (fun π => (I π : ℝ)) ≤ ∑ a : Fin n, ∑ d : Fin L, uniformAverage (err a d) at hj
  have hpoint (π : α) : V π ≤ B π-(I π : ℝ) := by
    have hh := grouped_carried_deficit_score_transport hb τ t (fun i => times (carrier π (.inr i)))
      (carrier π) ownerItem (hgood π) (out π)
    dsimp only at hh
    have hclock : Sum.elim (fun i => (t (spokeOwner τ (Fin.cast hb (groupOf i))) : ℝ))
        (fun i => times (carrier π (.inr i)))=(fun x => times (carrier π x)) := by
      funext x
      cases x with
      | inl i => simpa only [Sum.elim_inl,hgood,htime,finCongr_apply]
      | inr i => rfl
    rw [hclock] at hh
    push_cast at hh
    have hd : T π\((T π).filter (fun i => carrier π (.inr i) ∈ out π))=T π\A π := by
      ext i
      simp only [A,mem_sdiff,mem_filter,mem_univ,true_and]
      tauto
    change _ ≤ (12*(M+1) : ℝ)-(T π).card+
      (T π\((T π).filter (fun i => carrier π (.inr i) ∈ out π))).card-
      12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)-
      (internalSelected (T π\((T π).filter (fun i => carrier π (.inr i) ∈ out π))) (blocks π)).card+
      groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π) at hh
    rw [hd] at hh
    dsimp only [V,B,I]
    linarith
  have hv := uniformAverage_mono hpoint
  rw [uniformAverage_sub] at hv
  change uniformAverage V ≤ uniformAverage B-
    uniformAverage (fun π => ∑ a ∈ Z π, ∑ d : Fin L, K a d π)+
      ∑ a : Fin n, ∑ d : Fin L, uniformAverage (err a d)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedRoleRetention -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The isolated pool is unchanged by the internal reassignment used in
conditional sampling. This explicitly handles its dependence on the outer
placement, instead of treating a random pool as fixed without justification. -/
theorem isolated_role_pool_fixed {M n ν : ℕ} (times : Fin n → ℝ)
    (item : Fin ν → Fin n) (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Function.Injective role) (π ρ : Equiv.Perm (Fin ν))
    (P : Finset (Fin M)) (s : ℝ)
    (hfix : ∀ r ∈ (univ.image role) \
      (poolInternalEdges (isolatedFanPool P s (fun i => times (item (π.symm (role i)))))).image role,
      ρ r=r) :
    isolatedFanPool P s (fun i => times (item ((ρ*π).symm (role i)))) =
      isolatedFanPool P s (fun i => times (item (π.symm (role i)))) := by
  classical
  apply isolatedFanPool_boundary_congr
  intro p
  have hnot := pool_internal_not_boundary
    (isolatedFanPool P s (fun i => times (item (π.symm (role i))))) p
  have hfixed : ρ (role (blockBoundary p))=role (blockBoundary p) := by
    apply hfix
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    simpa only [mem_image,hinj.eq_iff,exists_eq_right] using hnot
  have hh : ρ.symm (role (blockBoundary p))=role (blockBoundary p) := by
    calc _=ρ.symm (ρ (role (blockBoundary p))) := congrArg ρ.symm hfixed.symm
         _=role (blockBoundary p) := ρ.symm_apply_apply _
  change times (item (π.symm (ρ.symm (role (blockBoundary p))))) = _
  rw [hh]

/-- Every counted early rejected internal role is an actual retained fan
edge whose carrier the actual policy rejected. This is the concrete incidence
premise used when summing one-owner credits into `I_Z^-`. -/
theorem isolated_rejected_pool_retained {Ω : Type} {M n ν : ℕ}
    (policy : TimedPolicy Ω n) (cap : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (history : List (Fin n)) (item : Fin ν → Fin n)
    (role : Fin (12*(M+1)) → Fin ν) (π : Equiv.Perm (Fin ν))
    (P : Finset (Fin M)) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ isolatedFanPool P s (fun i => times (item (π.symm (role i)))), U p.castSucc=s)
    (f : Objective n) (i : Fin (12*(M+1)))
    (hi : i ∈ (poolInternalEdges (isolatedFanPool P s (fun i => times (item (π.symm (role i)))))).filter
      (fun i => π.symm (role i) ∈ fanPrefixRejectedSlots policy cap seed times history item f)) :
    i ∈ retainedBad (blockClocks U (fun i => times (item (π.symm (role i))))) ∧
      item (π.symm (role i)) ∉ (timedRunList policy cap f seed times history).accepted ∧
      i.val%12 ≠ 0 := by
  classical
  have hiQ := (mem_filter.mp hi).1
  have hiZ := (mem_filter.mp hi).2
  have hrejected : item (π.symm (role i)) ∈ history.toFinset ∧
      item (π.symm (role i)) ∉ (timedRunList policy cap f seed times history).accepted :=
    (mem_filter.mp hiZ).2
  refine ⟨pool_internal_edges_retained P s _ U hU i hiQ (hpast _ hrejected.1),hrejected.2,?_⟩
  obtain ⟨_,_,_,hm⟩ := pool_internal_edges_group _ i hiQ
  exact hm

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedRoleSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The carrier-role sample counts exactly the corresponding internal fan
edges whose carriers belong to the chosen slot set. -/
theorem fan_role_sample_card {R ν : ℕ} (role : Fin R → Fin ν)
    (hinj : Function.Injective role) (π : Equiv.Perm (Fin ν))
    (B : Finset (Fin R)) (S : Finset (Fin ν)) :
    (((B.image role).image π.symm ∩ S).card : ℝ) =
      ((B.filter (fun i => π.symm (role i) ∈ S)).card : ℝ) := by
  classical
  have he : (B.image role).image π.symm ∩ S =
      (B.filter (fun i => π.symm (role i) ∈ S)).image (fun i => π.symm (role i)) := by
    ext r
    simp only [mem_inter,mem_image,mem_filter]
    aesop
  have hi : Function.Injective (fun i => π.symm (role i)) := π.symm.injective.comp hinj
  rw [he,card_image_of_injective _ hi]

/-- Finite sampling for actual policy rejections before an isolated pool's
owner. The owner selection may depend arbitrarily on the internal sample.
Only the named generic W2 finite-permutation law is assumed. In particular,
full history invariance is proved from fan geometry, not a hypothesis.
The pool and boundary clocks are fixed by the outer placement π. This is a
conditional law; integrating the outer placement remains a separate step. -/
theorem isolated_role_sampling (sampling : TransferInternalPoolSampling)
    {Ω : Type} {M n ν : ℕ} (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (good : Fin (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Function.Injective role)
    (π : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (s : ℝ)
    (U : Fin (M+1) → ℝ) (hgood : ∀ i, times (good i)=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ isolatedFanPool P s (fun i => times (item (π.symm (role i)))), s ≤ U p.castSucc)
    (hpool : (isolatedFanPool P s (fun i => times (item (π.symm (role i))))).Nonempty)
    (w : ℝ) (other : Objective n) :
    let pool := isolatedFanPool P s (fun i => times (item (π.symm (role i))))
    let Q := poolInternalEdges pool
    let F := fun σ S => other S+w*fanValue (fanCarriedAtoms (fanRoleCarrier good item role σ) S)
    let Z := fun σ => fanPrefixRejectedSlots policy cap seed times history item (F σ)
    ∃ p : ℕ, ∃ twist : Equiv.Perm (Fin p) → Equiv.Perm (Fin ν),
      (∀ ρ r, r ∈ univ.image role \ Q.image role → twist ρ r=r) ∧
      ∀ select : Equiv.Perm (Fin p) → ℝ, (∀ ρ, 0 ≤ select ρ ∧ select ρ ≤ 1) →
        permutationAverage (fun ρ => select ρ *
          (((Z (twist ρ*π)).card : ℝ)/ν -
            ((Q.filter (fun i => (twist ρ*π).symm (role i) ∈ Z (twist ρ*π))).card : ℝ)/
              (11*pool.card))) ≤
          (12*(M+1) : ℝ)/ν + 1/Real.sqrt (11*pool.card) := by
  classical
  dsimp only
  let pool := isolatedFanPool P s (fun i => times (item (π.symm (role i))))
  let Q := poolInternalEdges pool
  let B := (univ : Finset (Fin (12*(M+1)))).image role
  let F := fun σ S => other S+w*fanValue (fanCarriedAtoms (fanRoleCarrier good item role σ) S)
  let Z := fun σ => fanPrefixRejectedSlots policy cap seed times history item (F σ)
  have hQcard : Q.card=11*pool.card := pool_internal_edges_card pool
  have hQ : (Q.image role).Nonempty := by
    apply Nonempty.image
    apply card_pos.mp
    rw [hQcard]
    exact Nat.mul_pos (by omega) (card_pos.mpr hpool)
  obtain ⟨p,twist,hfix,hlaw⟩ := sampling ν B (Q.image role) hQ
  refine ⟨p,twist,hfix,?_⟩
  intro select hs
  have hhist (ρ : Equiv.Perm (Fin p)) := isolated_role_history policy cap seed times history
    good item role hinj π (twist ρ) P s U hgood hpast hU (hfix ρ) w other
  have hZ (ρ : Equiv.Perm (Fin p)) : Z (twist ρ*π)=Z π := by
    unfold Z fanPrefixRejectedSlots F
    rw [hhist ρ]
  have hh := hlaw π (Z π) select hs
  have hBcard : B.card=12*(M+1) := by
    dsimp only [B]
    rw [card_image_of_injective _ hinj]
    simp
  have hrolecard : (Q.image role).card=11*pool.card := by
    rw [card_image_of_injective _ hinj,hQcard]
  simp_rw [fan_role_sample_card role hinj] at hh
  rw [hBcard,hrolecard] at hh
  push_cast at hh
  change permutationAverage (fun ρ => select ρ *
    (((Z (twist ρ*π)).card : ℝ)/ν -
      ((Q.filter (fun i => (twist ρ*π).symm (role i) ∈ Z (twist ρ*π))).card : ℝ)/
        (11*pool.card))) ≤ (12*(M+1) : ℝ)/ν+1/Real.sqrt (11*pool.card)
  simp_rw [hZ]
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolKernel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The finite slot assignment of the boundary roles, on which the isolated
pool depends. Internal roles and dummy slots are not revealed here. -/
noncomputable def boundarySlots {M ν : ℕ} (role : Fin (12*(M+1)) → Fin ν)
    (π : Equiv.Perm (Fin ν)) : Fin (M+1) → Fin ν := fun p => π.symm (role (blockBoundary p))

noncomputable def isolatedPoolFromSlots {M ν : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (a : Fin ν → ℝ) (c : Fin (M+1) → Fin ν) : Finset (Fin M) := by
  classical
  exact P.filter (fun p => s < a (c p.castSucc) ∧ s < a (c p.succ))

lemma isolatedPoolFromSlots_actual {M ν : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (a : Fin ν → ℝ) (role : Fin (12*(M+1)) → Fin ν) (π : Equiv.Perm (Fin ν)) :
    isolatedPoolFromSlots P s a (boundarySlots role π) =
      isolatedFanPool P s (fun i => a (π.symm (role i))) := rfl

/-- Generic internal sampling data; its existence follows from the exact W2
finite pool law. Empty pools are permitted and use the identity kernel. -/
structure InternalPoolKernel (ν : ℕ) (B Q : Finset (Fin ν)) where
  population : ℕ
  twist : Equiv.Perm (Fin population) → Equiv.Perm (Fin ν)
  fixed : ∀ ρ r, r ∈ B\Q → twist ρ r=r
  sampling : Q.Nonempty → ∀ (π : Equiv.Perm (Fin ν)) (S : Finset (Fin ν))
    (select : Equiv.Perm (Fin population) → ℝ),
    (∀ ρ, 0 ≤ select ρ ∧ select ρ ≤ 1) →
    permutationAverage (fun ρ => select ρ*((S.card : ℝ)/ν-
      ((Q.image (twist ρ*π).symm ∩ S).card : ℝ)/Q.card)) ≤
      (B.card : ℝ)/ν+1/Real.sqrt (Q.card : ℝ)

noncomputable def internalPoolKernel (sampling : TransferInternalPoolSampling)
    (ν : ℕ) (B Q : Finset (Fin ν)) : InternalPoolKernel ν B Q := by
  classical
  by_cases hQ : Q.Nonempty
  · let p := Classical.choose (sampling ν B Q hQ)
    let twist := Classical.choose (Classical.choose_spec (sampling ν B Q hQ))
    have hh := Classical.choose_spec (Classical.choose_spec (sampling ν B Q hQ))
    exact ⟨p,twist,hh.1,fun _ => hh.2⟩
  · exact ⟨0,(fun _ => 1),(by intro ρ r hr; rfl),(fun h => (hQ h).elim)⟩

/-- Every internal pool kernel preserves all boundary slots, for every
outer placement, even when its designated pool was chosen using different
boundary data. This is the exact invariance needed for conditional averaging. -/
theorem pool_kernel_boundary_fixed {M ν : ℕ} (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Function.Injective role) (P : Finset (Fin M))
    (K : InternalPoolKernel ν (univ.image role) ((poolInternalEdges P).image role))
    (ρ : Equiv.Perm (Fin K.population)) (π : Equiv.Perm (Fin ν)) :
    boundarySlots role (K.twist ρ*π)=boundarySlots role π := by
  classical
  funext p
  have hfixed : K.twist ρ (role (blockBoundary p))=role (blockBoundary p) := by
    apply K.fixed
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,mem_univ _,rfl⟩,?_⟩
    simpa only [mem_image,hinj.eq_iff,exists_eq_right] using pool_internal_not_boundary P p
  have hh : (K.twist ρ).symm (role (blockBoundary p))=role (blockBoundary p) := by
    calc _=(K.twist ρ).symm (K.twist ρ (role (blockBoundary p))) := congrArg (K.twist ρ).symm hfixed.symm
         _=role (blockBoundary p) := (K.twist ρ).symm_apply_apply _
  change π.symm ((K.twist ρ).symm (role (blockBoundary p)))=π.symm (role (blockBoundary p))
  rw [hh]

/-- The conditional pool resampling used by isolated-block credit preserves
the whole outer uniform prior, despite the pool's dependence on boundary
slots. This completes the finite conditioning identity needed for that step. -/
theorem isolated_pool_kernel_average {M ν : ℕ} (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Function.Injective role) (P : Finset (Fin M)) (s : ℝ) (a : Fin ν → ℝ)
    (K : ∀ c : Fin (M+1) → Fin ν, InternalPoolKernel ν (univ.image role)
      ((poolInternalEdges (isolatedPoolFromSlots P s a c)).image role))
    (f : Equiv.Perm (Fin ν) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (K (boundarySlots role π)).population) =>
        f ((K (boundarySlots role π)).twist ρ*π))) = permutationAverage f :=
  permutationAverage_conditional_symmetrize (boundarySlots role) (fun c => (K c).population)
    (fun c => (K c).twist) (fun c ρ π => pool_kernel_boundary_fixed role hinj _ (K c) ρ π) f

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedPoolKernel -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Revealed slots for variable boundary roles. Boundaries outside the class
are fixed and are recorded as none. -/
noncomputable def partialBoundarySlots {M ν : ℕ} (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (π : Equiv.Perm (Fin ν)) :
    Fin (M+1) → Option (Fin ν) := by
  classical
  exact fun p => if blockBoundary p ∈ B then some (π.symm (role (blockBoundary p))) else none

noncomputable def partialPoolFromSlots {M ν : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (a : Fin ν → ℝ) (v : Fin (12*(M+1)) → ℝ) (c : Fin (M+1) → Option (Fin ν)) : Finset (Fin M) := by
  classical
  exact P.filter (fun p => s < (c p.castSucc).elim (v (blockBoundary p.castSucc)) a ∧
    s < (c p.succ).elim (v (blockBoundary p.succ)) a)

lemma partial_pool_from_slots_actual {M ν : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (a : Fin ν → ℝ) (v : Fin (12*(M+1)) → ℝ) (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (π : Equiv.Perm (Fin ν)) :
    partialPoolFromSlots P s a v (partialBoundarySlots B role π) =
      isolatedFanPool P s (fun i => if i ∈ B then a (π.symm (role i)) else v i) := by
  classical
  ext p
  unfold partialPoolFromSlots isolatedFanPool
  rw [mem_filter,mem_filter]
  change (p ∈ P ∧ s < (partialBoundarySlots B role π p.castSucc).elim (v (blockBoundary p.castSucc)) a ∧
    s < (partialBoundarySlots B role π p.succ).elim (v (blockBoundary p.succ)) a) ↔
    (p ∈ P ∧ s < (if blockBoundary p.castSucc ∈ B then a (π.symm (role (blockBoundary p.castSucc))) else v (blockBoundary p.castSucc)) ∧
    s < (if blockBoundary p.succ ∈ B then a (π.symm (role (blockBoundary p.succ))) else v (blockBoundary p.succ)))
  by_cases h₁ : blockBoundary p.castSucc ∈ B <;> by_cases h₂ : blockBoundary p.succ ∈ B <;>
    simp [partialBoundarySlots,h₁,h₂]

/-- Internal resampling preserves every variable boundary assignment and
leaves the fixed outside-class boundaries untouched. -/
theorem partial_pool_kernel_boundary_fixed {M ν : ℕ}
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Set.InjOn role (B : Set _)) (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B)
    (K : InternalPoolKernel ν (B.image role) ((poolInternalEdges P).image role))
    (ρ : Equiv.Perm (Fin K.population)) (π : Equiv.Perm (Fin ν)) :
    partialBoundarySlots B role (K.twist ρ*π)=partialBoundarySlots B role π := by
  classical
  funext p
  by_cases hp : blockBoundary p ∈ B
  · have hfixed : K.twist ρ (role (blockBoundary p))=role (blockBoundary p) := by
      apply K.fixed
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨_,hp,rfl⟩,?_⟩
      intro h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      have heq : i=blockBoundary p := hinj (hPB hi) hp he
      exact pool_internal_not_boundary P p (heq ▸ hi)
    have hh : (K.twist ρ).symm (role (blockBoundary p))=role (blockBoundary p) := by
      calc _=(K.twist ρ).symm (K.twist ρ (role (blockBoundary p))) := congrArg (K.twist ρ).symm hfixed.symm
           _=role (blockBoundary p) := (K.twist ρ).symm_apply_apply _
    simp only [partialBoundarySlots,if_pos hp]
    change some (π.symm ((K.twist ρ).symm (role (blockBoundary p))))=some (π.symm (role (blockBoundary p)))
    rw [hh]
  · simp [partialBoundarySlots,hp]

/-- Conditional resampling remains measure preserving in the class-restricted
model, including class-end blocks whose right boundary has a fixed carrier. -/
theorem partial_isolated_pool_kernel_average {M ν : ℕ}
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin ν)
    (hinj : Set.InjOn role (B : Set _)) (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B)
    (s : ℝ) (a : Fin ν → ℝ) (v : Fin (12*(M+1)) → ℝ)
    (K : ∀ c : Fin (M+1) → Option (Fin ν), InternalPoolKernel ν (B.image role)
      ((poolInternalEdges (partialPoolFromSlots P s a v c)).image role))
    (f : Equiv.Perm (Fin ν) → ℝ) :
    permutationAverage (fun π => permutationAverage
      (fun ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population) =>
        f ((K (partialBoundarySlots B role π)).twist ρ*π))) = permutationAverage f :=
  permutationAverage_conditional_symmetrize (partialBoundarySlots B role) (fun c => (K c).population)
    (fun c => (K c).twist) (fun c ρ π => partial_pool_kernel_boundary_fixed B role hinj _
      ((poolInternalEdges_mono (filter_subset _ P)).trans hPB) (K c) ρ π) f

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialRoleSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exact sample count under injectivity only on the sampled edge set. -/
lemma fan_role_sample_card_injOn {R ν : ℕ} (role : Fin R → Fin ν)
    (B : Finset (Fin R)) (hinj : Set.InjOn role (B : Set _))
    (π : Equiv.Perm (Fin ν)) (S : Finset (Fin ν)) :
    (((B.image role).image π.symm ∩ S).card : ℝ) =
      ((B.filter (fun i => π.symm (role i) ∈ S)).card : ℝ) := by
  classical
  have he : (B.image role).image π.symm ∩ S =
      (B.filter (fun i => π.symm (role i) ∈ S)).image (fun i => π.symm (role i)) := by
    ext r
    simp only [mem_inter,mem_image,mem_filter]
    aesop
  rw [he]
  have hi : Set.InjOn (fun i => π.symm (role i))
      (B.filter (fun i => π.symm (role i) ∈ S) : Set _) := by
    intro x hx y hy h
    exact hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (π.symm.injective h)
  rw [card_image_of_injOn hi]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SelectedPoolSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Adaptive selection does not enlarge the expected absolute-error charge
for an isolated pool. The sample I and rejected population S are fixed before
the uniform permutation; the owner's final decision may inspect everything. -/
theorem selected_pool_sampling {p : ℕ} (hp : 0 < p) (I S : Finset (Fin p))
    (select : Equiv.Perm (Fin p) → ℝ) (hs : ∀ π, 0 ≤ select π ∧ select π ≤ 1) :
    permutationAverage (fun π => select π*((I.card : ℝ)*((S.card : ℝ)/p)-
      (I.filter (fun i => π i ∈ S)).card)) ≤ Real.sqrt I.card := by
  apply (permutationAverage_mono ?_).trans (permutation_subset_count_error hp I S)
  intro π
  let x := (I.card : ℝ)*((S.card : ℝ)/p)-(I.filter (fun i => π i ∈ S)).card
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self x) (hs π).1
  have h₂ := mul_le_mul_of_nonneg_right (hs π).2 (abs_nonneg x)
  change select π*x ≤ _
  rw [abs_sub_comm]
  exact h₁.trans (by simpa [x] using h₂)

/-- The population correction for previously occupied carrier roles. This
is the generic excluded-carrier correction used in `bu3:joint`; no fan event
or online-information assertion is hidden in the hypotheses. -/
lemma excluded_carrier_fraction {p ν a b c : ℕ} (hp : 0 < p) (hpν : p ≤ ν)
    (ha : a=c+b) (hb : b ≤ ν-p) :
    (a : ℝ)/ν-(c : ℝ)/p ≤ ((ν-p : ℕ) : ℝ)/ν := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hp.trans_le hpν
  have hsum : (p : ℝ)+((ν-p : ℕ) : ℝ) = ν := by exact_mod_cast Nat.add_sub_of_le hpν
  have haR : (a : ℝ)=c+b := by exact_mod_cast ha
  have hbR : (b : ℝ) ≤ (ν-p : ℕ) := by exact_mod_cast hb
  have hcR : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  apply (sub_le_iff_le_add).mpr
  apply (div_le_iff₀ hνR).mpr
  have hd : 0 ≤ (c : ℝ)/p := div_nonneg hcR hpR.le
  have hmul := mul_nonneg hd (Nat.cast_nonneg (ν-p) : (0 : ℝ) ≤ (ν-p : ℕ))
  have he : (((ν-p : ℕ) : ℝ)/ν+(c : ℝ)/p)*ν = ((ν-p : ℕ) : ℝ)+c+((c : ℝ)/p)*(ν-p : ℕ) := by
    rw [← hsum]
    field_simp
    <;> ring
  rw [he]
  linarith

/-- Finite isolated-pool sampling with arbitrary adaptive selection and
excluded carriers. A pool of K internal edges loses at most √K plus K times
the excluded fraction. The fixed population is the set rejected before the
owner under the invisible-prefix oracle. -/
theorem selected_pool_sampling_exclusions {p ν : ℕ} (hp : 0 < p) (hpν : p ≤ ν)
    (I S : Finset (Fin p)) (a b : ℕ) (ha : a=S.card+b) (hb : b ≤ ν-p)
    (select : Equiv.Perm (Fin p) → ℝ) (hs : ∀ π, 0 ≤ select π ∧ select π ≤ 1) :
    permutationAverage (fun π => select π*((I.card : ℝ)*((a : ℝ)/ν)-
      (I.filter (fun i => π i ∈ S)).card)) ≤
      (I.card : ℝ)*((ν-p : ℕ) : ℝ)/ν+Real.sqrt I.card := by
  have hbase := excluded_carrier_fraction hp hpν ha hb
  have hI := Nat.cast_nonneg I.card (α := ℝ)
  have herr := mul_le_mul_of_nonneg_left hbase hI
  have hc : 0 ≤ (I.card : ℝ)*((ν-p : ℕ) : ℝ)/ν := by positivity
  have hpoint (π : Equiv.Perm (Fin p)) :
      select π*((I.card : ℝ)*((a : ℝ)/ν)-(I.filter (fun i => π i ∈ S)).card) ≤
      (I.card : ℝ)*((ν-p : ℕ) : ℝ)/ν+
      select π*((I.card : ℝ)*((S.card : ℝ)/p)-(I.filter (fun i => π i ∈ S)).card) := by
    have h₁ := mul_le_mul_of_nonneg_left herr (hs π).1
    have h₂ := mul_le_mul_of_nonneg_right (hs π).2 hc
    simp only [mul_div_assoc] at h₂ ⊢
    nlinarith
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add,permutationAverage_const] at hh
  have he := selected_pool_sampling hp I S select hs
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.CenteredSamplingCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Convert a selected sampling-fraction estimate to an unnormalized credit
with any prescribed population center. The population-replacement loss is
absolute error, so the result can be integrated without measurable policy
selections after the whole-objective terms are combined. -/
theorem centered_sampling_credit {p : ℕ} (K A δ : ℝ) (hK : 0 < K)
    (select density hits : Equiv.Perm (Fin p) → ℝ)
    (hs : ∀ ρ, 0 ≤ select ρ ∧ select ρ ≤ 1)
    (hd : ∀ ρ, 0 ≤ density ρ ∧ density ρ ≤ 1)
    (hfrac : permutationAverage (fun ρ => select ρ*(density ρ-hits ρ/K)) ≤ δ+1/Real.sqrt K) :
    permutationAverage (fun ρ => select ρ*(A*density ρ-hits ρ)) ≤
      |K-A|+Real.sqrt K+K*δ := by
  have hp (ρ : Equiv.Perm (Fin p)) :
      select ρ*(A*density ρ-hits ρ) ≤ K*(select ρ*(density ρ-hits ρ/K))+|K-A| := by
    have hprod0 : 0 ≤ select ρ*density ρ := mul_nonneg (hs ρ).1 (hd ρ).1
    have hprod1 : select ρ*density ρ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hd ρ).2 (hs ρ).1).trans (by simpa using (hs ρ).2)
    have herr : (select ρ*density ρ)*(A-K) ≤ |K-A| := by
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (le_abs_self (A-K)) hprod0).trans
        (mul_le_of_le_one_left (abs_nonneg _) hprod1)
    have he : select ρ*(A*density ρ-hits ρ) =
        K*(select ρ*(density ρ-hits ρ/K))+(select ρ*density ρ)*(A-K) := by
      field_simp [hK.ne']
      <;> ring
    rw [he]
    linarith
  have hh := permutationAverage_mono hp
  rw [permutationAverage_add,permutationAverage_mul,permutationAverage_const] at hh
  have hscaled := mul_le_mul_of_nonneg_left hfrac hK.le
  have hsqrt : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK).ne'
  have he : K*(1/Real.sqrt K)=Real.sqrt K := by
    rw [mul_one_div]
    apply (div_eq_iff hsqrt).mpr
    nlinarith [Real.sq_sqrt hK.le]
  rw [mul_add,he] at hscaled
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedKernelCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The actual-policy credit bound for a prescribed internal sampling kernel.
This class-restricted version fixes all outside-class carriers and requires
role injectivity only within B. The kernel is fixed by boundary data. Empty pools and adaptive owner selections are both included. -/
theorem partial_isolated_role_kernel_credit
    {Ω : Type} {M n ν : ℕ} (hνnat : 0 < ν) (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (π : Equiv.Perm (Fin ν)) (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (s : ℝ)
    (U : Fin (M+1) → ℝ) (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))), s ≤ U p.castSucc)
    (w : ℝ) (other : Objective n) (A : ℝ)
    (K : InternalPoolKernel ν (B.image role)
      ((poolInternalEdges (isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))))).image role)) :
    let pool := isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    let Q := poolInternalEdges pool
    let F := fun σ S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role σ) S)
    let Z := fun σ => fanPrefixRejectedSlots policy cap seed times history item (F σ)
    ∀ select : Equiv.Perm (Fin K.population) → ℝ, (∀ ρ, 0 ≤ select ρ ∧ select ρ ≤ 1) →
        permutationAverage (fun ρ => select ρ *
          (A*((Z (K.twist ρ*π)).card : ℝ)/ν -
            ((Q.filter (fun i => (K.twist ρ*π).symm (role i) ∈ Z (K.twist ρ*π))).card : ℝ))) ≤
          |(11*pool.card : ℝ)-A|+Real.sqrt (11*pool.card)+(11*pool.card : ℝ)*((B.card : ℝ)/ν) := by
  classical
  dsimp only
  intro select hs
  let pool := isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
  let Q := poolInternalEdges pool
  let F := fun σ S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role σ) S)
  let Z := fun σ => fanPrefixRejectedSlots policy cap seed times history item (F σ)
  have hν : (0 : ℝ) < ν := by exact_mod_cast hνnat
  have hQB : Q ⊆ B := (poolInternalEdges_mono (filter_subset _ P)).trans hPB
  have hd (σ : Equiv.Perm (Fin ν)) : 0 ≤ ((Z σ).card : ℝ)/ν ∧ ((Z σ).card : ℝ)/ν ≤ 1 := by
    refine ⟨by positivity,(div_le_one hν).mpr ?_⟩
    have hh : (Z σ).card ≤ ν := by simpa using card_le_univ (Z σ)
    exact_mod_cast hh
  by_cases hpool : pool.Nonempty
  · have hQcard : Q.card=11*pool.card := pool_internal_edges_card pool
    have hQ : (Q.image role).Nonempty := by
      apply Nonempty.image
      apply card_pos.mp
      rw [hQcard]
      exact Nat.mul_pos (by omega) (card_pos.mpr hpool)
    have hhist (ρ : Equiv.Perm (Fin K.population)) := partial_isolated_role_history policy cap seed times history
      base item B role hinj π (K.twist ρ) P hPB s U hgood hpast hU (K.fixed ρ) w other
    have hZ (ρ : Equiv.Perm (Fin K.population)) : Z (K.twist ρ*π)=Z π := by
      unfold Z fanPrefixRejectedSlots F
      rw [hhist ρ]
    have hlaw := K.sampling hQ π (Z π) select hs
    have hBcard : (B.image role).card=B.card := card_image_of_injOn hinj
    have hrolecard : (Q.image role).card=11*pool.card := by
      rw [card_image_of_injOn (hinj.mono hQB),hQcard]
    change permutationAverage (fun ρ => select ρ*((Z π).card/(ν : ℝ)-
      (((Q.image role).image (K.twist ρ*π).symm ∩ Z π).card : ℝ)/(Q.image role).card)) ≤
      ((B.image role).card : ℝ)/ν+
        1/Real.sqrt ((Q.image role).card : ℝ) at hlaw
    simp_rw [fan_role_sample_card_injOn role Q (hinj.mono hQB)] at hlaw
    rw [hBcard,hrolecard] at hlaw
    push_cast at hlaw
    have hfrac : permutationAverage (fun ρ => select ρ*(((Z (K.twist ρ*π)).card : ℝ)/ν-
        ((Q.filter (fun i => (K.twist ρ*π).symm (role i) ∈ Z (K.twist ρ*π))).card : ℝ)/(11*pool.card))) ≤
        (B.card : ℝ)/ν+1/Real.sqrt (11*pool.card) := by
      simpa only [hZ] using hlaw
    have hK : (0 : ℝ) < 11*pool.card := by
      have hp : 0 < pool.card := card_pos.mpr hpool
      positivity
    have hh := centered_sampling_credit (11*pool.card) A ((B.card : ℝ)/ν) hK select
      (fun ρ => ((Z (K.twist ρ*π)).card : ℝ)/ν)
      (fun ρ => ((Q.filter (fun i => (K.twist ρ*π).symm (role i) ∈ Z (K.twist ρ*π))).card : ℝ))
      hs (fun ρ => hd (K.twist ρ*π)) hfrac
    simpa only [mul_div_assoc] using hh
  · have hempty : pool=∅ := not_nonempty_iff_eq_empty.mp hpool
    have hQ : Q=∅ := by simp [Q,poolInternalEdges,hempty]
    change permutationAverage (fun ρ : Equiv.Perm (Fin K.population) => select ρ *
      (A*((Z (K.twist ρ*π)).card : ℝ)/ν -
        ((Q.filter (fun i => (K.twist ρ*π).symm (role i) ∈ Z (K.twist ρ*π))).card : ℝ))) ≤
      |(11*pool.card : ℝ)-A|+Real.sqrt (11*pool.card)+(11*pool.card : ℝ)*((B.card : ℝ)/ν)
    simp only [hQ,filter_empty,card_empty,Nat.cast_zero,sub_zero,hempty,mul_zero,zero_sub,
      abs_neg,Real.sqrt_zero,add_zero,zero_mul]
    have hp (ρ : Equiv.Perm (Fin K.population)) : select ρ*(A*((Z (K.twist ρ*π)).card : ℝ)/ν) ≤ |A| := by
      have hprod0 : 0 ≤ select ρ*(((Z (K.twist ρ*π)).card : ℝ)/ν) := mul_nonneg (hs ρ).1 (hd _).1
      have hprod1 : select ρ*(((Z (K.twist ρ*π)).card : ℝ)/ν) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (hd _).2 (hs ρ).1).trans (by simpa using (hs ρ).2)
      have hh := (mul_le_mul_of_nonneg_left (le_abs_self A) hprod0).trans
        (mul_le_of_le_one_left (abs_nonneg A) hprod1)
      convert hh using 1 <;> ring
    simpa using permutationAverage_mono hp

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedPriorCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- Class-restricted actual-policy isolated-pool credit averaged over the outer uniform
role prior. Outside-class carriers are fixed. The internal pool is chosen from variable boundary slots; conditional
symmetrization is proved explicitly. The remaining error depends only on
pool size and the carrier population, with no policy-measurability premise.
The only external hypothesis is the exact generic W2 internal pool law. -/
theorem partial_isolated_role_prior_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {M n ν : ℕ} (hνnat : 0 < ν) (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ P, s ≤ U p.castSucc) (w : ℝ) (other : Objective n) (A : ℝ)
    (select : Equiv.Perm (Fin ν) → ℝ) (hs : ∀ π, 0 ≤ select π ∧ select π ≤ 1) :
    let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    let Q : Equiv.Perm (Fin ν) → Finset (Fin (12*(M+1))) := fun π => poolInternalEdges (pool π)
    let F : Equiv.Perm (Fin ν) → Objective n := fun π S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
    let Z : Equiv.Perm (Fin ν) → Finset (Fin ν) := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
    permutationAverage (fun π => select π*(A*((Z π).card : ℝ)/ν-
      (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ))) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν)) := by
  classical
  dsimp only
  let a := fun j => times (item j)
  let v := fun i => times (base (.inr i))
  let pool := fun (π : Equiv.Perm (Fin ν)) => partialPoolFromSlots P s a v (partialBoundarySlots B role π)
  have hactual (π : Equiv.Perm (Fin ν)) : pool π =
      isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))) := by
    rw [show pool π=partialPoolFromSlots P s a v (partialBoundarySlots B role π) from rfl,
      partial_pool_from_slots_actual]
    congr 1
    funext i
    by_cases hi : i ∈ B <;> simp [fanPartialRoleCarrier,a,v,hi]
  let Q : Equiv.Perm (Fin ν) → Finset (Fin (12*(M+1))) := fun π => poolInternalEdges (pool π)
  let F : Equiv.Perm (Fin ν) → Objective n := fun π S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
  let Z : Equiv.Perm (Fin ν) → Finset (Fin ν) := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
  let f : Equiv.Perm (Fin ν) → ℝ := fun π => select π*(A*((Z π).card : ℝ)/ν-
    (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ))
  let err : Equiv.Perm (Fin ν) → ℝ := fun π => |(11*(pool π).card : ℝ)-A|+
    Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν)
  let K : ∀ c : Fin (M+1) → Option (Fin ν), InternalPoolKernel ν (B.image role)
    ((poolInternalEdges (partialPoolFromSlots P s a v c)).image role) := fun c => internalPoolKernel sampling ν (B.image role)
    ((poolInternalEdges (partialPoolFromSlots P s a v c)).image role)
  have hpool (π : Equiv.Perm (Fin ν))
      (ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population)) :
      pool ((K (partialBoundarySlots B role π)).twist ρ*π)=pool π := by
    change partialPoolFromSlots P s a v (partialBoundarySlots B role ((K (partialBoundarySlots B role π)).twist ρ*π)) =
      partialPoolFromSlots P s a v (partialBoundarySlots B role π)
    rw [partial_pool_kernel_boundary_fixed B role hinj _
      ((poolInternalEdges_mono (filter_subset _ P)).trans hPB) (K (partialBoundarySlots B role π)) ρ π]
  have hp (π : Equiv.Perm (Fin ν)) : permutationAverage
      (fun ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population) =>
        f ((K (partialBoundarySlots B role π)).twist ρ*π)) ≤ err π := by
    have hUP : ∀ p ∈ isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i))), s ≤ U p.castSucc :=
      fun p hp => hU p (mem_filter.mp hp).1
    have hcredit := partial_isolated_role_kernel_credit hνnat policy cap seed times history base item B role hinj
      π P hPB s U hgood hpast hUP w other A
    rw [←hactual π] at hcredit
    have hh := hcredit (K (partialBoundarySlots B role π))
      (fun ρ => select ((K (partialBoundarySlots B role π)).twist ρ*π)) (fun ρ => hs _)
    change permutationAverage (fun ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population) =>
      select ((K (partialBoundarySlots B role π)).twist ρ*π)*
        (A*((Z ((K (partialBoundarySlots B role π)).twist ρ*π)).card : ℝ)/ν-
          (((Q π).filter (fun i => ((K (partialBoundarySlots B role π)).twist ρ*π).symm (role i) ∈
            Z ((K (partialBoundarySlots B role π)).twist ρ*π))).card : ℝ))) ≤ err π at hh
    have heq : (fun ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population) =>
        f ((K (partialBoundarySlots B role π)).twist ρ*π)) =
      (fun ρ : Equiv.Perm (Fin (K (partialBoundarySlots B role π)).population) =>
        select ((K (partialBoundarySlots B role π)).twist ρ*π)*
          (A*((Z ((K (partialBoundarySlots B role π)).twist ρ*π)).card : ℝ)/ν-
            (((Q π).filter (fun i => ((K (partialBoundarySlots B role π)).twist ρ*π).symm (role i) ∈
              Z ((K (partialBoundarySlots B role π)).twist ρ*π))).card : ℝ))) := by
      funext ρ
      dsimp only [f,Q]
      rw [hpool π ρ]
    rw [heq]
    exact hh
  have hh := permutationAverage_mono hp
  rw [partial_isolated_pool_kernel_average B role hinj P hPB s a v K f] at hh
  dsimp only [f,Q,err] at hh
  simp_rw [hactual] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ExcludedPolicyCarriers -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The rejected fraction in a full carrier population exceeds that in
an injectively embedded remaining population by at most the excluded
fraction. This holds for every selected set, without independence. -/
theorem injected_carrier_fraction {p ν : ℕ} (hp : 0 < p) (inc : Fin p → Fin ν)
    (hinj : Function.Injective inc) (S : Finset (Fin ν)) :
    (S.card : ℝ)/ν-((univ.filter (fun i => inc i ∈ S)).card : ℝ)/p ≤ ((ν-p : ℕ) : ℝ)/ν := by
  classical
  let W := (univ : Finset (Fin p)).image inc
  let T := (univ : Finset (Fin p)).filter (fun i => inc i ∈ S)
  have hpν : p ≤ ν := by simpa using Fintype.card_le_of_injective inc hinj
  have hW : W.card=p := by simp only [W,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
  have he : S ∩ W=T.image inc := by
    ext x
    simp only [W,T,mem_inter,mem_image,mem_filter,mem_univ,true_and]
    aesop
  have hc := card_inter_add_card_sdiff S W
  rw [he,card_image_of_injective _ hinj] at hc
  have hb : (S\W).card ≤ ν-p := by
    have hh : S\W ⊆ (univ : Finset (Fin ν))\W := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have hh' := card_le_card hh
    rw [card_sdiff_of_subset (subset_univ W),card_univ,Fintype.card_fin,hW] at hh'
    exact hh'
  exact excluded_carrier_fraction hp hpν hc.symm hb

/-- The remaining-population correction for the actual policy's strict
prefix rejections. Both populations use the same execution, with no
measurability or independence assumption on its decisions. -/
theorem fan_prefix_rejected_fraction_extension {Ω : Type} {n p ν : ℕ} (hp : 0 < p)
    (P : TimedPolicy Ω n) (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (history : List (Fin n)) (item : Fin p → Fin n) (fullItem : Fin ν → Fin n)
    (inc : Fin p → Fin ν) (hinj : Function.Injective inc) (hitem : ∀ i, item i=fullItem (inc i)) :
    ((fanPrefixRejectedSlots P cap seed times history fullItem f).card : ℝ)/ν-
      ((fanPrefixRejectedSlots P cap seed times history item f).card : ℝ)/p ≤ ((ν-p : ℕ) : ℝ)/ν := by
  classical
  have he : univ.filter (fun i => inc i ∈ fanPrefixRejectedSlots P cap seed times history fullItem f) =
      fanPrefixRejectedSlots P cap seed times history item f := by
    ext i
    simp only [fanPrefixRejectedSlots,mem_filter,mem_univ,true_and,hitem]
  have hh := injected_carrier_fraction hp inc hinj (fanPrefixRejectedSlots P cap seed times history fullItem f)
  rwa [he] at hh

/-- Adaptive selection preserves a deterministic population-correction
charge in the unnormalized credit. -/
theorem selected_credit_population_extension {p : ℕ} (A δ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (select full restricted hits : Equiv.Perm (Fin p) → ℝ)
    (hs : ∀ π, 0 ≤ select π ∧ select π ≤ 1) (hpop : ∀ π, full π-restricted π ≤ δ) :
    permutationAverage (fun π => select π*(A*full π-hits π)) ≤
      permutationAverage (fun π => select π*(A*restricted π-hits π))+A*δ := by
  have hp (π : Equiv.Perm (Fin p)) : select π*(A*full π-hits π) ≤
      select π*(A*restricted π-hits π)+A*δ := by
    have hh := mul_le_mul_of_nonneg_left (hpop π) (mul_nonneg (hs π).1 hA)
    have hb := mul_le_mul_of_nonneg_right (hs π).2 (mul_nonneg hA hδ)
    nlinarith
  have hh := permutationAverage_mono hp
  rwa [permutationAverage_add,permutationAverage_const] at hh

/-- Bounded nonnegative weights in a remaining carrier population have
average at most the full-population average plus the excluded fraction. -/
theorem injected_weighted_carrier_fraction {p ν : ℕ} (hp : 0 < p)
    (inc : Fin p → Fin ν) (hinj : Function.Injective inc)
    (g : Fin ν → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    (∑ i : Fin p, g (inc i))/(p : ℝ)-(∑ j : Fin ν, g j)/(ν : ℝ) ≤
      ((ν-p : ℕ) : ℝ)/ν := by
  classical
  have hpν : p ≤ ν := by simpa using Fintype.card_le_of_injective inc hinj
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hνR : (0 : ℝ) < ν := by exact_mod_cast (lt_of_lt_of_le hp hpν)
  have hd : (0 : ℝ) ≤ ν-p := sub_nonneg.mpr (by exact_mod_cast hpν)
  have hsum : (∑ i : Fin p, g (inc i)) ≤ ∑ j : Fin ν, g j := by
    rw [←sum_image (fun i _ j _ h => hinj h)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hg i).1)
  have hbound : (∑ i : Fin p, g (inc i)) ≤ (p : ℝ) := by
    calc _ ≤ ∑ _i : Fin p, (1 : ℝ) := sum_le_sum (fun i _ => (hg (inc i)).2)
         _ = _ := by simp
  rw [Nat.cast_sub hpν]
  apply (mul_le_mul_iff_of_pos_right (mul_pos hpR hνR)).mp
  have h₁ := mul_le_mul_of_nonneg_right hbound hd
  have h₂ := mul_le_mul_of_nonneg_left hsum hpR.le
  field_simp
  nlinarith

/-- A finite prior does not change the excluded-population hazard charge,
even when every weight depends on the actual policy execution. -/
theorem averaged_weighted_population_extension {p ν r : ℕ} (hp : 0 < p)
    (inc : Fin p → Fin ν) (hinj : Function.Injective inc) (w : ℝ) (hw : 0 ≤ w)
    (g : Equiv.Perm (Fin r) → Fin ν → ℝ) (hg : ∀ π i, 0 ≤ g π i ∧ g π i ≤ 1) :
    w/(p : ℝ)*permutationAverage (fun π => ∑ i : Fin p, g π (inc i)) ≤
      w/(ν : ℝ)*permutationAverage (fun π => ∑ j : Fin ν, g π j)+
        w*(((ν-p : ℕ) : ℝ)/ν) := by
  have h (π : Equiv.Perm (Fin r)) :=
    mul_le_mul_of_nonneg_left (injected_weighted_carrier_fraction hp inc hinj (g π) (hg π)) hw
  have hh := permutationAverage_mono (fun π =>
    (show w/(p : ℝ)*(∑ i : Fin p, g π (inc i)) ≤
      w/(ν : ℝ)*(∑ j : Fin ν, g π j)+w*(((ν-p : ℕ) : ℝ)/ν) by
      have hh : w/(p : ℝ)*(∑ i : Fin p, g π (inc i))-
          w/(ν : ℝ)*(∑ j : Fin ν, g π j) ≤ w*(((ν-p : ℕ) : ℝ)/ν) := by
        convert h π using 1 <;> ring
      linarith only [hh]))
  simpa only [permutationAverage_add,permutationAverage_mul,permutationAverage_const] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedFullPopulation -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- The class-restricted one-owner credit with the full lower-level rejected
fraction. Remaining carrier slots embed injectively into the full population;
the exact additional error is A times its excluded fraction. This allows
conditioning on other fixed bad-role placements without silently replacing
the paper's full lower-level rejection process by a restricted one. -/
theorem partial_isolated_full_population_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {M n ν N : ℕ} (hνnat : 0 < ν) (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n) (fullItem : Fin N → Fin n)
    (inc : Fin ν → Fin N) (hinc : Function.Injective inc) (hitem : ∀ i, item i=fullItem (inc i))
    (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (s : ℝ) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hpast : ∀ e ∈ history.toFinset, times e < s)
    (hU : ∀ p ∈ P, s ≤ U p.castSucc) (w : ℝ) (other : Objective n) (A : ℝ) (hA : 0 ≤ A)
    (select : Equiv.Perm (Fin ν) → ℝ) (hs : ∀ π, 0 ≤ select π ∧ select π ≤ 1) :
    let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P s (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    let Q : Equiv.Perm (Fin ν) → Finset (Fin (12*(M+1))) := fun π => poolInternalEdges (pool π)
    let F : Equiv.Perm (Fin ν) → Objective n := fun π S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
    let Z : Equiv.Perm (Fin ν) → Finset (Fin ν) := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
    let Zfull : Equiv.Perm (Fin ν) → Finset (Fin N) := fun π => fanPrefixRejectedSlots policy cap seed times history fullItem (F π)
    permutationAverage (fun π => select π*(A*((Zfull π).card : ℝ)/N-
      (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ))) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν)) + A*(((N-ν : ℕ) : ℝ)/N) := by
  classical
  dsimp only
  let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P s
    (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
  let Q := fun π => poolInternalEdges (pool π)
  let F : Equiv.Perm (Fin ν) → Objective n := fun π S =>
    other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
  let Z := fun π => fanPrefixRejectedSlots policy cap seed times history item (F π)
  let Zfull := fun π => fanPrefixRejectedSlots policy cap seed times history fullItem (F π)
  let hits := fun π => (((Q π).filter (fun i => π.symm (role i) ∈ Z π)).card : ℝ)
  let err := fun π => |(11*(pool π).card : ℝ)-A|+
    Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν)
  let δ := ((N-ν : ℕ) : ℝ)/N
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hprior := partial_isolated_role_prior_credit sampling hνnat policy cap seed times history
    base item B role hinj P hPB s U hgood hpast hU w other A select hs
  change permutationAverage (fun π => select π*(A*((Z π).card : ℝ)/ν-hits π)) ≤ permutationAverage err at hprior
  have hpop := selected_credit_population_extension A δ hA hδ select
    (fun π => ((Zfull π).card : ℝ)/N) (fun π => ((Z π).card : ℝ)/ν) hits hs
    (fun π => fan_prefix_rejected_fraction_extension hνnat policy cap (F π) seed times history
      item fullItem inc hinc hitem)
  have hbase : permutationAverage (fun π => select π*(A*(((Z π).card : ℝ)/ν)-hits π)) ≤ permutationAverage err := by
    simpa only [mul_div_assoc] using hprior
  have hh := hpop.trans (add_le_add hbase le_rfl)
  simpa only [pool,Q,F,Z,Zfull,hits,err,δ,mul_div_assoc] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHarmonicRejection -/
section
namespace SubmodularSecretary.FanBound
open Finset Set

lemma arrivalStepPath_increment_le_full {n : ℕ} (w τ : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1/(n : ℝ)) {s t : ℝ} (hst : s ≤ t) :
    arrivalStepPath w τ t-arrivalStepPath w τ s ≤
      arrivalStepPath (fun _ => 1/(n : ℝ)) τ t-arrivalStepPath (fun _ => 1/(n : ℝ)) τ s := by
  unfold arrivalStepPath
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  by_cases hs : τ i < s
  · have ht := hs.trans_le hst
    simp [hs,ht]
  · by_cases ht : τ i < t
    · simpa only [hs,ht,ite_true,ite_false,sub_zero] using (hw i).2
    · simp [hs,ht]

lemma ownerEarly_eq_arrivalStepPath {n : ℕ} (τ : Fin n → FanTime) (t : ℝ) :
    ownerEarly τ t = arrivalStepPath (fun _ => 1/(n : ℝ)) (fun i => (τ i : ℝ)) t := by
  classical
  unfold ownerEarly arrivalStepPath
  rw [← sum_filter]
  simp
  <;> ring

lemma weighted_arrival_increment {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ)
    (τ : Fin n → FanTime) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1/(n : ℝ))
    {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) t) :
    arrivalStepPath w (fun i => (τ i : ℝ)) t-arrivalStepPath w (fun i => (τ i : ℝ)) s ≤
      t-s+2*empiricalError τ := by
  have h := arrivalStepPath_increment_le_full w (fun i => (τ i : ℝ)) hw hs.2
  rw [← ownerEarly_eq_arrivalStepPath,← ownerEarly_eq_arrivalStepPath] at h
  have h1 := abs_le.mp (empirical_error_strict (by omega : 0 < n) τ ht)
  have h0 := abs_le.mp (empirical_error_strict (by omega : 0 < n) τ ⟨hs.1,hs.2.trans ht.2⟩)
  linarith

lemma rejectionStepWeights_bounds {n : ℕ} (Z : Finset (Fin n)) (i : Fin n) :
    0 ≤ rejectionStepWeights Z i ∧ rejectionStepWeights Z i ≤ 1/(n : ℝ) := by
  classical
  unfold rejectionStepWeights
  split_ifs <;> constructor <;> first | exact le_rfl | positivity

lemma rejectionStepWeights_sum_le {n : ℕ} (hn : 1 ≤ n) (Z : Finset (Fin n)) :
    (∑ i, rejectionStepWeights Z i) ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => (rejectionStepWeights_bounds Z i).2)
  simpa [hn'.ne'] using hs

/-- Finite rejection-step `bu3:harm` on the actual empirical clock event,
conditional only on the generic staircase control theorem. -/
theorem grouped_harmonic_rejection (hcontrol : TransferStepControl) : GroupedHarmonicRejection := by
  intro m N hN hm L hL t Z ht η hη herr
  apply grouped_harmonic hcontrol m N hN hm L
    (fun j => rejectionStepWeights (Z j)) (fun j i => (t j i : ℝ))
    (fun j i => (rejectionStepWeights_bounds (Z j) i).1)
    (fun j i => ⟨(t j i).property.1,ht j i⟩)
    (fun j => rejectionStepWeights_sum_le (hL j) (Z j)) η hη
  intro j u hu s hs
  have h := weighted_arrival_increment (hL j) (rejectionStepWeights (Z j)) (t j)
    (rejectionStepWeights_bounds (Z j)) hu hs
  linarith [herr j]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RejectionStepMeasure -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset Set

/-- Weighted rejection-step sums are exactly integrals against the same
rejection measure used by the fan-credit theorems. -/
lemma rejection_step_sum_integral {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (f : FanTime → ℝ) :
    (∑ i, rejectionStepWeights Z i*f (t i)) = ∫ u, f u ∂rejectionMeasure t Z := by
  classical
  rw [integral_rejectionMeasure]
  unfold rejectionStepWeights
  simp only [ite_mul,zero_mul,sum_ite_mem,Finset.univ_inter]
  rw [mul_sum]

/-- The step path is the strict CDF λ([0,s)), including tied atoms with
exactly the paper's left-limit convention. -/
theorem rejection_step_path_measure {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n)) (s : ℝ) :
    arrivalStepPath (rejectionStepWeights Z) (fun i => (t i : ℝ)) s =
      (rejectionMeasure t Z).real {u : FanTime | (u : ℝ) < s} := by
  classical
  have he : arrivalStepPath (rejectionStepWeights Z) (fun i => (t i : ℝ)) s =
      ∑ i, rejectionStepWeights Z i*(if (t i : ℝ) < s then (1 : ℝ) else 0) := by
    apply sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [he,rejection_step_sum_integral t Z (fun u : FanTime => if (u : ℝ) < s then (1 : ℝ) else 0)]
  exact integral_event_indicator _ _ (measurableSet_lt measurable_subtype_coe measurable_const)

/-- The finite harmonic interaction is the rejection-measure integral of
the cyclic weighted strict CDF kernel. -/
theorem rejection_step_interaction_integral {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) :
    arrivalInteraction N L (fun j => rejectionStepWeights (Z j)) (fun j i => (t j i : ℝ)) j =
      ∫ u : FanTime, (∑ d : Fin N, harmonicWeight N d *
        (rejectionMeasure (t (cyclicPrevious j (d.val+1))) (Z (cyclicPrevious j (d.val+1)))).real
          {v : FanTime | (v : ℝ) < (u : ℝ)}) ∂rejectionMeasure (t j) (Z j) := by
  unfold arrivalInteraction
  rw [rejection_step_sum_integral (t j) (Z j) (fun u : FanTime =>
    levelKernel N (fun j => arrivalStepPath (rejectionStepWeights (Z j)) (fun i => (t j i : ℝ))) j u)]
  apply integral_congr_ae
  filter_upwards [] with u
  unfold levelKernel
  apply sum_congr rfl
  intro d _
  exact congrArg (fun x : ℝ => harmonicWeight N d*x)
    (rejection_step_path_measure (t (cyclicPrevious j (d.val+1))) (Z (cyclicPrevious j (d.val+1))) u)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanDecisionMeasure -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Strict rejection CDF as an exact finite count, with timestamp ties
handled by the strict inequality in both expressions. -/
theorem rejection_cdf_count {ν : ℕ} (a : Fin ν → FanTime) (Z : Finset (Fin ν)) (s : ℝ) :
    (rejectionMeasure a Z).real {u : FanTime | (u : ℝ) < s} =
      ((Z.filter (fun i => (a i : ℝ) < s)).card : ℝ)/ν := by
  classical
  have hh := integral_event_indicator (rejectionMeasure a Z) (fun u : FanTime => (u : ℝ) < s)
    (measurableSet_lt measurable_subtype_coe measurable_const)
  rw [integral_rejectionMeasure] at hh
  simp only [sum_boole] at hh
  simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one] using hh.symm

/-- The actual strict-prefix rejected-slot density is the strict CDF of the
final-output rejection measure. No policy measurability is needed for this
pointwise equality. -/
theorem fan_prefix_rejected_cdf {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (ht : Function.Injective times) (item : Fin ν → Fin n)
    (a : Fin ν → FanTime) (ha : ∀ i, (a i : ℝ)=times (item i)) (e : Fin n) :
    ((fanPrefixRejectedSlots P cap seed times (historyBefore (timedArrivals univ times) e) item f).card : ℝ)/ν =
      (rejectionMeasure a (univ.filter (fun i => item i ∉ timedOutput P cap f seed times))).real
        {u : FanTime | (u : ℝ) < times e} := by
  classical
  rw [fan_prefix_rejected_before P cap f seed times ht item e,rejection_cdf_count]
  have he : (univ.filter (fun i => times (item i) < times e ∧ item i ∉ timedOutput P cap f seed times)) =
      (univ.filter (fun i => item i ∉ timedOutput P cap f seed times)).filter
        (fun i => (a i : ℝ) < times e) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,ha]
    tauto
  rw [he]

/-- Integrating against final policy rejections equals the weighted final
rejection indicators used by the actual-policy hazard bounds. -/
theorem fan_final_rejection_integral {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (item : Fin ν → Fin n) (a : Fin ν → FanTime) (g : FanTime → ℝ) :
    (∫ u, g u ∂rejectionMeasure a (univ.filter (fun i => item i ∉ timedOutput P cap f seed times))) =
      (1/(ν : ℝ))*∑ i : Fin ν, g (a i)*(if item i ∈ timedOutput P cap f seed times then (0 : ℝ) else 1) := by
  classical
  rw [integral_rejectionMeasure,sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : item i ∈ timedOutput P cap f seed times <;> simp [hi]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PartialIsolatedFinalCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- Actual-owner form of the finite-prior `bu3:joint` estimate. The selection
is the final rejection of the owner, the density is the strict CDF of the
full lower-level final rejection measure, and D counts actual final-output
credits. Only the generic internal-pool sampling law is assumed. -/
theorem partial_isolated_final_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {M n ν N : ℕ} (hνnat : 0 < ν) (policy : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (ht : Function.Injective times) (owner : Fin n)
    (base : FanEdge (12*(M+1)) → Fin n) (item : Fin ν → Fin n) (fullItem : Fin N → Fin n)
    (a : Fin N → FanTime) (ha : ∀ i, (a i : ℝ)=times (fullItem i))
    (inc : Fin ν → Fin N) (hinc : Function.Injective inc) (hitem : ∀ i, item i=fullItem (inc i))
    (B : Finset (Fin (12*(M+1))))
    (role : Fin (12*(M+1)) → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hU : ∀ p ∈ P, times owner ≤ U p.castSucc) (w : ℝ) (other : Objective n) (A : ℝ) (hA : 0 ≤ A) :
    let pool := fun (π : Equiv.Perm (Fin ν)) => isolatedFanPool P (times owner)
      (fun i => times (fanPartialRoleCarrier base item B role π (.inr i)))
    let F : Equiv.Perm (Fin ν) → Objective n := fun π S =>
      other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
    let out := fun π => timedOutput policy cap (F π) seed times
    let rejLaw := fun π => rejectionMeasure a (univ.filter (fun i => fullItem i ∉ out π))
    let D := fun π => (poolInternalEdges (pool π)).filter (fun i =>
      times (fanPartialRoleCarrier base item B role π (.inr i)) < times owner ∧
      fanPartialRoleCarrier base item B role π (.inr i) ∉ out π)
    permutationAverage (fun π => (if owner ∈ out π then (0 : ℝ) else 1)*
      (A*(rejLaw π).real {u : FanTime | (u : ℝ) < times owner}-(D π).card)) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/ν))+
      A*(((N-ν : ℕ) : ℝ)/N) := by
  classical
  let history := historyBefore (timedArrivals univ times) owner
  let F : Equiv.Perm (Fin ν) → Objective n := fun π S =>
    other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
  let select := fun π => if owner ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
  have hs (π : Equiv.Perm (Fin ν)) : 0 ≤ select π ∧ select π ≤ 1 := by
    dsimp only [select]
    split_ifs <;> norm_num
  have hpast : ∀ e ∈ history.toFinset, times e < times owner := by
    intro e he
    exact (mem_historyBefore_clocks times ht owner e).mp (List.mem_toFinset.mp he)
  have hh := partial_isolated_full_population_credit sampling hνnat policy cap seed times history
    base item fullItem inc hinc hitem B role hinj P hPB (times owner) U hgood hpast hU w other A hA select hs
  have hcdf (π : Equiv.Perm (Fin ν)) := fan_prefix_rejected_cdf policy cap (F π) seed times ht fullItem a ha owner
  have hset (π : Equiv.Perm (Fin ν)) := partial_pool_credit_set_eq_final policy cap (F π) seed times ht
    base item B role π P hPB owner
  dsimp only at hh hset ⊢
  dsimp only [F] at hcdf hset
  dsimp only [history,select,F] at hh
  simp_rw [mul_div_assoc,hcdf,hset] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RemainingPriorBound -/
section
namespace SubmodularSecretary.FanBound

/-- Lift a family of finite conditional bounds to the complete uniform
role prior using the proved remaining-carrier symmetrization. Every term
can depend arbitrarily on a policy run; only finite averages occur. -/
theorem remaining_prior_bound {N : ℕ} (O : Finset (Fin N))
    (f g err : Equiv.Perm (Fin N) → ℝ) (w : ℝ)
    (hlocal : ∀ π : Equiv.Perm (Fin N),
      permutationAverage (fun ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card) =>
        f (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ)) ≤
      w*permutationAverage (fun ρ : Equiv.Perm (Fin (remainingCarrierSlots (outsideRoleSlots O π)).card) =>
        g (π*embeddedCarrierPerm (remainingCarrierEmbedding (outsideRoleSlots O π)) ρ))+err π) :
    permutationAverage f ≤ w*permutationAverage g+permutationAverage err := by
  have hh := permutationAverage_mono hlocal
  rw [permutationAverage_add,permutationAverage_mul,
    remaining_carrier_prior_average,remaining_carrier_prior_average] at hh
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FullPriorJointCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- Full uniform-role-prior isolated-block credit for an explicit family
whose other components depend only on outside-role observations. All local
carriers and oracles are constructed and the conditional kernel is averaged
away. The result has the full lower-level strict rejection CDF, actual final
owner selection, and explicit clock-only pool and excluded-slot errors.
The multi-level construction and subsequent owner/class sum remain separate. -/
theorem full_prior_joint_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {M g N : ℕ} (O : Finset (Fin N)) (hO : O.card < N)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (owner : Fin g)
    (base : FanEdge (12*(M+1)) → Fin g) (fullItem : Fin N → Fin g)
    (a : Fin N → FanTime) (ha : ∀ j, (a j : ℝ)=times (fullItem j))
    (B : Finset (Fin (12*(M+1)))) (role : Fin (12*(M+1)) → Fin N)
    (hinj : Set.InjOn role (B : Set _)) (hout : ∀ i ∈ B, role i ∉ O)
    (P : Finset (Fin M)) (hPB : poolInternalEdges P ⊆ B) (U : Fin (M+1) → ℝ)
    (hgood : ∀ i, times (base (.inl i))=U (groupOf i))
    (hU : ∀ p ∈ P, times owner ≤ U p.castSucc)
    (other : ({r : Fin N // r ∈ O} → Fin N) → Objective g) (w A : ℝ) (hA : 0 ≤ A) :
    let carrier := fun π => fanPartialRoleCarrier base fullItem B role π
    let F : Equiv.Perm (Fin N) → Objective g := fun π X => other (outsideRoleSlots O π) X+
      w*fanValue (fanCarriedAtoms (carrier π) X)
    let out := fun π => timedOutput policy cap (F π) seed times
    let pool := fun π => isolatedFanPool P (times owner) (fun i => times (carrier π (.inr i)))
    let D := fun π => (poolInternalEdges (pool π)).filter (fun i =>
      times (carrier π (.inr i)) < times owner ∧ carrier π (.inr i) ∉ out π)
    permutationAverage (fun π => (if owner ∈ out π then (0 : ℝ) else 1)*
      (A*(rejectionMeasure a (univ.filter (fun j => fullItem j ∉ out π))).real
        {u : FanTime | (u : ℝ) < times owner}-(D π).card)) ≤
    permutationAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/(N-O.card : ℕ)))+
      A*((O.card : ℝ)/N) := by
  classical
  let carrier := fun π => fanPartialRoleCarrier base fullItem B role π
  let F : Equiv.Perm (Fin N) → Objective g := fun π X => other (outsideRoleSlots O π) X+
    w*fanValue (fanCarriedAtoms (carrier π) X)
  let pool := fun π => isolatedFanPool P (times owner) (fun i => times (carrier π (.inr i)))
  let X := fun π => (if owner ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1)*
    (A*(rejectionMeasure a (univ.filter (fun j => fullItem j ∉ timedOutput policy cap (F π) seed times))).real
      {u : FanTime | (u : ℝ) < times owner}-
      ((poolInternalEdges (pool π)).filter (fun i => times (carrier π (.inr i)) < times owner ∧
        carrier π (.inr i) ∉ timedOutput policy cap (F π) seed times)).card)
  let G := fun π => |(11*(pool π).card : ℝ)-A|+
    Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/(N-O.card : ℕ))
  change permutationAverage X ≤ permutationAverage G+A*((O.card : ℝ)/N)
  suffices hh : permutationAverage X ≤ 1*permutationAverage G+
      permutationAverage (fun _ : Equiv.Perm (Fin N) => A*((O.card : ℝ)/N)) by
    simpa only [one_mul,permutationAverage_const] using hh
  apply remaining_prior_bound O X G (fun _ => A*((O.card : ℝ)/N)) 1
  intro π
  let ν := (remainingCarrierSlots (outsideRoleSlots O π)).card
  let inc := remainingCarrierEmbedding (outsideRoleSlots O π)
  let item := fun i => fullItem (inc i)
  have hν : 0 < ν := by dsimp only [ν]; rw [remaining_carrier_card]; omega
  have hνR : (ν : ℝ)=(N-O.card : ℕ) := by exact_mod_cast remaining_carrier_card O π
  have hsub : N-ν=O.card := by dsimp only [ν]; rw [remaining_carrier_card]; omega
  obtain ⟨localRole,hlocal,hmatch⟩ := exists_remaining_fan_roles O B role hinj hout π hO
  let localF : Equiv.Perm (Fin ν) → Objective g := fun ρ X => other (outsideRoleSlots O π) X+
    w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier (carrier π) item B localRole ρ) X)
  let localPool := fun ρ : Equiv.Perm (Fin ν) => isolatedFanPool P (times owner)
    (fun i => times (fanPartialRoleCarrier (carrier π) item B localRole ρ (.inr i)))
  have hF (ρ : Equiv.Perm (Fin ν)) : F (π*embeddedCarrierPerm inc ρ)=localF ρ :=
    remaining_fan_objective_reindex O base fullItem B role π localRole hmatch other w ρ
  have hc (ρ : Equiv.Perm (Fin ν)) : carrier (π*embeddedCarrierPerm inc ρ)=
      fanPartialRoleCarrier (carrier π) item B localRole ρ :=
    partial_carrier_embedded_reindex base fullItem B role π inc localRole hmatch ρ
  have hp (ρ : Equiv.Perm (Fin ν)) : pool (π*embeddedCarrierPerm inc ρ)=localPool ρ := by
    dsimp only [pool,localPool]
    rw [hc]
  have hg : ∀ i, times (carrier π (.inl i))=U (groupOf i) := hgood
  have hloc := partial_isolated_final_credit sampling hν policy cap seed times ht owner (carrier π)
    item fullItem a ha inc inc.injective (fun _ => rfl) B localRole hlocal P hPB U hg hU w
    (other (outsideRoleSlots O π)) A hA
  have hX (ρ : Equiv.Perm (Fin ν)) : X (π*embeddedCarrierPerm inc ρ)=
      (if owner ∈ timedOutput policy cap (localF ρ) seed times then (0 : ℝ) else 1)*
      (A*(rejectionMeasure a (univ.filter (fun j => fullItem j ∉ timedOutput policy cap (localF ρ) seed times))).real
        {u : FanTime | (u : ℝ) < times owner}-
        ((poolInternalEdges (localPool ρ)).filter (fun i =>
          times (fanPartialRoleCarrier (carrier π) item B localRole ρ (.inr i)) < times owner ∧
          fanPartialRoleCarrier (carrier π) item B localRole ρ (.inr i) ∉
            timedOutput policy cap (localF ρ) seed times)).card) := by
    dsimp only [X]
    rw [hF,hp,hc]
  have hG (ρ : Equiv.Perm (Fin ν)) : G (π*embeddedCarrierPerm inc ρ)=
      |(11*(localPool ρ).card : ℝ)-A|+Real.sqrt (11*(localPool ρ).card)+
      (11*(localPool ρ).card : ℝ)*((B.card : ℝ)/ν) := by
    dsimp only [G]
    rw [hp,hνR]
  have hXa := congrArg (fun f : Equiv.Perm (Fin ν) → ℝ => permutationAverage f) (funext hX)
  have hGa := congrArg (fun f : Equiv.Perm (Fin ν) → ℝ => permutationAverage f) (funext hG)
  rw [hXa,hGa,one_mul]
  simpa only [localF,localPool,hsub] using hloc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductPriorJointCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- Actual selected-owner isolated credit under a common product prior
for an explicit sum of carried component objectives. The other oracle,
local class, and role map are all constructed from the common slot layout.
The only probabilistic transfer hypothesis is the exact internal-pool
sampling law. Load and clock-only errors remain explicit. -/
theorem product_prior_joint_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {r m g : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hvalue : value target=fanValue) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (hO : (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν).card < ν ℓ)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (owner : Fin g)
    (a : Fin (ν ℓ) → FanTime) (ha : ∀ j, (a j : ℝ)=times (item ⟨ℓ,j⟩))
    (P : Finset (Fin (M target)))
    (hPB : poolInternalEdges P ⊆ levelFanBadClass (slot target) ℓ)
    (U : Fin (M target+1) → ℝ) (hgood : ∀ i, times (good target i)=U (groupOf i))
    (hU : ∀ p ∈ P, times owner ≤ U p.castSucc) (A : ℝ) (hA : 0 ≤ A) :
    let O := multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν
    let B := levelFanBadClass (slot target) ℓ
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    let pool := fun π => isolatedFanPool P (times owner) (fun i => times (carrier π (.inr i)))
    let D := fun π => (poolInternalEdges (pool π)).filter (fun i =>
      times (carrier π (.inr i)) < times owner ∧ carrier π (.inr i) ∉ out π)
    uniformAverage (fun π => (if owner ∈ out π then (0 : ℝ) else 1)*
      (A*(rejectionMeasure a (univ.filter (fun j => item ⟨ℓ,j⟩ ∉ out π))).real
        {u : FanTime | (u : ℝ) < times owner}-(D π).card)) ≤
    uniformAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/(ν ℓ-O.card : ℕ)))+
      A*((O.card : ℝ)/(ν ℓ)) := by
  classical
  let R := fun c => 12*(M c+1)
  let O := multiLevelOutsideRoles R slot target ℓ hν
  let B := levelFanBadClass (slot target) ℓ
  let role := levelFanRole (slot target) ℓ hν
  let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
  let F := multiLevelFanObjective R ν good item slot value w fixed
  let out := fun π => timedOutput policy cap (F π) seed times
  let pool := fun π => isolatedFanPool P (times owner) (fun i => times (carrier π (.inr i)))
  let X := fun π => (if owner ∈ out π then (0 : ℝ) else 1)*
    (A*(rejectionMeasure a (univ.filter (fun j => item ⟨ℓ,j⟩ ∉ out π))).real
      {u : FanTime | (u : ℝ) < times owner}-
      ((poolInternalEdges (pool π)).filter (fun i => times (carrier π (.inr i)) < times owner ∧
        carrier π (.inr i) ∉ out π)).card)
  let G := fun π => |(11*(pool π).card : ℝ)-A|+Real.sqrt (11*(pool π).card)+
    (11*(pool π).card : ℝ)*((B.card : ℝ)/(ν ℓ-O.card : ℕ))
  change uniformAverage X ≤ uniformAverage G+A*((O.card : ℝ)/(ν ℓ))
  suffices hh : uniformAverage X ≤ 1*uniformAverage G+A*((O.card : ℝ)/(ν ℓ)) by simpa using hh
  apply uniformAverage_conditional_bound (fun j => Equiv.Perm (Fin (ν j))) ℓ X G 1 _
  intro π
  let other := multiLevelOtherOracle R ν good item slot value w fixed target π ℓ hν
  let localCarrier := fun ρ => fanPartialRoleCarrier (carrier π) (fun j => item ⟨ℓ,j⟩) B role ρ
  let localF : Equiv.Perm (Fin (ν ℓ)) → Objective g := fun ρ X =>
    other (outsideRoleSlots O ρ) X+w target*fanValue (fanCarriedAtoms (localCarrier ρ) X)
  have hc (ρ : Equiv.Perm (Fin (ν ℓ))) : carrier (Function.update π ℓ ρ)=localCarrier ρ :=
    multi_level_carrier_coordinate ν (good target) item (slot target) π ℓ hν ρ
  have hf (ρ : Equiv.Perm (Fin (ν ℓ))) : F (Function.update π ℓ ρ)=localF ρ := by
    have hh := multi_level_objective_coordinate R ν good item slot value w fixed target π ℓ hν ρ
    rw [hvalue] at hh
    exact hh
  have hs : Function.Injective (slot target) := by
    intro i j hij
    have he : (⟨target,i⟩ : (c : Fin r) × Fin (12*(M c+1)))=⟨target,j⟩ := hinj hij
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hrole := level_fan_role_injOn (slot target) hs ℓ hν
  have hout := target_level_role_not_mem R slot hinj target ℓ hν
  have hh := full_prior_joint_credit sampling O hO policy cap seed times ht owner (carrier π)
    (fun j => item ⟨ℓ,j⟩) a ha B role hrole hout P hPB U hgood hU other (w target) A hA
  let localPool := fun ρ => isolatedFanPool P (times owner) (fun i => times (localCarrier ρ (.inr i)))
  let localOut := fun ρ => timedOutput policy cap (localF ρ) seed times
  let localX := fun ρ => (if owner ∈ localOut ρ then (0 : ℝ) else 1)*
    (A*(rejectionMeasure a (univ.filter (fun j => item ⟨ℓ,j⟩ ∉ localOut ρ))).real
      {u : FanTime | (u : ℝ) < times owner}-
      ((poolInternalEdges (localPool ρ)).filter (fun i => times (localCarrier ρ (.inr i)) < times owner ∧
        localCarrier ρ (.inr i) ∉ localOut ρ)).card)
  let localG := fun ρ => |(11*(localPool ρ).card : ℝ)-A|+Real.sqrt (11*(localPool ρ).card)+
    (11*(localPool ρ).card : ℝ)*((B.card : ℝ)/(ν ℓ-O.card : ℕ))
  change permutationAverage localX ≤ permutationAverage localG+A*((O.card : ℝ)/(ν ℓ)) at hh
  have hx : (fun ρ => X (Function.update π ℓ ρ))=localX := by
    funext ρ
    dsimp only [X,localX,out,localOut,pool,localPool]
    simp only [hf,hc]
  have hg : (fun ρ => G (Function.update π ℓ ρ))=localG := by
    funext ρ
    dsimp only [G,localG,pool,localPool]
    rw [hc]
  rw [hx,hg,one_mul]
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedOwnerProductPriorCredit -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The actual grouped owner/class instance of joint credit on the common
product prior. The candidate pool and population center are constructed
from the token placement. Other component oracles and all conditional
role kernels are supplied by the explicit product-family construction. -/
theorem grouped_owner_product_prior_credit (sampling : TransferInternalPoolSampling)
    {Ω : Type} {r m g n q : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hvalue : value target=fanValue) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (hO : (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν).card < ν ℓ)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (ownerItem : Fin n → Fin g) (owner : Fin n)
    (τ : Equiv.Perm (Fin (n*q))) (e : Fin (M target+1) ≃ Fin (n*q)) (S : Finset (Fin (n*q)))
    (hclass : levelFanBadClass (slot target) ℓ=groupVertices (univ.filter (fun p => e p ∈ S)))
    (hgood : ∀ i, good target i=ownerItem (spokeOwner τ (e (groupOf i))))
    (a : Fin (ν ℓ) → FanTime) (ha : ∀ j, (a j : ℝ)=times (item ⟨ℓ,j⟩)) :
    let O := multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν
    let B := levelFanBadClass (slot target) ℓ
    let s := times (ownerItem owner)
    let A := 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    let pool := fun π => isolatedFanPool (ownerInteriorPool τ owner S e) s
      (fun i => times (carrier π (.inr i)))
    let D := fun π => (poolInternalEdges (pool π)).filter (fun i =>
      times (carrier π (.inr i)) < s ∧ carrier π (.inr i) ∉ out π)
    uniformAverage (fun π => (if ownerItem owner ∈ out π then (0 : ℝ) else 1)*
      (A*(rejectionMeasure a (univ.filter (fun j => item ⟨ℓ,j⟩ ∉ out π))).real
        {u : FanTime | (u : ℝ) < s}-(D π).card)) ≤
    uniformAverage (fun π => |(11*(pool π).card : ℝ)-A|+
      Real.sqrt (11*(pool π).card)+(11*(pool π).card : ℝ)*((B.card : ℝ)/(ν ℓ-O.card : ℕ)))+
      A*((O.card : ℝ)/(ν ℓ)) := by
  classical
  let U := fun p : Fin (M target+1) => times (ownerItem (spokeOwner τ (e p)))
  have hU : ∀ p ∈ ownerInteriorPool τ owner S e, times (ownerItem owner) ≤ U p.castSucc := by
    intro p hp
    dsimp only [U]
    rw [(mem_filter.mp hp).2.2]
  apply product_prior_joint_credit sampling M ν good item slot hinj value w fixed target hvalue ℓ hν hO
    policy cap seed times ht (ownerItem owner) a ha (ownerInteriorPool τ owner S e) _ U
    (fun i => congrArg times (hgood i)) hU
    (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem owner))^2) (by positivity)
  rw [hclass]
  exact owner_internal_pool_in_class τ owner S e

end SubmodularSecretary.FanBound
end


/-! ## FanBound.OwnerIsolatedRoleError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma isolated_role_error_bound {M : ℕ} (P : Finset (Fin M)) (q : ℕ) (hP : P.card ≤ q)
    (s b δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ z, |11*((isolatedFanPool P s z).card : ℝ)-11*b|+
      Real.sqrt (11*(isolatedFanPool P s z).card)+11*(isolatedFanPool P s z).card*δ
      ∂uniformClocks (12*(M+1))) ≤
      11*(∫ z, |((isolatedFanPool P s z).card : ℝ)-b| ∂uniformClocks (12*(M+1)))+
        Real.sqrt (11*q)+11*q*δ := by
  have habsi := isolatedFanPool_abs_integrable P s b
  have hupper := (habsi.const_mul 11).add (integrable_const (Real.sqrt (11*q)+11*q*δ))
  have hh := integral_mono (isolated_role_error_integrable P s (11*b) δ hδ) hupper
    (show ∀ z, |11*((isolatedFanPool P s z).card : ℝ)-11*b|+
      Real.sqrt (11*(isolatedFanPool P s z).card)+11*(isolatedFanPool P s z).card*δ ≤
      11*|((isolatedFanPool P s z).card : ℝ)-b|+(Real.sqrt (11*q)+11*q*δ) from by
      intro z
      have hsize : ((isolatedFanPool P s z).card : ℝ) ≤ q := by
        exact_mod_cast (card_le_card (filter_subset _ P)).trans hP
      have hsqrt := Real.sqrt_le_sqrt (show (11*(isolatedFanPool P s z).card : ℝ) ≤ 11*q by linarith)
      have hmul := mul_le_mul_of_nonneg_right hsize hδ
      rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 11)]
      nlinarith)
  simp only [Pi.add_apply] at hh
  rw [integral_add (f := fun z => 11*|((isolatedFanPool P s z).card : ℝ)-b|)
    (g := fun _ => Real.sqrt (11*q)+11*q*δ) (habsi.const_mul 11) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at hh
  linarith

/-- Clock-only error for the actual-policy outer-prior isolated-pool credit.
This includes both the actual carrier-role permutation and random owner
placement. Uniformity in n, the class, owner time, and role embedding is
explicit; no policy quantities are integrated. -/
theorem owner_isolated_role_error : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (role : Fin (12*(M+1)) → Fin ν), Function.Injective role →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
    permutationAverage (fun τ => permutationAverage (fun π => ∫ a,
      |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card : ℝ)-
        11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2|+
      Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card)+
      11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card*
        ((12*(M+1) : ℝ)/ν) ∂uniformClocks ν)) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*((12*(M+1) : ℝ)/ν) := by
  intro ε hε
  obtain ⟨Q,hQ,hpop⟩ := owner_isolated_pool_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M ν hn hq owner S e role hinj s hs
  let b := (q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2
  let δ := (12*(M+1) : ℝ)/ν
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hpoint (τ : Equiv.Perm (Fin (n*q))) :
      permutationAverage (fun π => ∫ a,
        |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card : ℝ)-11*b|+
        Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card)+
        11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => a (π.symm (role i)))).card*δ
        ∂uniformClocks ν) ≤
      11*(∫ z, |((isolatedFanPool (ownerInteriorPool τ owner S e) s z).card : ℝ)-b|
        ∂uniformClocks (12*(M+1)))+(Real.sqrt (11*q)+11*q*δ) := by
    have hm (π : Equiv.Perm (Fin ν)) := isolated_role_pool_integral role hinj π
      (ownerInteriorPool τ owner S e) s (fun x => |11*x-11*b|+Real.sqrt (11*x)+11*x*δ) (by fun_prop)
    simp_rw [hm]
    rw [permutationAverage_const]
    have hh := isolated_role_error_bound (ownerInteriorPool τ owner S e) q
      (ownerInteriorPool_card_le τ owner S e) s b δ hδ
    linarith
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add,permutationAverage_mul,permutationAverage_const] at hh
  have hp := hpop n q M hn hq owner S e s hs
  have hcenter : 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2=11*b := by dsimp [b]; ring
  rw [hcenter]
  dsimp only [b,δ] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedGlobalError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Uniform clock-only pool error when all actual bad carriers are sampled
from the full ground set. The carrier injection may depend on both the owner
placement and an arbitrary finite role prior. Only injectivity is used; no
policy variables are integrated. The owner time is fixed in [0,1]. -/
theorem owner_isolated_global_error : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → ∀ δ : ℝ, 0 ≤ δ →
    permutationAverage (fun τ => permutationAverage (fun π => ∫ times,
      |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card : ℝ)-
        11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2|+
      Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card)+
      11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card*δ
        ∂uniformClocks g)) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hpop⟩ := owner_isolated_pool_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g ν hn hq owner S e badItem hinj s hs δ hδ
  let b := (q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2
  have hpoint (τ : Equiv.Perm (Fin (n*q))) :
      permutationAverage (fun π => ∫ times,
        |11*((isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card : ℝ)-11*b|+
        Real.sqrt (11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card)+
        11*(isolatedFanPool (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))).card*δ ∂uniformClocks g) ≤
      11*(∫ z, |((isolatedFanPool (ownerInteriorPool τ owner S e) s z).card : ℝ)-b|
        ∂uniformClocks (12*(M+1)))+(Real.sqrt (11*q)+11*q*δ) := by
    have hm (π : Equiv.Perm (Fin ν)) := isolated_role_pool_integral (badItem τ π) (hinj τ π)
      (1 : Equiv.Perm (Fin g)) (ownerInteriorPool τ owner S e) s
      (fun x => |11*x-11*b|+Real.sqrt (11*x)+11*x*δ) (by fun_prop)
    simp only [Equiv.Perm.one_def,Equiv.refl_symm,Equiv.refl_apply] at hm
    simp_rw [hm]
    rw [permutationAverage_const]
    have hh := isolated_role_error_bound (ownerInteriorPool τ owner S e) q
      (ownerInteriorPool_card_le τ owner S e) s b δ hδ
    linarith
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add,permutationAverage_mul,permutationAverage_const] at hh
  have hp := hpop n q M hn hq owner S e s hs
  have hcenter : 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2=11*b := by dsimp [b]; ring
  rw [hcenter]
  dsimp only [b] at hh
  linarith

/-- The isolated-pool population center lies between zero and 11q.
This bounds the full-population correction by 11q times the excluded fraction. -/
theorem owner_pool_center_bounds {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (S : Finset (Fin (n*q))) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2 ∧
      11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2 ≤ 11*q := by
  have hfrac := shared_mass_bounds (by nlinarith : 1 ≤ n*q) S
  have hsq : (1-s)^2 ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ)) := mul_le_of_le_one_right (by positivity) hsq
    _ ≤ 11*q := mul_le_of_le_one_right (by positivity) hfrac.2

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolatedPoolErrorMeasurable -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Clock-only error in the isolated-pool credit estimate. -/
noncomputable def isolatedPoolError {M : ℕ} (P : Finset (Fin M)) (s : ℝ)
    (z : Fin (12*(M+1)) → ℝ) (A δ : ℝ) : ℝ :=
  |11*((isolatedFanPool P s z).card : ℝ)-A|+
    Real.sqrt (11*(isolatedFanPool P s z).card)+11*(isolatedFanPool P s z).card*δ

lemma isolatedFanPool_measurable {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Finset (Fin M)) (s : X → ℝ) (z : X → Fin (12*(M+1)) → ℝ)
    (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun x => isolatedFanPool P (s x) (z x)) := by
  classical
  apply measurable_finset_iff.mpr
  intro p
  simp only [isolatedFanPool,mem_filter]
  apply measurableSet_setOfPred.mp
  exact (MeasurableSet.const (p ∈ P)).inter
    ((measurableSet_lt hs ((measurable_pi_apply _).comp hz)).inter
      (measurableSet_lt hs ((measurable_pi_apply _).comp hz)))

lemma isolatedPoolError_measurable {X : Type*} [MeasurableSpace X] {M : ℕ}
    (P : Finset (Fin M)) (s : X → ℝ) (z : X → Fin (12*(M+1)) → ℝ)
    (A : X → ℝ) (δ : ℝ) (hs : Measurable s) (hz : Measurable z) (hA : Measurable A) :
    Measurable (fun x => isolatedPoolError P (s x) (z x) (A x) δ) := by
  have hc : Measurable (fun x => ((isolatedFanPool P (s x) (z x)).card : ℝ)) :=
    (measurable_of_finite (fun T : Finset (Fin M) => (T.card : ℝ))).comp
      (isolatedFanPool_measurable P s z hs hz)
  exact (((hc.const_mul 11).sub hA).abs.add (hc.const_mul 11).sqrt).add
    ((hc.const_mul 11).mul_const δ)

/-- A uniform envelope, valid independently of all policy decisions. -/
lemma isolatedPoolError_bounds {M q : ℕ} (P : Finset (Fin M)) (hP : P.card ≤ q)
    (s : ℝ) (z : Fin (12*(M+1)) → ℝ) (A δ : ℝ)
    (hA : A ∈ Set.Icc (0 : ℝ) (11*q)) (hδ : 0 ≤ δ) :
    isolatedPoolError P s z A δ ∈ Set.Icc (0 : ℝ) (11*q+Real.sqrt (11*q)+11*q*δ) := by
  have hc : ((isolatedFanPool P s z).card : ℝ) ≤ q := by
    exact_mod_cast (card_le_card (filter_subset _ P)).trans hP
  have hc0 : (0 : ℝ) ≤ (isolatedFanPool P s z).card := Nat.cast_nonneg _
  have hab : |11*((isolatedFanPool P s z).card : ℝ)-A| ≤ 11*q :=
    abs_le.mpr ⟨by linarith [hA.2],by linarith [hA.1]⟩
  have hsqrt := Real.sqrt_le_sqrt (show (11*(isolatedFanPool P s z).card : ℝ) ≤ 11*q by linarith)
  have hmul := mul_le_mul_of_nonneg_right hc hδ
  unfold isolatedPoolError
  exact ⟨by positivity,by nlinarith⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedProductFanDeficitScore -/
section
namespace SubmodularSecretary.FanBound
open Finset
set_option maxHeartbeats 800000

/-- Actual fan value on the explicit common product family after joint
credit, rank credit and shared boundaries are assembled. The remaining
additive concentration deficits and pool/load errors are clock-only.
The retained baseline and rejected bad-edge hazard count stay explicit. -/
theorem grouped_product_fan_deficit_score (sampling : TransferInternalPoolSampling)
    {Ω : Type} {r m g n q L : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hvalue : value target=fanValue) (ℓ : Fin L → Fin m) (hν : ∀ d, 0 < ν (ℓ d))
    (hO : ∀ d, (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)).card < ν (ℓ d))
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (ownerItem : Fin n → Fin g)
    (hb : M target+1=n*q) (t : Fin n → FanTime) (htime : ∀ b, (t b : ℝ)=times (ownerItem b))
    (τ : Equiv.Perm (Fin (n*q))) (e : Fin (M target+1) ≃ Fin (n*q)) (he : e=finCongr hb)
    (S : Fin L → Finset (Fin (n*q))) (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hclass : ∀ d, levelFanBadClass (slot target) (ℓ d)=groupVertices (univ.filter (fun p => e p ∈ S d)))
    (hgood : ∀ i, good target i=ownerItem (spokeOwner τ (e (groupOf i))))
    (a : ∀ d, Fin (ν (ℓ d)) → FanTime) (ha : ∀ d j, (a d j : ℝ)=times (item ⟨ℓ d,j⟩)) :
    let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
    let B := fun d => levelFanBadClass (slot target) (ℓ d)
    let A := fun b d => 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-times (ownerItem b))^2
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    let Z := fun π => univ.filter (fun b => ownerItem b ∉ out π)
    let pool := fun b d π => isolatedFanPool (ownerInteriorPool τ b (S d) e) (times (ownerItem b))
      (fun i => times (carrier π (.inr i)))
    let T := fun π => retainedBad (fun x => times (carrier π x))
    let accepted := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
    let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
    uniformAverage (fun π => fanValue (fanCarriedAtoms (carrier π) (out π))) ≤
      uniformAverage (fun π => (12*(M target+1) : ℝ)-(T π).card+(T π\accepted π).card-
        12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)+
        groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π))-
      uniformAverage (fun π => ∑ b ∈ Z π, ∑ d : Fin L, A b d*
        (rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real
          {u : FanTime | (u : ℝ) < times (ownerItem b)})+
      ∑ b : Fin n, ∑ d : Fin L, uniformAverage (fun π =>
        |(11*(pool b d π).card : ℝ)-A b d|+Real.sqrt (11*(pool b d π).card)+
        (11*(pool b d π).card : ℝ)*(((B d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ))+
        A b d*(((O d).card : ℝ)/(ν (ℓ d)))) := by
  classical
  let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
  let B := fun d => levelFanBadClass (slot target) (ℓ d)
  let A := fun b d => 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-times (ownerItem b))^2
  let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
  let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
  let out := fun π => timedOutput policy cap (F π) seed times
  let K := fun b d π => A b d*(rejectionMeasure (a d)
    (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real {u : FanTime | (u : ℝ) < times (ownerItem b)}
  let err := fun b d π => isolatedPoolError (ownerInteriorPool τ b (S d) e) (times (ownerItem b))
    (fun i => times (carrier π (.inr i))) (A b d) (((B d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ))+
    A b d*(((O d).card : ℝ)/(ν (ℓ d)))
  apply actual_fan_prior_deficit_score policy cap F seed times carrier ownerItem hb t htime τ e he S hS
    (fun π i => hgood i) K err
  intro b d
  have hh := grouped_owner_product_prior_credit sampling M ν good item slot hinj value w fixed target hvalue
    (ℓ d) (hν d) (hO d) policy cap seed times ht ownerItem b τ e (S d) (hclass d) hgood (a d) (ha d)
  dsimp only at hh
  simpa only [err,isolatedPoolError,uniformAverage_add,uniformAverage_const] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OrderedRoleReindex -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Relabelling item slots by a fixed permutation composes each observed
outside slot with that permutation. -/
lemma outside_role_slots_order_reindex {N : ℕ} (O : Finset (Fin N))
    (κ ρ : Equiv.Perm (Fin N)) :
    outsideRoleSlots O (ρ*κ.symm)=fun r => κ (outsideRoleSlots O ρ r) := by
  funext r
  rfl

/-- A right reindexing of the uniform role permutation is exactly a
reindexing of the carrier items. It can therefore order carrier clocks
without changing the role law. -/
lemma partial_carrier_order_reindex {R g N : ℕ} (base : FanEdge R → Fin g)
    (item : Fin N → Fin g) (B : Finset (Fin R)) (role : Fin R → Fin N)
    (κ ρ : Equiv.Perm (Fin N)) :
    fanPartialRoleCarrier base item B role (ρ*κ.symm)=
      fanPartialRoleCarrier base (fun j => item (κ j)) B role ρ := by
  classical
  funext x
  cases x with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ B <;> simp [fanPartialRoleCarrier,hi] <;> rfl

/-- The explicit complete product-family oracle in ordered carrier
coordinates. Its outside observations are relabelled by the same ordering
permutation, and the target carrier list follows that ordering exactly. -/
theorem multi_level_objective_ordered_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (value : ∀ c, Finset (FanEdge (R c)) → ℝ) (w : ι → ℝ) (fixed : Objective g)
    (target : ι) (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (κ ρ : Equiv.Perm (Fin (ν ℓ))) :
    multiLevelFanObjective R ν good item slot value w fixed (Function.update π ℓ (ρ*κ.symm)) =
      (fun X => multiLevelOtherOracle R ν good item slot value w fixed target π ℓ hν
        (fun r => κ (outsideRoleSlots (multiLevelOutsideRoles R slot target ℓ hν) ρ r)) X+
      w target*value target (fanCarriedAtoms
        (fanPartialRoleCarrier (multiLevelFanCarrier ν (good target) item (slot target) π)
          (fun j => item ⟨ℓ,κ j⟩) (levelFanBadClass (slot target) ℓ) (levelFanRole (slot target) ℓ hν) ρ) X)) := by
  rw [multi_level_objective_coordinate,outside_role_slots_order_reindex,partial_carrier_order_reindex]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPartialDecisions -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- On a dummy role, the actual history agrees with the reference determined
by the strict revealed prefix. Arbitrary other objective components are fixed. -/
theorem fan_partial_reference_dummy_history {Ω : Type} {R n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge R → Fin n) (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν)
    (hdummy : π j ∉ B.image role)
    (hseen : ∀ k, item k ∈ history.toFinset → k ≤ j) (w : ℝ) (other : Objective n) :
    timedRunList P cap (fun S => other S+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times history =
    timedRunList P cap (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
      seed times history := by
  apply timedRunList_congr_on
  intro S hS
  rw [fanPartialReference_apply]
  rw [fan_partial_prefix_dummy base item B role π j hdummy S (fun k hk => hseen k (hS hk))]

/-- Total discrepancy between the actual decisions and their strict-prefix
reference is at most the number of bad roles in the reassigned class. The bound is deterministic
and holds for every seed and every role permutation. -/
theorem fan_partial_reference_changed_decisions {Ω : Type} {R n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : Fin ν → List (Fin n))
    (base : FanEdge R → Fin n) (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R))) (π : Equiv.Perm (Fin ν))
    (hseen : ∀ j k, item k ∈ (history j).toFinset → k ≤ j) (w : ℝ) (other : Objective n) :
    (∑ j : Fin ν, |fanTimedRejection P cap
      (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
      seed times (history j) (item j) -
      fanTimedRejection P cap (fun S => other S+w*fanValue
        (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times (history j) (item j)|) ≤ B.card := by
  classical
  let roles := B.image role
  have hterm (j : Fin ν) : |fanTimedRejection P cap
      (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
      seed times (history j) (item j) -
      fanTimedRejection P cap (fun S => other S+w*fanValue
        (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times (history j) (item j)| ≤
        if π j ∈ roles then (1 : ℝ) else 0 := by
    by_cases hj : π j ∈ roles
    · rw [if_pos hj]
      have h₁ := fanTimedRejection_bounds P cap
        (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
        seed times (history j) (item j)
      have h₂ := fanTimedRejection_bounds P cap (fun S => other S+w*fanValue
        (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times (history j) (item j)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [if_neg hj]
      have hh := fan_partial_reference_dummy_history P cap seed times (history j) base item B role π j hj
        (hseen j) w other
      unfold fanTimedRejection
      rw [hh]
      simp
  have hh := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin ν))) => hterm j)
  have hcount : (∑ j : Fin ν, if π j ∈ roles then (1 : ℝ) else 0) = B.card := by
    rw [Equiv.sum_comp π (fun r => if r ∈ roles then (1 : ℝ) else 0)]
    simp only [sum_boole,filter_mem_eq_inter,univ_inter]
    exact_mod_cast (card_image_of_injOn hinj)
  rwa [hcount] at hh

/-- Retained-edge agreement supplies the exact decision identity required
by the invisible-role hazard sampling lemmas. -/
theorem fan_partial_reference_retained_rejection {Ω : Type} {R n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge R → Fin n) (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R))) (π : Equiv.Perm (Fin ν)) (j : Fin ν) (i : Fin R)
    (hiB : i ∈ B) (hrole : role i=π j) (hseen : ∀ k, item k ∈ history.toFinset → k ≤ j)
    (fanTimes : FanEdge R → ℝ) (hi : i ∈ retainedBad fanTimes)
    (hpast : fanCarriedAtoms (fanPartialRoleCarrier base item B role π) history.toFinset ⊆
      insert (.inr i) (arrivedEdges fanTimes (fanTimes (.inr i))))
    (w : ℝ) (other : Objective n) :
    fanTimedRejection P cap (fun S => other S+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times history (item j) =
    fanTimedRejection P cap (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
      seed times history (item j) := by
  have hh : timedRunList P cap (fun S => other S+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times history =
      timedRunList P cap (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
        seed times history := by
    apply timedRunList_congr_on
    intro S hS
    rw [fanPartialReference_apply]
    rw [fan_partial_prefix_erase base item B role hinj π j i hiB hrole S
      (fun k hk => hseen k (hS hk))]
    rw [retained_fan_query_delete fanTimes i hi _ ((fanCarriedAtoms_mono _ hS).trans hpast)]
  unfold fanTimedRejection
  rw [hh]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPartialClocks -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The actual class-restricted carrier map yields the strict fan past plus
its current bad edge. Fixed fan atoms cannot share the current timestamp. -/
theorem fan_partial_carried_prefix {R n ν : ℕ} (times : Fin n → ℝ)
    (base : FanEdge R → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R))) (π : Equiv.Perm (Fin ν))
    (j : Fin ν) (i : Fin R) (hi : i ∈ B) (hrole : role i=π j)
    (hslots : StrictMono (fun k => times (item k)))
    (hfixed : ∀ e, e ∉ B.image Sum.inr → times (base e) ≠ times (item j))
    (history : List (Fin n)) (hthrough : ∀ e ∈ history.toFinset, times e ≤ times (item j)) :
    fanCarriedAtoms (fanPartialRoleCarrier base item B role π) history.toFinset ⊆
      insert (.inr i) (arrivedEdges (fun e => times (fanPartialRoleCarrier base item B role π e))
        (times (fanPartialRoleCarrier base item B role π (.inr i)))) := by
  classical
  have hcurrent : times (fanPartialRoleCarrier base item B role π (.inr i))=times (item j) := by
    simp [fanPartialRoleCarrier,hi,hrole]
  rw [hcurrent]
  intro e he
  have hm : fanPartialRoleCarrier base item B role π e ∈ history.toFinset := (mem_filter.mp he).2
  cases e with
  | inl k =>
    apply mem_insert_of_mem
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_le_of_ne (hthrough _ hm) ?_⟩
    exact hfixed (.inl k) (by simp)
  | inr k =>
    by_cases hk : k=i
    · subst k
      exact mem_insert_self _ _
    · apply mem_insert_of_mem
      apply mem_filter.mpr
      refine ⟨mem_univ _,lt_of_le_of_ne (hthrough _ hm) ?_⟩
      by_cases hkB : k ∈ B
      · intro ht
        have hcarrier : fanPartialRoleCarrier base item B role π (.inr k)=item (π.symm (role k)) := by
          simp [fanPartialRoleCarrier,hkB]
        dsimp only at ht
        rw [hcarrier] at ht
        have heq : π.symm (role k)=j := hslots.injective ht
        apply hk
        apply hinj hkB hi
        rw [hrole,←heq,π.apply_symm_apply]
      · simpa [fanPartialRoleCarrier,hkB] using hfixed (.inr k) (by simpa using hkB)

/-- Retained-hit agreement with the actual staged clocks of the existing
hazard statements. All prefix and clock compatibility premises are derived
from the chronological history and the carrier definition. -/
theorem fan_partial_reference_from_clocks {Ω : Type} {R n ν : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (base : FanEdge R → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R))) (π : Equiv.Perm (Fin ν))
    (j : Fin ν) (i : Fin R) (hiB : i ∈ B) (hrole : role i=π j)
    (hslots : StrictMono (fun k => times (item k)))
    (hfixed : ∀ e, e ∉ B.image Sum.inr → times (base e) ≠ times (item j))
    (hthrough : ∀ e ∈ history.toFinset, times e ≤ times (item j))
    (hi : i ∈ retainedBad (stagedFanClocks (fun i => times (base (.inl i)))
      (fun i => times (base (.inr i))) B role (fun j => times (item j)) π))
    (w : ℝ) (other : Objective n) :
    fanTimedRejection P cap (fun S => other S+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)) seed times history (item j) =
    fanTimedRejection P cap (fanPartialReference base item B role w other j (arrivalPrefix π j.val))
      seed times history (item j) := by
  apply fan_partial_reference_retained_rejection P cap seed times history base item B role hinj
    π j i hiB hrole
  · intro k hk
    exact hslots.le_iff_le.mp (hthrough _ hk)
  · rw [← fan_partial_clocks] at hi
    exact hi
  · exact fan_partial_carried_prefix times base item B role hinj π j i hiB hrole hslots hfixed history hthrough

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanCarrierInventory -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma staged_early_iff_prefix {R ν : ℕ} (u v : Fin R → ℝ) (B : Finset (Fin R))
    (e : Fin R → Fin ν) (a : Fin ν → ℝ) (ha : StrictMono a)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) :
    arrivedEdges (stagedFanClocks u v B e a π) (a j) =
      prefixFanEdges u v B e (a j) (arrivalPrefix π j.val) := by
  classical
  ext f
  simp only [arrivedEdges,prefixFanEdges,mem_filter,mem_univ,true_and]
  cases f with
  | inl i => rfl
  | inr i =>
    simp only [stagedFanClocks,Sum.elim_inr]
    by_cases hi : i ∈ B
    · simp only [hi,ite_true,mem_arrivalPrefix,ha.lt_iff_lt]
      rfl
    · simp only [hi,ite_false]

lemma eligible_fan_roles_subset {R ν : ℕ} (u v : Fin R → ℝ) (B : Finset (Fin R))
    (e : Fin R → Fin ν) (t : ℝ) (l : List (Fin ν)) :
    eligibleFanRoles u v B e t l ⊆ B.image e := by
  classical
  exact image_subset_image (filter_subset _ _)

/-- Exact connection between the abstract predictable inventory and the
actual finite fan, with every other fan clock held fixed. -/
theorem fan_carrier_inventory : FanCarrierInventory := by
  classical
  intro R ν u v B e he a ha π j
  have hgraph : graphBefore (stagedFanClocks u v B e a π) (a j) =
      fanGraph (prefixFanEdges u v B e (a j) (arrivalPrefix π j.val)) := by
    unfold graphBefore
    rw [staged_early_iff_prefix u v B e a ha π j]
  let T := B.filter (fun i => a j ≤ stagedFanClocks u v B e a π (.inr i) ∧
    ¬(graphBefore (stagedFanClocks u v B e a π) (a j)).Reachable i.castSucc i.succ)
  have hTsub : T ⊆ B := filter_subset _ _
  have hsets : eligibleFanRoles u v B e (a j) (arrivalPrefix π j.val) \
      (arrivalPrefix π j.val).toFinset = T.image e := by
    ext r
    constructor
    · intro hr
      obtain ⟨hr,hn⟩ := mem_sdiff.mp hr
      obtain ⟨i,hi,hir⟩ := mem_image.mp hr
      obtain ⟨hi,hconn⟩ := mem_filter.mp hi
      apply mem_image.mpr
      refine ⟨i,mem_filter.mpr ⟨hi,?_,?_⟩,hir⟩
      · simp only [stagedFanClocks,Sum.elim_inr,hi,ite_true]
        apply ha.monotone
        have hn' : ¬(π.symm (e i)).val < j.val := by
          simpa only [← hir,List.mem_toFinset,mem_arrivalPrefix] using hn
        exact le_of_not_gt hn'
      · rwa [hgraph]
    · intro hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      obtain ⟨hi,ht,hconn⟩ := mem_filter.mp hi
      apply mem_sdiff.mpr
      constructor
      · apply mem_image.mpr
        exact ⟨i,mem_filter.mpr ⟨hi,by rwa [← hgraph]⟩,rfl⟩
      · simp only [List.mem_toFinset,mem_arrivalPrefix]
        have ht' : a j ≤ a (π.symm (e i)) := by
          simpa only [stagedFanClocks,Sum.elim_inr,hi,ite_true] using ht
        exact not_lt_of_ge (ha.le_iff_le.mp ht')
  unfold roleInventory
  rw [hsets,card_image_of_injOn (he.mono (by exact hTsub))]
  rfl

/-- Exact identification of a sampled eligible role with a retained target
edge, at the time it is assigned to the current carrier. -/
theorem fan_carrier_hit : FanCarrierHit := by
  classical
  intro R ν u v B e a ha π j
  have hgraph : graphBefore (stagedFanClocks u v B e a π) (a j) =
      fanGraph (prefixFanEdges u v B e (a j) (arrivalPrefix π j.val)) := by
    unfold graphBefore
    rw [staged_early_iff_prefix u v B e a ha π j]
  have htime (i : Fin R) (hi : i ∈ B) (he : e i=π j) :
      stagedFanClocks u v B e a π (.inr i) = a j := by
    simp only [stagedFanClocks,Sum.elim_inr,hi,ite_true,he,Equiv.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    obtain ⟨hi,hconn⟩ := mem_filter.mp hi
    refine ⟨i,hi,he,?_⟩
    simp only [retainedBad,mem_filter,mem_univ,true_and,htime i hi he,hgraph]
    exact hconn
  · rintro ⟨i,hi,he,hret⟩
    apply mem_image.mpr
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩
    simpa only [retainedBad,mem_filter,mem_univ,true_and,htime i hi he,hgraph] using hret

end SubmodularSecretary.FanBound
end

/-! ## FanBound.DynamicRoleSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exact conditional averaging for a changing eligible set. Both E and D
see only the strict role prefix; the next hidden role is unavailable to them.
This is the finite sampling identity used in the proof of `bh:hazard`. -/
theorem dynamic_role_average {ν : ℕ} (j : Fin ν)
    (E : List (Fin ν) → Finset (Fin ν)) (D : List (Fin ν) → ℝ) :
    permutationAverage (fun π => if π j ∈ E (arrivalPrefix π j.val)
      then D (arrivalPrefix π j.val) else 0) =
    permutationAverage (fun π => roleRate j E (arrivalPrefix π j.val)*D (arrivalPrefix π j.val)) := by
  classical
  have h := permutation_next_average j (fun l i => if i ∈ E l then D l else 0)
  have hs (π : Equiv.Perm (Fin ν)) :
      (∑ i ∈ arrivalRemaining π j.val,
        if i ∈ E (arrivalPrefix π j.val) then D (arrivalPrefix π j.val) else 0) =
      (roleInventory E (arrivalPrefix π j.val) : ℝ)*D (arrivalPrefix π j.val) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 2
    unfold roleInventory
    congr 1
    ext i
    simp only [mem_filter,arrivalRemaining,mem_sdiff,mem_univ,true_and]
    tauto
  simp_rw [hs] at h
  have hR : ((ν-j.val : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show ν-j.val ≠ 0 by omega)
  calc
    _ = ((ν-j.val : ℕ) : ℝ)⁻¹ *
        (((ν-j.val : ℕ) : ℝ)*permutationAverage (fun π =>
          if π j ∈ E (arrivalPrefix π j.val) then D (arrivalPrefix π j.val) else 0)) := by
      rw [← mul_assoc,inv_mul_cancel₀ hR,one_mul]
    _ = ((ν-j.val : ℕ) : ℝ)⁻¹ * permutationAverage (fun π =>
        (roleInventory E (arrivalPrefix π j.val) : ℝ)*D (arrivalPrefix π j.val)) := by rw [h]
    _ = _ := by
      rw [← permutationAverage_mul]
      congr 1
      funext π
      unfold roleRate
      ring

/-- A prefix-measurable truncation enforces a pointwise hazard bound without
conditioning a decision on a future good event. -/
theorem dynamic_safe_role_bound {ν : ℕ} (j : Fin ν)
    (E : List (Fin ν) → Finset (Fin ν)) (D : List (Fin ν) → ℝ)
    (hD : ∀ l, 0 ≤ D l) {c : ℝ} (hc : 0 ≤ c) :
    permutationAverage (fun π =>
      if π j ∈ E (arrivalPrefix π j.val) ∧ roleRate j E (arrivalPrefix π j.val) ≤ c
      then D (arrivalPrefix π j.val) else 0) ≤
    c*permutationAverage (fun π => D (arrivalPrefix π j.val)) := by
  classical
  let D' := fun l => if roleRate j E l ≤ c then D l else 0
  have he (π : Equiv.Perm (Fin ν)) :
      (if π j ∈ E (arrivalPrefix π j.val) ∧ roleRate j E (arrivalPrefix π j.val) ≤ c
      then D (arrivalPrefix π j.val) else 0) =
      if π j ∈ E (arrivalPrefix π j.val) then D' (arrivalPrefix π j.val) else 0 := by
    dsimp [D']
    split_ifs <;> simp_all
  simp_rw [he]
  rw [dynamic_role_average,← permutationAverage_mul]
  apply permutationAverage_mono
  intro π
  dsimp [D']
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right h (hD _)
  · simpa using mul_nonneg hc (hD (arrivalPrefix π j.val))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PredictableInventory -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The total number of target roles is a pathwise bound even though their
eligibility may depend on the revealed prefix and change at every step. -/
lemma dynamic_role_total_bound {ν : ℕ} (W : Finset (Fin ν))
    (E : Fin ν → List (Fin ν) → Finset (Fin ν))
    (D : Fin ν → List (Fin ν) → ℝ)
    (hE : ∀ j l, E j l ⊆ W) (hD : ∀ j l, D j l ≤ 1)
    (π : Equiv.Perm (Fin ν)) :
    (∑ j : Fin ν, if π j ∈ E j (arrivalPrefix π j.val) then D j (arrivalPrefix π j.val) else 0) ≤
    W.card := by
  classical
  calc
    _ ≤ ∑ j : Fin ν, if π j ∈ W then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      by_cases hj : π j ∈ E j (arrivalPrefix π j.val)
      · rw [if_pos hj,if_pos (hE j _ hj)]
        exact hD j _
      · rw [if_neg hj]
        split <;> norm_num
    _ = _ := by
      rw [Equiv.sum_comp π (fun a => if a ∈ W then (1 : ℝ) else 0)]
      simp

/-- Prefix truncation plus pathwise charging proves the finite predictable
inventory bound. No decision is conditioned on the global future good event. -/
theorem predictable_inventory_bound : PredictableInventoryBound := by
  classical
  intro ν W E D hE hD c hc early G hG
  let X := fun π : Equiv.Perm (Fin ν) => ∑ j : Fin ν,
    if π j ∈ E j (arrivalPrefix π j.val) then D j (arrivalPrefix π j.val) else 0
  let S := fun π : Equiv.Perm (Fin ν) => ∑ j : Fin ν,
    if j ∈ early then
      if π j ∈ E j (arrivalPrefix π j.val) ∧ roleRate j (E j) (arrivalPrefix π j.val) ≤ c j
      then D j (arrivalPrefix π j.val) else 0
    else 0
  let L := fun π : Equiv.Perm (Fin ν) => ∑ j : Fin ν,
    if j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val) then (1 : ℝ) else 0
  let B := fun π : Equiv.Perm (Fin ν) => if π ∉ G then (1 : ℝ) else 0
  have hS (π) : 0 ≤ S π := by
    apply sum_nonneg
    intro j _
    split_ifs <;> first | exact (hD j _).1 | rfl
  have hL (π) : 0 ≤ L π := by apply sum_nonneg; intro j _; split <;> norm_num
  have hpoint (π) : X π ≤ S π+L π+W.card*B π := by
    by_cases hπ : π ∈ G
    · have hstep (j : Fin ν) :
          (if π j ∈ E j (arrivalPrefix π j.val) then D j (arrivalPrefix π j.val) else 0) ≤
          (if j ∈ early then
            if π j ∈ E j (arrivalPrefix π j.val) ∧ roleRate j (E j) (arrivalPrefix π j.val) ≤ c j
            then D j (arrivalPrefix π j.val) else 0 else 0)+
          (if j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val) then (1 : ℝ) else 0) := by
        by_cases hj : j ∈ early
        · simp only [hj,if_true,not_true_eq_false,false_and,if_false,add_zero]
          have hr := hG π hπ j hj
          simp only [hr,and_true,le_refl]
        · simp only [hj,if_false,not_false_eq_true,true_and,zero_add]
          split <;> first | exact (hD j _).2 | rfl
      have hs := sum_le_sum (s := univ) (fun j _ => hstep j)
      rw [sum_add_distrib] at hs
      simpa only [B,not_not,if_neg (not_not.mpr hπ),mul_zero,add_zero] using hs
    · have hx := dynamic_role_total_bound W E D hE (fun j l => (hD j l).2) π
      have hb : B π = 1 := if_pos hπ
      rw [hb,mul_one]
      change X π ≤ _ at hx
      linarith [hS π,hL π]
  have hs : permutationAverage S ≤ ∑ j ∈ early,
      c j*permutationAverage (fun π => D j (arrivalPrefix π j.val)) := by
    unfold S
    rw [permutationAverage_sum]
    calc
      _ ≤ ∑ j : Fin ν, if j ∈ early then
          c j*permutationAverage (fun π => D j (arrivalPrefix π j.val)) else 0 := by
        apply sum_le_sum
        intro j _
        by_cases hj : j ∈ early
        · simp only [hj,if_true]
          exact dynamic_safe_role_bound j (E j) (D j) (fun l => (hD j l).1) (hc j)
        · simp only [hj,if_false,permutationAverage_const,le_refl]
      _ = _ := by simp
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_add,permutationAverage_add,permutationAverage_mul] at hh
  change permutationAverage X ≤ _
  change permutationAverage X ≤ permutationAverage S+permutationAverage L+
    (W.card : ℝ)*permutationAverage B at hh
  change permutationAverage S ≤ _ at hs
  exact hh.trans (by dsimp [L,B]; linarith)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma deletion_weighted_change {ν : ℕ} (w d r : Fin ν → ℝ)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) {b : ℝ}
    (hb : (∑ j, |d j-r j|) ≤ b) :
    (∑ j, w j*d j) ≤ (∑ j, w j*r j)+b := by
  have hstep (j : Fin ν) : w j*d j ≤ w j*r j+|d j-r j| := by
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (d j-r j)) (hw j).1
    have h₂ := mul_le_of_le_one_left (abs_nonneg (d j-r j)) (hw j).2
    nlinarith
  have hh := sum_le_sum (s := univ) (fun j _ => hstep j)
  rw [sum_add_distrib] at hh
  linarith

/-- The finite rejected-role bound with a dynamic predictable inventory.
The oracle agreement and changed-decision hypotheses are explicit, leaving
only their connection to the transfer construction as a model obligation. -/
theorem fan_hazard_sampling_finite : FanHazardSamplingFinite := by
  classical
  intro ν hν W E D R hE hD hagree b κ hκ hchange w hw early G hG
  let c := fun j => (W.card : ℝ)/ν*(w j+κ)
  have hc (j) : 0 ≤ c j := mul_nonneg (by positivity) (add_nonneg (hw j).1 hκ)
  have hbound := predictable_inventory_bound ν W E D hE hD c hc early G hG
  have hmatch (π : Equiv.Perm (Fin ν)) :
      (∑ j : Fin ν, if π j ∈ E j (arrivalPrefix π j.val) then R π j else 0) =
      ∑ j : Fin ν, if π j ∈ E j (arrivalPrefix π j.val) then D j (arrivalPrefix π j.val) else 0 := by
    apply sum_congr rfl
    intro j _
    split_ifs with hj
    · exact hagree π j hj
    · rfl
  simp_rw [hmatch]
  apply hbound.trans
  have hmean0 (j : Fin ν) : 0 ≤ permutationAverage (fun π => D j (arrivalPrefix π j.val)) := by
    simpa using permutationAverage_mono (fun π : Equiv.Perm (Fin ν) => (hD j (arrivalPrefix π j.val)).1)
  have hearly : (∑ j ∈ early, c j*permutationAverage (fun π => D j (arrivalPrefix π j.val))) ≤
      ∑ j : Fin ν, c j*permutationAverage (fun π => D j (arrivalPrefix π j.val)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ early) (fun j _ _ => mul_nonneg (hc j) (hmean0 j))
  have hfull : (∑ j : Fin ν, c j*permutationAverage (fun π => D j (arrivalPrefix π j.val))) =
      permutationAverage (fun π => ∑ j : Fin ν, c j*D j (arrivalPrefix π j.val)) := by
    rw [permutationAverage_sum]
    simp_rw [permutationAverage_mul]
  have hpoint (π : Equiv.Perm (Fin ν)) :
      (∑ j : Fin ν, c j*D j (arrivalPrefix π j.val)) ≤
      (W.card : ℝ)/ν*((∑ j : Fin ν, w j*R π j)+b+κ*ν) := by
    have hwchange := deletion_weighted_change w (fun j => D j (arrivalPrefix π j.val)) (R π) hw (hchange π)
    have hcount : (∑ j : Fin ν, D j (arrivalPrefix π j.val)) ≤ ν := by
      simpa using sum_le_sum (s := (univ : Finset (Fin ν))) (g := fun _ => (1 : ℝ))
        (fun j _ => (hD j (arrivalPrefix π j.val)).2)
    calc
      _ = (W.card : ℝ)/ν*((∑ j : Fin ν, w j*D j (arrivalPrefix π j.val))+
          κ*(∑ j : Fin ν, D j (arrivalPrefix π j.val))) := by
        simp only [c,mul_add,add_mul,mul_sum,sum_add_distrib,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hcount hκ]) (by positivity)
  have hh := permutationAverage_mono hpoint
  rw [permutationAverage_mul,permutationAverage_add,permutationAverage_add,
    permutationAverage_const,permutationAverage_const] at hh
  rw [hfull] at hearly
  have hν0 : (ν : ℝ) ≠ 0 := by exact_mod_cast (show ν ≠ 0 by omega)
  have he : (W.card : ℝ)/ν*(permutationAverage (fun π => ∑ j : Fin ν, w j*R π j)+b+κ*ν) =
      (W.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, w j*R π j)+W.card*(b/ν+κ) := by
    field_simp
    <;> ring
  rw [he] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardRate -/
section
namespace SubmodularSecretary.FanBound

/-- Inventory control implies hazard control up to the early-time cutoff. -/
theorem inventory_hazard_rate : InventoryHazardRate := by
  intro s ν θ η γ t I r hs hν hθ hη hηγ ht hI hr
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
  have hρ := rho_bounds ht1
  have hχ : 0 ≤ chi t ∧ chi t ≤ 1 := by
    unfold chi
    constructor <;> nlinarith [sq_nonneg (rho t)]
  let k := (θ+η)/(γ-η)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hden : 0 < 1-t-η := by linarith [ht.2]
  have hr0 : 0 < r := (mul_pos hν hden).trans_le hr
  have he : (γ-η)*k=θ+η := mul_div_cancel₀ _ (by linarith : γ-η ≠ 0)
  apply (div_le_iff₀ hr0).mpr
  calc
    I ≤ s*((1-t)*chi t+θ) := hI
    _ ≤ s*((1-t-η)*(chi t+k)) := by
      apply mul_le_mul_of_nonneg_left _ hs
      nlinarith [mul_nonneg hη (sub_nonneg.mpr hχ.2),
        mul_nonneg hk (show 0 ≤ 1-t-γ by linarith [ht.2])]
    _ = (s/ν*(chi t+k))*(ν*(1-t-η)) := by field_simp <;> ring
    _ ≤ (s/ν*(chi t+k))*r :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (div_nonneg hs hν.le) (add_nonneg hχ.1 hk))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.LateRoleSampling -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Exactly a |W|/ν fraction of a fixed set of late slots carries a target
role in expectation, without replacement. -/
theorem late_role_average {ν : ℕ} (hν : 1 ≤ ν) (W late : Finset (Fin ν)) :
    permutationAverage (fun π => ∑ j : Fin ν,
      if j ∈ late ∧ π j ∈ W then (1 : ℝ) else 0) = (W.card : ℝ)/ν*late.card := by
  classical
  have hcoord (j : Fin ν) : permutationAverage (fun π => if π j ∈ W then (1 : ℝ) else 0) =
      (W.card : ℝ)/ν := by
    simpa using permutation_coordinate_average (by omega : 0 < ν)
      (fun i => if i ∈ W then (1 : ℝ) else 0) j
  simp_rw [ite_and]
  rw [permutationAverage_sum]
  have hs : (∑ j : Fin ν, permutationAverage (fun π =>
      if j ∈ late then (if π j ∈ W then (1 : ℝ) else 0) else 0)) =
      ∑ j : Fin ν, if j ∈ late then (W.card : ℝ)/ν else 0 := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ late
    · simp only [hj,ite_true,hcoord]
    · simp only [hj,ite_false,permutationAverage_const]
  rw [hs]
  simp [mul_comm]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanHazardPrefix -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The paper's finite conditional hazard estimate, now for the actual fan.
Only the explicit transfer oracle/deletion data and good-event inputs remain. -/
theorem fan_hazard_prefix_bound : FanHazardPrefixBound := by
  classical
  intro R ν hν u v B e he a ha ha01 D A hD hagree b θ η γ hθ hη hηγ hchange G hI hremain
  let W := B.image e
  let E := fun j => eligibleFanRoles u v B e (a j)
  let early := univ.filter (fun j : Fin ν => a j ≤ 1-γ)
  let late := univ.filter (fun j : Fin ν => 1-γ < a j)
  let κ := (θ+η)/(γ-η)
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hW : W.card = B.card := card_image_of_injOn he
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hw (j : Fin ν) : 0 ≤ chi (a j) ∧ chi (a j) ≤ 1 := by
    have hρ := rho_bounds (ha01 j)
    unfold chi
    constructor <;> nlinarith [sq_nonneg (rho (a j))]
  have hE (j l) : E j l ⊆ W := eligible_fan_roles_subset u v B e (a j) l
  have hhits (π : Equiv.Perm (Fin ν)) (j : Fin ν) :
      π j ∈ E j (arrivalPrefix π j.val) ↔
      ∃ i ∈ B, e i=π j ∧ i ∈ retainedBad (stagedFanClocks u v B e a π) :=
    fan_carrier_hit R ν u v B e a ha π j
  have hrate (π : Equiv.Perm (Fin ν)) (hπ : π ∈ G) (j : Fin ν) (hj : j ∈ early) :
      roleRate j (E j) (arrivalPrefix π j.val) ≤ (W.card : ℝ)/ν*(chi (a j)+κ) := by
    have ht : a j ≤ 1-γ := (mem_filter.mp hj).2
    unfold roleRate
    rw [fan_carrier_inventory R ν u v B e he a ha π j,hW]
    exact inventory_hazard_rate B.card ν θ η γ (a j)
      (inventory (stagedFanClocks u v B e a π) B (a j)) (ν-j.val : ℕ)
      (by positivity) hνr hθ hη hηγ ⟨(ha01 j).1,ht⟩ (hI π hπ j ht) (hremain π hπ j ht)
  have hh := fan_hazard_sampling_finite ν hν W E D A hE hD
    (fun π j hj => hagree π j ((hhits π j).mp hj)) b κ hκ hchange
    (fun j => chi (a j)) hw early G hrate
  simp_rw [hhits] at hh
  rw [hW] at hh
  have hlate : permutationAverage (fun π => ∑ j : Fin ν,
      if j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val) then (1 : ℝ) else 0) ≤
      (B.card : ℝ)/ν*late.card := by
    rw [← hW,← late_role_average hν W late]
    apply permutationAverage_mono
    intro π
    apply sum_le_sum
    intro j _
    by_cases hj : j ∉ early ∧ π j ∈ E j (arrivalPrefix π j.val)
    · have hl : j ∈ late := by simpa [early,late,not_le] using hj.1
      simp only [hj,ite_true,hl,hE j _ hj.2,and_self]
      norm_num
    · rw [if_neg hj]
      split <;> norm_num
  have heq : (B.card : ℝ)/ν*late.card = B.card*((late.card : ℝ)/ν) := by ring
  rw [heq] at hlate
  simp_rw [hhits] at hlate
  change _ ≤ (B.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chi (a j)*A π j)+
    B.card*(b/ν+κ+(late.card : ℝ)/ν+permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0))
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPolicyHazard -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Actual-policy version of the finite `bh:hazard` prefix estimate.
Only the designated class B is reassigned; the other objective components
are fixed. The strict-prefix reference, retained-hit agreement, and total
changed-decision bound are all constructed and proved here. The remaining
inputs are chronological carrier clocks and the stated inventory/empirical
good-event bounds. This is still a conditional local estimate, not the full
multi-level expected asymptotic lemma. -/
theorem fan_policy_hazard_prefix {Ω : Type} {R n ν : ℕ} (hν : 1 ≤ ν)
    (P : TimedPolicy Ω n) (cap : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (history : Fin ν → List (Fin n)) (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R)))
    (hslots : StrictMono (fun j => times (item j)))
    (ha : ∀ j, times (item j) ∈ Set.Icc (0 : ℝ) 1)
    (hfixed : ∀ j e, e ∉ B.image Sum.inr → times (base e) ≠ times (item j))
    (hthrough : ∀ j e, e ∈ (history j).toFinset → times e ≤ times (item j))
    (w : ℝ) (other : Objective n) (θ η γ : ℝ)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hηγ : η < γ)
    (G : Finset (Equiv.Perm (Fin ν)))
    (hInv : ∀ π ∈ G, ∀ j, times (item j) ≤ 1-γ →
      (inventory (stagedFanClocks (fun i => times (base (.inl i)))
        (fun i => times (base (.inr i))) B role (fun j => times (item j)) π) B (times (item j)) : ℝ) ≤
        B.card*((1-times (item j))*chi (times (item j))+θ))
    (hDen : ∀ π ∈ G, ∀ j, times (item j) ≤ 1-γ →
      (ν : ℝ)*(1-times (item j)-η) ≤ (ν-j.val : ℕ)) :
    let F := fun π S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
    let A := fun π j => fanTimedRejection P cap (F π) seed times (history j) (item j)
    permutationAverage (fun π => ∑ j : Fin ν,
      if ∃ i ∈ B, role i=π j ∧ i ∈ retainedBad (stagedFanClocks
        (fun i => times (base (.inl i))) (fun i => times (base (.inr i))) B role (fun j => times (item j)) π)
      then A π j else 0) ≤
      (B.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chi (times (item j))*A π j)+
      B.card*((B.card : ℝ)/ν+(θ+η)/(γ-η)+
        ((univ.filter (fun j => 1-γ < times (item j))).card : ℝ)/ν+
        permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0)) := by
  classical
  dsimp only
  apply fan_hazard_prefix_bound R ν hν (fun i => times (base (.inl i)))
    (fun i => times (base (.inr i))) B role hinj (fun j => times (item j)) hslots ha
    (fun j l => fanTimedRejection P cap (fanPartialReference base item B role w other j l)
      seed times (history j) (item j)) _
  · intro j l
    exact fanTimedRejection_bounds P cap _ seed times (history j) (item j)
  · intro π j hh
    obtain ⟨i,hi,hrole,hret⟩ := hh
    exact fan_partial_reference_from_clocks P cap seed times (history j) base item B role hinj
      π j i hi hrole hslots (hfixed j) (hthrough j) hret w other
  · exact hθ
  · exact hη
  · exact hηγ
  · intro π
    exact fan_partial_reference_changed_decisions P cap seed times history base item B role hinj π
      (fun j k hk => hslots.le_iff_le.mp (hthrough j _ hk)) w other
  · exact hInv
  · exact hDen

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ScheduledInvisibleExcess -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Finite-prior form of scheduled invisible sampling with a deterministic
eligible-population excess. It does not integrate policy-dependent quantities
or require their measurability, so it can be used inside a whole-objective
prior bound before the final integration. -/
theorem scheduled_invisible_excess {ν : ℕ} (hν : 0 < ν)
    (E : Fin ν → Finset (Fin ν)) (χ : Fin ν → ℝ) (w b : ℝ) (hw : 0 ≤ w)
    (hE : ∀ j, ((E j).card : ℝ) ≤ w)
    (D : Fin ν → List (Fin ν) → ℝ) (hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1)
    (R : Equiv.Perm (Fin ν) → Fin ν → ℝ) (hR : ∀ π j, 0 ≤ R π j ∧ R π j ≤ 1)
    (X : Equiv.Perm (Fin ν) → ℝ)
    (hdom : ∀ π, X π ≤ ∑ j : Fin ν, if π j ∈ E j then D j (arrivalPrefix π j.val) else 0)
    (hchange : ∀ π, (∑ j : Fin ν, |D j (arrivalPrefix π j.val)-R π j|) ≤ b) :
    permutationAverage X ≤
      w/ν*permutationAverage (fun π => ∑ j : Fin ν, χ j*R π j)+
      w/ν*b+2*Real.sqrt w+(1/(ν : ℝ))*∑ j : Fin ν, max (((E j).card : ℝ)-w*χ j) 0 := by
  have hνr : (0 : ℝ) < ν := by exact_mod_cast hν
  have hs := scheduled_invisible_sampling ν hν E w hw hE D hD R X b hdom hchange
  have hp (π : Equiv.Perm (Fin ν)) :
      (∑ j : Fin ν, ((E j).card : ℝ)/ν*R π j) ≤
        w/ν*(∑ j : Fin ν, χ j*R π j)+(1/(ν : ℝ))*∑ j : Fin ν, max (((E j).card : ℝ)-w*χ j) 0 := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hunit := hR π j
    have hx : (((E j).card : ℝ)-w*χ j)*R π j ≤ max (((E j).card : ℝ)-w*χ j) 0 := by
      by_cases hnonneg : 0 ≤ ((E j).card : ℝ)-w*χ j
      · rw [max_eq_left hnonneg]
        exact mul_le_of_le_one_right hnonneg hunit.2
      · rw [max_eq_right (le_of_not_ge hnonneg)]
        exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnonneg) hunit.1
    apply (le_of_mul_le_mul_left (a := (ν : ℝ)) ?_ hνr)
    field_simp
    nlinarith
  have hh := permutationAverage_mono hp
  rw [permutationAverage_add,permutationAverage_mul,permutationAverage_const] at hh
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCarrierHazardPointwise -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The grouped hazard bound before integrating any timestamps or policy
quantities. Its only extra error is the predetermined eligible-population
excess, whose expectation is already controlled uniformly in the owner
placement. This is the form needed for a whole-prior objective argument. -/
theorem grouped_carrier_hazard_pointwise {n q ν : ℕ} (hν : 0 < ν)
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ) (v : Fin (12*(n*q)) → ℝ)
    (S : Finset (Fin (n*q))) (e : Fin (12*(n*q)) → Fin ν)
    (he : Set.InjOn e (groupVertices S : Set _)) (a : Fin ν → ℝ)
    (howner : ∀ j k, a j ≠ t k)
    (D : Fin ν → List (Fin ν) → ℝ) (R : Equiv.Perm (Fin ν) → Fin ν → ℝ)
    (hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1) (hR : ∀ π j, 0 ≤ R π j ∧ R π j ≤ 1)
    (hagree : ∀ π j, (∃ i ∈ groupVertices S, e i=π j ∧
      i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)) → R π j=D j (arrivalPrefix π j.val))
    (b : ℝ) (hchange : ∀ π, (∑ j : Fin ν, |D j (arrivalPrefix π j.val)-R π j|) ≤ b) :
    permutationAverage (groupedCarrierHitCount τ v S e a (fun _ => R) t) ≤
      (12*S.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chiBlock (a j)*R π j)+
      (12*S.card : ℝ)/ν*b+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (a j) : ℝ)-12*S.card*chiBlock (a j)) 0 := by
  classical
  let E := fun j => groupedEligibleRoles τ t S e (a j)
  have hdom (π : Equiv.Perm (Fin ν)) : groupedCarrierHitCount τ v S e a (fun _ => R) t π ≤
      ∑ j : Fin ν, if π j ∈ E j then D j (arrivalPrefix π j.val) else 0 := by
    unfold groupedCarrierHitCount
    dsimp only
    apply sum_le_sum
    intro j _
    by_cases hh : ∃ i ∈ groupVertices S, e i=π j ∧
      i ∈ retainedBad (stagedGroupedClocks τ t v S e a π)
    · have hel : π j ∈ E j := grouped_carrier_hit_eligible τ t v S e a π j (howner j) hh
      rw [if_pos hh,if_pos hel,hagree π j hh]
    · rw [if_neg hh]
      split
      · exact (hD _ _).1
      · exact le_rfl
  have hh := scheduled_invisible_excess hν E (fun j => chiBlock (a j)) (12*S.card) b
    (by positivity) (fun j => groupedEligibleRoles_card_le τ t S e (a j)) D hD R hR
    (groupedCarrierHitCount τ v S e a (fun _ => R) t) hdom hchange
  simpa only [E,groupedEligibleRoles_card τ t S e he] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedPolicyHazardPointwise -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Actual-policy grouped hazard estimate at fixed distinct clocks, before
any integration. The only reassigned atoms are one complete-block class;
all other objective components are fixed. Reference decisions and their
change budget are derived from the policy's actual oracle history. The
remaining eligible-population excess is independent of policy decisions.
No measurability of accepted or rejected sets is assumed. -/
theorem grouped_policy_hazard_pointwise {Ω : Type} {n q ν g : ℕ} (hν : 0 < ν)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (history : Fin ν → List (Fin g)) (base : FanEdge (12*(n*q)) → Fin g)
    (item : Fin ν → Fin g) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hslots : StrictMono (fun j => times (item j)))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (item j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (item j))
    (hthrough : ∀ j e, e ∈ (history j).toFinset → times e ≤ times (item j))
    (w : ℝ) (other : Objective g) :
    let F := fun π S' => other S'+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
    let A := fun π j => fanTimedRejection policy cap (F π) seed times (history j) (item j)
    permutationAverage (groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ => A) t) ≤
      (12*S.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chiBlock (times (item j))*A π j)+
      (12*S.card : ℝ)/ν*(12*S.card)+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (times (item j)) : ℝ)-
          12*S.card*chiBlock (times (item j))) 0 := by
  classical
  dsimp only
  have hfixed (j : Fin ν) (e : FanEdge (12*(n*q))) (he : e ∉ (groupVertices S).image Sum.inr) :
      times (base e) ≠ times (item j) := by
    cases e with
    | inl i => rw [hgood]; exact (howner j _).symm
    | inr i => exact hbad j i (by simpa using he)
  have hclocks (π : Equiv.Perm (Fin ν)) :
      stagedGroupedClocks τ t (fun i => times (base (.inr i))) S role (fun j => times (item j)) π =
      stagedFanClocks (fun i => times (base (.inl i))) (fun i => times (base (.inr i)))
        (groupVertices S) role (fun j => times (item j)) π := by
    unfold stagedGroupedClocks
    congr 1
    funext i
    exact (hgood i).symm
  apply grouped_carrier_hazard_pointwise hν τ t (fun i => times (base (.inr i))) S role hinj
    (fun j => times (item j)) howner
    (fun j l => fanTimedRejection policy cap (fanPartialReference base item (groupVertices S) role w other j l)
      seed times (history j) (item j)) _
  · intro j l
    exact fanTimedRejection_bounds policy cap _ seed times (history j) (item j)
  · intro π j
    exact fanTimedRejection_bounds policy cap _ seed times (history j) (item j)
  · intro π j hh
    obtain ⟨i,hi,hrole,hret⟩ := hh
    rw [hclocks π] at hret
    exact fan_partial_reference_from_clocks policy cap seed times (history j) base item (groupVertices S)
      role hinj π j i hi hrole hslots (hfixed j) (hthrough j) hret w other
  · intro π
    have hh := fan_partial_reference_changed_decisions policy cap seed times history base item
      (groupVertices S) role hinj π (fun j k hk => hslots.le_iff_le.mp (hthrough j _ hk)) w other
    rwa [groupVertices_card_real S] at hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.FanPolicyFinalHazard -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Finite local fan hazard bound for the actual final policy output, with
its chronological histories supplied by the audited timestamp runner. -/
theorem fan_policy_hazard_final {Ω : Type} {R n ν : ℕ} (hν : 1 ≤ ν)
    (P : TimedPolicy Ω n) (cap : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (base : FanEdge R → Fin n)
    (item : Fin ν → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (hinj : Set.InjOn role (B : Set (Fin R)))
    (hslots : StrictMono (fun j => times (item j)))
    (ha : ∀ j, times (item j) ∈ Set.Icc (0 : ℝ) 1)
    (hfixed : ∀ j e, e ∉ B.image Sum.inr → times (base e) ≠ times (item j))
    (w : ℝ) (other : Objective n) (θ η γ : ℝ)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hηγ : η < γ)
    (G : Finset (Equiv.Perm (Fin ν)))
    (hInv : ∀ π ∈ G, ∀ j, times (item j) ≤ 1-γ →
      (inventory (stagedFanClocks (fun i => times (base (.inl i)))
        (fun i => times (base (.inr i))) B role (fun j => times (item j)) π) B (times (item j)) : ℝ) ≤
        B.card*((1-times (item j))*chi (times (item j))+θ))
    (hDen : ∀ π ∈ G, ∀ j, times (item j) ≤ 1-γ →
      (ν : ℝ)*(1-times (item j)-η) ≤ (ν-j.val : ℕ)) :
    let F := fun π S => other S+w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier base item B role π) S)
    let A := fun π j => if item j ∈ timedOutput P cap (F π) seed times then (0 : ℝ) else 1
    permutationAverage (fun π => ∑ j : Fin ν,
      if ∃ i ∈ B, role i=π j ∧ i ∈ retainedBad (stagedFanClocks
        (fun i => times (base (.inl i))) (fun i => times (base (.inr i))) B role (fun j => times (item j)) π)
      then A π j else 0) ≤
      (B.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chi (times (item j))*A π j)+
      B.card*((B.card : ℝ)/ν+(θ+η)/(γ-η)+
        ((univ.filter (fun j => 1-γ < times (item j))).card : ℝ)/ν+
        permutationAverage (fun π => if π ∉ G then (1 : ℝ) else 0)) := by
  classical
  have hh := fan_policy_hazard_prefix hν P cap seed times
    (fun j => historyThrough (timedArrivals univ times) (item j)) base item B role hinj hslots ha hfixed
    (fun j e he => historyThrough_clock_le times (item j) e (List.mem_toFinset.mp he))
    w other θ η γ hθ hη hηγ G hInv hDen
  dsimp only at hh ⊢
  simpa only [rejection_timestamp_prefix] using hh

/-- Grouped finite-prior local hazard bound for the actual final policy
output. The error is clock-only and no intermediate policy-measurability
assumption is made. Multi-component prior assembly remains separate. -/
theorem grouped_policy_hazard_final {Ω : Type} {n q ν g : ℕ} (hν : 0 < ν)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*(n*q)) → Fin g)
    (item : Fin ν → Fin g) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hslots : StrictMono (fun j => times (item j)))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (item j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (item j))
    (w : ℝ) (other : Objective g) :
    let F := fun π S' => other S'+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
    let A := fun π j => if item j ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
    permutationAverage (groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ => A) t) ≤
      (12*S.card : ℝ)/ν*permutationAverage (fun π => ∑ j : Fin ν, chiBlock (times (item j))*A π j)+
      (12*S.card : ℝ)/ν*(12*S.card)+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (times (item j)) : ℝ)-
          12*S.card*chiBlock (times (item j))) 0 := by
  classical
  have hh := grouped_policy_hazard_pointwise hν policy cap seed times
    (fun j => historyThrough (timedArrivals univ times) (item j)) base item τ t S role hinj hslots
    hgood howner hbad
    (fun j e he => historyThrough_clock_le times (item j) e (List.mem_toFinset.mp he)) w other
  dsimp only at hh ⊢
  simpa only [rejection_timestamp_prefix] using hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHazardFullPopulation -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The actual-policy grouped hazard uses the complete lower-level weighted
rejection rate. Restricting the random role assignment to a remaining
population costs at most the class size times the excluded carrier fraction.
The estimate is pointwise in all clocks and the private seed. -/
theorem grouped_policy_hazard_full_population {Ω : Type} {n q ν N g : ℕ} (hν : 0 < ν)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*(n*q)) → Fin g)
    (item : Fin ν → Fin g) (fullItem : Fin N → Fin g)
    (inc : Fin ν → Fin N) (hinc : Function.Injective inc)
    (hitem : ∀ i, item i=fullItem (inc i))
    (hfull : ∀ j, times (fullItem j) ∈ Set.Icc (0 : ℝ) 1) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hslots : StrictMono (fun j => times (item j)))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (item j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (item j))
    (w : ℝ) (other : Objective g) :
    let F := fun π S' => other S'+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
    let Afull := fun π j => if fullItem j ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
    let A := fun π j => if item j ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
    permutationAverage (groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ => A) t) ≤
      (12*S.card : ℝ)/N*permutationAverage (fun π => ∑ j : Fin N, chiBlock (times (fullItem j))*Afull π j)+
      (12*S.card : ℝ)/ν*(12*S.card)+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (times (item j)) : ℝ)-
          12*S.card*chiBlock (times (item j))) 0 + (12*S.card : ℝ)*(((N-ν : ℕ) : ℝ)/N) := by
  classical
  dsimp only
  let F := fun π S' => other S'+w*fanValue
    (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
  let Afull := fun (π : Equiv.Perm (Fin ν)) (j : Fin N) =>
    if fullItem j ∈ timedOutput policy cap (F π) seed times then (0 : ℝ) else 1
  have hg (π : Equiv.Perm (Fin ν)) (j : Fin N) :
      0 ≤ chiBlock (times (fullItem j))*Afull π j ∧
      chiBlock (times (fullItem j))*Afull π j ≤ 1 := by
    have hc := grouped_scalar.2.2 (times (fullItem j)) (hfull j)
    dsimp only [Afull]
    split_ifs <;> simp only [mul_zero,mul_one] <;> constructor <;> first | positivity | exact hc.2.1 | exact hc.2.2.1
  have hpop := averaged_weighted_population_extension hν inc hinc (12*S.card : ℝ)
    (by positivity) (fun π j => chiBlock (times (fullItem j))*Afull π j) hg
  have hbase := grouped_policy_hazard_final hν policy cap seed times base item τ t S role hinj
    hslots hgood howner hbad w other
  dsimp only [Afull,F] at hpop
  simp_rw [←hitem] at hpop
  dsimp only at hbase
  linarith only [hbase,hpop]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedActualHitCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The scheduled carrier-slot count is exactly the number of rejected
retained roles when role labels are injective on the target class. -/
theorem retained_role_hit_count {R ν : ℕ} (B T : Finset (Fin R))
    (role : Fin R → Fin ν) (hinj : Set.InjOn role (B : Set _))
    (π : Equiv.Perm (Fin ν)) (Z : Finset (Fin ν)) :
    (∑ j : Fin ν, if ∃ i ∈ B, role i=π j ∧ i ∈ T then
      (if j ∈ Z then (1 : ℝ) else 0) else 0) =
    (((B ∩ T).filter (fun i => π.symm (role i) ∈ Z)).card : ℝ) := by
  classical
  have he (j : Fin ν) : (∃ i ∈ B, role i=π j ∧ i ∈ T) ↔
      j ∈ ((B ∩ T).image role).image π.symm := by
    constructor
    · rintro ⟨i,hi,he,hiT⟩
      exact mem_image.mpr ⟨role i,mem_image.mpr ⟨i,mem_inter.mpr ⟨hi,hiT⟩,rfl⟩,
        by rw [he,π.symm_apply_apply]⟩
    · intro hj
      obtain ⟨r,hr,hj⟩ := mem_image.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact ⟨i,(mem_inter.mp hi).1,by rw [←hj,π.apply_symm_apply],(mem_inter.mp hi).2⟩
  simp_rw [he]
  have hs : (∑ j : Fin ν, if j ∈ ((B ∩ T).image role).image π.symm then
      (if j ∈ Z then (1 : ℝ) else 0) else 0) =
      ((((B ∩ T).image role).image π.symm ∩ Z).card : ℝ) := by
    simp_rw [←ite_and]
    simp only [←mem_inter,sum_boole,filter_mem_eq_inter,univ_inter]
  rw [hs]
  exact fan_role_sample_card_injOn role (B ∩ T)
    (fun _ hx _ hy h => hinj (mem_inter.mp hx).1 (mem_inter.mp hy).1 h) π Z

/-- The grouped scheduled-hit expression is the actual number of retained
class edges whose carriers are absent from the final selected set. The
objective and policy can be arbitrary; this is an exact counting identity. -/
theorem grouped_actual_hit_count {n q ν g : ℕ}
    (base : FanEdge (12*(n*q)) → Fin g) (item : Fin ν → Fin g)
    (times : Fin g → ℝ) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (π : Equiv.Perm (Fin ν)) (out : Finset (Fin g)) :
    groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ _ j => if item j ∈ out then (0 : ℝ) else 1) t π =
    (((groupVertices S).filter (fun i =>
      i ∈ retainedBad (fun x => times (fanPartialRoleCarrier base item (groupVertices S) role π x)) ∧
      fanPartialRoleCarrier base item (groupVertices S) role π (.inr i) ∉ out)).card : ℝ) := by
  classical
  let T := retainedBad (stagedGroupedClocks τ t (fun i => times (base (.inr i))) S role
    (fun j => times (item j)) π)
  let Z := univ.filter (fun j => item j ∉ out)
  have hclock : (fun x => times (fanPartialRoleCarrier base item (groupVertices S) role π x))=
      stagedGroupedClocks τ t (fun i => times (base (.inr i))) S role (fun j => times (item j)) π := by
    rw [fan_partial_clocks]
    unfold stagedGroupedClocks
    congr 1
    funext i
    exact hgood i
  have hh := retained_role_hit_count (groupVertices S) T role hinj π Z
  have hdec (j : Fin ν) : (if item j ∈ out then (0 : ℝ) else 1)=(if j ∈ Z then 1 else 0) := by
    simp only [Z,mem_filter,mem_univ,true_and]
    split_ifs <;> simp_all
  unfold groupedCarrierHitCount
  simp_rw [hdec]
  rw [hh,hclock]
  congr 2
  ext i
  by_cases hi : i ∈ groupVertices S
  · simp only [mem_filter,mem_inter,hi,true_and]
    have hc : fanPartialRoleCarrier base item (groupVertices S) role π (.inr i)=item (π.symm (role i)) := by
      simp only [fanPartialRoleCarrier,Sum.elim_inr,if_pos hi]
    rw [hc]
    simp only [Z,T,mem_filter,mem_univ,true_and]
  · simp [mem_filter,mem_inter,hi]

/-- The exact hit-count identity with a prior-dependent output map, so the
actual policy can be substituted without unfolding the hit-count definition. -/
theorem grouped_actual_hit_count_prior {n q ν g : ℕ}
    (base : FanEdge (12*(n*q)) → Fin g) (item : Fin ν → Fin g)
    (times : Fin g → ℝ) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (out : Equiv.Perm (Fin ν) → Finset (Fin g)) (π : Equiv.Perm (Fin ν)) :
    groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
      (fun j => times (item j)) (fun _ π' j => if item j ∈ out π' then (0 : ℝ) else 1) t π =
    (((groupVertices S).filter (fun i =>
      i ∈ retainedBad (fun x => times (fanPartialRoleCarrier base item (groupVertices S) role π x)) ∧
      fanPartialRoleCarrier base item (groupVertices S) role π (.inr i) ∉ out π)).card : ℝ) := by
  exact grouped_actual_hit_count base item times τ t S role hinj hgood π (out π)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedActualHazardFinal -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- Finite-prior `bu3:hazard` for actual retained/rejected class edges and
the full lower-level final rejection measure. The complete error is explicit
and clock-only. No intermediate decision-measurability premise is used. -/
theorem grouped_actual_hazard_final {Ω : Type} {n q ν N g : ℕ} (hν : 0 < ν)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*(n*q)) → Fin g)
    (item : Fin ν → Fin g) (fullItem : Fin N → Fin g)
    (inc : Fin ν → Fin N) (hinc : Function.Injective inc)
    (hitem : ∀ i, item i=fullItem (inc i))
    (a : Fin N → FanTime) (ha : ∀ j, (a j : ℝ)=times (fullItem j)) (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ)
    (S : Finset (Fin (n*q))) (role : Fin (12*(n*q)) → Fin ν)
    (hinj : Set.InjOn role (groupVertices S : Set _))
    (hslots : StrictMono (fun j => times (item j)))
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (item j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (item j))
    (w : ℝ) (other : Objective g) :
    let F : Equiv.Perm (Fin ν) → Objective g := fun π S' => other S'+w*fanValue
      (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
    let out := fun π => timedOutput policy cap (F π) seed times
    let rejLaw := fun π => rejectionMeasure a (univ.filter (fun i => fullItem i ∉ out π))
    let T := fun π => retainedBad (fun x => times (fanPartialRoleCarrier base item (groupVertices S) role π x))
    permutationAverage (fun π => (((groupVertices S).filter (fun i =>
      i ∈ T π ∧ fanPartialRoleCarrier base item (groupVertices S) role π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*S.card : ℝ)*permutationAverage (fun π => ∫ u : FanTime, chiBlock u ∂rejLaw π)+
      (12*S.card : ℝ)/ν*(12*S.card)+2*Real.sqrt (12*S.card)+
      (1/(ν : ℝ))*∑ j : Fin ν,
        max ((groupedEligibleCount τ t (groupVertices S) (times (item j)) : ℝ)-
          12*S.card*chiBlock (times (item j))) 0 +
      (12*S.card : ℝ)*(((N-ν : ℕ) : ℝ)/N) := by
  classical
  let F : Equiv.Perm (Fin ν) → Objective g := fun π S' => other S'+w*fanValue
    (fanCarriedAtoms (fanPartialRoleCarrier base item (groupVertices S) role π) S')
  let out := fun π => timedOutput policy cap (F π) seed times
  have hfull (j : Fin N) : times (fullItem j) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [←ha j]
    exact (a j).property
  have hb := grouped_policy_hazard_full_population hν policy cap seed times base item fullItem
    inc hinc hitem hfull τ t S role hinj hslots hgood howner hbad w other
  have hhit (π : Equiv.Perm (Fin ν)) :
      groupedCarrierHitCount τ (fun i => times (base (.inr i))) S role
        (fun j => times (item j)) (fun _ π' j => if item j ∈ out π' then (0 : ℝ) else 1) t π =
      (((groupVertices S).filter (fun i =>
        i ∈ retainedBad (fun x => times (fanPartialRoleCarrier base item (groupVertices S) role π x)) ∧
        fanPartialRoleCarrier base item (groupVertices S) role π (.inr i) ∉ out π)).card : ℝ) :=
    grouped_actual_hit_count_prior base item times τ t S role hinj hgood out π
  have hmeasure (π : Equiv.Perm (Fin ν)) := fan_final_rejection_integral policy cap (F π) seed times
    fullItem a (fun u => chiBlock u)
  simp_rw [ha] at hmeasure
  have hmean : (12*S.card : ℝ)/N*permutationAverage (fun π => ∑ j : Fin N,
      chiBlock (times (fullItem j))*(if fullItem j ∈ out π then (0 : ℝ) else 1)) =
      (12*S.card : ℝ)*permutationAverage (fun π => ∫ u : FanTime, chiBlock u ∂
        rejectionMeasure a (univ.filter (fun i => fullItem i ∉ out π))) := by
    dsimp only [out]
    simp_rw [hmeasure]
    rw [permutationAverage_mul]
    ring
  have hhitavg := congrArg (fun f : Equiv.Perm (Fin ν) → ℝ => permutationAverage f) (funext hhit)
  dsimp only
  calc
    _ = _ := hhitavg.symm
    _ ≤ _ := hb
    _ = _ := by rw [hmean]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFullPriorHazard -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- Whole-role-prior `bu3:hazard` for an explicitly conditioned family.
Other components depend only on the observed outside-role slots; the target
class uses the complementary roles. The remaining population and local
oracle are constructed, and their finite averages are lifted to the full
uniform prior. All errors are clock-only. Instantiating this family form
for every class of the complete multi-level construction remains separate. -/
theorem grouped_full_prior_hazard {Ω : Type} {n q g N : ℕ}
    (O : Finset (Fin N)) (hO : O.card < N)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*(n*q)) → Fin g) (fullItem : Fin N → Fin g)
    (hslots : StrictMono (fun j => times (fullItem j)))
    (a : Fin N → FanTime) (ha : ∀ j, (a j : ℝ)=times (fullItem j))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ) (S : Finset (Fin (n*q)))
    (role : Fin (12*(n*q)) → Fin N) (hinj : Set.InjOn role (groupVertices S : Set _))
    (hout : ∀ i ∈ groupVertices S, role i ∉ O)
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)))
    (howner : ∀ j k, times (fullItem j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (fullItem j))
    (other : ({r : Fin N // r ∈ O} → Fin N) → Objective g) (w : ℝ) :
    let carrier := fun π => fanPartialRoleCarrier base fullItem (groupVertices S) role π
    let F : Equiv.Perm (Fin N) → Objective g := fun π X => other (outsideRoleSlots O π) X+
      w*fanValue (fanCarriedAtoms (carrier π) X)
    let out := fun π => timedOutput policy cap (F π) seed times
    permutationAverage (fun π => (((groupVertices S).filter (fun i =>
      i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*S.card : ℝ)*permutationAverage (fun π => ∫ u : FanTime, chiBlock u ∂
        rejectionMeasure a (univ.filter (fun i => fullItem i ∉ out π)))+
      permutationAverage (fun π =>
        (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card*(12*S.card)+
        2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
          (fun i => times (fullItem (remainingCarrierEmbedding (outsideRoleSlots O π) i)))+
        (12*S.card : ℝ)*(((N-(remainingCarrierSlots (outsideRoleSlots O π)).card : ℕ) : ℝ)/N)) := by
  classical
  let carrier := fun π => fanPartialRoleCarrier base fullItem (groupVertices S) role π
  let F : Equiv.Perm (Fin N) → Objective g := fun π X => other (outsideRoleSlots O π) X+
    w*fanValue (fanCarriedAtoms (carrier π) X)
  let X := fun π => (((groupVertices S).filter (fun i =>
    i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉
      timedOutput policy cap (F π) seed times)).card : ℝ)
  let Y := fun π => ∫ u : FanTime, chiBlock u ∂rejectionMeasure a
    (univ.filter (fun i => fullItem i ∉ timedOutput policy cap (F π) seed times))
  let E := fun π =>
    (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card*(12*S.card)+
    2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
      (fun i => times (fullItem (remainingCarrierEmbedding (outsideRoleSlots O π) i)))+
    (12*S.card : ℝ)*(((N-(remainingCarrierSlots (outsideRoleSlots O π)).card : ℕ) : ℝ)/N)
  change permutationAverage X ≤ (12*S.card : ℝ)*permutationAverage Y+permutationAverage E
  apply remaining_prior_bound O X Y E (12*S.card : ℝ)
  intro π
  let ν := (remainingCarrierSlots (outsideRoleSlots O π)).card
  let inc := remainingCarrierEmbedding (outsideRoleSlots O π)
  let item := fun i => fullItem (inc i)
  have hν : 0 < ν := by dsimp only [ν]; rw [remaining_carrier_card]; omega
  obtain ⟨localRole,hlocal,hmatch⟩ := exists_remaining_fan_roles O (groupVertices S) role hinj hout π hO
  let localF : Equiv.Perm (Fin ν) → Objective g := fun ρ X => other (outsideRoleSlots O π) X+
    w*fanValue (fanCarriedAtoms (fanPartialRoleCarrier (carrier π) item (groupVertices S) localRole ρ) X)
  have hF (ρ : Equiv.Perm (Fin ν)) : F (π*embeddedCarrierPerm inc ρ)=localF ρ :=
    remaining_fan_objective_reindex O base fullItem (groupVertices S) role π localRole hmatch other w ρ
  have hc (ρ : Equiv.Perm (Fin ν)) : carrier (π*embeddedCarrierPerm inc ρ)=
      fanPartialRoleCarrier (carrier π) item (groupVertices S) localRole ρ :=
    partial_carrier_embedded_reindex base fullItem (groupVertices S) role π inc localRole hmatch ρ
  have hg : ∀ i, times (carrier π (.inl i))=t (spokeOwner τ (groupOf i)) := hgood
  have hb : ∀ j i, i ∉ groupVertices S → times (carrier π (.inr i)) ≠ times (item j) := by
    intro j i hi
    simpa only [carrier,fanPartialRoleCarrier,Sum.elim_inr,if_neg hi] using hbad (inc j) i hi
  have hloc := grouped_actual_hazard_final hν policy cap seed times (carrier π) item fullItem
    inc inc.injective (fun _ => rfl) a ha τ t S localRole hlocal
    (remaining_carrier_strictMono (outsideRoleSlots O π) (fun j => times (fullItem j)) hslots)
    hg (fun j k => howner (inc j) k) hb w (other (outsideRoleSlots O π))
  have hX (ρ : Equiv.Perm (Fin ν)) : X (π*embeddedCarrierPerm inc ρ)=
      (((groupVertices S).filter (fun i =>
        i ∈ retainedBad (fun x => times (fanPartialRoleCarrier (carrier π) item (groupVertices S) localRole ρ x)) ∧
        fanPartialRoleCarrier (carrier π) item (groupVertices S) localRole ρ (.inr i) ∉
          timedOutput policy cap (localF ρ) seed times)).card : ℝ) := by
    dsimp only [X]
    rw [hF,hc]
  have hY (ρ : Equiv.Perm (Fin ν)) : Y (π*embeddedCarrierPerm inc ρ)=
      ∫ u : FanTime, chiBlock u ∂rejectionMeasure a
        (univ.filter (fun i => fullItem i ∉ timedOutput policy cap (localF ρ) seed times)) := by
    dsimp only [Y]
    rw [hF]
  have hXa := congrArg (fun f : Equiv.Perm (Fin ν) → ℝ => permutationAverage f) (funext hX)
  have hYa := congrArg (fun f : Equiv.Perm (Fin ν) → ℝ => permutationAverage f) (funext hY)
  rw [hXa,hYa]
  simpa only [localF,E,ν,inc,item,groupedHazardExcess,add_assoc] using hloc

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedHazardIndexTransport -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

/-- The actual full-role-prior hazard bound with an explicit equality
between the physical block count and n*q. This matches the isolated-pool
indexing while preserving the original owner concentration statistic. -/
theorem grouped_full_prior_hazard_transport {Ω : Type} {n q b g N : ℕ} (hb : b=n*q)
    (O : Finset (Fin N)) (hO : O.card < N)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (base : FanEdge (12*b) → Fin g) (fullItem : Fin N → Fin g)
    (hslots : StrictMono (fun j => times (fullItem j)))
    (a : Fin N → FanTime) (ha : ∀ j, (a j : ℝ)=times (fullItem j))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ) (S : Finset (Fin (n*q)))
    (role : Fin (12*b) → Fin N) (hinj : Set.InjOn role (groupVertices (univ.filter (fun p : Fin b => Fin.cast hb p ∈ S)) : Set _))
    (hout : ∀ i ∈ groupVertices (univ.filter (fun p : Fin b => Fin.cast hb p ∈ S)), role i ∉ O)
    (hgood : ∀ i, times (base (.inl i))=t (spokeOwner τ (Fin.cast hb (groupOf i))))
    (howner : ∀ j k, times (fullItem j) ≠ t k)
    (hbad : ∀ j i, i ∉ groupVertices (univ.filter (fun p : Fin b => Fin.cast hb p ∈ S)) → times (base (.inr i)) ≠ times (fullItem j))
    (other : ({r : Fin N // r ∈ O} → Fin N) → Objective g) (w : ℝ) :
    let carrier := fun π => fanPartialRoleCarrier base fullItem (groupVertices (univ.filter (fun p : Fin b => Fin.cast hb p ∈ S))) role π
    let F : Equiv.Perm (Fin N) → Objective g := fun π X => other (outsideRoleSlots O π) X+
      w*fanValue (fanCarriedAtoms (carrier π) X)
    let out := fun π => timedOutput policy cap (F π) seed times
    permutationAverage (fun π => (((groupVertices (univ.filter (fun p : Fin b => Fin.cast hb p ∈ S))).filter (fun i =>
      i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*S.card : ℝ)*permutationAverage (fun π => ∫ u : FanTime, chiBlock u ∂
        rejectionMeasure a (univ.filter (fun i => fullItem i ∉ out π)))+
      permutationAverage (fun π =>
        (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card*(12*S.card)+
        2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
          (fun i => times (fullItem (remainingCarrierEmbedding (outsideRoleSlots O π) i)))+
        (12*S.card : ℝ)*(((N-(remainingCarrierSlots (outsideRoleSlots O π)).card : ℕ) : ℝ)/N)) := by
  subst b
  have hS : univ.filter (fun p : Fin (n*q) => p ∈ S)=S := by ext p; simp
  have hinj' : Set.InjOn role (groupVertices S : Set _) := by
    simpa only [Fin.cast_refl,id_eq,hS] using hinj
  have hout' : ∀ i ∈ groupVertices S, role i ∉ O := by
    simpa only [Fin.cast_refl,id_eq,hS] using hout
  have hgood' : ∀ i, times (base (.inl i))=t (spokeOwner τ (groupOf i)) := by
    simpa only [Fin.cast_refl,id_eq] using hgood
  have hbad' : ∀ j i, i ∉ groupVertices S → times (base (.inr i)) ≠ times (fullItem j) := by
    simpa only [Fin.cast_refl,id_eq,hS] using hbad
  simpa only [Fin.cast_refl,id_eq,hS] using grouped_full_prior_hazard O hO policy cap seed times
    base fullItem hslots a ha τ t S role hinj' hout' hgood' howner hbad' other w

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductPriorHazardBlocks -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- Actual retained/rejected class count on the common product prior of
an explicit component family, with physical block count M+1=n*q. Carrier clocks may be reordered by any
permutation making them strictly increasing. The remaining-slot eligibility
error is a clock-only statistic on that same product prior. -/
theorem product_prior_hazard_blocks {Ω : Type} {r m g n q : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g) (hitem : Function.Injective item)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hb : M target+1=n*q) (hvalue : value target=fanValue) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (hO : (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν).card < ν ℓ)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (κ : Equiv.Perm (Fin (ν ℓ)))
    (hslots : StrictMono (fun j => times (item ⟨ℓ,κ j⟩)))
    (a : Fin (ν ℓ) → FanTime) (ha : ∀ j, (a j : ℝ)=times (item ⟨ℓ,κ j⟩))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin (n) → ℝ)
    (S : Finset (Fin (n*q))) (hclass : levelFanBadClass (slot target) ℓ=groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S)))
    (hgood : ∀ i, times (good target i)=t (spokeOwner τ (Fin.cast hb (groupOf i))))
    (howner : ∀ j k, times (item ⟨ℓ,κ j⟩) ≠ t k) :
    let O := multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    uniformAverage (fun π => (((groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S))).filter (fun i =>
      i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*S.card : ℝ)*uniformAverage (fun π => ∫ u : FanTime, chiBlock u ∂
        rejectionMeasure a (univ.filter (fun i => item ⟨ℓ,κ i⟩ ∉ out π)))+
      uniformAverage (fun (π : ∀ j, Equiv.Perm (Fin (ν j))) =>
        (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O (π ℓ*κ))).card*(12*S.card)+
        2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
          (fun i => times (item ⟨ℓ,κ (remainingCarrierEmbedding (outsideRoleSlots O (π ℓ*κ)) i)⟩))+
        (12*S.card : ℝ)*(((ν ℓ-(remainingCarrierSlots (outsideRoleSlots O (π ℓ*κ))).card : ℕ) : ℝ)/(ν ℓ))) := by
  classical
  let R := fun c => 12*(M c+1)
  let O := multiLevelOutsideRoles R slot target ℓ hν
  let role := levelFanRole (slot target) ℓ hν
  let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
  let F := multiLevelFanObjective R ν good item slot value w fixed
  let out := fun π => timedOutput policy cap (F π) seed times
  let X := fun π => (((groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S))).filter (fun i =>
    i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉ out π)).card : ℝ)
  let Y := fun π => ∫ u : FanTime, chiBlock u ∂
    rejectionMeasure a (univ.filter (fun i => item ⟨ℓ,κ i⟩ ∉ out π))
  let E := fun (π : ∀ j, Equiv.Perm (Fin (ν j))) =>
    (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O (π ℓ*κ))).card*(12*S.card)+
    2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
      (fun i => times (item ⟨ℓ,κ (remainingCarrierEmbedding (outsideRoleSlots O (π ℓ*κ)) i)⟩))+
    (12*S.card : ℝ)*(((ν ℓ-(remainingCarrierSlots (outsideRoleSlots O (π ℓ*κ))).card : ℕ) : ℝ)/(ν ℓ))
  change uniformAverage X ≤ (12*S.card : ℝ)*uniformAverage Y+uniformAverage E
  apply product_prior_ordered_coordinate_bound ν ℓ κ X Y E _
  intro π
  let other : ({j : Fin (ν ℓ) // j ∈ O} → Fin (ν ℓ)) → Objective g := fun obs => multiLevelOtherOracle R ν good item slot value w fixed target π ℓ hν
    (fun r => κ (obs r))
  let localCarrier := fun ρ => fanPartialRoleCarrier (carrier π) (fun j => item ⟨ℓ,κ j⟩)
    (groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S))) role ρ
  let localF : Equiv.Perm (Fin (ν ℓ)) → Objective g := fun ρ X =>
    other (outsideRoleSlots O ρ) X+w target*fanValue (fanCarriedAtoms (localCarrier ρ) X)
  have hc (ρ : Equiv.Perm (Fin (ν ℓ))) : carrier (Function.update π ℓ (ρ*κ.symm))=localCarrier ρ := by
    dsimp only [carrier,localCarrier]
    rw [multi_level_carrier_coordinate ν (good target) item (slot target) π ℓ hν,
      partial_carrier_order_reindex,hclass]
  have hf (ρ : Equiv.Perm (Fin (ν ℓ))) : F (Function.update π ℓ (ρ*κ.symm))=localF ρ := by
    have hh := multi_level_objective_ordered_coordinate R ν good item slot value w fixed target π ℓ hν κ ρ
    rw [hvalue,hclass] at hh
    exact hh
  have hs : Function.Injective (slot target) := by
    intro i j hij
    have he : (⟨target,i⟩ : (c : Fin r) × Fin (12*(M c+1)))=⟨target,j⟩ := hinj hij
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  have hrole : Set.InjOn role (groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S)) : Set _) := by
    rw [←hclass]
    exact level_fan_role_injOn (slot target) hs ℓ hν
  have hout : ∀ i ∈ groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S)), role i ∉ O := by
    rw [←hclass]
    exact target_level_role_not_mem R slot hinj target ℓ hν
  have hbad : ∀ j i, i ∉ groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S)) → times (carrier π (.inr i)) ≠ times (item ⟨ℓ,κ j⟩) := by
    intro j i hi he
    apply multi_level_bad_other_level ν (good target) item hitem (slot target) π ℓ i
      (by rwa [hclass]) (κ j)
    exact ht he
  have hh := grouped_full_prior_hazard_transport hb O hO policy cap seed times (carrier π) (fun j => item ⟨ℓ,κ j⟩)
    hslots a ha τ t S role hrole hout hgood howner hbad other (w target)
  let localX := fun ρ => (((groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S))).filter (fun i =>
    i ∈ retainedBad (fun x => times (localCarrier ρ x)) ∧ localCarrier ρ (.inr i) ∉
      timedOutput policy cap (localF ρ) seed times)).card : ℝ)
  let localY := fun ρ => ∫ u : FanTime, chiBlock u ∂rejectionMeasure a
    (univ.filter (fun i => item ⟨ℓ,κ i⟩ ∉ timedOutput policy cap (localF ρ) seed times))
  let localE := fun ρ =>
    (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O ρ)).card*(12*S.card)+
    2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
      (fun i => times (item ⟨ℓ,κ (remainingCarrierEmbedding (outsideRoleSlots O ρ) i)⟩))+
    (12*S.card : ℝ)*(((ν ℓ-(remainingCarrierSlots (outsideRoleSlots O ρ)).card : ℕ) : ℝ)/(ν ℓ))
  change permutationAverage localX ≤ (12*S.card : ℝ)*permutationAverage localY+permutationAverage localE at hh
  have hx : (fun ρ => X (Function.update π ℓ (ρ*κ.symm)))=localX := by
    funext ρ
    dsimp only [X,localX,out]
    simp only [hf,hc]
  have hy : (fun ρ => Y (Function.update π ℓ (ρ*κ.symm)))=localY := by
    funext ρ
    dsimp only [Y,localY,out]
    simp only [hf]
  have he : (fun ρ => E (Function.update π ℓ (ρ*κ.symm)))=localE := by
    funext ρ
    have hr : (ρ*κ.symm)*κ=ρ := by
      change (ρ*κ⁻¹)*κ=ρ
      group
    change localE ((Function.update π ℓ (ρ*κ.symm)) ℓ*κ)=localE ρ
    rw [Function.update_self,hr]
  rw [hx,hy,he]
  exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardRemainingEnvelope -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Restricting a nonnegative eligibility excess to an injected carrier
population costs only the reciprocal retained-population fraction. -/
theorem grouped_hazard_excess_subpopulation {n q ν N : ℕ}
    (hν : 0 < ν) (hN : 0 < N) (τ : Equiv.Perm (Fin (n*q)))
    (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin N → ℝ)
    (inc : Fin ν → Fin N) (hinj : Function.Injective inc) :
    groupedHazardExcess τ t S (fun i => a (inc i)) ≤
      ((N : ℝ)/ν)*groupedHazardExcess τ t S a := by
  classical
  let f := fun j : Fin N => max ((groupedEligibleCount τ t (groupVertices S) (a j) : ℝ)-
    12*S.card*chiBlock (a j)) 0
  have he : (∑ i : Fin ν, f (inc i))=∑ j ∈ univ.image inc, f j := by
    rw [sum_image]
    exact fun i _ j _ hij => hinj hij
  have hh : (∑ i : Fin ν, f (inc i)) ≤ ∑ j : Fin N, f j := by
    rw [he]
    exact sum_le_univ_sum_of_nonneg (fun j => le_max_right _ _)
  have hνr : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  change (1/(ν : ℝ))*(∑ i : Fin ν, f (inc i)) ≤ ((N : ℝ)/ν)*((1/(N : ℝ))*(∑ j, f j))
  calc
    _ ≤ (1/(ν : ℝ))*(∑ j : Fin N, f j) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp

/-- A pointwise envelope removes all conditioning and clock-ordering
permutations from the hazard error. Its only statistic is the full-level
eligibility excess, simplifying subsequent global-clock integration. -/
theorem remaining_hazard_excess_envelope {n q N : ℕ}
    (O : Finset (Fin N)) (hO : O.card < N) (π κ : Equiv.Perm (Fin N))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin N → ℝ) :
    groupedHazardExcess τ t S (fun i => a (κ (remainingCarrierEmbedding (outsideRoleSlots O π) i))) ≤
      ((N : ℝ)/(N-O.card : ℕ))*groupedHazardExcess τ t S a := by
  have hν : 0 < (remainingCarrierSlots (outsideRoleSlots O π)).card := by
    rw [remaining_carrier_card]
    omega
  have hh := grouped_hazard_excess_subpopulation hν (by omega : 0 < N) τ t S a
    (fun i => κ (remainingCarrierEmbedding (outsideRoleSlots O π) i))
    (κ.injective.comp (remainingCarrierEmbedding (outsideRoleSlots O π)).injective)
  calc
    _ ≤ ((N : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card)*groupedHazardExcess τ t S a := hh
    _ = _ := by rw [remaining_carrier_card]

/-- The complete finite hazard error admits the same unconditioned
clock-only envelope; the remaining population is exactly N-|O|. -/
theorem remaining_hazard_error_envelope {n q N : ℕ}
    (O : Finset (Fin N)) (hO : O.card < N) (π κ : Equiv.Perm (Fin N))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin n → ℝ) (S : Finset (Fin (n*q))) (a : Fin N → ℝ) :
    (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card*(12*S.card)+
      2*Real.sqrt (12*S.card)+groupedHazardExcess τ t S
        (fun i => a (κ (remainingCarrierEmbedding (outsideRoleSlots O π) i)))+
      (12*S.card : ℝ)*(((N-(remainingCarrierSlots (outsideRoleSlots O π)).card : ℕ) : ℝ)/N) ≤
    (12*S.card : ℝ)/(N-O.card : ℕ)*(12*S.card)+2*Real.sqrt (12*S.card)+
      ((N : ℝ)/(N-O.card : ℕ))*groupedHazardExcess τ t S a+
      (12*S.card : ℝ)*((O.card : ℝ)/N) := by
  calc
    _ ≤ (12*S.card : ℝ)/(remainingCarrierSlots (outsideRoleSlots O π)).card*(12*S.card)+
      2*Real.sqrt (12*S.card)+((N : ℝ)/(N-O.card : ℕ))*groupedHazardExcess τ t S a+
      (12*S.card : ℝ)*(((N-(remainingCarrierSlots (outsideRoleSlots O π)).card : ℕ) : ℝ)/N) := by
        linarith [remaining_hazard_excess_envelope O hO π κ τ t S a]
    _ = _ := by rw [remaining_carrier_card,Nat.sub_sub_self hO.le]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductPriorHazardEnvelope -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- Actual common-prior hazard with an unconditioned full-level clock
error. The error is independent of every role-prior outcome and of the
carrier-clock ordering permutation. All finite load corrections remain. -/
theorem product_prior_hazard_envelope {Ω : Type} {r m g n q : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g) (hitem : Function.Injective item)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hb : M target+1=n*q) (hvalue : value target=fanValue) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (hO : (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν).card < ν ℓ)
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (κ : Equiv.Perm (Fin (ν ℓ)))
    (hslots : StrictMono (fun j => times (item ⟨ℓ,κ j⟩)))
    (a : Fin (ν ℓ) → FanTime) (ha : ∀ j, (a j : ℝ)=times (item ⟨ℓ,κ j⟩))
    (τ : Equiv.Perm (Fin (n*q))) (t : Fin (n) → ℝ)
    (S : Finset (Fin (n*q))) (hclass : levelFanBadClass (slot target) ℓ=groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S)))
    (hgood : ∀ i, times (good target i)=t (spokeOwner τ (Fin.cast hb (groupOf i))))
    (howner : ∀ j k, times (item ⟨ℓ,κ j⟩) ≠ t k) :
    let O := multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    uniformAverage (fun π => (((groupVertices (univ.filter (fun p : Fin (M target+1) => Fin.cast hb p ∈ S))).filter (fun i =>
      i ∈ retainedBad (fun x => times (carrier π x)) ∧ carrier π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*S.card : ℝ)*uniformAverage (fun π => ∫ u : FanTime, chiBlock u ∂
        rejectionMeasure a (univ.filter (fun i => item ⟨ℓ,κ i⟩ ∉ out π)))+
      ((12*S.card : ℝ)/(ν ℓ-O.card : ℕ)*(12*S.card)+2*Real.sqrt (12*S.card)+
        ((ν ℓ : ℝ)/(ν ℓ-O.card : ℕ))*groupedHazardExcess τ t S (fun j => times (item ⟨ℓ,j⟩))+
        (12*S.card : ℝ)*((O.card : ℝ)/(ν ℓ))) := by
  let O := multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target ℓ hν
  have hh := product_prior_hazard_blocks M ν good item hitem slot hinj value w fixed target hb hvalue
    ℓ hν hO policy cap seed times ht κ hslots a ha τ t S hclass hgood howner
  have he (π : ∀ j, Equiv.Perm (Fin (ν j))) := remaining_hazard_error_envelope O hO (π ℓ*κ) κ
    τ t S (fun j => times (item ⟨ℓ,j⟩))
  have havg := uniformAverage_mono he
  rw [uniformAverage_const] at havg
  exact hh.trans (add_le_add (le_refl _) havg)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedClassCount -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Disjoint classes covering the block positions partition the retained
bad edges with rejected carriers exactly. This permits summing the local
actual class-hazard counts on one common prior without losing or duplicating
an edge. -/
theorem grouped_rejected_class_partition {M g L : ℕ}
    (S : Fin L → Finset (Fin M))
    (hdis : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ S d)
    (T : Finset (Fin (12*M))) (carrier : Fin (12*M) → Fin g) (out : Finset (Fin g)) :
    (∑ d : Fin L, ((groupVertices (S d)).filter (fun i => i ∈ T ∧ carrier i ∉ out)).card) =
      (T\(univ.filter (fun i => carrier i ∈ out))).card := by
  classical
  let D := fun d => (groupVertices (S d)).filter (fun i => i ∈ T ∧ carrier i ∉ out)
  have hd : ((univ : Finset (Fin L)) : Set (Fin L)).PairwiseDisjoint D := by
    intro d hd c hc hdc
    apply disjoint_left.mpr
    intro i hid hic
    have hiS : groupOf i ∈ S d := (mem_filter.mp (mem_filter.mp hid).1).2
    have hiS' : groupOf i ∈ S c := (mem_filter.mp (mem_filter.mp hic).1).2
    exact disjoint_left.mp (hdis hdc) hiS hiS'
  have he : univ.biUnion D=T\(univ.filter (fun i => carrier i ∈ out)) := by
    ext i
    constructor
    · intro hi
      obtain ⟨d,_,hi⟩ := mem_biUnion.mp hi
      have hh := (mem_filter.mp hi).2
      exact mem_sdiff.mpr ⟨hh.1,by simpa only [mem_filter,mem_univ,true_and] using hh.2⟩
    · intro hi
      have hh := mem_sdiff.mp hi
      obtain ⟨d,hd⟩ := hcover (groupOf i)
      apply mem_biUnion.mpr
      exact ⟨d,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hd⟩,
        hh.1,by simpa only [mem_filter,mem_univ,true_and] using hh.2⟩⟩
  rw [←he,card_biUnion hd]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.HazardPriorAggregation -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Assemble all actual class hazard estimates on one finite prior.
The disjoint covering classes partition the retained rejected bad edges
exactly; each local score and error keeps the same final output/prior. -/
theorem actual_hazard_prior_aggregation {α : Type*} [Fintype α] {M g L : ℕ}
    (S : Fin L → Finset (Fin M)) (hdis : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ S d)
    (T : α → Finset (Fin (12*M))) (carrier : α → Fin (12*M) → Fin g)
    (out : α → Finset (Fin g)) (w : Fin L → ℝ) (Q err : Fin L → α → ℝ)
    (hlocal : ∀ d, uniformAverage (fun π => (((groupVertices (S d)).filter
      (fun i => i ∈ T π ∧ carrier π i ∉ out π)).card : ℝ)) ≤
        w d*uniformAverage (Q d)+uniformAverage (err d)) :
    uniformAverage (fun π => ((T π\(univ.filter (fun i => carrier π i ∈ out π))).card : ℝ)) ≤
      uniformAverage (fun π => ∑ d : Fin L, w d*Q d π)+∑ d : Fin L, uniformAverage (err d) := by
  classical
  have he (π : α) : ((T π\(univ.filter (fun i => carrier π i ∈ out π))).card : ℝ) =
      ∑ d : Fin L, (((groupVertices (S d)).filter (fun i => i ∈ T π ∧ carrier π i ∉ out π)).card : ℝ) := by
    exact_mod_cast (grouped_rejected_class_partition S hdis hcover (T π) (carrier π) (out π)).symm
  simp_rw [he,uniformAverage_sum,uniformAverage_mul]
  have hh := sum_le_sum (s := (univ : Finset (Fin L))) (fun d _ => hlocal d)
  rwa [sum_add_distrib] at hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RejectionMeasureReindex -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Reordering the carrier list leaves its atomic rejection measure
unchanged. This holds for every rejected set, including tied clocks. -/
theorem rejectionMeasure_reindex {n : ℕ} (t : Fin n → FanTime) (Z : Finset (Fin n))
    (κ : Equiv.Perm (Fin n)) :
    rejectionMeasure (fun i => t (κ i)) (univ.filter (fun i => κ i ∈ Z))=rejectionMeasure t Z := by
  classical
  unfold rejectionMeasure
  congr 1
  rw [sum_filter]
  have he := Equiv.sum_comp κ (fun j => if j ∈ Z then Measure.dirac (t j) else 0)
  rw [he,←sum_filter]
  have hZ : univ.filter (fun j => j ∈ Z)=Z := by ext j; simp
  rw [hZ]

/-- The actual lower-level rejection measure is identical in sorted and
original carrier coordinates. No policy-output measurability is involved. -/
theorem actual_rejection_measure_reindex {n g : ℕ} (t : Fin n → FanTime)
    (item : Fin n → Fin g) (out : Finset (Fin g)) (κ : Equiv.Perm (Fin n)) :
    rejectionMeasure (fun i => t (κ i)) (univ.filter (fun i => item (κ i) ∉ out))=
      rejectionMeasure t (univ.filter (fun i => item i ∉ out)) := by
  simpa only [mem_filter,mem_univ,true_and] using
    rejectionMeasure_reindex t (univ.filter (fun i => item i ∉ out)) κ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedProductFanRowBound -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- Complete finite-prior one-fan row bound for the explicit component
family. Actual hazard and joint credits are assembled with canonical
rank-credit/shared deficits. Every additive error is clock-only; the
baseline is still the actual retained-edge baseline for later integration. -/
theorem grouped_product_fan_row_bound (sampling : TransferInternalPoolSampling)
    {Ω : Type} {r m g n q L : ℕ} (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g) (hitem : Function.Injective item)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hvalue : value target=fanValue) (ℓ : Fin L → Fin m) (hν : ∀ d, 0 < ν (ℓ d))
    (hO : ∀ d, (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)).card < ν (ℓ d))
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (ownerItem : Fin n → Fin g)
    (hb : M target+1=n*q) (t : Fin n → FanTime) (htime : ∀ b, (t b : ℝ)=times (ownerItem b))
    (τ : Equiv.Perm (Fin (n*q))) (e : Fin (M target+1) ≃ Fin (n*q)) (he : e=finCongr hb)
    (S : Fin L → Finset (Fin (n*q))) (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hcover : ∀ p : Fin (n*q), ∃ d, p ∈ S d)
    (hclass : ∀ d, levelFanBadClass (slot target) (ℓ d)=groupVertices (univ.filter (fun p => e p ∈ S d)))
    (hgood : ∀ i, good target i=ownerItem (spokeOwner τ (e (groupOf i))))
    (a : ∀ d, Fin (ν (ℓ d)) → FanTime) (ha : ∀ d j, (a d j : ℝ)=times (item ⟨ℓ d,j⟩))
    (κ : ∀ d, Equiv.Perm (Fin (ν (ℓ d))))
    (hslots : ∀ d, StrictMono (fun j => times (item ⟨ℓ d,κ d j⟩)))
    (howner : ∀ d j b, item ⟨ℓ d,j⟩ ≠ ownerItem b) :
    let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
    let B := fun d => levelFanBadClass (slot target) (ℓ d)
    let A := fun b d => 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-times (ownerItem b))^2
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    let Z := fun π => univ.filter (fun b => ownerItem b ∉ out π)
    let pool := fun b d π => isolatedFanPool (ownerInteriorPool τ b (S d) e) (times (ownerItem b))
      (fun i => times (carrier π (.inr i)))
    let T := fun π => retainedBad (fun x => times (carrier π x))
    let accepted := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
    let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
    let H := fun d => (12*(S d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ)*(12*(S d).card)+
      2*Real.sqrt (12*(S d).card)+((ν (ℓ d) : ℝ)/(ν (ℓ d)-(O d).card : ℕ))*
        groupedHazardExcess τ (fun b => t b) (S d) (fun j => times (item ⟨ℓ d,j⟩))+
      (12*(S d).card : ℝ)*(((O d).card : ℝ)/(ν (ℓ d)))
    uniformAverage (fun π => fanValue (fanCarriedAtoms (carrier π) (out π))) ≤
      uniformAverage (fun π => (12*(M target+1) : ℝ)-(T π).card+(∑ d : Fin L, (12*(S d).card : ℝ)*
        ∫ u : FanTime, chiBlock u ∂rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π)))-
        12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)+
        groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π))-
      uniformAverage (fun π => ∑ b ∈ Z π, ∑ d : Fin L, A b d*
        (rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real
          {u : FanTime | (u : ℝ) < times (ownerItem b)})+
      ∑ b : Fin n, ∑ d : Fin L, uniformAverage (fun π =>
        |(11*(pool b d π).card : ℝ)-A b d|+Real.sqrt (11*(pool b d π).card)+
        (11*(pool b d π).card : ℝ)*(((B d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ))+
        A b d*(((O d).card : ℝ)/(ν (ℓ d))))+
      ∑ d : Fin L, H d := by
  classical
  subst e
  let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
  let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
  let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
  let out := fun π => timedOutput policy cap (F π) seed times
  let T := fun π => retainedBad (fun x => times (carrier π x))
  let Q := fun d π => ∫ u : FanTime, chiBlock u ∂rejectionMeasure (a d)
    (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))
  let H := fun d => (12*(S d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ)*(12*(S d).card)+
      2*Real.sqrt (12*(S d).card)+((ν (ℓ d) : ℝ)/(ν (ℓ d)-(O d).card : ℕ))*
        groupedHazardExcess τ (fun b => t b) (S d) (fun j => times (item ⟨ℓ d,j⟩))+
      (12*(S d).card : ℝ)*(((O d).card : ℝ)/(ν (ℓ d)))
  let C := fun d => univ.filter (fun p : Fin (M target+1) => finCongr hb p ∈ S d)
  have hC : Pairwise (fun d c => Disjoint (C d) (C c)) := by
    intro d c hdc
    exact disjoint_left.mpr (fun p hp hq => disjoint_left.mp (hS hdc)
      (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have hfull : ∀ p : Fin (M target+1), ∃ d, p ∈ C d := by
    intro p
    obtain ⟨d,hd⟩ := hcover (finCongr hb p)
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have hlocal (d : Fin L) : uniformAverage (fun π => (((groupVertices (C d)).filter
      (fun i => i ∈ T π ∧ carrier π (.inr i) ∉ out π)).card : ℝ)) ≤
      (12*(S d).card : ℝ)*uniformAverage (Q d)+uniformAverage (fun _ : ∀ j, Equiv.Perm (Fin (ν j)) => H d) := by
    have hg : ∀ i, times (good target i)=(t (spokeOwner τ (Fin.cast hb (groupOf i))) : ℝ) := by
      intro i
      exact (congrArg times (hgood i)).trans (htime _).symm
    have ho : ∀ j b, times (item ⟨ℓ d,κ d j⟩) ≠ (t b : ℝ) := by
      intro j b heq
      exact howner d (κ d j) b (ht (heq.trans (htime b)))
    have hh := product_prior_hazard_envelope M ν good item hitem slot hinj value w fixed target hb hvalue
      (ℓ d) (hν d) (hO d) policy cap seed times ht (κ d) (hslots d) (fun j => a d (κ d j))
      (fun j => ha d (κ d j)) τ (fun b => t b) (S d) (hclass d) hg ho
    dsimp only at hh
    simp_rw [actual_rejection_measure_reindex (a d) (fun j => item ⟨ℓ d,j⟩) _ (κ d)] at hh
    rw [uniformAverage_const]
    exact hh
  have htotal := actual_hazard_prior_aggregation C hC hfull T (fun π i => carrier π (.inr i)) out
    (fun d => (12*(S d).card : ℝ)) Q (fun d _ => H d) hlocal
  simp only [uniformAverage_const] at htotal
  have hfan := grouped_product_fan_deficit_score sampling M ν good item slot hinj value w fixed target hvalue
    ℓ hν hO policy cap seed times ht ownerItem hb t htime τ (finCongr hb) rfl S hS hclass hgood a ha
  dsimp only [T,Q,out,F,carrier,H,O] at htotal
  dsimp only at hfan ⊢
  simp only [uniformAverage_add,uniformAverage_sub] at hfan ⊢
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedJointMeasure -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The exact normalization of the selected-owner isolated credit in
`bu3:joint`. Taking g_d(t)=Λ_{j-d}(t^-) gives its strict-CDF integrand.
All owner-time ties are allowed: the identity uses the same atomic rejection
measure as the rank-credit and harmonic estimates. -/
theorem grouped_joint_measure_identity {n L : ℕ} (hn : 0 < n) (q : ℕ)
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (π : Fin L → ℝ)
    (g : Fin L → FanTime → ℝ) :
    (∑ a ∈ Z, ∑ d : Fin L, 11*(q : ℝ)*π d*(1-(t a : ℝ))^2*g d (t a)) =
      (12*(n*q : ℝ))*(11/12 : ℝ)*∑ d : Fin L,
        π d*(∫ u, (1-(u : ℝ))^2*g d u ∂rejectionMeasure t Z) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro d _
  have he : (∑ a ∈ Z, 11*(q : ℝ)*π d*(1-(t a : ℝ))^2*g d (t a)) =
      11*(q : ℝ)*π d*∑ a ∈ Z, (1-(t a : ℝ))^2*g d (t a) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  rw [he,integral_rejectionMeasure]
  field_simp
  <;> ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFanRowNormalization -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Exact normalization of every deterministic term of the grouped one-fan
row by its component weight 1/(2R), R=12nq. The class masses need not be
harmonic for this identity; that is a separate layout condition. -/
theorem grouped_fan_row_normalization {n q L : ℕ} (hn : 0 < n) (hq : 0 < q)
    (t : Fin n → FanTime) (Z : Finset (Fin n)) (S : Fin L → Finset (Fin (n*q)))
    (hazard : Fin L → ℝ) (g : Fin L → FanTime → ℝ) (base : ℝ) :
    (base+(∑ d, (12*(S d).card : ℝ)*hazard d)-12*(n*q : ℝ)*groupedGammaCredit t Z-
      (n*q : ℝ)*sigma ((Z.card : ℝ)/n)-
      (∑ a ∈ Z, ∑ d, 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-(t a : ℝ))^2*g d (t a))) /
      (24*(n*q : ℝ)) =
    base/(24*(n*q : ℝ))+
      (∑ d, (((S d).card : ℝ)/(n*q : ℕ))*hazard d)/2-
      groupedGammaCredit t Z/2-sigma ((Z.card : ℝ)/n)/24-
      (11/24 : ℝ)*(∑ d, (((S d).card : ℝ)/(n*q : ℕ))*
        ∫ u, (1-(u : ℝ))^2*g d u ∂rejectionMeasure t Z) := by
  rw [grouped_joint_measure_identity hn q t Z (fun d => ((S d).card : ℝ)/(n*q : ℕ)) g]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : (∑ d, (12*(S d).card : ℝ)*hazard d) =
      12*(n*q : ℝ)*(∑ d, (((S d).card : ℝ)/(n*q : ℕ))*hazard d) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    push_cast
    field_simp
  rw [he]
  field_simp
  <;> ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.PriorRowNormalization -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Normalizing an actual finite-prior row preserves its single common
prior, with clock deficits and other additive errors kept explicit. -/
theorem uniformAverage_normalized_row_bound {A : Type*} [Fintype A]
    (f raw joint deficit score : A → ℝ) (R err : ℝ) (hR : 0 ≤ R)
    (hraw : uniformAverage f ≤ uniformAverage (fun a => raw a+deficit a)-uniformAverage joint+err)
    (hid : ∀ a, (raw a-joint a)/R=score a) :
    uniformAverage f/R ≤ uniformAverage score+uniformAverage deficit/R+err/R := by
  have he : uniformAverage score = (uniformAverage raw-uniformAverage joint)/R := by
    change uniformAverage (fun a => score a) = _
    simp_rw [← hid]
    rw [uniformAverage_div,uniformAverage_sub]
  have hh := div_le_div_of_nonneg_right hraw hR
  rw [uniformAverage_add] at hh
  rw [he]
  linarith [show (uniformAverage raw+uniformAverage deficit-uniformAverage joint+err)/R =
    (uniformAverage raw-uniformAverage joint)/R+uniformAverage deficit/R+err/R by ring]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedProductFanNormalizedRow -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
set_option maxHeartbeats 800000

/-- The complete actual-policy fan row at its component weight 1/(2R).
Hazard, rank, shared and joint terms use the same output and finite role prior;
all canonical deficits and clock/load errors are explicit. -/
theorem grouped_product_fan_normalized_row (sampling : TransferInternalPoolSampling)
    {Ω : Type} {r m g n q L : ℕ} (hn : 0 < n) (hq : 0 < q) (M : Fin r → ℕ) (ν : Fin m → ℕ)
    (good : ∀ c, Fin (12*(M c+1)) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g) (hitem : Function.Injective item)
    (slot : ∀ c, Fin (12*(M c+1)) → (j : Fin m) × Fin (ν j))
    (hinj : Function.Injective (fun x : (c : Fin r) × Fin (12*(M c+1)) => slot x.1 x.2))
    (value : ∀ c, Finset (FanEdge (12*(M c+1))) → ℝ) (w : Fin r → ℝ) (fixed : Objective g)
    (target : Fin r) (hvalue : value target=fanValue) (ℓ : Fin L → Fin m) (hν : ∀ d, 0 < ν (ℓ d))
    (hO : ∀ d, (multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)).card < ν (ℓ d))
    (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (ht : Function.Injective times) (ownerItem : Fin n → Fin g)
    (hb : M target+1=n*q) (t : Fin n → FanTime) (htime : ∀ b, (t b : ℝ)=times (ownerItem b))
    (τ : Equiv.Perm (Fin (n*q))) (e : Fin (M target+1) ≃ Fin (n*q)) (he : e=finCongr hb)
    (S : Fin L → Finset (Fin (n*q))) (hS : Pairwise (fun d c => Disjoint (S d) (S c)))
    (hcover : ∀ p : Fin (n*q), ∃ d, p ∈ S d)
    (hclass : ∀ d, levelFanBadClass (slot target) (ℓ d)=groupVertices (univ.filter (fun p => e p ∈ S d)))
    (hgood : ∀ i, good target i=ownerItem (spokeOwner τ (e (groupOf i))))
    (a : ∀ d, Fin (ν (ℓ d)) → FanTime) (ha : ∀ d j, (a d j : ℝ)=times (item ⟨ℓ d,j⟩))
    (κ : ∀ d, Equiv.Perm (Fin (ν (ℓ d))))
    (hslots : ∀ d, StrictMono (fun j => times (item ⟨ℓ d,κ d j⟩)))
    (howner : ∀ d j b, item ⟨ℓ d,j⟩ ≠ ownerItem b) :
    let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
    let B := fun d => levelFanBadClass (slot target) (ℓ d)
    let A := fun b d => 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-times (ownerItem b))^2
    let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
    let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
    let out := fun π => timedOutput policy cap (F π) seed times
    let Z := fun π => univ.filter (fun b => ownerItem b ∉ out π)
    let pool := fun b d π => isolatedFanPool (ownerInteriorPool τ b (S d) e) (times (ownerItem b))
      (fun i => times (carrier π (.inr i)))
    let T := fun π => retainedBad (fun x => times (carrier π x))
    let accepted := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
    let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
    let H := fun d => (12*(S d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ)*(12*(S d).card)+
      2*Real.sqrt (12*(S d).card)+((ν (ℓ d) : ℝ)/(ν (ℓ d)-(O d).card : ℕ))*
        groupedHazardExcess τ (fun b => t b) (S d) (fun j => times (item ⟨ℓ d,j⟩))+
      (12*(S d).card : ℝ)*(((O d).card : ℝ)/(ν (ℓ d)))
    uniformAverage (fun π => fanValue (fanCarriedAtoms (carrier π) (out π)))/(24*(n*q : ℝ)) ≤
      uniformAverage (fun π => ((12*(M target+1) : ℝ)-(T π).card)/(24*(n*q : ℝ))+
        (∑ d : Fin L, (((S d).card : ℝ)/(n*q : ℕ))*
          ∫ u : FanTime, chiBlock u ∂rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π)))/2-
        groupedGammaCredit t (Z π)/2-sigma (((Z π).card : ℝ)/n)/24-
        (11/24 : ℝ)*(∑ d : Fin L, (((S d).card : ℝ)/(n*q : ℕ))*
          ∫ u : FanTime, (1-(u : ℝ))^2*
            (rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real
              {v : FanTime | (v : ℝ)<(u : ℝ)} ∂rejectionMeasure t (Z π)))+
      uniformAverage (fun π => groupedCreditDeficit τ t (z' π)+groupedSharedDeficit τ t (z' π))/(24*(n*q : ℝ))+
      ((∑ b : Fin n, ∑ d : Fin L, uniformAverage (fun π =>
        |(11*(pool b d π).card : ℝ)-A b d|+Real.sqrt (11*(pool b d π).card)+
        (11*(pool b d π).card : ℝ)*(((B d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ))+
        A b d*(((O d).card : ℝ)/(ν (ℓ d)))))+∑ d : Fin L, H d)/(24*(n*q : ℝ)) := by
  classical
  let O := fun d => multiLevelOutsideRoles (fun c => 12*(M c+1)) slot target (ℓ d) (hν d)
  let B := fun d => levelFanBadClass (slot target) (ℓ d)
  let A := fun b d => 11*(q : ℝ)*(((S d).card : ℝ)/(n*q : ℕ))*(1-times (ownerItem b))^2
  let carrier := fun π => multiLevelFanCarrier ν (good target) item (slot target) π
  let F := multiLevelFanObjective (fun c => 12*(M c+1)) ν good item slot value w fixed
  let out := fun π => timedOutput policy cap (F π) seed times
  let Z := fun π => univ.filter (fun b => ownerItem b ∉ out π)
  let pool := fun b d π => isolatedFanPool (ownerInteriorPool τ b (S d) e) (times (ownerItem b))
      (fun i => times (carrier π (.inr i)))
  let T := fun π => retainedBad (fun x => times (carrier π x))
  let accepted := fun π => univ.filter (fun i => carrier π (.inr i) ∈ out π)
  let z' := fun π (i : Fin (12*(n*q))) => times (carrier π (.inr (Fin.cast (congrArg (fun k => 12*k) hb.symm) i)))
  let H := fun d => (12*(S d).card : ℝ)/(ν (ℓ d)-(O d).card : ℕ)*(12*(S d).card)+
      2*Real.sqrt (12*(S d).card)+((ν (ℓ d) : ℝ)/(ν (ℓ d)-(O d).card : ℕ))*
        groupedHazardExcess τ (fun b => t b) (S d) (fun j => times (item ⟨ℓ d,j⟩))+
      (12*(S d).card : ℝ)*(((O d).card : ℝ)/(ν (ℓ d)))
  have hraw := grouped_product_fan_row_bound sampling M ν good item hitem slot hinj value w fixed
    target hvalue ℓ hν hO policy cap seed times ht ownerItem hb t htime τ e he S hS hcover hclass
    hgood a ha κ hslots howner
  let raw := fun π => (12*(M target+1) : ℝ)-(T π).card+
    (∑ d : Fin L, (12*(S d).card : ℝ)*
      ∫ u : FanTime, chiBlock u ∂rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π)))-
    12*(n*q : ℝ)*groupedGammaCredit t (Z π)-(n*q : ℝ)*sigma (((Z π).card : ℝ)/n)
  let joint := fun π => ∑ b ∈ Z π, ∑ d : Fin L, A b d*
    (rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real
      {u : FanTime | (u : ℝ)<times (ownerItem b)}
  apply uniformAverage_normalized_row_bound _ raw joint _ _ _ _ (by positivity)
  · dsimp only [raw,joint,A,T,Z,out,F,carrier] at hraw ⊢
    simp only [uniformAverage_add,uniformAverage_sub] at hraw ⊢
    linarith
  · intro π
    have hh := grouped_fan_row_normalization hn hq t (Z π) S
      (fun d => ∫ u : FanTime, chiBlock u ∂rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π)))
      (fun d u => (rejectionMeasure (a d) (univ.filter (fun j => item ⟨ℓ d,j⟩ ∉ out π))).real
        {v : FanTime | (v : ℝ)<(u : ℝ)}) ((12*(M target+1) : ℝ)-(T π).card)
    simp only [htime] at hh
    exact hh

end SubmodularSecretary.FanBound
end

/-! ## FanBound.TruncatedRejection -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Cutting off future rejected atoms does not change a strict CDF before
the cutoff, including at the cutoff itself. -/
theorem truncated_rejection_path {n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (κ s : ℝ) (hs : s ≤ κ) :
    arrivalStepPath (rejectionStepWeights (truncatedRejection t Z κ)) (fun i => (t i : ℝ)) s =
      arrivalStepPath (rejectionStepWeights Z) (fun i => (t i : ℝ)) s := by
  classical
  unfold arrivalStepPath
  apply sum_congr rfl
  intro i _
  by_cases hi : (t i : ℝ) < s
  · have hik : (t i : ℝ) ≤ κ := hi.le.trans hs
    simp [hi,rejectionStepWeights,truncatedRejection,hik]
  · simp [hi]

/-- A truncated rejection interaction is exactly the original interaction
restricted to current-level atoms at or before the cutoff. The lower-level
truncation has no further effect because its CDF is strict. -/
theorem truncated_rejection_interaction {m N : ℕ} (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j)))
    (κ : ℝ) (j : Fin m) :
    arrivalInteraction N L (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) κ))
      (fun j i => (t j i : ℝ)) j =
    ∑ i : Fin (L j), if (t j i : ℝ) ≤ κ then
      rejectionStepWeights (Z j) i * levelKernel N
        (fun k => arrivalStepPath (rejectionStepWeights (Z k)) (fun a => (t k a : ℝ))) j (t j i) else 0 := by
  classical
  unfold arrivalInteraction
  dsimp only
  apply sum_congr rfl
  intro i _
  by_cases hi : (t j i : ℝ) ≤ κ
  · rw [if_pos hi]
    have hw : rejectionStepWeights (truncatedRejection (t j) (Z j) κ) i = rejectionStepWeights (Z j) i := by
      simp [rejectionStepWeights,truncatedRejection,hi]
    rw [hw]
    congr 1
    unfold levelKernel
    apply sum_congr rfl
    intro d _
    dsimp only
    rw [truncated_rejection_path (t (cyclicPrevious j (d.val+1)))
      (Z (cyclicPrevious j (d.val+1))) κ (t j i) hi]
  · have hw : rejectionStepWeights (truncatedRejection (t j) (Z j) κ) i = 0 := by
      simp [rejectionStepWeights,truncatedRejection,hi]
    rw [if_neg hi,hw,zero_mul]

lemma rejection_levelKernel_nonneg {m N : ℕ} (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) (s : ℝ) :
    0 ≤ levelKernel N (fun k => arrivalStepPath (rejectionStepWeights (Z k))
      (fun a => (t k a : ℝ))) j s := by
  unfold levelKernel
  apply sum_nonneg
  intro d _
  apply mul_nonneg (harmonicWeight_nonneg N d)
  unfold arrivalStepPath
  apply sum_nonneg
  intro i _
  split
  · exact (rejectionStepWeights_bounds _ _).1
  · exact le_rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Staircase -/
section
namespace SubmodularSecretary.FanBound
open Finset Set

/-- A monotone function's increments, included only after their right
endpoints, never exceed its increase up to t. -/
lemma staircase_increments_le {a b t : ℝ} (F : ℝ → ℝ) (hF : MonotoneOn F (Icc a b))
    (N : ℕ) (k : ℕ → ℝ) (hk : ∀ i, i ≤ N → k i ∈ Icc a b)
    (hstep : ∀ i, i < N → k i ≤ k (i+1)) (ht : t ∈ Icc a b) (h0 : k 0 ≤ t) :
    (∑ i ∈ range N, if k (i+1) < t then F (k (i+1))-F (k i) else 0) ≤ F t-F (k 0) := by
  have hmin (i : ℕ) (hi : i ≤ N) : min t (k i) ∈ Icc a b :=
    ⟨le_min ht.1 (hk i hi).1,(min_le_left _ _).trans ht.2⟩
  have hpoint (i : ℕ) (hi : i ∈ range N) :
      (if k (i+1) < t then F (k (i+1))-F (k i) else 0) ≤
        F (min t (k (i+1)))-F (min t (k i)) := by
    have hin := mem_range.mp hi
    have hm := hstep i hin
    by_cases h : k (i+1) < t
    · simp [h,min_eq_right h.le,min_eq_right (hm.trans h.le)]
    · rw [ite_eq_right h]
      exact sub_nonneg.mpr (hF (hmin i (by omega)) (hmin (i+1) (by omega))
        (min_le_min_left t hm))
  have hs := sum_le_sum hpoint
  rw [sum_range_sub (fun i => F (min t (k i))) N] at hs
  rw [min_eq_right h0] at hs
  have hend := hF (hmin N le_rfl) ht (min_le_left _ _)
  linarith

private noncomputable def thetaKnot (i : ℕ) : ℝ := if i = 0 then 1/2 else (49+(i : ℝ))/100
private lemma thetaKnot_succ (i : ℕ) : thetaKnot (i+1) = (50+(i : ℝ))/100 := by
  simp only [thetaKnot,Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,Nat.cast_add,Nat.cast_one]
  ring
private lemma thetaKnot_bounds (i : ℕ) (hi : i ≤ 41) : thetaKnot i ∈ Icc (1/2 : ℝ) 1 := by
  by_cases hz : i = 0
  · norm_num [thetaKnot,hz]
  · have hi' : (i : ℝ) ≤ 41 := by exact_mod_cast hi
    have hl : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    simp only [thetaKnot,ite_eq_right hz,Set.mem_Icc]
    constructor <;> linarith
private lemma thetaKnot_step (i : ℕ) : thetaKnot i ≤ thetaKnot (i+1) := by
  rw [thetaKnot_succ]
  by_cases hz : i = 0
  · norm_num [thetaKnot,hz]
  · simp only [thetaKnot,ite_eq_right hz]
    linarith

/-- The 41-step boundary-credit inequality used in the proof of `bu3:thm`. -/
theorem boundary_credit_staircase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    chiBlock t-gammaBlock t ≤ cb-∑ i : Fin 41, if tau i < t then nu i else 0 := by
  have hsum : (∑ i : Fin 41, if tau i < t then nu i else 0) ≤ (theta t-theta (1/2))/6 := by
    by_cases hhalf : 1/2 ≤ t
    · have hs := staircase_increments_le theta theta_monotone 41 thetaKnot thetaKnot_bounds
        (fun i _ => thetaKnot_step i) ⟨hhalf,ht.2⟩ (by simpa [thetaKnot] using hhalf)
      have he : (∑ i : Fin 41, if tau i < t then nu i else 0) =
          (∑ i ∈ range 41, if thetaKnot (i+1) < t then theta (thetaKnot (i+1))-theta (thetaKnot i) else 0)/6 := by
        rw [← Fin.sum_univ_eq_sum_range, sum_div]
        apply sum_congr rfl
        intro i _
        rw [thetaKnot_succ]
        change (if (50+(i.val : ℝ))/100 < t then
          (theta ((50+(i.val : ℝ))/100)-theta (if i.val = 0 then 1/2 else (49+(i.val : ℝ))/100))/6 else 0) =
          (if (50+(i.val : ℝ))/100 < t then
          theta ((50+(i.val : ℝ))/100)-theta (if i.val = 0 then 1/2 else (49+(i.val : ℝ))/100) else 0)/6
        split_ifs <;> simp
      rw [he]
      have hz : thetaKnot 0 = 1/2 := by simp [thetaKnot]
      rw [hz] at hs
      linarith
    · have he : (∑ i : Fin 41, if tau i < t then nu i else 0) = 0 := by
        apply sum_eq_zero
        intro i _
        have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
        have hn : ¬tau i < t := by unfold tau; linarith
        simp [hn]
      rw [he]
      have hm := theta_minimum ht
      linarith
  unfold chiBlock gammaBlock cb
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolationStaircase -/
section
namespace SubmodularSecretary.FanBound
open Finset Set

lemma staircase_tails_le {a b t : ℝ} (F : ℝ → ℝ) (hF : AntitoneOn F (Icc a b))
    (N : ℕ) (k : ℕ → ℝ) (hk : ∀ i, i ≤ N → k i ∈ Icc a b)
    (hstep : ∀ i, i < N → k i ≤ k (i+1)) (ht : t ∈ Icc a b)
    (hN : k N = b) (hzero : F b = 0) :
    (∑ i ∈ range N, if t ≤ k i then F (k i)-F (k (i+1)) else 0) ≤ F t := by
  have hmax (i : ℕ) (hi : i ≤ N) : max t (k i) ∈ Icc a b :=
    ⟨ht.1.trans (le_max_left _ _),max_le ht.2 (hk i hi).2⟩
  have hpoint (i : ℕ) (hi : i ∈ range N) :
      (if t ≤ k i then F (k i)-F (k (i+1)) else 0) ≤
        F (max t (k i))-F (max t (k (i+1))) := by
    have hin := mem_range.mp hi
    have hm := hstep i hin
    by_cases h : t ≤ k i
    · simp [h,max_eq_right (h.trans hm)]
    · rw [ite_eq_right h]
      exact sub_nonneg.mpr (hF (hmax i (by omega)) (hmax (i+1) (by omega))
        (max_le_max_left t hm))
  have hs := sum_le_sum hpoint
  rw [sum_range_sub' (fun i => F (max t (k i))) N,hN,max_eq_right ht.2,hzero,sub_zero] at hs
  exact hs.trans (hF ht (hmax 0 (Nat.zero_le N)) (le_max_left _ _))

private noncomputable def isolationKnot (i : ℕ) : ℝ := if i < 41 then (50+(i : ℝ))/100 else 1
private lemma isolationKnot_bounds (i : ℕ) (hi : i ≤ 41) : isolationKnot i ∈ Icc (0 : ℝ) 1 := by
  by_cases h : i < 41
  · have hi' : (i : ℝ) ≤ 40 := by exact_mod_cast (show i ≤ 40 by omega)
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    simp only [isolationKnot,ite_eq_left h,Set.mem_Icc]
    constructor <;> linarith
  · simp [isolationKnot,h]
private lemma isolationKnot_step (i : ℕ) (hi : i < 41) : isolationKnot i ≤ isolationKnot (i+1) := by
  by_cases h : i+1 < 41
  · simp only [isolationKnot,ite_eq_left hi,ite_eq_left h,Nat.cast_add,Nat.cast_one]
    linarith
  · simpa [isolationKnot,h] using (isolationKnot_bounds i (by omega)).2

/-- The isolation-weight staircase used in `bu3:thm`, pointwise for all t∈[0,1]. -/
theorem isolation_weight_staircase {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑ i : Fin 41, if t ≤ tau i then alpha i else 0) ≤ (1-t)^2 := by
  have hF : AntitoneOn (fun t : ℝ => (1-t)^2) (Icc 0 1) := by
    intro x hx y hy hxy
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith [hx.2,hy.2])]
  have hs := staircase_tails_le (fun t : ℝ => (1-t)^2) hF 41 isolationKnot isolationKnot_bounds
    isolationKnot_step ht (by norm_num [isolationKnot]) (by norm_num)
  have he : (∑ i : Fin 41, if t ≤ tau i then alpha i else 0) =
      ∑ i ∈ range 41, if t ≤ isolationKnot i then (1-isolationKnot i)^2-(1-isolationKnot (i+1))^2 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have hik : isolationKnot i.val = tau i := by simp [isolationKnot,i.isLt,tau]
    rw [hik]
    by_cases hi : i.val < 40
    · have his : i.val+1 < 41 := by omega
      have hnext : isolationKnot (i.val+1) = (51+(i.val : ℝ))/100 := by
        simp only [isolationKnot,ite_eq_left his,Nat.cast_add,Nat.cast_one]
        ring
      simp [alpha,hi,hnext]
    · have his : ¬i.val+1 < 41 := by omega
      simp [alpha,hi,isolationKnot,his,tau]
  rw [he]
  exact hs

theorem grouped_staircases : GroupedStaircases :=
  ⟨fun _ ht => boundary_credit_staircase ht,fun _ ht => isolation_weight_staircase ht⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.RejectionBoundaryStaircase -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma rejectionStepWeights_truncated {n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (κ : ℝ) (i : Fin n) :
    rejectionStepWeights (truncatedRejection t Z κ) i =
      if (t i : ℝ) ≤ κ then rejectionStepWeights Z i else 0 := by
  classical
  by_cases hi : (t i : ℝ) ≤ κ <;> simp [rejectionStepWeights,truncatedRejection,hi]

/-- Atomic boundary credit after the staircase refinement, using the same
cut masses as the isolation harmonic estimate. -/
theorem rejection_boundary_staircase {n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) :
    (∫ u, chiBlock (u : ℝ)-gammaBlock (u : ℝ) ∂rejectionMeasure t Z) ≤
      cb*(∑ i, rejectionStepWeights Z i)-∑ k : Fin 41, nu k*
        ((∑ i, rejectionStepWeights Z i)-(∑ i, rejectionStepWeights (truncatedRejection t Z (tau k)) i)) := by
  classical
  rw [← rejection_step_sum_integral t Z (fun u : FanTime => chiBlock u-gammaBlock u)]
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    mul_le_mul_of_nonneg_left (boundary_credit_staircase (t i).property) (rejectionStepWeights_bounds Z i).1)
  have he (i : Fin n) : rejectionStepWeights Z i*(cb-∑ k : Fin 41,
      if tau k < (t i : ℝ) then nu k else 0) =
      cb*rejectionStepWeights Z i-∑ k : Fin 41, nu k*
        (rejectionStepWeights Z i-rejectionStepWeights (truncatedRejection t Z (tau k)) i) := by
    rw [mul_sub,mul_sum,mul_comm (rejectionStepWeights Z i) cb]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [rejectionStepWeights_truncated]
    by_cases hi : (t i : ℝ) ≤ tau k
    · simp [hi,not_lt.mpr hi]
    · simp [hi,lt_of_not_ge hi,mul_comm]
  simp_rw [he] at hh
  rw [sum_sub_distrib,← mul_sum,sum_comm] at hh
  have hsum : (∑ k : Fin 41, ∑ i : Fin n, nu k*
      (rejectionStepWeights Z i-rejectionStepWeights (truncatedRejection t Z (tau k)) i)) =
      ∑ k : Fin 41, nu k*((∑ i, rejectionStepWeights Z i)-
        ∑ i, rejectionStepWeights (truncatedRejection t Z (tau k)) i) := by
    apply sum_congr rfl
    intro k _
    rw [← mul_sum,sum_sub_distrib]
  rw [hsum] at hh
  exact hh

/-- Rejection mass is in [0,1], and cutoff masses increase with the cutoff. -/
lemma truncated_rejection_mass_bounds {n : ℕ} (hn : 1 ≤ n) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) (κ : ℝ) :
    0 ≤ (∑ i, rejectionStepWeights (truncatedRejection t Z κ) i) ∧
      (∑ i, rejectionStepWeights (truncatedRejection t Z κ) i) ≤ ∑ i, rejectionStepWeights Z i := by
  constructor
  · exact sum_nonneg (fun i _ => (rejectionStepWeights_bounds _ _).1)
  · apply sum_le_sum
    intro i _
    rw [rejectionStepWeights_truncated]
    split
    · exact le_rfl
    · exact (rejectionStepWeights_bounds _ _).1

lemma truncated_rejection_mass_mono {n : ℕ} (t : Fin n → FanTime)
    (Z : Finset (Fin n)) {κ κ' : ℝ} (hκ : κ ≤ κ') :
    (∑ i, rejectionStepWeights (truncatedRejection t Z κ) i) ≤
      ∑ i, rejectionStepWeights (truncatedRejection t Z κ') i := by
  classical
  apply sum_le_sum
  intro i _
  rw [rejectionStepWeights_truncated,rejectionStepWeights_truncated]
  by_cases hi : (t i : ℝ) ≤ κ
  · simp [hi,hi.trans hκ]
  · rw [if_neg hi]
    split
    · exact (rejectionStepWeights_bounds _ _).1
    · exact le_rfl

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedBoundaryLevelSum -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma boundary_average_identity {m K : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (y : Fin K → Fin m → ℝ) (v : Fin K → ℝ) (c : ℝ) :
    (∑ j : Fin m, (c*x j-∑ k : Fin K, v k*(x j-y k j))) =
      (m : ℝ)*(c*((∑ j, x j)/m)-∑ k : Fin K, v k*((∑ j, x j)/m-(∑ j, y k j)/m)) := by
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hleft : (∑ j : Fin m, (c*x j-∑ k : Fin K, v k*(x j-y k j))) =
      c*(∑ j, x j)-∑ k : Fin K, v k*((∑ j, x j)-(∑ j, y k j)) := by
    rw [sum_sub_distrib,← mul_sum,sum_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [← mul_sum,sum_sub_distrib]
  rw [hleft]
  conv_rhs => rw [mul_sub]
  congr 1
  · field_simp
    <;> ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro k _
    field_simp
    <;> ring

/-- Boundary-credit sum expressed in the averaged rejection profile. -/
theorem grouped_boundary_level_sum {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) :
    (∑ j, ∫ u, chiBlock (u : ℝ)-gammaBlock (u : ℝ) ∂rejectionMeasure (t j) (Z j)) ≤
      (m : ℝ)*(cb*arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))-
        ∑ k : Fin 41, nu k*(arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))-
          arrivalTerminalMean L (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k))))) := by
  have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => rejection_boundary_staircase (t j) (Z j))
  rw [boundary_average_identity hm] at hh
  exact hh

end SubmodularSecretary.FanBound
end


/-! ## FanBound.GroupedMassJensen -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Jensen's shared-boundary credit for the finite level masses. -/
theorem grouped_sigma_jensen {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    (m : ℝ)*sigma ((∑ j, x j)/m) ≤ ∑ j, sigma (x j) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : (∑ j : Fin m, (1/(m : ℝ))) = 1 := by simp [hmr.ne']
  have hh := grouped_scalar.2.1.map_sum_le (t := (univ : Finset (Fin m)))
    (w := fun _ => 1/(m : ℝ)) (p := x) (fun _ _ => by positivity) hw (fun j _ => hx j)
  simp only [smul_eq_mul,← mul_sum] at hh
  have he : (1/(m : ℝ))*(∑ j, x j) = (∑ j, x j)/m := by ring
  rw [he] at hh
  have hscaled := mul_le_mul_of_nonneg_left hh hmr.le
  simpa [mul_assoc,hmr.ne'] using hscaled

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedMassProfile -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma rejection_mass_bounds {n : ℕ} (hn : 1 ≤ n) (Z : Finset (Fin n)) :
    0 ≤ (∑ i, rejectionStepWeights Z i) ∧ (∑ i, rejectionStepWeights Z i) ≤ 1 :=
  ⟨sum_nonneg (fun i _ => (rejectionStepWeights_bounds Z i).1),rejectionStepWeights_sum_le hn Z⟩

/-- The averaged finite rejection masses satisfy the full feasible-profile
constraints of Phi, including monotonicity in the cutoff. -/
theorem grouped_rejection_profile {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ)
    (hL : ∀ j, 1 ≤ L j) (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) :
    let x := arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))
    let y := fun k : Fin 41 => arrivalTerminalMean L
      (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k)))
    0 ≤ x ∧ x ≤ 1 ∧ (∀ k, 0 ≤ y k ∧ y k ≤ x) ∧ Monotone y := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  dsimp only
  refine ⟨div_nonneg (sum_nonneg (fun j _ => (rejection_mass_bounds (hL j) (Z j)).1)) hmr.le,?_,?_,?_⟩
  · apply (div_le_one hmr).mpr
    have hh := sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => (rejection_mass_bounds (hL j) (Z j)).2)
    simpa using hh
  · intro k
    constructor
    · exact div_nonneg (sum_nonneg (fun j _ => (rejection_mass_bounds (hL j) _).1)) hmr.le
    · apply div_le_div_of_nonneg_right _ hmr.le
      exact sum_le_sum (fun j _ => (truncated_rejection_mass_bounds (hL j) (t j) (Z j) (tau k)).2)
  · intro k l hkl
    apply div_le_div_of_nonneg_right _ hmr.le
    apply sum_le_sum
    intro j _
    apply truncated_rejection_mass_mono
    have hv : (k.val : ℝ) ≤ l.val := by exact_mod_cast hkl
    unfold tau
    linarith

/-- Feasible profiles lie below the optimization constant used in
`bu3:thm`. The finite certificate is used only to establish boundedness of
the optimization set, not as an unproved analytic inequality. -/
lemma phi_le_Cblk {x : ℝ} {y : Fin 41 → ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ x) (hmono : Monotone y) :
    Phi x y ≤ Cblk := by
  apply le_csSup
  · refine ⟨(blockUpperQ : ℝ),?_⟩
    rintro z ⟨x,y,hx0,hx1,hy,hmono,rfl⟩
    exact phi_upper x y ⟨hx0,hx1⟩
  · exact ⟨x,y,hx.1,hx.2,hy,hmono,rfl⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolationInteraction -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The isolation weight dominates the weighted interactions of all
truncated rejection paths, with strict-CDF/timestamp ties handled exactly. -/
theorem isolation_interaction_staircase {m N : ℕ} (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) :
    (∑ k : Fin 41, alpha k*arrivalInteraction N L
      (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k)))
      (fun j i => (t j i : ℝ)) j) ≤ isolationInteraction N L t Z j := by
  classical
  simp_rw [truncated_rejection_interaction,mul_sum]
  rw [sum_comm]
  unfold isolationInteraction
  apply sum_le_sum
  intro i _
  let v := rejectionStepWeights (Z j) i*levelKernel N
    (fun k => arrivalStepPath (rejectionStepWeights (Z k)) (fun a => (t k a : ℝ))) j (t j i)
  have hv : 0 ≤ v := mul_nonneg (rejectionStepWeights_bounds _ _).1 (rejection_levelKernel_nonneg L t Z j _)
  calc
    _ = (∑ k : Fin 41, if (t j i : ℝ) ≤ tau k then alpha k else 0)*v := by
      rw [sum_mul]
      apply sum_congr rfl
      intro k _
      split_ifs <;> simp [v]
    _ ≤ (1-(t j i : ℝ))^2*v := mul_le_mul_of_nonneg_right (isolation_weight_staircase (t j i).property) hv
    _ = _ := by dsimp [v]; ring

lemma isolation_interaction_tail_staircase {m N : ℕ} (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) :
    (∑ k : Fin 41, alpha k*(∑ j : Fin m, if N ≤ j.val then
      arrivalInteraction N L (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k)))
        (fun j i => (t j i : ℝ)) j else 0)) ≤
      ∑ j : Fin m, if N ≤ j.val then isolationInteraction N L t Z j else 0 := by
  classical
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  by_cases hj : N ≤ j.val
  · simp only [hj,ite_true]
    exact isolation_interaction_staircase L t Z j
  · simp [hj]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.IsolationCoefficients -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Kernel-checked positivity of the finite isolation staircase coefficients. -/
lemma isolation_alpha_nonneg (i : Fin 41) : 0 ≤ alpha i := by
  fin_cases i <;> norm_num [alpha,tau]

/-- Kernel-checked total isolation weight. No native certificate is used. -/
lemma isolation_alpha_sum : (∑ i : Fin 41, alpha i) = 1/4 := by
  norm_num [Fin.sum_univ_succ,alpha,tau]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedIsolationHarmonic -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- The isolation-staircase harmonic lower bound used in `bu3:thm`,
conditional only on the generic W2 finite-step control inequality. -/
theorem grouped_isolation_harmonic (hcontrol : TransferStepControl) : GroupedIsolationHarmonic := by
  intro m N hN hm L hL t Z ht η hη herr
  let Y := fun k : Fin 41 => arrivalTerminalMean L
    (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k)))
  let E : ℝ := 9*m/(8*harmonicMass N)+N+4*m*η
  have hi (k : Fin 41) : (m : ℝ)*(Y k)^2/2-E ≤
      ∑ j : Fin m, if N ≤ j.val then arrivalInteraction N L
        (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k)))
        (fun j i => (t j i : ℝ)) j else 0 := by
    have hh := grouped_harmonic_rejection hcontrol m N hN hm L hL t
      (fun j => truncatedRejection (t j) (Z j) (tau k)) ht η hη herr
    change (m : ℝ)*(Y k)^2/2-9*m/(8*harmonicMass N)-N-4*m*η ≤ _ at hh
    dsimp [E]
    linarith
  have hs := sum_le_sum (s := (univ : Finset (Fin 41)))
    (fun k _ => mul_le_mul_of_nonneg_left (hi k) (isolation_alpha_nonneg k))
  have he : (m : ℝ)/2*(∑ k : Fin 41, alpha k*(Y k)^2)-E/4 =
      ∑ k : Fin 41, alpha k*((m : ℝ)*(Y k)^2/2-E) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,isolation_alpha_sum]
    have hfirst : (m : ℝ)/2*(∑ k : Fin 41, alpha k*(Y k)^2) =
        ∑ k : Fin 41, alpha k*((m : ℝ)*(Y k)^2/2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    rw [hfirst]
    ring
  change (m : ℝ)/2*(∑ k : Fin 41, alpha k*(Y k)^2)-E/4 ≤ _
  rw [he]
  exact hs.trans (isolation_interaction_tail_staircase L t Z)

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedLevelScore -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Analytic assembly of the grouped finite-level score into Phi. It uses
only the generic W2 harmonic control, with all fan-specific staircase and
shared-boundary Jensen arguments proved locally. -/
theorem grouped_level_score_phi (hcontrol : TransferStepControl)
    (m N : ℕ) (hN : 1 ≤ N) (hm : 2*N < m) (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j)))
    (ht : ∀ j i, (t j i : ℝ) < 1) (η : ℝ) (hη : 0 ≤ η)
    (herr : ∀ j, empiricalError (t j) ≤ η) :
    groupedLevelScore N L t Z ≤ (m : ℝ)*Phi
      (arrivalTerminalMean L (fun j => rejectionStepWeights (Z j)))
      (fun k => arrivalTerminalMean L (fun j => rejectionStepWeights (truncatedRejection (t j) (Z j) (tau k))))+
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*η) := by
  have hm0 : 0 < m := by omega
  have hb := grouped_boundary_level_sum hm0 L t Z
  have hs := grouped_sigma_jensen hm0 (fun j => ∑ i, rejectionStepWeights (Z j) i)
    (fun j => rejection_mass_bounds (hL j) (Z j))
  have hi := grouped_isolation_harmonic hcontrol m N hN hm L hL t Z ht η hη herr
  change (m : ℝ)*sigma (arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))) ≤ _ at hs
  unfold groupedLevelScore Phi
  dsimp only
  nlinarith

/-- Finite analytic grouped level bound at the exact optimization constant.
This is the analytic conclusion of the proof of `bu3:thm`; connecting actual
policy values to this score remains a separate construction obligation. -/
theorem grouped_level_score_bound (hcontrol : TransferStepControl) : GroupedLevelScoreBound := by
  intro m N hN hm L hL t Z ht η hη herr
  have hm0 : 0 < m := by omega
  have hp := grouped_rejection_profile hm0 L hL t Z
  have hφ := phi_le_Cblk ⟨hp.1,hp.2.1⟩ hp.2.2.1 hp.2.2.2
  have hscale := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hh := grouped_level_score_phi hcontrol m N hN hm L hL t Z ht η hη herr
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedLevelRowSum -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Exact conversion of the normalized joint credits to the isolation
interaction used by the harmonic estimate. Strict CDFs retain their tie
convention throughout the identity. -/
theorem grouped_joint_harmonic_identity {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) :
    (∑ d : Fin N, harmonicWeight N d * (∫ u : FanTime, (1-(u : ℝ))^2 *
      (rejectionMeasure (t (cyclicPrevious j (d.val+1))) (Z (cyclicPrevious j (d.val+1)))).real
        {v : FanTime | (v : ℝ)<(u : ℝ)} ∂rejectionMeasure (t j) (Z j))) =
      isolationInteraction N L t Z j := by
  simp_rw [← rejection_step_sum_integral, mul_sum]
  rw [sum_comm]
  unfold isolationInteraction levelKernel
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  dsimp only
  rw [rejection_step_path_measure]
  ring

/-- A fixed backward shift injects the retained levels into all levels.
Consequently summing a nonnegative lower-level charge costs at most its
full-level sum; no cyclic boundary terms are added. -/
lemma backward_level_sum_le {m N : ℕ} (hm : 2*N < m) (d : Fin N)
    (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j : Fin m, if N ≤ j.val then f (cyclicPrevious j (d.val+1)) else 0) ≤ ∑ j, f j := by
  classical
  let S := univ.filter (fun j : Fin m => N ≤ j.val)
  have hi : Set.InjOn (fun j : Fin m => cyclicPrevious j (d.val+1)) S := by
    intro j hj k hk he
    have hjN := (mem_filter.mp hj).2
    have hkN := (mem_filter.mp hk).2
    have he' := congrArg Fin.val he
    rw [cyclicPrevious_tail hm j hjN d,cyclicPrevious_tail hm k hkN d] at he'
    apply Fin.ext
    have hd := d.isLt
    omega
  calc
    _ = ∑ j ∈ S, f (cyclicPrevious j (d.val+1)) := by simp [S,sum_filter]
    _ = ∑ k ∈ S.image (fun j => cyclicPrevious j (d.val+1)), f k := (sum_image hi).symm
    _ ≤ ∑ k : Fin m, f k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hf k)

/-- Harmonic averaging of the actual lower-level hazard charges has total
mass at most one in each lower-level column. -/
theorem grouped_harmonic_hazard_sum {m N : ℕ} (hN : 1 ≤ N) (hm : 2*N < m)
    (f : Fin m → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ j : Fin m, if N ≤ j.val then
      ∑ d : Fin N, harmonicWeight N d*f (cyclicPrevious j (d.val+1)) else 0) ≤ ∑ j, f j := by
  classical
  have he : (∑ j : Fin m, if N ≤ j.val then
      ∑ d : Fin N, harmonicWeight N d*f (cyclicPrevious j (d.val+1)) else 0) =
      ∑ d : Fin N, harmonicWeight N d *
        (∑ j : Fin m, if N ≤ j.val then f (cyclicPrevious j (d.val+1)) else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  rw [he]
  calc
    _ ≤ ∑ d : Fin N, harmonicWeight N d*(∑ j, f j) := sum_le_sum (fun d _ =>
      mul_le_mul_of_nonneg_left (backward_level_sum_le hm d f hf) (harmonicWeight_nonneg N d))
    _ = _ := by rw [← sum_mul,harmonicWeight_sum hN,one_mul]

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyRow -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

lemma rejectionStepWeights_mass {n : ℕ} (Z : Finset (Fin n)) :
    (∑ i, rejectionStepWeights Z i)=(Z.card : ℝ)/n := by
  classical
  simp [rejectionStepWeights,div_eq_mul_inv,mul_comm]

namespace GroupedLevelFamily

lemma rowCore_integral {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (out : Finset (Fin g)) (j : Fin m) :
    D.rowCore τ π times out j =
      ((12*(D.blocks (D.component j)+1) : ℝ)-(retainedBad (fun x => times (D.carrier τ π j x))).card)/(24*(D.size j*q : ℝ))+
      (∑ d : Fin N, harmonicWeight N d*(∫ u : FanTime, chiBlock u
        ∂rejectionMeasure (D.ownerTimes times (cyclicPrevious j (d.val+1)))
          (D.rejected out (cyclicPrevious j (d.val+1)))))/2-
      groupedGammaCredit (D.ownerTimes times j) (D.rejected out j)/2-
      sigma (((D.rejected out j).card : ℝ)/D.size j)/24-
      (11/24 : ℝ)*(∑ d : Fin N, harmonicWeight N d*(∫ u : FanTime, (1-(u : ℝ))^2*
        (rejectionMeasure (D.ownerTimes times (cyclicPrevious j (d.val+1)))
          (D.rejected out (cyclicPrevious j (d.val+1)))).real
          {v : FanTime | (v : ℝ)<(u : ℝ)} ∂rejectionMeasure (D.ownerTimes times j) (D.rejected out j))) := by
  unfold rowCore baseline
  rw [← grouped_joint_harmonic_identity,rejectionStepWeights_mass]
  ring

/-- The complete normalized actual-policy row for a static grouped family.
Only the exact generic internal-pool sampling law remains an online
hypothesis. All owner/class, carrier, prior, and clock identifications are
constructed from the family data. -/
theorem normalized_row (sampling : TransferInternalPoolSampling)
    {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (hm : 2*N < m) (hq : 0 < q)
    {Ω : Type} (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω)
    (times : Fin g → ℝ) (ht : Function.Injective times)
    (hcc : ∀ i, times i ∈ Set.Icc (0 : ℝ) 1)
    (τ : D.TokenPrior) (j : Fin m) (hj : N ≤ j.val) :
    let out := fun π => timedOutput policy cap (D.objective τ π) seed times
    uniformAverage (fun π => fanValue (fanCarriedAtoms (D.carrier τ π j) (out π))/(24*(D.size j*q : ℝ))) ≤
      uniformAverage (fun π => D.rowCore τ π times (out π) j+
        D.canonicalDeficit τ π times j hj+D.jointClockError τ π times j hj)+D.hazardClockError τ times j := by
  classical
  let out := fun π => timedOutput policy cap (D.objective τ π) seed times
  let ℓ := fun d : Fin N => cyclicPrevious j (d.val+1)
  let κ := fun d : Fin N => arrivalEquiv (fun i => times (D.owner (ℓ d) i))
  have ha d a : (D.ownerTimes times (ℓ d) a : ℝ)=times (D.item ⟨ℓ d,a⟩) :=
    fanClock_coe_of_mem _ (hcc _)
  have hslots d : StrictMono (fun a => times (D.item ⟨ℓ d,κ d a⟩)) :=
    (arrivalEquiv_monotone (fun a => times (D.owner (ℓ d) a))).strictMono_of_injective
      ((ht.comp (D.owner_injective (ℓ d))).comp (arrivalEquiv _).injective)
  have howner d a b : D.item ⟨ℓ d,a⟩ ≠ D.owner j b := by
    intro he
    have he' := congrArg Sigma.fst (D.item_injective he)
    have hv := congrArg Fin.val he'
    dsimp only [ℓ] at hv
    rw [cyclicPrevious_tail hm j hj d] at hv
    have hd := d.isLt
    omega
  have hraw := grouped_product_fan_normalized_row sampling (D.size_pos j) hq D.blocks D.size
    (D.good τ) D.item D.item_injective D.slot D.slot_injective D.value D.weight D.fixed
    (D.component j) (D.fan_value j hj) ℓ (fun d => D.size_pos _) (D.outside_lt j hj)
    policy cap seed times ht (D.owner j) (D.fan_blocks j hj) (D.ownerTimes times j)
    (fun a => fanClock_coe_of_mem _ (hcc _)) (τ j) (finCongr (D.fan_blocks j hj)) rfl
    (D.classes j) (D.classes_disjoint j hj) (D.classes_cover j hj) (D.classes_slots j hj)
    (D.fan_good τ j hj) (fun d => D.ownerTimes times (ℓ d)) ha κ hslots howner
  dsimp only at hraw ⊢
  simp_rw [D.classes_fraction j hj] at hraw
  simp_rw [D.rowCore_integral]
  unfold canonicalDeficit jointClockError hazardClockError
  simp only [uniformAverage_add,uniformAverage_sub,uniformAverage_div,uniformAverage_mul,
    uniformAverage_sum,uniformAverage_const] at hraw ⊢
  dsimp only [outside,poolCenter,carrier,objective,rejected,owner,ℓ,out] at hraw ⊢
  simp_rw [D.classes_fraction j hj] at hraw ⊢
  convert hraw using 1 <;> ring!

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyDecomposition -/
section
namespace SubmodularSecretary.FanBound
open Finset
namespace GroupedLevelFamily

noncomputable def activeComponents {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) : Finset (Fin r) :=
  (univ.filter (fun j : Fin m => N ≤ j.val)).image D.component

noncomputable def contribution {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (X : Finset (Fin g)) (c : Fin r) : ℝ :=
  D.weight c*D.value c (fanCarriedAtoms (multiLevelFanCarrier D.size (D.good τ c) D.item (D.slot c) π) X)

/-- The exact part of the common objective outside active fan components.
It includes pair components and any boundary/fixed components. No bound on
this remainder is imposed by its definition. -/
noncomputable def remainder {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (X : Finset (Fin g)) : ℝ :=
  D.fixed X+∑ c ∈ univ\D.activeComponents, D.contribution τ π X c

lemma active_contribution {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (X : Finset (Fin g)) (j : Fin m) (hj : N ≤ j.val) :
    D.contribution τ π X (D.component j)=
      fanValue (fanCarriedAtoms (D.carrier τ π j) X)/(24*(D.size j*q : ℝ)) := by
  unfold contribution carrier
  rw [D.fan_value j hj,D.fan_weight j hj]
  ring

/-- Exact decomposition of the actual common objective into its active
weighted fan values and its explicit remainder. All terms use one and the
same set X; the equality is therefore valid for the actual policy output. -/
theorem objective_decomposition {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (X : Finset (Fin g)) :
    D.objective τ π X = D.remainder τ π X+
      ∑ j : Fin m, if N ≤ j.val then
        fanValue (fanCarriedAtoms (D.carrier τ π j) X)/(24*(D.size j*q : ℝ)) else 0 := by
  classical
  have hs : (∑ c ∈ D.activeComponents, D.contribution τ π X c) =
      ∑ j : Fin m, if N ≤ j.val then
        fanValue (fanCarriedAtoms (D.carrier τ π j) X)/(24*(D.size j*q : ℝ)) else 0 := by
    unfold activeComponents
    rw [sum_image (fun a _ b _ h => D.component_injective h)]
    rw [← sum_filter]
    apply sum_congr rfl
    intro j hj
    exact D.active_contribution τ π X j (mem_filter.mp hj).2
  change D.fixed X+∑ c, D.contribution τ π X c = _
  unfold remainder
  rw [← hs,add_assoc,sum_sdiff (subset_univ D.activeComponents)]

/-- Finite-prior averaging preserves the exact actual-output decomposition.
No measurability of any component or selected set is needed for this step. -/
theorem objective_prior_decomposition {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (out : D.TokenPrior → D.RolePrior → Finset (Fin g)) :
    uniformAverage (fun τ => uniformAverage (fun π => D.objective τ π (out τ π))) =
    uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)))+
    ∑ j : Fin m, if N ≤ j.val then uniformAverage (fun τ => uniformAverage (fun π =>
      fanValue (fanCarriedAtoms (D.carrier τ π j) (out τ π))/(24*(D.size j*q : ℝ)))) else 0 := by
  classical
  simp_rw [D.objective_decomposition,uniformAverage_add,uniformAverage_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases hj : N ≤ j.val <;> simp [hj,uniformAverage_const]

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedActiveRowAssembly -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Algebraic assembly of the normalized active fan rows. The missing
rank/shared credits from the first N levels cost at most N. This is a
row-summation identity/inequality, not an assumed online fan estimate. -/
theorem grouped_active_row_sum {m N : ℕ} (hN : 1 ≤ N) (hm : 2*N < m)
    (base hazard credit shared joint : Fin m → ℝ)
    (hh : ∀ j, 0 ≤ hazard j) (hc : ∀ j, credit j ≤ 1) (hs : ∀ j, shared j ≤ 1) :
    (∑ j : Fin m, if N ≤ j.val then
      base j/2+(∑ d : Fin N, harmonicWeight N d*hazard (cyclicPrevious j (d.val+1)))/2-
        credit j/2-shared j/24-(11/24 : ℝ)*joint j else 0) ≤
    (∑ j : Fin m, if N ≤ j.val then base j else 0)/2+
      (∑ j, (hazard j-credit j))/2-(∑ j, shared j)/24-
      (11/24 : ℝ)*(∑ j : Fin m, if N ≤ j.val then joint j else 0)+N := by
  classical
  have hpoint (j : Fin m) :
      (if N ≤ j.val then base j/2+
        (∑ d : Fin N, harmonicWeight N d*hazard (cyclicPrevious j (d.val+1)))/2-
        credit j/2-shared j/24-(11/24 : ℝ)*joint j else 0) ≤
      (if N ≤ j.val then base j else 0)/2+
      (if N ≤ j.val then ∑ d : Fin N, harmonicWeight N d*hazard (cyclicPrevious j (d.val+1)) else 0)/2-
      credit j/2-shared j/24-(11/24 : ℝ)*(if N ≤ j.val then joint j else 0)+
      (if j.val < N then 1 else 0) := by
    by_cases hj : N ≤ j.val
    · simp [hj,not_lt.mpr hj]
    · simp only [hj,ite_false,not_le.mp hj,ite_true]
      linarith [hc j,hs j]
  have hsum := sum_le_sum (s := univ) (fun j _ => hpoint j)
  simp only [sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum,sum_boole] at hsum
  have hcard : ((univ.filter (fun j : Fin m => j.val < N)).card : ℝ) ≤ N := by
    have h := boundary_count_margins m N 0
    simpa using (show ((univ.filter (fun j : Fin m => ¬(N ≤ j.val ∧ j.val+0 < m))).card : ℝ) ≤ N+0 by exact_mod_cast h)
  have hshift := grouped_harmonic_hazard_sum hN hm hazard hh
  rw [sum_sub_distrib]
  linarith

/-- The scalar active-row assembly specialized to the fan's exact atomic
rejection measures and harmonic strict-CDF interaction. The baseline row
values remain arbitrary and explicit for subsequent expectation bounds. -/
theorem grouped_active_fan_rows {m N : ℕ} (hN : 1 ≤ N) (hm : 2*N < m)
    (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (base : Fin m → ℝ) :
    (∑ j : Fin m, if N ≤ j.val then base j/2+
      (∑ d : Fin N, harmonicWeight N d*
        ∫ u : FanTime, chiBlock u ∂rejectionMeasure (t (cyclicPrevious j (d.val+1))) (Z (cyclicPrevious j (d.val+1))))/2-
      groupedGammaCredit (t j) (Z j)/2-sigma (∑ i, rejectionStepWeights (Z j) i)/24-
      (11/24 : ℝ)*isolationInteraction N L t Z j else 0) ≤
    (∑ j : Fin m, if N ≤ j.val then base j else 0)/2+
      (∑ j, ∫ u : FanTime, chiBlock u-gammaBlock u ∂rejectionMeasure (t j) (Z j))/2-
      (∑ j, sigma (∑ i, rejectionStepWeights (Z j) i))/24-
      (11/24 : ℝ)*(∑ j : Fin m, if N ≤ j.val then isolationInteraction N L t Z j else 0)+N := by
  have hh j : 0 ≤ ∫ u : FanTime, chiBlock u ∂rejectionMeasure (t j) (Z j) :=
    integral_nonneg (fun u => (grouped_scalar.2.2 u u.property).2.1)
  have h := grouped_active_row_sum hN hm base
    (fun j => ∫ u : FanTime, chiBlock u ∂rejectionMeasure (t j) (Z j))
    (fun j => groupedGammaCredit (t j) (Z j))
    (fun j => sigma (∑ i, rejectionStepWeights (Z j) i))
    (isolationInteraction N L t Z) hh
    (fun j => (groupedGammaCredit_bounds (hL j) (t j) (Z j)).2)
    (fun j => shared_sigma_le_one (rejection_mass_bounds (hL j) (Z j)))
  have he j : (∫ u : FanTime, chiBlock u-gammaBlock u ∂rejectionMeasure (t j) (Z j)) =
      (∫ u : FanTime, chiBlock u ∂rejectionMeasure (t j) (Z j))-groupedGammaCredit (t j) (Z j) :=
    integral_sub (integrable_rejectionMeasure _ _ _) (integrable_rejectionMeasure _ _ _)
  simp_rw [he]
  exact h

/-- Exact analytic destination of the assembled active fan rows, with the
pair scalar term displayed and the baseline correction retained explicitly.
Obtaining that pair term from actual policy values is a separate obligation. -/
theorem grouped_active_rows_to_score {m N : ℕ} (hN : 1 ≤ N) (hm : 2*N < m)
    (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (base : Fin m → ℝ) :
    (m : ℝ)*(1-(arrivalTerminalMean L (fun j => rejectionStepWeights (Z j)))^2)/4+
    (∑ j : Fin m, if N ≤ j.val then base j/2+
      (∑ d : Fin N, harmonicWeight N d*
        ∫ u : FanTime, chiBlock u ∂rejectionMeasure (t (cyclicPrevious j (d.val+1))) (Z (cyclicPrevious j (d.val+1))))/2-
      groupedGammaCredit (t j) (Z j)/2-sigma (∑ i, rejectionStepWeights (Z j) i)/24-
      (11/24 : ℝ)*isolationInteraction N L t Z j else 0) ≤
    groupedLevelScore N L t Z+
      ((∑ j : Fin m, if N ≤ j.val then base j else 0)-(m : ℝ)*beta)/2+N := by
  have h := grouped_active_fan_rows hN hm L hL t Z base
  unfold groupedLevelScore
  dsimp only
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyRowSum -/
section
namespace SubmodularSecretary.FanBound
open Finset
namespace GroupedLevelFamily

/-- All active actual-policy fan rows under one full token/role prior.
The remainder is still its exact value, with no pair bound assumed. -/
theorem objective_prior_row_bound (sampling : TransferInternalPoolSampling)
    {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (hm : 2*N < m) (hq : 0 < q)
    {Ω : Type} (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω)
    (times : Fin g → ℝ) (ht : Function.Injective times)
    (hcc : ∀ i, times i ∈ Set.Icc (0 : ℝ) 1) :
    let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
    uniformAverage (fun τ => uniformAverage (fun π => D.objective τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)))+
      ∑ j : Fin m, if hj : N ≤ j.val then
        uniformAverage (fun τ => uniformAverage (fun π => D.rowCore τ π times (out τ π) j+
          D.canonicalDeficit τ π times j hj+D.jointClockError τ π times j hj))+
        uniformAverage (fun τ => D.hazardClockError τ times j) else 0 := by
  classical
  dsimp only
  rw [D.objective_prior_decomposition]
  apply add_le_add (le_refl _) _
  apply sum_le_sum
  intro j _
  by_cases hj : N ≤ j.val
  · simp only [hj,ite_true,dite_true]
    have h := uniformAverage_mono (fun τ => D.normalized_row sampling hm hq policy cap seed times ht hcc τ j hj)
    dsimp only at h
    simpa only [uniformAverage_add] using h
  · simp [hj]

/-- Summing the actual row-core functions yields the analytic level score,
with the exact random baseline correction and the pair scalar displayed. -/
theorem row_core_sum_bound {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hm : 2*N < m) (τ : D.TokenPrior) (π : D.RolePrior)
    (times : Fin g → ℝ) (out : Finset (Fin g)) :
    (m : ℝ)*(1-(arrivalTerminalMean D.size (fun j => rejectionStepWeights (D.rejected out j)))^2)/4+
      (∑ j : Fin m, if N ≤ j.val then D.rowCore τ π times out j else 0) ≤
    groupedLevelScore N D.size (D.ownerTimes times) (D.rejected out)+
      ((∑ j : Fin m, if N ≤ j.val then D.baseline τ π times j else 0)-(m : ℝ)*beta)/2+N := by
  exact grouped_active_rows_to_score hN hm D.size (fun j => by have := D.size_pos j; omega)
    (D.ownerTimes times) (D.rejected out) (D.baseline τ π times)

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyScore -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma uniformAverage_dite_zero {A : Type*} [Fintype A] [Nonempty A]
    (p : Prop) [Decidable p] (f : p → A → ℝ) :
    uniformAverage (fun a => if h : p then f h a else 0)=if h : p then uniformAverage (f h) else 0 := by
  by_cases hp : p <;> simp [hp,uniformAverage_const]

namespace GroupedLevelFamily

noncomputable def pairScalar {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (out : Finset (Fin g)) : ℝ :=
  (m : ℝ)*(1-(arrivalTerminalMean D.size (fun j => rejectionStepWeights (D.rejected out j)))^2)/4

noncomputable def baselineCorrection {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) : ℝ :=
  ((∑ j : Fin m, if N ≤ j.val then D.baseline τ π times j else 0)-(m : ℝ)*beta)/2

noncomputable def totalClockError {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) : ℝ :=
  ∑ j : Fin m, if hj : N ≤ j.val then D.canonicalDeficit τ π times j hj+
    D.jointClockError τ π times j hj+D.hazardClockError τ times j else 0

/-- Complete finite-prior reduction of the actual objective's fan part to
the analytic level score. The exact nonfan remainder minus the pair scalar
is displayed, so a generic pair estimate remains an explicit obligation.
No fan-specific inequality is assumed in this theorem. -/
theorem objective_prior_score_bound (sampling : TransferInternalPoolSampling)
    {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (hN : 1 ≤ N) (hm : 2*N < m) (hq : 0 < q)
    {Ω : Type} (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω)
    (times : Fin g → ℝ) (ht : Function.Injective times)
    (hcc : ∀ i, times i ∈ Set.Icc (0 : ℝ) 1) :
    let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
    uniformAverage (fun τ => uniformAverage (fun π => D.objective τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)-D.pairScalar (out τ π)+
        groupedLevelScore N D.size (D.ownerTimes times) (D.rejected (out τ π))+
        D.baselineCorrection τ π times+D.totalClockError τ π times))+N := by
  classical
  let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
  let rows := fun τ π => ∑ j : Fin m, if hj : N ≤ j.val then D.rowCore τ π times (out τ π) j+
    D.canonicalDeficit τ π times j hj+D.jointClockError τ π times j hj+D.hazardClockError τ times j else 0
  have hrows : uniformAverage (fun τ => uniformAverage (fun π => D.objective τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)+rows τ π)) := by
    have h := D.objective_prior_row_bound sampling hm hq policy cap seed times ht hcc
    dsimp only at h
    dsimp only [rows]
    simp only [uniformAverage_add,uniformAverage_sum,uniformAverage_dite_zero,uniformAverage_const] at h ⊢
    exact h
  have he τ π : rows τ π =
      (∑ j : Fin m, if N ≤ j.val then D.rowCore τ π times (out τ π) j else 0)+D.totalClockError τ π times := by
    dsimp only [rows,totalClockError]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : N ≤ j.val <;> simp [hj] <;> ring
  have hp τ π : D.remainder τ π (out τ π)+rows τ π ≤
      D.remainder τ π (out τ π)-D.pairScalar (out τ π)+
        groupedLevelScore N D.size (D.ownerTimes times) (D.rejected (out τ π))+
        D.baselineCorrection τ π times+D.totalClockError τ π times+N := by
    have hh := D.row_core_sum_bound hN hm τ π times (out τ π)
    rw [he]
    dsimp only [pairScalar,baselineCorrection]
    linarith
  have hmean := uniformAverage_mono (fun τ => uniformAverage_mono (fun π => hp τ π))
  simp only [uniformAverage_add,uniformAverage_const] at hmean
  dsimp only
  apply hrows.trans
  simpa only [uniformAverage_add,uniformAverage_const] using hmean

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyBaselineCorrection -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma uniformAverage_ite_zero {A : Type*} [Fintype A] [Nonempty A]
    (p : Prop) [Decidable p] (f : A → ℝ) :
    uniformAverage (fun a => if p then f a else 0)=if p then uniformAverage f else 0 := by
  by_cases hp : p <;> simp [hp,uniformAverage_const]

namespace GroupedLevelFamily

set_option maxHeartbeats 800000 in
lemma baseline_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (j : Fin m) (hj : N ≤ j.val) :
    Integrable (fun times => D.baseline τ π times j) (uniformClocks g) := by
  simp_rw [D.baseline_eq_canonical _ _ _ j hj]
  apply Integrable.div_const
  apply Integrable.of_mem_Icc 0 (12*(D.size j*q) : ℝ)
  · have hc : Measurable (fun times : Fin g → ℝ =>
        ((fun a => times (D.owner j a)),fun i => times (D.canonicalBadCarrier τ π j hj i))) :=
        (Measurable.of_eval (fun a => measurable_pi_apply (D.owner j a))).prodMk
          (Measurable.of_eval (fun i => measurable_pi_apply (D.canonicalBadCarrier τ π j hj i)))
    exact ((grouped_baseline_statistic_measurable (τ j)).comp hc).aemeasurable
  · exact Filter.Eventually.of_forall (fun times => grouped_baseline_statistic_bounds (τ j) _ _)

lemma baseline_correction_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) :
    Integrable (fun times : Fin g → ℝ => uniformAverage (fun τ => uniformAverage (fun π =>
      D.baselineCorrection τ π times))) (uniformClocks g) := by
  apply integrable_uniformAverage
  intro τ
  apply integrable_uniformAverage
  intro π
  unfold baselineCorrection
  apply Integrable.div_const
  apply Integrable.sub _ (integrable_const _)
  apply integrable_finsetSum
  intro j _
  by_cases hj : N ≤ j.val
  · simp only [hj,ite_true]
    exact D.baseline_integrable τ π j hj
  · simp only [hj,ite_false]
    exact integrable_const _

/-- The baseline correction in the actual score reduction costs at most
m ε/2. Missing early fan rows only improve this bound since β is nonnegative. -/
theorem baseline_correction_small (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m N q r g : ℕ, 1 ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, (∀ j : Fin m, N ≤ j.val → K ≤ D.size j) →
    (∫ times : Fin g → ℝ, uniformAverage (fun τ => uniformAverage (fun π =>
      D.baselineCorrection τ π times)) ∂uniformClocks g) ≤ (m : ℝ)*ε/2 := by
  obtain ⟨K,hK,hbound⟩ := baseline_small ε hε
  refine ⟨K,hK,?_⟩
  intro m N q r g hq hm D hsize
  let b := fun (j : Fin m) (times : Fin g → ℝ) => if N ≤ j.val then
    uniformAverage (fun τ => uniformAverage (fun π => D.baseline τ π times j)) else 0
  have hi j : Integrable (b j) (uniformClocks g) := by
    dsimp only [b]
    by_cases hj : N ≤ j.val
    · simp only [hj,ite_true]
      exact integrable_uniformAverage _ _ (fun τ => integrable_uniformAverage _ _ (fun π => D.baseline_integrable τ π j hj))
    · simp only [hj,ite_false]
      exact integrable_const _
  have hb j : (∫ times, b j times ∂uniformClocks g) ≤ beta+ε := by
    dsimp only [b]
    by_cases hj : N ≤ j.val
    · simp only [hj,ite_true]
      exact hbound m N q r g hq hm D j hj (hsize j hj)
    · simp only [hj,ite_false,integral_zero]
      linarith [beta_nonneg]
  have he (times : Fin g → ℝ) : uniformAverage (fun τ => uniformAverage (fun π =>
      D.baselineCorrection τ π times))=((∑ j, b j times)-(m : ℝ)*beta)/2 := by
    simp only [baselineCorrection,b,uniformAverage_div,uniformAverage_sub,uniformAverage_sum,
      uniformAverage_ite_zero,uniformAverage_const]
  simp_rw [he]
  rw [integral_div,integral_sub (integrable_finsetSum _ (fun j _ => hi j)) (integrable_const _),
    integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const,probReal_univ,one_smul]
  have hh := sum_le_sum (s := univ) (fun j _ => hb j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  nlinarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedGlobalHazardError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- Joint owner/carrier clock version of the full-level eligibility
error estimate. The integrability proof covers both clock vectors. -/
theorem grouped_hazard_excess_product_expected : ∀ α ε : ℝ, 0 < α → 0 < ε →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n q N : ℕ, K ≤ n → 1 ≤ q → 0 < N →
    ∀ (τ : Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))), α*(n*q : ℝ) ≤ S.card →
    (∫ v : (Fin n → ℝ) × (Fin N → ℝ), groupedHazardExcess τ v.1 S v.2
      ∂((uniformClocks n).prod (uniformClocks N))) ≤ (12*S.card : ℝ)*ε := by
  intro α ε hα hε
  obtain ⟨K,hK,hbound⟩ := grouped_hazard_excess_expected α ε hα hε
  refine ⟨K,hK,?_⟩
  intro n q N hn hq hN τ S hS
  have hi := grouped_hazard_excess_joint_integrable hN τ S
  rw [integral_prod_symm _ hi]
  have hh := integral_mono_ae hi.integral_prod_right (integrable_const ((12*S.card : ℝ)*ε))
    ((uniformClocks_mem_Icc N).mono (fun a ha => hbound n q N hn hq hN τ S hS a ha))
  simpa only [integral_const,probReal_univ,one_smul] using hh

/-- Full-level hazard excess is uniformly small under one actual global
clock sample and any finite construction prior. The prior may alter the
token placement and carrier embeddings arbitrarily, subject to distinct
owner items, distinct carrier items, and disjointness of those two levels.
No algorithm selections occur in this statistic. -/
theorem grouped_global_hazard_excess_expected : ∀ α ε : ℝ, 0 < α → 0 < ε →
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n q N g : ℕ, K ≤ n → 1 ≤ q → 0 < N →
    ∀ (Prior : Type) [Fintype Prior] [Nonempty Prior],
    ∀ (τ : Prior → Equiv.Perm (Fin (n*q))) (S : Finset (Fin (n*q))), α*(n*q : ℝ) ≤ S.card →
    ∀ (ownerItem : Prior → Fin n → Fin g) (item : Prior → Fin N → Fin g),
    (∀ π, Function.Injective (ownerItem π)) → (∀ π, Function.Injective (item π)) →
    (∀ π a i, ownerItem π a ≠ item π i) →
    (∫ times, uniformAverage (fun π => groupedHazardExcess (τ π)
      (fun a => times (ownerItem π a)) S (fun i => times (item π i))) ∂uniformClocks g) ≤
      (12*S.card : ℝ)*ε := by
  intro α ε hα hε
  obtain ⟨K,hK,hbound⟩ := grouped_hazard_excess_product_expected α ε hα hε
  refine ⟨K,hK,?_⟩
  intro n q N g hn hq hN Prior instF instN τ S hS ownerItem item ho hi hd
  have hlocal (π : Prior) := grouped_hazard_excess_joint_integrable hN (τ π) S
  have hint (π : Prior) : Integrable (fun times => groupedHazardExcess (τ π)
      (fun a => times (ownerItem π a)) S (fun i => times (item π i))) (uniformClocks g) :=
    (owner_bad_clock_law (ownerItem π) (item π) (ho π) (hi π) (hd π)).integrable_comp_of_integrable (hlocal π)
  apply uniformAverage_clock_error_bound _ _ hint ((12*S.card : ℝ)*ε)
  intro π
  rw [owner_bad_clock_integral (ownerItem π) (item π) (ho π) (hi π) (hd π)
    (fun v => groupedHazardExcess (τ π) v.1 S v.2)
    (groupedHazardExcess_joint_measurable (τ π) S _ _ measurable_fst measurable_snd)]
  exact hbound n q N hn hq hN (τ π) S hS

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFanErrorBudget -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- If at most half of a carrier level is occupied by outside roles,
conditioning inflates its error by at most a factor two. -/
lemma remaining_population_ratio_le_two {ν O : ℕ} (hO : O < ν)
    (hload : (O : ℝ)/(ν : ℝ) ≤ 1/2) :
    (ν : ℝ)/(ν-O : ℕ) ≤ 2 := by
  have hν : (0 : ℝ) < ν := by exact_mod_cast (show 0 < ν by omega)
  have hrem : (0 : ℝ) < (ν-O : ℕ) := by exact_mod_cast (show 0 < ν-O by omega)
  have hh := (div_le_iff₀ hν).mp hload
  rw [div_le_iff₀ hrem]
  rw [Nat.cast_sub (by omega : O ≤ ν)]
  linarith

/-- Finite normalized hazard-error budget after applying the global-clock
excess bound. The weights sum to the fan's rank R. -/
theorem grouped_hazard_normalized_error {D : ℕ} (w excess ratio load : Fin D → ℝ)
    (R δ ε η : ℝ) (hR : 0 < R) (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d, w d=R)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hex : ∀ d, excess d ≤ w d*ε)
    (hr : ∀ d, 0 ≤ ratio d ∧ ratio d ≤ 2)
    (hl : ∀ d, load d ≤ w d*δ+w d*η) :
    (∑ d, (load d+2*Real.sqrt (w d)+ratio d*excess d))/(2*R) ≤
      δ/2+(D : ℝ)/Real.sqrt R+ε+η/2 := by
  have hwR d : w d ≤ R := by
    rw [← hsum]
    exact single_le_sum (fun i _ => hw i) (mem_univ d)
  have hh d : load d+2*Real.sqrt (w d)+ratio d*excess d ≤
      w d*δ+w d*η+2*Real.sqrt R+2*w d*ε := by
    have he := mul_le_mul_of_nonneg_left (hex d) (hr d).1
    have he' := mul_le_mul_of_nonneg_right (hr d).2 (mul_nonneg (hw d) hε)
    have hs := Real.sqrt_le_sqrt (hwR d)
    nlinarith [hl d]
  have htotal := sum_le_sum (s := univ) (fun d _ => hh d)
  simp only [sum_add_distrib,← sum_mul,← mul_sum,hsum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at htotal
  have hroot : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsq := Real.sq_sqrt hR.le
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
  have hid : (δ/2+(D : ℝ)/Real.sqrt R+ε+η/2)*(2*R) =
      R*δ+R*η+(D : ℝ)*(2*Real.sqrt R)+2*R*ε := by
    field_simp
    nlinarith [hsq]
  rw [hid]
  simp only [sum_add_distrib,← mul_sum]
  nlinarith

/-- Finite normalized joint-error budget from the owner/class sum. It
makes the roles of the token size q, clock tolerance, and finite load
explicit before the construction parameters are chosen. -/
theorem grouped_joint_normalized_error (n q D : ℕ) (hn : 0 < n) (hq : 0 < q)
    (ε δ η : ℝ) :
    ((n : ℝ)*D*(11*q*ε+Real.sqrt (11*q)+11*q*(δ+η)))/(24*(n*q : ℝ)) =
      (11/24 : ℝ)*D*(ε+δ+η)+(D : ℝ)*Real.sqrt (11*q)/(24*q) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp
  <;> ring

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyHazard -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

/-- Static load conditions, with no policy or stochastic conclusion. -/
def HasLoads {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (δ η : ℝ) : Prop :=
  ∀ j : Fin m, N ≤ j.val → ∀ d : Fin N,
    (12*(D.classes j d).card : ℝ)/(D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ) ≤ δ ∧
    ((D.outside j d).card : ℝ)/D.size (cyclicPrevious j (d.val+1)) ≤ η

lemma lower_owner_disjoint {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val) (d : Fin N)
    (a : Fin (D.size j)) (b : Fin (D.size (cyclicPrevious j (d.val+1)))) :
    D.owner j a ≠ D.owner (cyclicPrevious j (d.val+1)) b := by
  intro he
  have he' := congrArg (fun x => x.1.val) (D.item_injective he)
  change j.val=(cyclicPrevious j (d.val+1)).val at he'
  have htail := cyclicPrevious_tail hm j hj d
  have hd := d.isLt
  omega

lemma class_weight_sum {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val) :
    (∑ d : Fin N, (12*(D.classes j d).card : ℝ))=12*(D.size j*q : ℝ) := by
  have hn : (0 : ℝ) < D.size j := by exact_mod_cast D.size_pos j
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have he d : ((D.classes j d).card : ℝ)=harmonicWeight N d*(D.size j*q : ℝ) := by
    have hh := D.classes_fraction j hj d
    push_cast at hh
    exact (div_eq_iff (by positivity)).mp hh
  simp_rw [he,← mul_sum,← sum_mul,harmonicWeight_sum hN]
  ring

noncomputable def hazardExcess {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (times : Fin g → ℝ) (j : Fin m) (d : Fin N) : ℝ :=
  groupedHazardExcess (τ j) (fun a => D.ownerTimes times j a) (D.classes j d)
    (fun a => times (D.owner (cyclicPrevious j (d.val+1)) a))

lemma hazard_excess_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (j : Fin m) (d : Fin N) :
    Integrable (fun times => D.hazardExcess τ times j d) (uniformClocks g) := by
  apply Integrable.of_mem_Icc 0 (12*(D.classes j d).card)
  · exact (groupedHazardExcess_joint_measurable (τ j) (D.classes j d) _ _
      (Measurable.of_eval (fun a =>
        (measurable_subtype_coe.comp fanClock_measurable).comp (measurable_pi_apply (D.owner j a))))
      (Measurable.of_eval (fun a => measurable_pi_apply (D.owner (cyclicPrevious j (d.val+1)) a)))).aemeasurable
  · filter_upwards [uniformClocks_mem_Icc g] with times ht
    exact groupedHazardExcess_bounds (D.size_pos _) (τ j) _ _ _ (fun a => ht _)

/-- The hazard excess for the actual family has the uniform small-clock
bound. The lower carrier clocks and owner clocks are proved disjoint. -/
theorem hazard_excess_small (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m N q r g : ℕ, 1 ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val, K ≤ D.size j →
    ∀ d : Fin N, α ≤ harmonicWeight N d → ∀ τ : D.TokenPrior,
    (∫ times, D.hazardExcess τ times j d ∂uniformClocks g) ≤ (12*(D.classes j d).card : ℝ)*ε := by
  obtain ⟨K,hK,hbound⟩ := grouped_hazard_excess_product_expected α ε hα hε
  refine ⟨K,hK,?_⟩
  intro m N q r g hq hm D j hj hn d hd τ
  have he : (fun times => D.hazardExcess τ times j d) =ᵐ[uniformClocks g]
      (fun times => groupedHazardExcess (τ j) (fun a => times (D.owner j a)) (D.classes j d)
        (fun a => times (D.owner (cyclicPrevious j (d.val+1)) a))) := by
    filter_upwards [uniformClocks_mem_Icc g] with times ht
    unfold hazardExcess ownerTimes
    simp only [fanClock_coe_of_mem _ (ht _)]
  rw [integral_congr_ae he]
  rw [owner_bad_clock_integral (D.owner j) (D.owner (cyclicPrevious j (d.val+1)))
    (D.owner_injective _) (D.owner_injective _) (D.lower_owner_disjoint hm j hj d)
    (fun v => groupedHazardExcess (τ j) v.1 (D.classes j d) v.2)
    (groupedHazardExcess_joint_measurable _ _ _ _ measurable_fst measurable_snd)]
  apply hbound (D.size j) q (D.size (cyclicPrevious j (d.val+1))) hn hq (D.size_pos _) (τ j) (D.classes j d)
  have hh := D.classes_fraction j hj d
  have hpos : (0 : ℝ) < (D.size j*q : ℕ) := by exact_mod_cast Nat.mul_pos (D.size_pos j) (show 0 < q by omega)
  have hdiv : α ≤ ((D.classes j d).card : ℝ)/(D.size j*q : ℕ) := by rwa [hh]
  simpa only [Nat.cast_mul] using (le_div_iff₀ hpos).mp hdiv

lemma hazard_clock_error_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (j : Fin m) :
    Integrable (fun times => D.hazardClockError τ times j) (uniformClocks g) := by
  unfold hazardClockError
  apply Integrable.div_const
  apply integrable_finsetSum
  intro d _
  exact ((integrable_const _).add ((D.hazard_excess_integrable τ j d).const_mul _)).add (integrable_const _)

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyHazardBudget -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

/-- Finite expected hazard budget for a complete active fan. Static loads
and the already isolated per-class clock expectations are the inputs. -/
theorem hazard_clock_budget {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hq : 0 < q) (τ : D.TokenPrior) (j : Fin m) (hj : N ≤ j.val)
    (δ ε η : ℝ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hηhalf : η ≤ 1/2)
    (hload : D.HasLoads δ η)
    (hex : ∀ d : Fin N, (∫ times, D.hazardExcess τ times j d ∂uniformClocks g) ≤
      (12*(D.classes j d).card : ℝ)*ε) :
    (∫ times, D.hazardClockError τ times j ∂uniformClocks g) ≤
      δ/2+(N : ℝ)/Real.sqrt (12*(D.size j*q : ℝ))+ε+η/2 := by
  let w := fun d : Fin N => (12*(D.classes j d).card : ℝ)
  let ratio := fun d : Fin N => (D.size (cyclicPrevious j (d.val+1)) : ℝ)/
    (D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ)
  let load := fun d : Fin N => w d/(D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ)*w d+
    w d*(((D.outside j d).card : ℝ)/D.size (cyclicPrevious j (d.val+1)))
  let excess := fun d : Fin N => ∫ times, D.hazardExcess τ times j d ∂uniformClocks g
  have hi d := D.hazard_excess_integrable τ j d
  have hid : (∫ times, D.hazardClockError τ times j ∂uniformClocks g)=
      (∑ d : Fin N, (load d+2*Real.sqrt (w d)+ratio d*excess d))/(2*(12*(D.size j*q : ℝ))) := by
    unfold hazardClockError
    rw [integral_div,integral_finsetSum]
    · congr 1
      · apply sum_congr rfl
        intro d _
        change (∫ times, (w d/(D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ)*w d+
          2*Real.sqrt (w d)+ratio d*D.hazardExcess τ times j d)+
          w d*(((D.outside j d).card : ℝ)/D.size (cyclicPrevious j (d.val+1))) ∂uniformClocks g) = _
        have hterm : Integrable (fun times =>
            w d/(D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ)*w d+
            2*Real.sqrt (w d)+ratio d*D.hazardExcess τ times j d) (uniformClocks g) :=
          (integrable_const _).add ((hi d).const_mul _)
        rw [integral_add hterm (integrable_const _),
          integral_add (integrable_const _) ((hi d).const_mul _),integral_const_mul]
        simp only [integral_const,probReal_univ,one_smul]
        dsimp only [load,ratio,excess,w,hazardExcess]
        ring
      · ring
    · intro d _
      exact ((integrable_const _).add ((hi d).const_mul _)).add (integrable_const _)
  rw [hid]
  apply grouped_hazard_normalized_error w excess ratio load (12*(D.size j*q : ℝ)) δ ε η
  · have : (0 : ℝ) < D.size j := by exact_mod_cast D.size_pos j
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  · intro d
    positivity
  · exact D.class_weight_sum hN hq j hj
  · exact hδ
  · exact hε
  · exact hη
  · exact hex
  · intro d
    refine ⟨by positivity,?_⟩
    exact remaining_population_ratio_le_two (D.outside_lt j hj d) ((hload j hj d).2.trans hηhalf)
  · intro d
    have h1 := mul_le_mul_of_nonneg_right (hload j hj d).1 (show 0 ≤ w d by positivity)
    have h2 := mul_le_mul_of_nonneg_left (hload j hj d).2 (show 0 ≤ w d by positivity)
    dsimp only [load,w] at *
    nlinarith

/-- Uniform actual-family hazard estimate after averaging the complete
product token prior. The clock and conditioning errors are explicit. -/
theorem hazard_clock_small (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m N q r g : ℕ, 1 ≤ N → 1 ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val, K ≤ D.size j →
    (∀ d : Fin N, α ≤ harmonicWeight N d) →
    ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η → η ≤ 1/2 → D.HasLoads δ η →
    (∫ times, uniformAverage (fun τ => D.hazardClockError τ times j) ∂uniformClocks g) ≤
      δ/2+(N : ℝ)/Real.sqrt (12*(D.size j*q : ℝ))+ε+η/2 := by
  obtain ⟨K,hK,hbound⟩ := hazard_excess_small α ε hα hε
  refine ⟨K,hK,?_⟩
  intro m N q r g hN hq hm D j hj hn hαN δ η hδ hη hηhalf hload
  apply uniformAverage_clock_error_bound (uniformClocks g) _
    (fun τ => D.hazard_clock_error_integrable τ j)
  intro τ
  exact D.hazard_clock_budget hN (by omega) τ j hj δ ε η hδ hε.le hη hηhalf hload
    (fun d => hbound m N q r g hq hm D j hj hn d (hαN d) τ)

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedIntegratedError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma owner_pool_error_joint_integrable {n q M g : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (τ : Equiv.Perm (Fin (n*q))) (owner : Fin n) (S : Finset (Fin (n*q)))
    (e : Fin (M+1) ≃ Fin (n*q)) (badItem : Fin (12*(M+1)) → Fin g)
    (δ : ℝ) (hδ : 0 ≤ δ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, s ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun v : ℝ × (Fin g → ℝ) =>
      isolatedPoolError (ownerInteriorPool τ owner S e) v.1 (fun i => v.2 (badItem i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-v.1)^2) δ)
      (μ.prod (uniformClocks g)) := by
  apply Integrable.of_mem_Icc 0 (11*q+Real.sqrt (11*q)+11*q*δ)
    (isolatedPoolError_measurable _ _ _ _ δ measurable_fst (by fun_prop) (by fun_prop)).aemeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := uniformClocks g)).ae hμ] with v hv
  exact isolatedPoolError_bounds _ (ownerInteriorPool_card_le τ owner S e) _ _ _ δ
    (owner_pool_center_bounds hn hq S v.1 hv) hδ

/-- The uniform joint-credit error remains small after integrating owner
arrival time. This statement permits every probability law supported on
[0,1]; no measurable policy-selection hypothesis is required. -/
theorem owner_isolated_integrated_error : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    ∀ δ : ℝ, 0 ≤ δ → ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    (∀ᵐ s ∂μ, s ∈ Set.Icc (0 : ℝ) 1) →
    (∫ s, permutationAverage (fun τ => permutationAverage (fun π => ∫ times,
      isolatedPoolError (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2) δ ∂uniformClocks g)) ∂μ) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := owner_isolated_global_error ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g ν hn hq owner S e badItem hinj δ hδ μ hprob hμ
  letI := hprob
  have hi (τ : Equiv.Perm (Fin (n*q))) (π : Equiv.Perm (Fin ν)) :=
    (owner_pool_error_joint_integrable hn (hQ.trans hq) τ owner S e (badItem τ π) δ hδ μ hμ).integral_prod_left
  have havg := integrable_permutationAverage μ _ (fun τ => integrable_permutationAverage μ _ (hi τ))
  have hb := integral_mono_ae havg (integrable_const (11*q*ε+Real.sqrt (11*q)+11*q*δ))
    (show ∀ᵐ s ∂μ, permutationAverage (fun τ => permutationAverage (fun π => ∫ times,
      isolatedPoolError (ownerInteriorPool τ owner S e) s (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-s)^2) δ ∂uniformClocks g)) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ from by
      filter_upwards [hμ] with s hs
      exact hbound n q M g ν hn hq owner S e badItem hinj s hs δ hδ)
  simpa only [integral_const,probReal_univ,one_smul] using hb

end SubmodularSecretary.FanBound
end

/-! ## FanBound.SingleOwnerClockLaw -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- A single owner's clock is independent of all distinct bad carriers
when the owner itself is not one of those carriers. -/
theorem single_owner_bad_clock_law {R g : ℕ} (ownerItem : Fin g)
    (badItem : Fin R → Fin g) (hb : Function.Injective badItem)
    (hd : ∀ i, ownerItem ≠ badItem i) :
    MeasurePreserving (fun times : Fin g → ℝ => (times ownerItem,fun i => times (badItem i)))
      (uniformClocks g) (clockLaw.prod (uniformClocks R)) := by
  have hp := owner_bad_clock_law (fun _ : Fin 1 => ownerItem) badItem
    (fun _ _ _ => Subsingleton.elim _ _) hb (fun _ i => hd i)
  have he := (measurePreserving_eval (fun _ : Fin 1 => clockLaw) (0 : Fin 1)).prod
    (MeasurePreserving.id (uniformClocks R))
  exact he.comp hp

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerIsolatedActualClockError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The isolated-pool error under the actual global arrival-clock sample.
Owner and bad-carrier placements may depend on both finite priors. Their
injectivity and disjointness alone give the independent local clock law.
This bound contains no intermediate policy decisions. -/
theorem owner_isolated_actual_clock_error : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (ownerItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin g)
      (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    (∀ τ π i, ownerItem τ π ≠ badItem τ π i) →
    ∀ δ : ℝ, 0 ≤ δ →
    permutationAverage (fun τ => permutationAverage (fun π => ∫ times,
      isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
        (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ
        ∂uniformClocks g)) ≤ 11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := owner_isolated_integrated_error ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g ν hn hq owner S e ownerItem badItem hinj hdis δ hδ
  have hs : ∀ᵐ s ∂clockLaw, s ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  let F (τ : Equiv.Perm (Fin (n*q))) (v : ℝ × (Fin (12*(M+1)) → ℝ)) :=
    isolatedPoolError (ownerInteriorPool τ owner S e) v.1 v.2
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-v.1)^2) δ
  have hF (τ : Equiv.Perm (Fin (n*q))) : Measurable (F τ) :=
    isolatedPoolError_measurable _ _ _ _ δ measurable_fst measurable_snd (by fun_prop)
  have hi (τ : Equiv.Perm (Fin (n*q))) :
      Integrable (F τ) (clockLaw.prod (uniformClocks (12*(M+1)))) :=
    owner_pool_error_joint_integrable hn (hQ.trans hq) τ owner S e id δ hδ clockLaw hs
  have he (τ : Equiv.Perm (Fin (n*q))) (π : Equiv.Perm (Fin ν)) :
      (∫ times, F τ (times (ownerItem τ π),fun i => times (badItem τ π i)) ∂uniformClocks g) =
        ∫ s, ∫ z, F τ (s,z) ∂uniformClocks (12*(M+1)) ∂clockLaw := by
    have hp := single_owner_bad_clock_law (ownerItem τ π) (badItem τ π) (hinj τ π) (hdis τ π)
    calc
      _ = ∫ v, F τ v ∂(clockLaw.prod (uniformClocks (12*(M+1)))) := by
        rw [←hp.map_eq,integral_map hp.measurable.aemeasurable (hF τ).aestronglyMeasurable]
      _ = _ := integral_prod (F τ) (hi τ)
  change permutationAverage (fun τ => permutationAverage (fun π => ∫ times,
    F τ (times (ownerItem τ π),fun i => times (badItem τ π i)) ∂uniformClocks g)) ≤ _
  simp_rw [he,permutationAverage_const]
  have hb := hbound n q M (12*(M+1)) 0 hn hq owner S e (fun _ _ => id)
    (fun _ _ => Function.injective_id) δ hδ clockLaw inferInstance hs
  simp only [permutationAverage_const] at hb
  change (∫ s, permutationAverage (fun τ => ∫ z, F τ (s,z) ∂uniformClocks (12*(M+1))) ∂clockLaw) ≤ _ at hb
  rw [integral_permutationAverage clockLaw _ (fun τ => (hi τ).integral_prod_left)] at hb
  exact hb

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerPoolClockError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma owner_pool_error_actual_integrable {n q M g : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (τ : Equiv.Perm (Fin (n*q))) (owner : Fin n) (S : Finset (Fin (n*q)))
    (e : Fin (M+1) ≃ Fin (n*q)) (ownerItem : Fin g)
    (badItem : Fin (12*(M+1)) → Fin g) (hb : Function.Injective badItem)
    (hd : ∀ i, ownerItem ≠ badItem i) (δ : ℝ) (hδ : 0 ≤ δ) :
    Integrable (fun times => isolatedPoolError (ownerInteriorPool τ owner S e) (times ownerItem)
      (fun i => times (badItem i))
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times ownerItem)^2) δ) (uniformClocks g) := by
  have hs : ∀ᵐ s ∂clockLaw, s ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (single_owner_bad_clock_law ownerItem badItem hb hd).integrable_comp_of_integrable
    (owner_pool_error_joint_integrable hn hq τ owner S e id δ hδ clockLaw hs)

/-- The finite-prior clock error for one owner and one block class. -/
noncomputable def ownerPoolClockError {n q M g ν : ℕ} (owner : Fin n)
    (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
    (ownerItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin g)
    (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g)
    (δ : ℝ) (times : Fin g → ℝ) : ℝ :=
  permutationAverage (fun τ => permutationAverage (fun π =>
    isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
      (fun i => times (badItem τ π i))
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ))

lemma ownerPoolClockError_measurable {n q M g ν : ℕ} (owner : Fin n)
    (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
    (ownerItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin g)
    (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g)
    (δ : ℝ) : Measurable (ownerPoolClockError owner S e ownerItem badItem δ) := by
  have hm (τ : Equiv.Perm (Fin (n*q))) (π : Equiv.Perm (Fin ν)) : Measurable
      (fun times : Fin g → ℝ => isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
        (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ) :=
    isolatedPoolError_measurable _ _ _ _ δ (by fun_prop) (by fun_prop) (by fun_prop)
  unfold ownerPoolClockError permutationAverage
  fun_prop

lemma ownerPoolClockError_integrable {n q M g ν : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
    (ownerItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin g)
    (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g)
    (hb : ∀ τ π, Function.Injective (badItem τ π))
    (hd : ∀ τ π i, ownerItem τ π ≠ badItem τ π i) (δ : ℝ) (hδ : 0 ≤ δ) :
    Integrable (ownerPoolClockError owner S e ownerItem badItem δ) (uniformClocks g) :=
  integrable_permutationAverage _ _ (fun τ => integrable_permutationAverage _ _ (fun π =>
    owner_pool_error_actual_integrable hn hq τ owner S e (ownerItem τ π) (badItem τ π) (hb τ π) (hd τ π) δ hδ))

/-- Expected error of the jointly measurable finite-prior statistic.
This is the form that can be combined with a whole objective inequality
before any integration involving an adaptive algorithm. -/
theorem owner_pool_clock_error_expected : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g ν : ℕ, 1 ≤ n → Q ≤ q →
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (ownerItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin g)
      (badItem : Equiv.Perm (Fin (n*q)) → Equiv.Perm (Fin ν) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    (∀ τ π i, ownerItem τ π ≠ badItem τ π i) → ∀ δ : ℝ, 0 ≤ δ →
    (∫ times, ownerPoolClockError owner S e ownerItem badItem δ times ∂uniformClocks g) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := owner_isolated_actual_clock_error ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g ν hn hq owner S e ownerItem badItem hb hd δ hδ
  have hi (τ : Equiv.Perm (Fin (n*q))) (π : Equiv.Perm (Fin ν)) :=
    owner_pool_error_actual_integrable hn (hQ.trans hq) τ owner S e (ownerItem τ π)
      (badItem τ π) (hb τ π) (hd τ π) δ hδ
  unfold ownerPoolClockError
  rw [integral_permutationAverage _ _ (fun τ => integrable_permutationAverage _ _ (hi τ))]
  simp_rw [integral_permutationAverage _ _ (hi _)]
  exact hbound n q M g ν hn hq owner S e ownerItem badItem hb hd δ hδ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductOwnerPoolClockError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- The actual global-clock pool error averaged over the whole product
of level-role permutations and the target fan's token permutation. The
carrier injections may depend on all those coordinates. -/
theorem product_owner_pool_clock_error_mean : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g m : ℕ, 1 ≤ n → Q ≤ q → ∀ ν : Fin m → ℕ, ∀ ℓ : Fin m,
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (ownerItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin g)
      (badItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    (∀ τ π i, ownerItem τ π ≠ badItem τ π i) → ∀ δ : ℝ, 0 ≤ δ →
    permutationAverage (fun τ => uniformAverage (fun π => ∫ times,
      isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
        (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ ∂uniformClocks g)) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := owner_isolated_actual_clock_error ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g m hn hq ν ℓ owner S e ownerItem badItem hb hd δ hδ
  let F (τ : Equiv.Perm (Fin (n*q))) (π : ∀ j, Equiv.Perm (Fin (ν j))) := ∫ times,
    isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
      (fun i => times (badItem τ π i))
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ ∂uniformClocks g
  have hpoint (rest : ∀ j : {j : Fin m // j ≠ ℓ}, Equiv.Perm (Fin (ν j))) :
      uniformAverage (fun τ => uniformAverage (fun ρ : Equiv.Perm (Fin (ν ℓ)) =>
        F τ ((Equiv.piSplitAt ℓ (fun j => Equiv.Perm (Fin (ν j)))).symm (ρ,rest)))) ≤
        11*q*ε+Real.sqrt (11*q)+11*q*δ := by
    exact hbound n q M g (ν ℓ) hn hq owner S e
      (fun τ ρ => ownerItem τ ((Equiv.piSplitAt ℓ (fun j => Equiv.Perm (Fin (ν j)))).symm (ρ,rest)))
      (fun τ ρ => badItem τ ((Equiv.piSplitAt ℓ (fun j => Equiv.Perm (Fin (ν j)))).symm (ρ,rest)))
      (fun τ ρ => hb τ _) (fun τ ρ i => hd τ _ i) δ hδ
  change uniformAverage (fun τ => uniformAverage (F τ)) ≤ _
  simp_rw [uniformAverage_pi_split (fun j => Equiv.Perm (Fin (ν j))) ℓ]
  rw [uniformAverage_comm]
  exact (uniformAverage_mono hpoint).trans_eq (uniformAverage_const _)

/-- Integrating the common-prior clock statistic is justified without
integrating an adaptive selected/rejected set. All priors remain finite. -/
theorem product_owner_pool_clock_error_expected : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g m : ℕ, 1 ≤ n → Q ≤ q → ∀ ν : Fin m → ℕ, ∀ ℓ : Fin m,
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (ownerItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin g)
      (badItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    (∀ τ π i, ownerItem τ π ≠ badItem τ π i) → ∀ δ : ℝ, 0 ≤ δ →
    (∫ times, permutationAverage (fun τ => uniformAverage (fun π =>
      isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
        (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ)) ∂uniformClocks g) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*δ := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := product_owner_pool_clock_error_mean ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g m hn hq ν ℓ owner S e ownerItem badItem hb hd δ hδ
  have hi (τ : Equiv.Perm (Fin (n*q))) (π : ∀ j, Equiv.Perm (Fin (ν j))) :=
    owner_pool_error_actual_integrable hn (hQ.trans hq) τ owner S e (ownerItem τ π)
      (badItem τ π) (hb τ π) (hd τ π) δ hδ
  rw [integral_permutationAverage _ _ (fun τ => integrable_uniformAverage _ _ (hi τ))]
  simp_rw [integral_uniformAverage _ _ (hi _)]
  exact hbound n q M g m hn hq ν ℓ owner S e ownerItem badItem hb hd δ hδ

end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerCenterClock -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma owner_center_clock_bounds {n q g : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (S : Finset (Fin (n*q))) (ownerItem : Fin g) :
    ∀ᵐ times ∂uniformClocks g,
      11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times ownerItem)^2 ∈ Set.Icc (0 : ℝ) (11*q) := by
  have hp := measurePreserving_eval (fun _ : Fin g => clockLaw) ownerItem
  have hs : ∀ᵐ s ∂clockLaw, s ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact (hp.quasiMeasurePreserving.ae hs).mono (fun times ht => owner_pool_center_bounds hn hq S _ ht)

lemma owner_center_clock_integrable {n q g : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (S : Finset (Fin (n*q))) (ownerItem : Fin g) :
    Integrable (fun times : Fin g → ℝ => 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times ownerItem)^2)
      (uniformClocks g) :=
  Integrable.of_mem_Icc 0 (11*q)
    (show Measurable (fun times : Fin g → ℝ => 11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times ownerItem)^2) from by fun_prop).aemeasurable
    (owner_center_clock_bounds hn hq S ownerItem)

/-- Excluded-role charges remain bounded after any additional finite
construction prior. The owner item may depend on every prior coordinate. -/
theorem owner_center_excluded_error {α : Type*} [Fintype α] [Nonempty α]
    {n q g : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (S : Finset (Fin (n*q)))
    (ownerItem : α → Fin g) (η : ℝ) (hη : 0 ≤ η) :
    (∫ times, uniformAverage (fun π =>
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem π))^2)*η) ∂uniformClocks g) ≤
      11*q*η := by
  apply uniformAverage_clock_error_bound _ _
    (fun π => (owner_center_clock_integrable hn hq S (ownerItem π)).mul_const η) (11*q*η)
  intro π
  have hh := integral_mono_ae (owner_center_clock_integrable hn hq S (ownerItem π))
    (integrable_const (11*q : ℝ)) ((owner_center_clock_bounds hn hq S (ownerItem π)).mono (fun _ h => h.2))
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hh hη

end SubmodularSecretary.FanBound
end

/-! ## FanBound.ProductJointTotalClockError -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

/-- The complete one-owner/class joint-credit error, including excluded
roles, under the token and common level-role priors. Both load parameters
remain explicit, and the q threshold is uniform over all carrier maps. -/
theorem product_joint_total_clock_error_expected : ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 1 ≤ Q ∧
    ∀ n q M g m : ℕ, 1 ≤ n → Q ≤ q → ∀ ν : Fin m → ℕ, ∀ ℓ : Fin m,
    ∀ (owner : Fin n) (S : Finset (Fin (n*q))) (e : Fin (M+1) ≃ Fin (n*q))
      (ownerItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin g)
      (badItem : Equiv.Perm (Fin (n*q)) → (∀ j, Equiv.Perm (Fin (ν j))) → Fin (12*(M+1)) → Fin g),
    (∀ τ π, Function.Injective (badItem τ π)) →
    (∀ τ π i, ownerItem τ π ≠ badItem τ π i) → ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η →
    (∫ times, permutationAverage (fun τ => uniformAverage (fun π =>
      isolatedPoolError (ownerInteriorPool τ owner S e) (times (ownerItem τ π))
        (fun i => times (badItem τ π i))
        (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2) δ+
      (11*(q : ℝ)*((S.card : ℝ)/(n*q : ℕ))*(1-times (ownerItem τ π))^2)*η)) ∂uniformClocks g) ≤
      11*q*ε+Real.sqrt (11*q)+11*q*(δ+η) := by
  intro ε hε
  obtain ⟨Q,hQ,hbound⟩ := product_owner_pool_clock_error_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro n q M g m hn hq ν ℓ owner S e ownerItem badItem hb hd δ η hδ hη
  have hp := hbound n q M g m hn hq ν ℓ owner S e ownerItem badItem hb hd δ hδ
  have hc := owner_center_excluded_error hn (hQ.trans hq) S
    (fun x : Equiv.Perm (Fin (n*q)) × (∀ j, Equiv.Perm (Fin (ν j))) => ownerItem x.1 x.2) η hη
  simp_rw [uniformAverage_prod] at hc
  simp only [uniformAverage_eq_permutationAverage] at hc
  have hiP := integrable_permutationAverage (uniformClocks g) _ (fun τ =>
    integrable_uniformAverage (uniformClocks g) _ (fun π =>
      owner_pool_error_actual_integrable hn (hQ.trans hq) τ owner S e (ownerItem τ π)
        (badItem τ π) (hb τ π) (hd τ π) δ hδ))
  have hiC := integrable_permutationAverage (uniformClocks g) _ (fun τ =>
    integrable_uniformAverage (uniformClocks g) _ (fun π =>
      (owner_center_clock_integrable hn (hQ.trans hq) S (ownerItem τ π)).mul_const η))
  simp_rw [uniformAverage_add,permutationAverage_add]
  rw [integral_add hiP hiC]
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyJoint -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

lemma bad_class_card {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (j : Fin m) (hj : N ≤ j.val) (d : Fin N) :
    ((levelFanBadClass (D.slot (D.component j)) (cyclicPrevious j (d.val+1))).card : ℝ)=
      12*(D.classes j d).card := by
  classical
  rw [D.classes_slots j hj d,groupVertices_card_real]
  congr 1
  exact_mod_cast (show (univ.filter (fun p => Fin.cast (D.fan_blocks j hj) p ∈ D.classes j d)).card=
      (D.classes j d).card from by
    apply card_bij (fun p _ => Fin.cast (D.fan_blocks j hj) p)
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro a ha b hb he
      exact (finCongr (D.fan_blocks j hj)).injective he
    · intro p hp
      refine ⟨Fin.cast (D.fan_blocks j hj).symm p,?_,?_⟩ <;> simp [hp])

noncomputable def jointTerm {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val)
    (a : Fin (D.size j)) (d : Fin N) (δ η : ℝ) : ℝ :=
  isolatedPoolError (ownerInteriorPool (τ j) a (D.classes j d) (finCongr (D.fan_blocks j hj)))
    (times (D.owner j a)) (fun i => times (D.carrier τ π j (.inr i)))
    (D.poolCenter times j a d) δ+D.poolCenter times j a d*η

lemma joint_term_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (hq : 1 ≤ q) (τ : D.TokenPrior) (π : D.RolePrior)
    (j : Fin m) (hj : N ≤ j.val) (a : Fin (D.size j)) (d : Fin N) (δ η : ℝ) (hδ : 0 ≤ δ) :
    Integrable (fun times => D.jointTerm τ π times j hj a d δ η) (uniformClocks g) := by
  have hn : 1 ≤ D.size j := D.size_pos j
  exact (owner_pool_error_actual_integrable hn hq (τ j) a (D.classes j d) (finCongr (D.fan_blocks j hj))
    (D.owner j a) (fun i => D.carrier τ π j (.inr i)) (D.bad_carrier_injective τ π j)
    (D.owner_bad_disjoint hm τ π j hj a) δ hδ).add
    ((owner_center_clock_integrable hn hq (D.classes j d) (D.owner j a)).mul_const η)

/-- A single owner/class joint-clock error under both full product priors.
The proof resamples the target token coordinate; all other coordinates
and the carrier roles remain part of the same construction. -/
theorem joint_term_small (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ m N q r g : ℕ, Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val,
    ∀ a : Fin (D.size j), ∀ d : Fin N, ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η →
    (∫ times, uniformAverage (fun τ => uniformAverage (fun π => D.jointTerm τ π times j hj a d δ η))
      ∂uniformClocks g) ≤ 11*q*ε+Real.sqrt (11*q)+11*q*(δ+η) := by
  obtain ⟨Q,hQ,hbound⟩ := product_joint_total_clock_error_expected ε hε
  refine ⟨Q,hQ,?_⟩
  intro m N q r g hq hm D j hj a d δ η hδ hη
  have hi τ π := D.joint_term_integrable hm (hQ.trans hq) τ π j hj a d δ η hδ
  let f := fun τ : D.TokenPrior => uniformAverage (fun π => ∫ times,
    D.jointTerm τ π times j hj a d δ η ∂uniformClocks g)
  have hlocal (rest : D.TokenPrior) :
      uniformAverage (fun σ => f (Function.update rest j σ)) ≤
        11*q*ε+Real.sqrt (11*q)+11*q*(δ+η) := by
    have hh := hbound (D.size j) q (D.blocks (D.component j)) g m (D.size_pos j) hq D.size j
      a (D.classes j d) (finCongr (D.fan_blocks j hj))
      (fun _σ _π => D.owner j a)
      (fun σ π i => D.carrier (Function.update rest j σ) π j (.inr i))
      (fun σ π => D.bad_carrier_injective _ π j)
      (fun σ π => D.owner_bad_disjoint hm _ π j hj a) δ η hδ hη
    have hi' σ π := hi (Function.update rest j σ) π
    simp only [jointTerm,Function.update_self,poolCenter] at hi'
    rw [integral_permutationAverage _ _ (fun σ => integrable_uniformAverage _ _ (hi' σ))] at hh
    simp_rw [integral_uniformAverage _ _ (hi' _)] at hh
    simpa only [f,jointTerm,poolCenter,Function.update_self,uniformAverage_eq_permutationAverage] using hh
  rw [integral_uniformAverage _ _ (fun τ => integrable_uniformAverage _ _ (hi τ))]
  simp_rw [integral_uniformAverage _ _ (hi _)]
  change uniformAverage f ≤ _
  rw [← uniformAverage_resample (fun k => Equiv.Perm (Fin (D.size k*q))) j f]
  exact (uniformAverage_mono hlocal).trans_eq (uniformAverage_const _)

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyJointBudget -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

noncomputable def classLoad {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (j : Fin m) (d : Fin N) : ℝ :=
  (12*(D.classes j d).card : ℝ)/(D.size (cyclicPrevious j (d.val+1))-(D.outside j d).card : ℕ)

noncomputable def outsideLoad {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (j : Fin m) (d : Fin N) : ℝ :=
  ((D.outside j d).card : ℝ)/D.size (cyclicPrevious j (d.val+1))

lemma joint_clock_error_eq {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (τ : D.TokenPrior) (π : D.RolePrior) (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val) :
    D.jointClockError τ π times j hj=
      (∑ a : Fin (D.size j), ∑ d : Fin N, D.jointTerm τ π times j hj a d
        (D.classLoad j d) (D.outsideLoad j d))/(24*(D.size j*q : ℝ)) := by
  dsimp only [jointClockError]
  simp_rw [D.bad_class_card j hj]
  rfl

lemma joint_clock_error_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (hq : 1 ≤ q) (τ : D.TokenPrior) (π : D.RolePrior)
    (j : Fin m) (hj : N ≤ j.val) :
    Integrable (fun times => D.jointClockError τ π times j hj) (uniformClocks g) := by
  simp_rw [D.joint_clock_error_eq]
  apply Integrable.div_const
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro d _
  exact D.joint_term_integrable hm hq τ π j hj a d _ _ (by unfold classLoad; positivity)

/-- Complete normalized actual-family joint-error bound. All owners and
harmonic classes, and both entire finite priors, are averaged together.
The only remaining parameters are the token size and static load ratios. -/
theorem joint_clock_small (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ m N q r g : ℕ, Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, ∀ j : Fin m, ∀ hj : N ≤ j.val,
    ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η → D.HasLoads δ η →
    (∫ times, uniformAverage (fun τ => uniformAverage (fun π =>
      D.jointClockError τ π times j hj)) ∂uniformClocks g) ≤
      (11/24 : ℝ)*N*(ε+δ+η)+(N : ℝ)*Real.sqrt (11*q)/(24*q) := by
  obtain ⟨Q,hQ,hbound⟩ := joint_term_small ε hε
  refine ⟨Q,hQ,?_⟩
  intro m N q r g hq hm D j hj δ η hδ hη hload
  have hi τ π a d := D.joint_term_integrable hm (hQ.trans hq) τ π j hj a d
    (D.classLoad j d) (D.outsideLoad j d) (by unfold classLoad; positivity)
  have hiAvg a d := integrable_uniformAverage (uniformClocks g) _
    (fun τ => integrable_uniformAverage _ _ (fun π => hi τ π a d))
  have hd (a : Fin (D.size j)) (d : Fin N) :
      (∫ times, uniformAverage (fun τ => uniformAverage (fun π =>
        D.jointTerm τ π times j hj a d (D.classLoad j d) (D.outsideLoad j d))) ∂uniformClocks g) ≤
        11*q*ε+Real.sqrt (11*q)+11*q*(δ+η) := by
    have hh := hbound m N q r g hq hm D j hj a d (D.classLoad j d) (D.outsideLoad j d)
      (by unfold classLoad; positivity) (by unfold outsideLoad; positivity)
    apply hh.trans
    have hl := hload j hj d
    dsimp only [classLoad,outsideLoad] at hh ⊢
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 11*q by positivity) (sub_nonneg.mpr (add_le_add hl.1 hl.2))]
  have htotal := sum_le_sum (s := (univ : Finset (Fin (D.size j)))) (fun a _ =>
    sum_le_sum (s := (univ : Finset (Fin N))) (fun d _ => hd a d))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  simp_rw [D.joint_clock_error_eq,uniformAverage_div,uniformAverage_sum]
  rw [integral_div,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun d _ => hiAvg a d))]
  simp_rw [integral_finsetSum _ (fun d _ => hiAvg _ d)]
  have hden : (0 : ℝ) ≤ 24*(D.size j*q) := by positivity
  have hh := div_le_div_of_nonneg_right htotal hden
  have hn := D.size_pos j
  have hq' : 0 < q := by omega
  have he := grouped_joint_normalized_error (D.size j) q N hn hq' ε δ η
  have he' : (D.size j : ℝ)*(N*(11*q*ε+Real.sqrt (11*q)+11*q*(δ+η)))/(24*(D.size j*q : ℝ)) =
      (11/24 : ℝ)*N*(ε+δ+η)+(N : ℝ)*Real.sqrt (11*q)/(24*q) := by
    simpa only [mul_assoc] using he
  exact hh.trans_eq he'

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyErrorSum -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

noncomputable def clockRowMean {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (times : Fin g → ℝ) (j : Fin m) (hj : N ≤ j.val) : ℝ :=
  uniformAverage (fun τ => uniformAverage (fun π => D.canonicalDeficit τ π times j hj))+
  uniformAverage (fun τ => uniformAverage (fun π => D.jointClockError τ π times j hj))+
  uniformAverage (fun τ => D.hazardClockError τ times j)

lemma clock_row_mean_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (hq : 1 ≤ q) (j : Fin m) (hj : N ≤ j.val) :
    Integrable (fun times => D.clockRowMean times j hj) (uniformClocks g) :=
  ((D.canonical_deficit_integrable hm j hj).add
    (integrable_uniformAverage _ _ (fun τ => integrable_uniformAverage _ _
      (fun π => D.joint_clock_error_integrable hm hq τ π j hj)))).add
    (integrable_uniformAverage _ _ (fun τ => D.hazard_clock_error_integrable τ j))

lemma total_clock_error_average {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (times : Fin g → ℝ) :
    uniformAverage (fun τ => uniformAverage (fun π => D.totalClockError τ π times))=
      ∑ j : Fin m, if hj : N ≤ j.val then D.clockRowMean times j hj else 0 := by
  simp only [totalClockError,clockRowMean,uniformAverage_sum,uniformAverage_dite_zero,
    uniformAverage_add,uniformAverage_const]

lemma total_clock_error_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (hq : 1 ≤ q) :
    Integrable (fun times => uniformAverage (fun τ => uniformAverage (fun π =>
      D.totalClockError τ π times))) (uniformClocks g) := by
  simp_rw [D.total_clock_error_average]
  apply integrable_finsetSum
  intro j _
  by_cases hj : N ≤ j.val
  · simp only [hj,dite_true]
    exact D.clock_row_mean_integrable hm hq j hj
  · simp only [hj,dite_false]
    exact integrable_const _

/-- Simultaneous finite error bound for the whole active family. The
thresholds are uniform over policies, ground-set sizes, all other family
data, and all positive token sizes above Q. Static loads remain explicit. -/
theorem total_clock_error_finite (α ε : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    ∃ K Q : ℕ, 1 ≤ K ∧ 1 ≤ Q ∧ ∀ m N q r g : ℕ, 1 ≤ N → Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, (∀ j : Fin m, N ≤ j.val → K ≤ D.size j) →
    (∀ d : Fin N, α ≤ harmonicWeight N d) →
    ∀ δ η : ℝ, 0 ≤ δ → 0 ≤ η → η ≤ 1/2 → D.HasLoads δ η →
    (∫ times, uniformAverage (fun τ => uniformAverage (fun π => D.totalClockError τ π times)) ∂uniformClocks g) ≤
      ∑ j : Fin m, if N ≤ j.val then
        ε+((11/24 : ℝ)*N*(ε+δ+η)+(N : ℝ)*Real.sqrt (11*q)/(24*q))+
        (δ/2+(N : ℝ)/Real.sqrt (12*(D.size j*q : ℝ))+ε+η/2) else 0 := by
  obtain ⟨Kc,Qc,hKc,hQc,hc⟩ := canonical_deficit_small ε hε
  obtain ⟨Kh,hKh,hh⟩ := hazard_clock_small α ε hα hε
  obtain ⟨Qj,hQj,hj⟩ := joint_clock_small ε hε
  refine ⟨max Kc Kh,max Qc Qj,hKc.trans (le_max_left _ _),hQc.trans (le_max_left _ _),?_⟩
  intro m N q r g hN hq hm D hsize hαN δ η hδ hη hηhalf hload
  have hq1 := hQc.trans ((le_max_left _ _).trans hq)
  have hi j : Integrable (fun times => if hj : N ≤ j.val then D.clockRowMean times j hj else 0)
      (uniformClocks g) := by
    by_cases hj : N ≤ j.val
    · simp only [hj,dite_true]
      exact D.clock_row_mean_integrable hm hq1 j hj
    · simp only [hj,dite_false]
      exact integrable_const _
  simp_rw [D.total_clock_error_average]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply sum_le_sum
  intro j _
  by_cases hj' : N ≤ j.val
  · simp only [hj',ite_true,dite_true]
    have hc' := hc m N q r g ((le_max_left _ _).trans hq) hm D j hj' ((le_max_left _ _).trans (hsize j hj'))
    have hh' := hh m N q r g hN hq1 hm D j hj' ((le_max_right _ _).trans (hsize j hj')) hαN δ η hδ hη hηhalf hload
    have hj'' := hj m N q r g ((le_max_right _ _).trans hq) hm D j hj' δ η hδ hη hload
    have hiC := D.canonical_deficit_integrable hm j hj'
    have hiJ := integrable_uniformAverage (uniformClocks g) _ (fun τ => integrable_uniformAverage _ _
      (fun π => D.joint_clock_error_integrable hm hq1 τ π j hj'))
    have hiH := integrable_uniformAverage (uniformClocks g) _ (fun τ => D.hazard_clock_error_integrable τ j)
    unfold clockRowMean
    have hiCJ : Integrable (fun times =>
        uniformAverage (fun τ => uniformAverage (fun π => D.canonicalDeficit τ π times j hj'))+
        uniformAverage (fun τ => uniformAverage (fun π => D.jointClockError τ π times j hj'))) (uniformClocks g) := hiC.add hiJ
    rw [integral_add hiCJ hiH,integral_add hiC hiJ]
    linarith
  · simp [hj']

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedClockTail -/
section
namespace SubmodularSecretary.FanBound

/-- Both square-root terms in the normalized fan errors vanish uniformly
in every positive owner population. Only q must exceed the threshold. -/
theorem grouped_clock_tail_small (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ q n : ℕ, Q ≤ q → 1 ≤ n →
      (N : ℝ)*Real.sqrt (11*q)/(24*q)+(N : ℝ)/Real.sqrt (12*(n*q : ℝ)) ≤ ε := by
  have hlim : Filter.Tendsto (fun q : ℕ => (2*N : ℝ)/Real.sqrt q)
      Filter.atTop (nhds (0 : ℝ)) := by
    have hh := ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).sqrt).const_mul (2*N : ℝ)
    have hid (q : ℕ) : (2*N : ℝ)*Real.sqrt (1/(q : ℝ))=(2*N : ℝ)/Real.sqrt q := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),Real.sqrt_one]
      ring
    simpa only [hid,Real.sqrt_zero,mul_zero] using hh
  obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨max 1 Q,le_max_left _ _,?_⟩
  intro q n hq hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqR
  have h11 : Real.sqrt (11 : ℝ) ≤ 24 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hfirst : Real.sqrt (11*q)/(24*q) ≤ 1/Real.sqrt q := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 24*q) hs).mpr
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11),mul_assoc,Real.mul_self_sqrt hqR.le]
    nlinarith [mul_le_mul_of_nonneg_right h11 hqR.le]
  have hden : Real.sqrt q ≤ Real.sqrt (12*(n*q : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
  have hsecond := div_le_div_of_nonneg_left (Nat.cast_nonneg N (α := ℝ)) hs hden
  have hfirstN := mul_le_mul_of_nonneg_left hfirst (Nat.cast_nonneg N (α := ℝ))
  have ht := hQ q ((le_max_right _ _).trans hq)
  ring_nf at hfirstN hsecond ht ⊢
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyErrorsSmall -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma harmonicWeight_lower {N : ℕ} (hN : 1 ≤ N) (d : Fin N) :
    1/((N : ℝ)*harmonicMass N) ≤ harmonicWeight N d := by
  have hH := harmonicMass_pos hN
  have hd : (d.val : ℝ)+1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt d.isLt
  unfold harmonicWeight
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right hd hH.le

namespace GroupedLevelFamily

/-- All clock errors for the common grouped family vanish together.
N is fixed first, then q and owner populations are made large and the
static load ratios small. No existence claim for the layout is included. -/
theorem total_clock_error_small (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ K Q : ℕ, ∃ δ : ℝ, 1 ≤ K ∧ 1 ≤ Q ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ m q r g : ℕ, Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, (∀ j : Fin m, N ≤ j.val → K ≤ D.size j) →
    D.HasLoads δ δ →
    (∫ times, uniformAverage (fun τ => uniformAverage (fun π => D.totalClockError τ π times)) ∂uniformClocks g) ≤
      (m : ℝ)*ε := by
  let e := ε/(8*((N : ℝ)+1))
  have he : 0 < e := by dsimp [e]; positivity
  have hH := harmonicMass_pos hN
  have hα : 0 < 1/((N : ℝ)*harmonicMass N) := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  obtain ⟨K,Q,hK,hQ,hfinite⟩ := total_clock_error_finite _ e hα he
  obtain ⟨Qt,hQt,htail⟩ := grouped_clock_tail_small N (ε/2) (by positivity)
  let δ := min (1/2 : ℝ) e
  have hδ : 0 < δ := lt_min (by norm_num) he
  have hδe : δ ≤ e := min_le_right _ _
  have hδhalf : δ ≤ 1/2 := min_le_left _ _
  refine ⟨K,max Q Qt,δ,hK,hQ.trans (le_max_left _ _),hδ,hδhalf,?_⟩
  intro m q r g hq hm D hsize hload
  have hh := hfinite m N q r g hN ((le_max_left _ _).trans hq) hm D hsize
    (harmonicWeight_lower hN) δ δ hδ.le hδ.le hδhalf hload
  apply hh.trans
  calc
    _ ≤ ∑ _j : Fin m, ε := by
      apply sum_le_sum
      intro j _
      by_cases hj : N ≤ j.val
      · simp only [hj,ite_true]
        have ht := htail q (D.size j) ((le_max_right _ _).trans hq) (D.size_pos j)
        have hscaled : e*(8*((N : ℝ)+1))=ε := by dsimp [e]; field_simp
        have hδN := mul_le_mul_of_nonneg_left hδe (Nat.cast_nonneg N (α := ℝ))
        have heN : 0 ≤ (N : ℝ)*e := mul_nonneg (Nat.cast_nonneg N) he.le
        nlinarith
      · simp only [hj,ite_false]
        exact hε.le
    _ = _ := by simp

noncomputable def fanErrorMean {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (times : Fin g → ℝ) : ℝ :=
  uniformAverage (fun τ => uniformAverage (fun π => D.baselineCorrection τ π times+D.totalClockError τ π times))

lemma fan_error_mean_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (hm : 2*N < m) (hq : 1 ≤ q) : Integrable D.fanErrorMean (uniformClocks g) := by
  unfold fanErrorMean
  simp_rw [uniformAverage_add]
  exact D.baseline_correction_integrable.add (D.total_clock_error_integrable hm hq)

/-- The entire random correction in the actual fan-to-score reduction is
at most m ε in expectation. This discharges the fan-specific clock errors;
construction existence, the nonfan remainder and the early-level cost N
are separate obligations. -/
theorem fan_error_small (N : ℕ) (hN : 1 ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ K Q : ℕ, ∃ δ : ℝ, 1 ≤ K ∧ 1 ≤ Q ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ m q r g : ℕ, Q ≤ q → 2*N < m →
    ∀ D : GroupedLevelFamily m N q r g, (∀ j : Fin m, N ≤ j.val → K ≤ D.size j) →
    D.HasLoads δ δ → (∫ times, D.fanErrorMean times ∂uniformClocks g) ≤ (m : ℝ)*ε := by
  obtain ⟨Kc,Q,δ,hKc,hQ,hδ,hδhalf,hc⟩ := total_clock_error_small N hN (ε/2) (by positivity)
  obtain ⟨Kb,hKb,hb⟩ := baseline_correction_small ε hε
  refine ⟨max Kc Kb,Q,δ,hKc.trans (le_max_left _ _),hQ,hδ,hδhalf,?_⟩
  intro m q r g hq hm D hsize hload
  have hc' := hc m q r g hq hm D (fun j hj => (le_max_left _ _).trans (hsize j hj)) hload
  have hb' := hb m N q r g (hQ.trans hq) hm D (fun j hj => (le_max_right _ _).trans (hsize j hj))
  simp only [fanErrorMean,uniformAverage_add]
  rw [integral_add D.baseline_correction_integrable (D.total_clock_error_integrable hm (hQ.trans hq))]
  linarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.OwnerEmpiricalGlobal -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma fan_owner_selection_law {n g : ℕ} (owner : Fin n → Fin g) (ho : Function.Injective owner) :
    MeasurePreserving (fun times : Fin g → ℝ => fun a => fanClock (times (owner a)))
      (uniformClocks g) (fanOwnerClockLaw n) :=
  (fan_owner_clock_law n).comp ⟨by fun_prop, finite_clock_sampling_law owner ho⟩

lemma global_owner_grid_integrable {n g : ℕ} (hn : 0 < n) (K : ℕ)
    (owner : Fin n → Fin g) (ho : Function.Injective owner) :
    Integrable (fun times : Fin g → ℝ => ownerGridError K (fun a => fanClock (times (owner a))))
      (uniformClocks g) :=
  (fan_owner_selection_law owner ho).integrable_comp_of_integrable (ownerGridError_integrable hn K)

lemma global_owner_grid_expected {n g K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (owner : Fin n → Fin g) (ho : Function.Injective owner) :
    (∫ times, ownerGridError K (fun a => fanClock (times (owner a))) ∂uniformClocks g) ≤
      (K+1 : ℝ)/Real.sqrt n+1/(K : ℝ) := by
  rw [preserving_integral (fan_owner_selection_law owner ho) _
    (ownerGridError_measurable n K).aestronglyMeasurable]
  exact ownerGridError_expected hn hK

/-- The sum of the owner discrepancy envelopes across levels is measurable,
integrable and small in mean. Owners from different levels may overlap. -/
theorem global_level_grid_expected {m g K : ℕ} (L : Fin m → ℕ)
    (hL : ∀ j, 0 < L j) (hK : 0 < K)
    (owner : ∀ j, Fin (L j) → Fin g) (ho : ∀ j, Function.Injective (owner j)) :
    (∫ times, ∑ j : Fin m, ownerGridError K (fun a => fanClock (times (owner j a))) ∂uniformClocks g) ≤
      ∑ j : Fin m, ((K+1 : ℝ)/Real.sqrt (L j)+1/(K : ℝ)) := by
  rw [integral_finsetSum _ (fun j _ => global_owner_grid_integrable (hL j) K (owner j) (ho j))]
  exact sum_le_sum (fun j _ => global_owner_grid_expected (hL j) hK (owner j) (ho j))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedLevelGridEnvelope -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

/-- Clock-only upper envelope of the analytic level score. The sum of the
finite-grid discrepancies replaces an exceptional event, so the envelope
can be integrated without measuring the rejected-set choices. -/
theorem grouped_level_score_grid (hcontrol : TransferStepControl)
    (m N K : ℕ) (hN : 1 ≤ N) (hm : 2*N < m) (hK : 0 < K)
    (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j)))
    (ht : ∀ j i, (t j i : ℝ) < 1) :
    groupedLevelScore N L t Z ≤ (m : ℝ)*Cblk+
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*∑ j, ownerGridError K (t j)) := by
  have hp j : 0 ≤ ownerGridError K (t j) := (ownerGridError_bounds (by have := hL j; omega) K (t j)).1
  apply grouped_level_score_bound hcontrol m N hN hm L hL t Z ht
    (∑ j, ownerGridError K (t j)) (sum_nonneg (fun j _ => hp j))
  intro j
  exact (empiricalError_le_ownerGridError hK (t j)).trans
    (single_le_sum (fun i _ => hp i) (mem_univ j))

/-- Expected clock envelope for the analytic grouped score. This bounds the
explicit clock statistic; the actual objective-to-score reduction is still
required separately before any secretary hardness conclusion. -/
theorem grouped_level_grid_envelope_expected {m g K : ℕ} (N : ℕ) (hK : 0 < K)
    (L : Fin m → ℕ) (hL : ∀ j, 0 < L j)
    (owner : ∀ j, Fin (L j) → Fin g) (ho : ∀ j, Function.Injective (owner j)) :
    (∫ times, (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
      4*m*∑ j, ownerGridError K (fun a => fanClock (times (owner j a)))) ∂uniformClocks g) ≤
    (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
      4*m*∑ j, ((K+1 : ℝ)/Real.sqrt (L j)+1/(K : ℝ))) := by
  have hi := integrable_finsetSum univ
    (fun j _ => global_owner_grid_integrable (hL j) K (owner j) (ho j))
  have hj : Integrable (fun times : Fin g → ℝ => 9*(m : ℝ)/(8*harmonicMass N)+N+
      4*m*∑ j, ownerGridError K (fun a => fanClock (times (owner j a)))) (uniformClocks g) :=
    (integrable_const _).add (hi.const_mul (4*m))
  rw [integral_add (integrable_const ((m : ℝ)*Cblk)) (hj.const_mul (11/96 : ℝ))]
  simp only [integral_const,probReal_univ,one_smul]
  rw [integral_const_mul,integral_add (integrable_const (9*(m : ℝ)/(8*harmonicMass N)+N))
      (hi.const_mul (4*m)),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  have hh := global_level_grid_expected L hL hK owner ho
  have hscale := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ 4*m by positivity)
  linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedScoreIntegration -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma uniformClocks_lt_one (g : ℕ) : ∀ᵐ times ∂uniformClocks g, ∀ i, times i < 1 := by
  letI : NullSingletonClass unitLaw := by unfold unitLaw; infer_instance
  have hne : ∀ᵐ times ∂uniformClocks g, ∀ i, times i ≠ 1 := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin g => unitLaw) i).quasiMeasurePreserving.ae
      (unitLaw.ae_ne 1)
  filter_upwards [uniformClocks_mem_Icc g,hne] with times hs hn
  intro i
  exact lt_of_le_of_ne (hs i).2 (hn i)

/-- Integrating a score domination uses only integrability of the final
quantity and its explicit additive error. The selected rejected sets may
be arbitrary functions of the outcome. This theorem does not supply the
separate actual-objective-to-score reduction. -/
theorem grouped_score_dominated_integral (hcontrol : TransferStepControl)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {m g N K : ℕ} (hN : 1 ≤ N) (hm : 2*N < m) (hK : 0 < K)
    (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (owner : ∀ j, Fin (L j) → Fin g) (ho : ∀ j, Function.Injective (owner j))
    (times : X → (Fin g → ℝ)) (htimes : MeasurePreserving times μ (uniformClocks g))
    (Z : X → (j : Fin m) → Finset (Fin (L j))) (F E : X → ℝ)
    (hF : Integrable F μ) (hE : Integrable E μ)
    (hbound : ∀ᵐ x ∂μ, F x ≤ groupedLevelScore N L
      (fun j a => fanClock (times x (owner j a))) (Z x)+E x) :
    (∫ x, F x ∂μ) ≤ (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
      4*m*∑ j, ((K+1 : ℝ)/Real.sqrt (L j)+1/(K : ℝ)))+(∫ x, E x ∂μ) := by
  let env := fun ts : Fin g → ℝ => (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
    4*m*∑ j, ownerGridError K (fun a => fanClock (ts (owner j a))))
  have hiSum := integrable_finsetSum univ
    (fun j _ => global_owner_grid_integrable (by have := hL j; omega) K (owner j) (ho j))
  have hi : Integrable env (uniformClocks g) :=
    (integrable_const _).add (((integrable_const _).add (hiSum.const_mul (4*m))).const_mul (11/96 : ℝ))
  have hi' : Integrable (fun x => env (times x)) μ := htimes.integrable_comp_of_integrable hi
  have hpoint : ∀ᵐ x ∂μ, F x ≤ env (times x)+E x := by
    filter_upwards [hbound,htimes.quasiMeasurePreserving.ae (uniformClocks_mem_Icc g),
      htimes.quasiMeasurePreserving.ae (uniformClocks_lt_one g)] with x hx hcc hlt
    have hs := grouped_level_score_grid hcontrol m N K hN hm hK L hL
      (fun j a => fanClock (times x (owner j a))) (Z x)
      (fun j a => by rw [fanClock_coe_of_mem _ (hcc _)]; exact hlt _)
    exact hx.trans (add_le_add hs (le_refl _))
  have hh := integral_mono_ae hF (hi'.add hE) hpoint
  simp only [Pi.add_apply] at hh
  rw [integral_add hi' hE,preserving_integral htimes env hi.aestronglyMeasurable] at hh
  exact hh.trans (add_le_add (grouped_level_grid_envelope_expected N hK L
    (fun j => by have := hL j; omega) owner ho) (le_refl _))

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyObjectiveEnvelope -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

noncomputable def scoreEnvelope {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (K : ℕ) (times : Fin g → ℝ) : ℝ :=
  (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
    4*m*∑ j, ownerGridError K (D.ownerTimes times j))

lemma score_envelope_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (K : ℕ) :
    Integrable (D.scoreEnvelope K) (uniformClocks g) := by
  have hi := integrable_finsetSum univ (fun j _ =>
    global_owner_grid_integrable (D.size_pos j) K (D.owner j) (D.owner_injective j))
  exact (integrable_const _).add (((integrable_const _).add (hi.const_mul (4*m))).const_mul (11/96 : ℝ))

/-- The actual common-prior objective is dominated by a clock-only envelope
and the exact nonfan remainder minus the pair scalar. This pointwise bound
requires no measurability of the algorithm's selected or rejected sets. -/
theorem objective_prior_clock_bound (sampling : TransferInternalPoolSampling) (control : TransferStepControl)
    {m N q r g K : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hm : 2*N < m) (hq : 0 < q) (hK : 0 < K)
    {Ω : Type} (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω)
    (times : Fin g → ℝ) (ht : Function.Injective times)
    (hcc : ∀ i, times i ∈ Set.Icc (0 : ℝ) 1) (hlt : ∀ i, times i < 1) :
    let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
    uniformAverage (fun τ => uniformAverage (fun π => D.objective τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)-D.pairScalar (out τ π)))+
        D.scoreEnvelope K times+D.fanErrorMean times+N := by
  let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
  have hs (τ : D.TokenPrior) (π : D.RolePrior) :
      groupedLevelScore N D.size (D.ownerTimes times) (D.rejected (out τ π)) ≤ D.scoreEnvelope K times :=
    grouped_level_score_grid control m N K hN hm hK D.size D.size_pos (D.ownerTimes times)
      (D.rejected (out τ π)) (fun j a => by
        change (fanClock (times (D.owner j a)) : ℝ) < 1
        rw [fanClock_coe_of_mem _ (hcc _)]
        exact hlt _)
  have hsMean := uniformAverage_mono (fun τ => uniformAverage_mono (fun π => hs τ π))
  simp only [uniformAverage_const] at hsMean
  have hh := D.objective_prior_score_bound sampling hN hm hq policy cap seed times ht hcc
  dsimp only at hh ⊢
  dsimp only [fanErrorMean]
  simp only [uniformAverage_add,uniformAverage_sub] at hh ⊢
  dsimp only [out] at hsMean
  linarith

/-- Integrating the actual objective needs only final-value admissibility
and an integrable upper bound for the nonfan remainder minus the pair
scalar. The latter is deliberately a separate input, not a proved pair
estimate or a fan inequality. All fan errors and score envelopes are the
clock statistics constructed above. -/
theorem objective_prior_integral_bound (sampling : TransferInternalPoolSampling) (control : TransferStepControl)
    {m N q r g K : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hm : 2*N < m) (hq : 1 ≤ q) (hK : 0 < K)
    {Ω : Type} [MeasurableSpace Ω] (law : Measure Ω) [IsProbabilityMeasure law]
    (policy : TimedPolicy Ω g) (cap : ℕ) (hadm : TimedAdmissible law policy cap)
    (pairError : Ω × (Fin g → ℝ) → ℝ) (hiPair : Integrable pairError (law.prod (uniformClocks g)))
    (hpair : ∀ᵐ z ∂law.prod (uniformClocks g),
      uniformAverage (fun τ => uniformAverage (fun π =>
        let out := timedOutput policy cap (D.objective τ π) z.1 z.2
        D.remainder τ π out-D.pairScalar out)) ≤ pairError z) :
    uniformAverage (fun τ => uniformAverage (fun π => timedValue law policy cap (D.objective τ π))) ≤
      (∫ times, D.scoreEnvelope K times ∂uniformClocks g)+
      (∫ times, D.fanErrorMean times ∂uniformClocks g)+(∫ z, pairError z ∂law.prod (uniformClocks g))+N := by
  let μ := law.prod (uniformClocks g)
  let F := fun z : Ω × (Fin g → ℝ) => uniformAverage (fun τ => uniformAverage (fun π =>
    D.objective τ π (timedOutput policy cap (D.objective τ π) z.1 z.2)))
  have hiF : Integrable F μ := integrable_uniformAverage _ _
    (fun τ => integrable_uniformAverage _ _ (fun π => hadm (D.objective τ π)))
  have hp := measurePreserving_snd (μ := law) (ν := uniformClocks g)
  have hiS : Integrable (fun z : Ω × (Fin g → ℝ) => D.scoreEnvelope K z.2) μ :=
    hp.integrable_comp_of_integrable (D.score_envelope_integrable K)
  have hiE : Integrable (fun z : Ω × (Fin g → ℝ) => D.fanErrorMean z.2) μ :=
    hp.integrable_comp_of_integrable (D.fan_error_mean_integrable hm hq)
  have hiR : Integrable (fun z : Ω × (Fin g → ℝ) =>
      D.scoreEnvelope K z.2+D.fanErrorMean z.2+pairError z+N) μ :=
    ((hiS.add hiE).add hiPair).add (integrable_const _)
  have hdom : ∀ᵐ z ∂μ, F z ≤ D.scoreEnvelope K z.2+D.fanErrorMean z.2+pairError z+N := by
    filter_upwards [hpair,hp.quasiMeasurePreserving.ae (uniform_timestamps_distinct g),
      hp.quasiMeasurePreserving.ae (uniformClocks_mem_Icc g),
      hp.quasiMeasurePreserving.ae (uniformClocks_lt_one g)] with z hz ht hcc hlt
    have hh := D.objective_prior_clock_bound sampling control hN hm (by omega) hK policy cap z.1 z.2 ht hcc hlt
    dsimp only at hh
    dsimp only [F]
    linarith
  have hh := integral_mono_ae hiF hiR hdom
  have hiSE : Integrable (fun z : Ω × (Fin g → ℝ) => D.scoreEnvelope K z.2+D.fanErrorMean z.2) μ := hiS.add hiE
  have hiSEP : Integrable (fun z : Ω × (Fin g → ℝ) => D.scoreEnvelope K z.2+D.fanErrorMean z.2+pairError z) μ := hiSE.add hiPair
  rw [integral_add hiSEP (integrable_const _),integral_add hiSE hiPair,integral_add hiS hiE] at hh
  dsimp only [μ] at hh
  rw [preserving_integral hp (D.scoreEnvelope K) (D.score_envelope_integrable K).aestronglyMeasurable,
    preserving_integral hp D.fanErrorMean (D.fan_error_mean_integrable hm hq).aestronglyMeasurable] at hh
  simp only [integral_const,probReal_univ,one_smul] at hh
  dsimp only [F] at hh
  rw [integral_uniformAverage _ _ (fun τ => integrable_uniformAverage _ _ (fun π => hadm (D.objective τ π)))] at hh
  simp_rw [integral_uniformAverage _ _ (fun π => hadm (D.objective _ π))] at hh
  exact hh

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedPairScore -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma complementary_step_mass {n : ℕ} (hn : 1 ≤ n) (Z : Finset (Fin n)) :
    (∑ i, rejectionStepWeights Zᶜ i)+(∑ i, rejectionStepWeights Z i)=1 := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← sum_add_distrib]
  have he i : rejectionStepWeights Zᶜ i+rejectionStepWeights Z i=1/(n : ℝ) := by
    by_cases hi : i ∈ Z <;> simp [rejectionStepWeights,hi]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma complementary_terminal_mean {m : ℕ} (hm : 0 < m) (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (Z : ∀ j, Finset (Fin (L j))) :
    arrivalTerminalMean L (fun j => rejectionStepWeights (Z j)ᶜ)=
      1-arrivalTerminalMean L (fun j => rejectionStepWeights (Z j)) := by
  have hh := congrArg (fun f : Fin m → ℝ => ∑ j, f j)
    (funext (fun j => complementary_step_mass (hL j) (Z j)))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold arrivalTerminalMean
  apply (eq_sub_iff_add_eq).mpr
  rw [← add_div,hh,div_self hmR]

/-- Half-weighted cyclic pair score for the accepted owners. This is an
analytic expression, not an estimate for any actual pair component. -/
noncomputable def groupedPairScore {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) : ℝ :=
  (∑ j, ∑ i, rejectionStepWeights (Z j)ᶜ i*
    (1-levelKernel N (fun j => arrivalStepPath (rejectionStepWeights (Z j)ᶜ)
      (fun a => (t j a : ℝ))) j (t j i)))/2

/-- The generic step control bounds the accepted pair score by the pair
scalar in the fan reduction, plus an explicit harmonic/clock envelope.
No measurability is required of the rejected-set argument. -/
theorem grouped_pair_score_grid (control : TransferStepControl)
    (m N K : ℕ) (hN : 1 ≤ N) (hm : 2*N < m) (hK : 0 < K)
    (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j)))
    (ht : ∀ j i, (t j i : ℝ) < 1) :
    groupedPairScore N L t Z ≤
      (m : ℝ)*(1-(arrivalTerminalMean L (fun j => rejectionStepWeights (Z j)))^2)/4+
      9*m/(16*harmonicMass N)+(m : ℝ)*∑ j, ownerGridError K (t j) := by
  let E := ∑ j, ownerGridError K (t j)
  have hE j : empiricalError (t j) ≤ E :=
    (empiricalError_le_ownerGridError hK (t j)).trans
      (single_le_sum (fun i _ => (ownerGridError_bounds (hL i) K (t i)).1) (mem_univ j))
  have hc := control m N hN hm L (fun j => rejectionStepWeights (Z j)ᶜ)
    (fun j i => (t j i : ℝ))
    (fun j i => (rejectionStepWeights_bounds (Z j)ᶜ i).1)
    (fun j i => ⟨(t j i).property.1,ht j i⟩)
    (fun j => rejectionStepWeights_sum_le (hL j) (Z j)ᶜ) (2*E)
    (fun j u hu s hs => (weighted_arrival_increment (hL j) (rejectionStepWeights (Z j)ᶜ) (t j)
      (rejectionStepWeights_bounds (Z j)ᶜ) hu hs).trans (by linarith [hE j]))
  rw [complementary_terminal_mean (by omega) L hL Z] at hc
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs := (div_le_iff₀ hmR).mp hc
  have hH := harmonicMass_pos hN
  have hid : (m : ℝ)*(9/(8*harmonicMass N))=2*(9*m/(16*harmonicMass N)) := by ring
  dsimp only [groupedPairScore,E] at *
  nlinarith

namespace GroupedLevelFamily

noncomputable def pairEnvelope {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g)
    (K : ℕ) (times : Fin g → ℝ) : ℝ :=
  9*m/(16*harmonicMass N)+(m : ℝ)*∑ j, ownerGridError K (D.ownerTimes times j)

lemma pair_envelope_integrable {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (K : ℕ) :
    Integrable (D.pairEnvelope K) (uniformClocks g) :=
  (integrable_const _).add ((integrable_finsetSum univ (fun j _ =>
    global_owner_grid_integrable (D.size_pos j) K (D.owner j) (D.owner_injective j))).const_mul _)

/-- Consequence of an explicit raw pair-score estimate on the nonfan
remainder. This lemma supplies only the analytic step; the raw pair-score
estimate must come from the actual pair model and is not established here. -/
theorem remainder_pair_scalar_bound (control : TransferStepControl)
    {m N q r g K : ℕ} (D : GroupedLevelFamily m N q r g)
    (hN : 1 ≤ N) (hm : 2*N < m) (hK : 0 < K)
    (times : Fin g → ℝ) (hcc : ∀ i, times i ∈ Set.Icc (0 : ℝ) 1) (hlt : ∀ i, times i < 1)
    (out : D.TokenPrior → D.RolePrior → Finset (Fin g)) (error : ℝ)
    (hpair : uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => groupedPairScore N D.size
        (D.ownerTimes times) (D.rejected (out τ π))))+error) :
    uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π)-D.pairScalar (out τ π))) ≤
      D.pairEnvelope K times+error := by
  have hs τ π := grouped_pair_score_grid control m N K hN hm hK D.size D.size_pos
    (D.ownerTimes times) (D.rejected (out τ π)) (fun j i => by
      change (fanClock (times (D.owner j i)) : ℝ) < 1
      rw [fanClock_coe_of_mem _ (hcc _)]
      exact hlt _)
  have hh := uniformAverage_mono (fun τ => uniformAverage_mono (fun π => hs τ π))
  simp only [uniformAverage_add,uniformAverage_const] at hh
  simp only [uniformAverage_sub]
  dsimp only [pairScalar,pairEnvelope]
  linarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedClockParameters -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma harmonicMass_eq_harmonic (N : ℕ) : harmonicMass N=(harmonic N : ℝ) := by
  simpa [harmonicMass,harmonic,one_div] using
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ)+1)⁻¹) N

/-- Elementary parameter lemma adapted from W2 Transfer/ParameterChoice.lean. -/
lemma exists_large_harmonicMass (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < harmonicMass N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1 : ℝ) (Real.exp B))
  have h1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hpos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hexp : Real.exp B < (N+1 : ℕ) := by
    have h := (le_max_right _ _).trans_lt hN
    exact h.trans (by exact_mod_cast Nat.lt_succ_self N)
  have hl := Real.log_lt_log (Real.exp_pos B) hexp
  rw [Real.log_exp] at hl
  refine ⟨N,hpos,?_⟩
  rw [harmonicMass_eq_harmonic]
  exact hl.trans_le (log_add_one_le_harmonic N)

/-- Choose the harmonic window, then the number of levels, then a common
owner grid and owner-size threshold. The analytic score's normalized
harmonic, boundary and empirical-clock errors are all at most ε in total.
This is parameter selection, not an objective-to-score assumption. -/
theorem grouped_level_clock_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ N m K n0 : ℕ, 1 ≤ N ∧ 2*N < m ∧ 0 < K ∧ 1 ≤ n0 ∧
    ∃ η : ℝ, 0 < η ∧
      (11/96 : ℝ)*(9/(8*harmonicMass N)+(N : ℝ)/m+4*m*η) ≤ ε ∧
      ∀ n : ℕ, n0 ≤ n → (∫ t, ownerGridError K t ∂fanOwnerClockLaw n) ≤ η := by
  obtain ⟨N,hN,hlarge⟩ := exists_large_harmonicMass (9/(8*ε))
  have hH := harmonicMass_pos hN
  have hsmallH : 9/(8*harmonicMass N) < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < 8*harmonicMass N)).mpr
    have hh := (div_lt_iff₀ (by positivity : 0 < 8*ε)).mp hlarge
    nlinarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max ((2*N : ℕ) : ℝ) ((N : ℝ)/ε))
  have hmn : 2*N < m := by exact_mod_cast (le_max_left _ _).trans_lt hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsmallm : (N : ℝ)/m < ε := by
    apply (div_lt_iff₀ hmR).mpr
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hm)
    nlinarith
  let η := ε/(4*m)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K,n0,hK,hn0,hgrid⟩ := owner_grid_error_small η hη
  refine ⟨N,m,K,n0,hN,hmn,hK,hn0,η,hη,?_,hgrid⟩
  have he : 4*(m : ℝ)*η=ε := by dsimp [η]; field_simp
  rw [he]
  linarith

/-- The clock-only analytic envelope is within ε per level of C_blk for
all sufficiently large level sizes. Shared owner coordinates across levels
are allowed; injectivity is needed only within each level. -/
theorem grouped_level_grid_envelope_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N m K n0 : ℕ, 1 ≤ N ∧ 2*N < m ∧ 0 < K ∧ 1 ≤ n0 ∧
    ∀ (g : ℕ) (L : Fin m → ℕ), (∀ j, n0 ≤ L j) →
    ∀ owner : (j : Fin m) → Fin (L j) → Fin g,
    (∀ j, Function.Injective (owner j)) →
    (∫ times : Fin g → ℝ, (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+
      4*m*∑ j, ownerGridError K (fun a => fanClock (times (owner j a)))) ∂uniformClocks g) ≤
      (m : ℝ)*(Cblk+ε) := by
  obtain ⟨N,m,K,n0,hN,hm,hK,hn0,η,hη,herr,hgrid⟩ := grouped_level_clock_parameters ε hε
  refine ⟨N,m,K,n0,hN,hm,hK,hn0,?_⟩
  intro g L hL owner ho
  have hLp j : 0 < L j := by have := hL j; omega
  have hiSum := integrable_finsetSum univ
    (fun j _ => global_owner_grid_integrable (hLp j) K (owner j) (ho j))
  have hsum : (∫ times, ∑ j, ownerGridError K (fun a => fanClock (times (owner j a)))
      ∂uniformClocks g) ≤ (m : ℝ)*η := by
    rw [integral_finsetSum _ (fun j _ => global_owner_grid_integrable (hLp j) K (owner j) (ho j))]
    calc
      _ ≤ ∑ _j : Fin m, η := by
        apply sum_le_sum
        intro j _
        rw [preserving_integral (fan_owner_selection_law (owner j) (ho j)) _
          (ownerGridError_measurable (L j) K).aestronglyMeasurable]
        exact hgrid (L j) (hL j)
      _ = _ := by simp
  have hi : Integrable (fun times : Fin g → ℝ => 9*(m : ℝ)/(8*harmonicMass N)+N+
      4*m*∑ j, ownerGridError K (fun a => fanClock (times (owner j a)))) (uniformClocks g) :=
    (integrable_const _).add (hiSum.const_mul (4*m))
  rw [integral_add (integrable_const ((m : ℝ)*Cblk)) (hi.const_mul (11/96 : ℝ))]
  simp only [integral_const,probReal_univ,one_smul]
  rw [integral_const_mul,integral_add (integrable_const (9*(m : ℝ)/(8*harmonicMass N)+N))
    (hiSum.const_mul (4*m)),integral_const_mul]
  simp only [integral_const,probReal_univ,one_smul]
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscaled := mul_le_mul_of_nonneg_left herr hmR.le
  have he : (m : ℝ)*((11/96 : ℝ)*(9/(8*harmonicMass N)+(N : ℝ)/m+4*m*η)) =
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*((m : ℝ)*η)) := by
    field_simp
    <;> ring
  rw [he] at hscaled
  have hsum' := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 4*m by positivity)
  nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedCombinedEnvelope -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

/-- Choose one harmonic window, level count and empirical grid for both
fan and pair analytic envelopes, including two early-level costs N. No
construction or pair-model assertion is made by this parameter theorem. -/
theorem combined_envelope_small (ε : ℝ) (hε : 0 < ε) :
    ∃ N m K n0 : ℕ, 1 ≤ N ∧ 2*N < m ∧ 0 < K ∧ 1 ≤ n0 ∧
    ∀ q r g : ℕ, ∀ D : GroupedLevelFamily m N q r g, (∀ j, n0 ≤ D.size j) →
    (∫ times, D.scoreEnvelope K times ∂uniformClocks g)+
      (∫ times, D.pairEnvelope K times ∂uniformClocks g)+2*N ≤ (m : ℝ)*(Cblk+ε) := by
  obtain ⟨N,m,K,n0,hN,hm,hK,hn0,η,hη,herr,hgrid⟩ :=
    grouped_level_clock_parameters (ε/20) (by positivity)
  refine ⟨N,m,K,n0,hN,hm,hK,hn0,?_⟩
  intro q r g D hsize
  let S := fun times : Fin g → ℝ => ∑ j, ownerGridError K (D.ownerTimes times j)
  have hiS : Integrable S (uniformClocks g) := integrable_finsetSum univ (fun j _ =>
    global_owner_grid_integrable (D.size_pos j) K (D.owner j) (D.owner_injective j))
  have hS : (∫ times, S times ∂uniformClocks g) ≤ (m : ℝ)*η := by
    unfold S ownerTimes
    rw [integral_finsetSum _ (fun j _ =>
      global_owner_grid_integrable (D.size_pos j) K (D.owner j) (D.owner_injective j))]
    calc
      _ ≤ ∑ _j : Fin m, η := by
        apply sum_le_sum
        intro j _
        rw [preserving_integral (fan_owner_selection_law (D.owner j) (D.owner_injective j)) _
          (ownerGridError_measurable (D.size j) K).aestronglyMeasurable]
        exact hgrid (D.size j) (hsize j)
      _ = _ := by simp
  have hiA : Integrable (fun times : Fin g → ℝ =>
      9*(m : ℝ)/(8*harmonicMass N)+N+4*m*S times) (uniformClocks g) :=
    (integrable_const _).add (hiS.const_mul _)
  have hscore : (∫ times, D.scoreEnvelope K times ∂uniformClocks g)=
      (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*(∫ times, S times ∂uniformClocks g)) := by
    unfold scoreEnvelope
    change (∫ times, (m : ℝ)*Cblk+(11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*S times) ∂uniformClocks g)=_
    rw [integral_add (integrable_const _) (hiA.const_mul _)]
    simp only [integral_const,probReal_univ,one_smul]
    rw [integral_const_mul,integral_add (integrable_const _) (hiS.const_mul _),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
  have hpair : (∫ times, D.pairEnvelope K times ∂uniformClocks g)=
      9*(m : ℝ)/(16*harmonicMass N)+m*(∫ times, S times ∂uniformClocks g) := by
    unfold pairEnvelope
    change (∫ times, 9*(m : ℝ)/(16*harmonicMass N)+m*S times ∂uniformClocks g)=_
    rw [integral_add (integrable_const _) (hiS.const_mul _)]
    simp only [integral_const,probReal_univ,one_smul]
    rw [integral_const_mul]
  rw [hscore,hpair]
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hscaled := mul_le_mul_of_nonneg_left herr hmR.le
  have he : (m : ℝ)*((11/96 : ℝ)*(9/(8*harmonicMass N)+N/m+4*m*η))=
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*((m : ℝ)*η)) := by
    field_simp
    <;> ring
  rw [he] at hscaled
  have hscaledS := mul_le_mul_of_nonneg_left hS hmR.le
  have hH := harmonicMass_pos hN
  have hharm : 0 ≤ 9*(m : ℝ)/(8*harmonicMass N) := by positivity
  have hgeom : 0 ≤ (m : ℝ)*((m : ℝ)*η) := by positivity
  have heharm : 9*(m : ℝ)/(16*harmonicMass N)=(9*(m : ℝ)/(8*harmonicMass N))/2 := by ring
  rw [heharm]
  nlinarith [Nat.cast_nonneg N (α := ℝ)]

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyExpectedBound -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

/-- Precise remaining pair-model interface: the exact nonfan remainder is
bounded by the half-weighted accepted-pair score plus a finite error. This
is a definition of a requested input, not a proved theorem. It contains no
active fan value, inventory, credit, hazard or C_blk estimate. In a concrete
construction the remainder's inactive/boundary terms must also be charged
to error. Identifying this interface with W2's pair model remains separate. -/
def RawPairBound {m N q r g : ℕ} (D : GroupedLevelFamily m N q r g) (error : ℝ) : Prop :=
  ∀ (Ω : Type) (policy : TimedPolicy Ω g) (cap : ℕ) (seed : Ω) (times : Fin g → ℝ),
    Function.Injective times → (∀ i, times i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, times i < 1) →
    let out := fun τ π => timedOutput policy cap (D.objective τ π) seed times
    uniformAverage (fun τ => uniformAverage (fun π => D.remainder τ π (out τ π))) ≤
      uniformAverage (fun τ => uniformAverage (fun π => groupedPairScore N D.size
        (D.ownerTimes times) (D.rejected (out τ π))))+error

/-- Complete expected-value estimate for the actual common grouped family,
conditional on the exact raw pair-model input. All fan-specific estimates,
clock errors and analytic parameter choices are proved here. The theorem
does not assert construction existence, objective validity, or hardness. -/
theorem expected_bound (sampling : TransferInternalPoolSampling) (control : TransferStepControl)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N m n0 Q : ℕ, ∃ δ : ℝ,
      1 ≤ N ∧ 2*N < m ∧ 1 ≤ n0 ∧ 1 ≤ Q ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ q r g : ℕ, Q ≤ q → ∀ D : GroupedLevelFamily m N q r g,
      (∀ j, n0 ≤ D.size j) → D.HasLoads δ δ →
    ∀ error : ℝ, D.RawPairBound error →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ (policy : TimedPolicy Ω g) (cap : ℕ), TimedAdmissible law policy cap →
    uniformAverage (fun τ => uniformAverage (fun π => timedValue law policy cap (D.objective τ π))) ≤
      (m : ℝ)*(Cblk+ε)+error := by
  obtain ⟨N,m,K,ns,hN,hm,hK,hns,hs⟩ := combined_envelope_small (ε/2) (by positivity)
  obtain ⟨nf,Q,δ,hnf,hQ,hδ,hδhalf,hf⟩ := fan_error_small N hN (ε/2) (by positivity)
  refine ⟨N,m,max ns nf,Q,δ,hN,hm,hns.trans (le_max_left _ _),hQ,hδ,hδhalf,?_⟩
  intro q r g hq D hsize hload error hpair Ω inst law hlaw policy cap hadm
  letI := hlaw
  let pairError := fun z : Ω × (Fin g → ℝ) => D.pairEnvelope K z.2+error
  have hp := measurePreserving_snd (μ := law) (ν := uniformClocks g)
  have hiPE : Integrable (fun z : Ω × (Fin g → ℝ) => D.pairEnvelope K z.2)
      (law.prod (uniformClocks g)) := hp.integrable_comp_of_integrable (D.pair_envelope_integrable K)
  have hiPair : Integrable pairError (law.prod (uniformClocks g)) := hiPE.add (integrable_const _)
  have hpairAE : ∀ᵐ z ∂law.prod (uniformClocks g),
      uniformAverage (fun τ => uniformAverage (fun π =>
        let out := timedOutput policy cap (D.objective τ π) z.1 z.2
        D.remainder τ π out-D.pairScalar out)) ≤ pairError z := by
    filter_upwards [hp.quasiMeasurePreserving.ae (uniform_timestamps_distinct g),
      hp.quasiMeasurePreserving.ae (uniformClocks_mem_Icc g),
      hp.quasiMeasurePreserving.ae (uniformClocks_lt_one g)] with z ht hcc hlt
    exact D.remainder_pair_scalar_bound control hN hm hK z.2 hcc hlt
      (fun τ π => timedOutput policy cap (D.objective τ π) z.1 z.2) error
      (hpair Ω policy cap z.1 z.2 ht hcc hlt)
  have hv := D.objective_prior_integral_bound sampling control hN hm (hQ.trans hq) hK
    law policy cap hadm pairError hiPair hpairAE
  have hs' := hs q r g D (fun j => (le_max_left _ _).trans (hsize j))
  have hf' := hf m q r g hq hm D (fun j _ => (le_max_right _ _).trans (hsize j)) hload
  have hePair : (∫ z, pairError z ∂law.prod (uniformClocks g))=
      (∫ times, D.pairEnvelope K times ∂uniformClocks g)+error := by
    dsimp only [pairError]
    rw [integral_add hiPE (integrable_const _),
      preserving_integral hp (D.pairEnvelope K) (D.pair_envelope_integrable K).aestronglyMeasurable]
    simp only [integral_const,probReal_univ,one_smul]
  rw [hePair] at hv
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  linarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedTransferStatements -/
section
namespace SubmodularSecretary.FanBound

/-- Exact construction/validity/pair-model input requested from W2 for
`bu3:thm`. The family is chosen before any policy. Its data are the explicit
common-prior component model; its loads are static cardinality ratios.
The only online inequality in this input is `RawPairBound`, which concerns
the nonfan remainder and accepted-pair score, with the early-level charge
N and the finite pair error displayed. No active fan, grouped credit,
hazard, full-objective, C_blk, or hardness inequality is assumed.

W2 must identify its concrete layout and pair theorem with this interface;
this workstream does not claim that construction theorem. Y is a requested
minimum precision, so the underlying construction may use a larger size.
This supplements the target definitions in Statements.lean; it is separate
because it refers to the subsequently defined explicit grouped family. -/
def TransferGroupedConstruction : Prop :=
  ∀ m N n0 Q : ℕ, 1 ≤ N → 2*N < m → 1 ≤ n0 → 1 ≤ Q →
  ∀ δ : ℝ, 0 < δ → ∀ Y : ℕ, 1 ≤ Y →
  ∃ q r g : ℕ, ∃ D : GroupedLevelFamily m N q r g,
    Q ≤ q ∧ 1 ≤ g ∧ (∀ j, n0 ≤ D.size j) ∧ D.HasLoads δ δ ∧
    D.RawPairBound ((N : ℝ)+(m : ℝ)*(1/(4*(Y : ℝ)^2)+1/(Y : ℝ))) ∧
    ∀ τ π, Normalized (D.objective τ π) ∧ Nonnegative (D.objective τ π) ∧
      Submodular (D.objective τ π) ∧ (∀ a, D.objective τ π {a} ≤ 1/(Y : ℝ)) ∧
      (m : ℝ)*(1-1/(4*(Y : ℝ)^2)) ≤ optimum g (D.objective τ π) ∧
      optimum g (D.objective τ π) ≤ m

end SubmodularSecretary.FanBound
end

/-! ## FanBound.TransferModelStatements -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

/-- Restrict a padded selection to the original items. Added items have
zero effect on the objective. -/
noncomputable def paddingPullback {n k : ℕ} (hnk : n ≤ k) (S : Finset (Fin k)) : Finset (Fin n) :=
  univ.filter (fun i => Fin.castLE hnk i ∈ S)
noncomputable def paddedObjective {n k : ℕ} (hnk : n ≤ k) (f : Objective n) : Objective k :=
  fun S => f (paddingPullback hnk S)

/-- Exact generic dummy-item simulation requested from the transfer model.
The additional private seed contains independent uniform dummy clocks.
The simulating policy is fixed before the objective and uses the actual
revealed-item timestamp runner. This assumption contains no bound on any
algorithm or objective. Deterministic padding properties are proved in W6. -/
def TransferPaddingSimulation : Prop :=
  ∀ n k : ℕ, ∀ hnk : n ≤ k, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
    IsProbabilityMeasure law → ∀ P : TimedPolicy Ω k, TimedAdmissible law P k →
    ∃ Q : TimedPolicy (Ω × (Fin k → ℝ)) n,
      TimedAdmissible (law.prod (uniformClocks k)) Q k ∧
      ∀ f : Objective n, timedValue law P k (paddedObjective hnk f)=
        timedValue (law.prod (uniformClocks k)) Q k f

/-- Exact generic embedding of permutation-observing policies into the
more informative timestamp model, including the final-value integrability
bridge. It is uniform over objectives and contains no hardness bound. -/
def TransferPermutationSimulation : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
  ∀ n k : ℕ, ∀ P : Policy Ω n, Admissible law P k →
    ∃ Q : TimedPolicy Ω n, TimedAdmissible law Q k ∧
      ∀ f : Objective n, timedValue law Q k f=expectedValue law P k f

end SubmodularSecretary.FanBound
end

/-! ## FanGlue.Statements -/
section
namespace SubmodularSecretary.FanGlue

/-- `bu3:sec`, “The construction. It is that of bh:thm, with the following
changes.” Exact W6 grouped-family construction obligation, without weakening. -/
def GroupedConstruction : Prop := FanBound.TransferGroupedConstruction
/-- `bu3:joint`: the internal permutation sampling input, exactly as in W6. -/
def InternalPoolSampling : Prop := FanBound.TransferInternalPoolSampling
/-- `bu3:harm`, `lem:control`: the exact finite-step W6 control input. -/
def StepControl : Prop := FanBound.TransferStepControl
/-- `thm:half-intro`(b): exact independent-dummy-clock simulation required by W6. -/
def PaddingSimulation : Prop := FanBound.TransferPaddingSimulation
/-- Upper `cor:general-between`: exact original-policy timestamp embedding. -/
def PermutationSimulation : Prop := FanBound.TransferPermutationSimulation
/-- `bh:thm`: “limsup ρ_k ≤ C_fan”, in W6's finite-family formulation. -/
def FanHardness : Prop := FanBound.FanHardness
/-- `bu3:thm`: “bh:thm holds with C_fan replaced by C_blk”. -/
def BlockHardness : Prop := FanBound.BlockHardness
/-- `thm:half-intro`(b): the exact W6 large-budget hardness statement. -/
def HalfIntroB : Prop := FanBound.HalfIntroB
/-- Upper `cor:general-between`: the exact W6 upper ratio statement. -/
def GeneralRatioUpper : Prop := FanBound.GeneralRatioUpper
/-- `bh:thm`: “limsup ρ_k ≤ C_fan”, literal exact-constant limsup. -/
def FanRatioUpper : Prop := FanBound.FanRatioUpper
/-- `bu3:thm`: “limsup ρ_k ≤ C_blk”, literal exact-constant limsup. -/
def BlockRatioUpper : Prop := FanBound.BlockRatioUpper

end SubmodularSecretary.FanGlue
end

/-! ## FanBound.PaddingProperties -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma paddingPullback_empty {n k : ℕ} (hnk : n ≤ k) : paddingPullback hnk ∅=∅ := by
  simp [paddingPullback]

lemma paddingPullback_union {n k : ℕ} (hnk : n ≤ k) (S T : Finset (Fin k)) :
    paddingPullback hnk (S ∪ T)=paddingPullback hnk S ∪ paddingPullback hnk T := by
  ext i
  simp [paddingPullback]

lemma paddingPullback_inter {n k : ℕ} (hnk : n ≤ k) (S T : Finset (Fin k)) :
    paddingPullback hnk (S ∩ T)=paddingPullback hnk S ∩ paddingPullback hnk T := by
  ext i
  simp [paddingPullback]

lemma paddingPullback_image {n k : ℕ} (hnk : n ≤ k) (S : Finset (Fin n)) :
    paddingPullback hnk (S.image (Fin.castLE hnk))=S := by
  have hi : Function.Injective (Fin.castLE hnk) := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
  ext i
  simp [paddingPullback,mem_image,hi.eq_iff]

/-- Dummy padding preserves normalization, nonnegativity and submodularity. -/
theorem padded_objective_properties {n k : ℕ} (hnk : n ≤ k) (f : Objective n)
    (hf0 : Normalized f) (hfN : Nonnegative f) (hfS : Submodular f) :
    Normalized (paddedObjective hnk f) ∧ Nonnegative (paddedObjective hnk f) ∧
      Submodular (paddedObjective hnk f) := by
  refine ⟨?_,fun S => hfN _,?_⟩
  · simpa only [Normalized,paddedObjective,paddingPullback_empty] using hf0
  · intro S T
    simpa only [paddedObjective,paddingPullback_union,paddingPullback_inter] using
      hfS (paddingPullback hnk S) (paddingPullback hnk T)

/-- With cap at least the original ground size, dummy padding preserves
its unconstrained optimum exactly. -/
theorem padded_optimum {n k : ℕ} (hnk : n ≤ k) (f : Objective n) :
    optimum k (paddedObjective hnk f)=optimum n f := by
  classical
  apply le_antisymm
  · unfold optimum
    apply sup'_le
    intro S hS
    exact le_optimum n f (paddingPullback hnk S) (by simpa using card_le_univ (paddingPullback hnk S))
  · unfold optimum
    apply sup'_le
    intro S hS
    have hc : (S.image (Fin.castLE hnk)).card ≤ k :=
      (card_image_le).trans ((by simpa using card_le_univ S : S.card ≤ n).trans hnk)
    have hh := le_optimum k (paddedObjective hnk f) (S.image (Fin.castLE hnk)) hc
    change f (paddingPullback hnk (S.image (Fin.castLE hnk))) ≤ optimum k (paddedObjective hnk f) at hh
    rw [paddingPullback_image] at hh
    exact hh

/-- Original singleton values are preserved and dummy singleton values
are zero, so every nonnegative uniform singleton bound is preserved. -/
theorem padded_singleton_bound {n k : ℕ} (hnk : n ≤ k) (f : Objective n)
    (hf0 : Normalized f) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ i, f {i} ≤ C) :
    ∀ a, paddedObjective hnk f {a} ≤ C := by
  classical
  intro a
  by_cases ha : a.val < n
  · let i : Fin n := ⟨a.val,ha⟩
    have he : Fin.castLE hnk i=a := Fin.ext rfl
    have hS : ({i} : Finset (Fin n)).image (Fin.castLE hnk)={a} := by simp [he]
    rw [paddedObjective,←hS,paddingPullback_image]
    exact hf i
  · have he : paddingPullback hnk {a}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hei : Fin.castLE hnk i=a := by simpa only [paddingPullback,mem_filter,mem_univ,true_and,mem_singleton] using hi
      have hv := congrArg Fin.val hei
      exact ha (hv ▸ i.isLt)
    rw [paddedObjective,he,hf0]
    exact hC

end SubmodularSecretary.FanBound
end

/-! ## Transfer.TimedModel -/
section
/-! Expected values for arbitrary timestamp-aware policies. The existing
`TimedPolicy` interface exposes only the current timestamp and arrived-set
oracle. Its private seed is independent of the vector of arrival times. -/
namespace SubmodularSecretary.Transfer
open MeasureTheory

noncomputable def timedExpectedValue {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : TimedPolicy Ω n) (k : ℕ) (f : Objective n) : ℝ :=
  ∫ z, f (timedOutput P k f z.1 z.2) ∂law.prod (uniformClocks n)

/-- Integrability is required explicitly, as in the existing `Admissible`.
No access to future times or unseen oracle queries is added. -/
def TimedAdmissible {Ω : Type} [MeasurableSpace Ω] {n : ℕ}
    (law : Measure Ω) (P : TimedPolicy Ω n) (k : ℕ) : Prop :=
  ∀ f : Objective n,
    Integrable (fun z : Ω × (Fin n → ℝ) => f (timedOutput P k f z.1 z.2))
      (law.prod (uniformClocks n))

/-- A finite family is fixed before the budget, algorithm, and private law.
Positive optimum excludes the vacuous zero-objective witness. Small singleton
values are required of every member. All budgets k ≥ n are covered. -/
def FiniteFamilyBound (c ε : ℝ) : Prop :=
  ∃ n : ℕ, ∃ F : Finset (Objective n), F.Nonempty ∧
    (∀ f ∈ F, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
      0 < optimum n f ∧ ∀ e, f {e} ≤ ε * optimum n f) ∧
    ∀ k, n ≤ k → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω),
      IsProbabilityMeasure law → ∀ P : TimedPolicy Ω n, TimedAdmissible law P k →
        ∃ f ∈ F, timedExpectedValue law P k f ≤ c * optimum k f

/-- Operational uniform eventual hardness, with the family known to the policy. -/
def AsymptoticFamilyBound (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → FiniteFamilyBound (c + ε) ε

/-- A ratio is achievable if there is an admissible randomized policy at every
input size. Budgets may exceed the ground-set size, exactly as in thm:transfer. -/
def AchievableRatio (k : ℕ) (c : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (Ω : Type) (ms : MeasurableSpace Ω) (law : Measure Ω),
    @IsProbabilityMeasure Ω ms law ∧ ∃ P : TimedPolicy Ω n,
      @TimedAdmissible Ω ms n law P k ∧
      ∀ f : Objective n, Nonnegative f → Submodular f →
        0 < optimum k f → c * optimum k f ≤ @timedExpectedValue Ω ms n law P k f

noncomputable def rho (k : ℕ) : ℝ := sSup {c | AchievableRatio k c}

end SubmodularSecretary.Transfer
end

/-! ## Transfer.RankModel -/
section
/-! Finite matroid rank axioms and the two disjoint bases of `thm:transfer`.
No probabilistic or hardness conclusion is included in these data. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- The usual integer rank axioms on the entire finite ground set. -/
structure RankMatroid (n : ℕ) where
  rank : Finset (Fin n) → ℕ
  rank_le_card : ∀ S, rank S ≤ S.card
  rank_mono : ∀ S T, S ⊆ T → rank S ≤ rank T
  rank_submodular : ∀ S T, rank (S ∪ T) + rank (S ∩ T) ≤ rank S + rank T

/-- The ground set is the disjoint union of bases G and B, of positive rank.
A basis is specified by cardinality = rank = rank of the whole ground set. -/
structure TwoBases (n : ℕ) extends RankMatroid n where
  good : Finset (Fin n)
  bad : Finset (Fin n)
  disjoint : Disjoint good bad
  cover : good ∪ bad = univ
  good_card : good.card = rank univ
  bad_card : bad.card = rank univ
  good_rank : rank good = rank univ
  bad_rank : rank bad = rank univ
  rank_pos : 0 < rank univ

/-- Rank minus the number of bad elements, as in `sec:below-half`. -/
noncomputable def matroidObjective {n : ℕ} (M : TwoBases n) : Objective n :=
  fun S => (M.rank S : ℝ) - (S ∩ M.bad).card

/-- Elements preceding e in a permutation, with π interpreted as position → label. -/
def preceding {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Fin n) : Finset (Fin n) :=
  univ.filter (fun a => π.symm a < π.symm e)

/-- Greedy scans all previous elements, not only previously accepted ones. -/
def greedyBasis {n : ℕ} (M : RankMatroid n) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter (fun e => M.rank (preceding π e) < M.rank (insert e (preceding π e)))

/-- The expected fraction of good elements in the greedy basis. -/
noncomputable def retention {n : ℕ} (M : TwoBases n) : ℝ :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M.rank univ)⁻¹ *
    ∑ π : Equiv.Perm (Fin n), ((greedyBasis M.toRankMatroid π ∩ M.good).card : ℝ)

end SubmodularSecretary.Transfer
end


/-! ## Transfer.MatroidObjective -/
section
/-! Deterministic matroid facts used by `lem:transfer-valid`, the relaxation,
and the invisible-role argument. These do not assert the transfer theorem. -/
namespace SubmodularSecretary.Transfer
open Finset

@[simp] theorem rank_empty {n : ℕ} (M : RankMatroid n) : M.rank ∅ = 0 := by
  have := M.rank_le_card ∅
  simpa using this

/-- Every subset of an independent set is independent, derived from rank axioms. -/
theorem rank_eq_card_of_subset {n : ℕ} (M : RankMatroid n)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (hT : M.rank T = T.card) :
    M.rank S = S.card := by
  have h := M.rank_submodular S (T \ S)
  have hu : S ∪ (T \ S) = T := union_sdiff_of_subset hST
  have hi : S ∩ (T \ S) = ∅ := by ext e; simp
  rw [hu, hi, rank_empty, hT, add_zero] at h
  have hc := card_sdiff_add_card_eq_card hST
  have h1 := M.rank_le_card (T \ S)
  have h2 := M.rank_le_card S
  omega

theorem rank_insert_le {n : ℕ} (M : RankMatroid n) (S : Finset (Fin n)) (e : Fin n) :
    M.rank (insert e S) ≤ M.rank S + 1 := by
  have h := M.rank_submodular S {e}
  have he := M.rank_le_card {e}
  simp only [card_singleton] at he
  rw [union_comm, singleton_union] at h
  omega

/-- A rank-increasing arrival increases the rank of every subset of its past. -/
theorem rank_insert_eq_add_one_of_subset {n : ℕ} (M : RankMatroid n)
    {S T : Finset (Fin n)} {e : Fin n} (hST : S ⊆ T)
    (he : M.rank T < M.rank (insert e T)) :
    M.rank (insert e S) = M.rank S + 1 := by
  have heT : e ∉ T := by intro h; simpa [insert_eq_of_mem h] using he
  have h := M.rank_submodular (insert e S) T
  have hu : insert e S ∪ T = insert e T := by
    rw [insert_union, union_eq_right.mpr hST]
  have hi : insert e S ∩ T = S := by
    ext a
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | ha, ht⟩
      · exact False.elim (heT ht)
      · exact ha
    · intro ha; exact ⟨Or.inr ha, hST ha⟩
  rw [hu, hi] at h
  have hle := rank_insert_le M S e
  omega

theorem bad_rank_eq_card {n : ℕ} (M : TwoBases n) {S : Finset (Fin n)}
    (h : S ⊆ M.bad) : M.rank S = S.card :=
  rank_eq_card_of_subset M.toRankMatroid h (M.bad_rank.trans M.bad_card.symm)

theorem good_rank_eq_card {n : ℕ} (M : TwoBases n) {S : Finset (Fin n)}
    (h : S ⊆ M.good) : M.rank S = S.card :=
  rank_eq_card_of_subset M.toRankMatroid h (M.good_rank.trans M.good_card.symm)

theorem matroidObjective_normalized {n : ℕ} (M : TwoBases n) :
    Normalized (matroidObjective M) := by
  simp [Normalized, matroidObjective, rank_empty M.toRankMatroid]

theorem matroidObjective_nonnegative {n : ℕ} (M : TwoBases n) :
    Nonnegative (matroidObjective M) := by
  intro S
  have h := M.rank_mono (S ∩ M.bad) S inter_subset_left
  rw [bad_rank_eq_card M inter_subset_right] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

theorem matroidObjective_submodular {n : ℕ} (M : TwoBases n) :
    Submodular (matroidObjective M) := by
  intro S T
  have h : (M.rank (S ∪ T) : ℝ) + M.rank (S ∩ T) ≤ M.rank S + M.rank T := by
    exact_mod_cast M.rank_submodular S T
  have hc := card_union_add_card_inter (S ∩ M.bad) (T ∩ M.bad)
  have hu : (S ∩ M.bad) ∪ (T ∩ M.bad) = (S ∪ T) ∩ M.bad := by
    ext a; simp only [mem_union, mem_inter]; tauto
  have hi : (S ∩ M.bad) ∩ (T ∩ M.bad) = (S ∩ T) ∩ M.bad := by
    ext a; simp only [mem_inter]; tauto
  rw [hu, hi] at hc
  have hc' : (((S ∪ T) ∩ M.bad).card : ℝ) + ((S ∩ T) ∩ M.bad).card =
      (S ∩ M.bad).card + (T ∩ M.bad).card := by exact_mod_cast hc
  simp only [matroidObjective]
  linarith

theorem matroidObjective_le_rank {n : ℕ} (M : TwoBases n) (S : Finset (Fin n)) :
    matroidObjective M S ≤ M.rank univ := by
  have h : (M.rank S : ℝ) ≤ M.rank univ := by
    exact_mod_cast M.rank_mono S univ (subset_univ S)
  dsimp [matroidObjective]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans h

@[simp] theorem matroidObjective_good {n : ℕ} (M : TwoBases n) :
    matroidObjective M M.good = M.rank univ := by
  simp [matroidObjective, disjoint_iff_inter_eq_empty.mp M.disjoint, M.good_rank]

/-- The unconstrained optimum, and any cap at least the rank, is exactly r. -/
theorem matroidObjective_optimum {n k : ℕ} (M : TwoBases n) (hk : M.rank univ ≤ k) :
    optimum k (matroidObjective M) = M.rank univ := by
  apply le_antisymm
  · unfold optimum
    apply sup'_le
    intro S _
    exact matroidObjective_le_rank M S
  · rw [← matroidObjective_good M]
    exact le_optimum k _ M.good (M.good_card.trans_le hk)

/-- Deleting a bad element never decreases the objective. -/
theorem matroidObjective_erase_bad {n : ℕ} (M : TwoBases n)
    (S : Finset (Fin n)) {e : Fin n} (he : e ∈ M.bad) :
    matroidObjective M S ≤ matroidObjective M (S.erase e) := by
  by_cases hS : e ∈ S
  · have h := rank_insert_le M.toRankMatroid (S.erase e) e
    rw [insert_erase hS] at h
    have hc : (S ∩ M.bad).card = (S.erase e ∩ M.bad).card + 1 := by
      have hi : S.erase e ∩ M.bad = (S ∩ M.bad).erase e := by
        ext a; simp only [mem_inter, mem_erase]; tauto
      rw [hi]
      exact (card_erase_add_one (mem_inter.mpr ⟨hS, he⟩)).symm
    have hr : (M.rank S : ℝ) ≤ M.rank (S.erase e) + 1 := by exact_mod_cast h
    have hc' : ((S ∩ M.bad).card : ℝ) = (S.erase e ∩ M.bad).card + 1 := by
      exact_mod_cast hc
    simp only [matroidObjective]
    linarith
  · rw [erase_eq_of_notMem hS]

/-- Precise local invisibility: a bad rank-increasing arrival has zero marginal
on every subset of its past. This is an oracle identity, not an independence
assumption about adaptive decisions. -/
theorem matroidObjective_invisible {n : ℕ} (M : TwoBases n)
    {S T : Finset (Fin n)} {e : Fin n} (hST : S ⊆ T) (he : e ∈ M.bad)
    (hr : M.rank T < M.rank (insert e T)) :
    matroidObjective M (insert e S) = matroidObjective M S := by
  have heT : e ∉ T := by intro h; simpa [insert_eq_of_mem h] using hr
  have heS : e ∉ S := fun h => heT (hST h)
  have h := rank_insert_eq_add_one_of_subset M.toRankMatroid hST hr
  have hi : insert e S ∩ M.bad = insert e (S ∩ M.bad) := by
    ext a
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨ha,hb⟩
    · rintro (rfl | ⟨ha,hb⟩)
      · exact ⟨Or.inl rfl,he⟩
      · exact ⟨Or.inr ha,hb⟩
  simp only [matroidObjective, h, hi, card_insert_of_notMem (fun h => heS (mem_inter.mp h).1),
    Nat.cast_add, Nat.cast_one]
  ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ObjectiveAssembly -/
section
/-! Pulling component objectives back from atoms to their unique carriers.
This is the deterministic closure step of `lem:transfer-valid`. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Each atom has exactly one carrier. An item can carry several atoms. -/
def carriedAtoms {a n : ℕ} (carrier : Fin a → Fin n) (S : Finset (Fin n)) : Finset (Fin a) :=
  univ.filter (fun e => carrier e ∈ S)

@[simp] theorem mem_carriedAtoms {a n : ℕ} (carrier : Fin a → Fin n)
    (S : Finset (Fin n)) (e : Fin a) : e ∈ carriedAtoms carrier S ↔ carrier e ∈ S := by
  simp [carriedAtoms]

@[simp] theorem carriedAtoms_empty {a n : ℕ} (carrier : Fin a → Fin n) :
    carriedAtoms carrier ∅ = ∅ := by ext e; simp

@[simp] theorem carriedAtoms_union {a n : ℕ} (carrier : Fin a → Fin n)
    (S T : Finset (Fin n)) :
    carriedAtoms carrier (S ∪ T) = carriedAtoms carrier S ∪ carriedAtoms carrier T := by
  ext e; simp

@[simp] theorem carriedAtoms_inter {a n : ℕ} (carrier : Fin a → Fin n)
    (S T : Finset (Fin n)) :
    carriedAtoms carrier (S ∩ T) = carriedAtoms carrier S ∩ carriedAtoms carrier T := by
  ext e; simp

noncomputable def carriedObjective {a n : ℕ} (carrier : Fin a → Fin n) (f : Objective a) :
    Objective n := fun S => f (carriedAtoms carrier S)

theorem carriedObjective_normalized {a n : ℕ} (carrier : Fin a → Fin n) (f : Objective a)
    (hf : Normalized f) : Normalized (carriedObjective carrier f) := by
  simpa [Normalized, carriedObjective] using hf

theorem carriedObjective_nonnegative {a n : ℕ} (carrier : Fin a → Fin n) (f : Objective a)
    (hf : Nonnegative f) : Nonnegative (carriedObjective carrier f) := fun S => hf _

theorem carriedObjective_submodular {a n : ℕ} (carrier : Fin a → Fin n) (f : Objective a)
    (hf : Submodular f) : Submodular (carriedObjective carrier f) := by
  intro S T
  simpa [carriedObjective] using hf (carriedAtoms carrier S) (carriedAtoms carrier T)

/-- A finite nonnegative weighted sum of component objectives. -/
noncomputable def weightedObjective {n : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) : Objective n := fun S => ∑ i, w i * f i S

theorem weightedObjective_normalized {n : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) (hf : ∀ i, Normalized (f i)) :
    Normalized (weightedObjective w f) := by
  have h : ∀ i, f i ∅ = 0 := hf
  simp [Normalized, weightedObjective, h]

theorem weightedObjective_nonnegative {n : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Nonnegative (f i)) : Nonnegative (weightedObjective w f) := by
  intro S
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hf i S)

theorem weightedObjective_submodular {n : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, Submodular (f i)) : Submodular (weightedObjective w f) := by
  intro S T
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => mul_le_mul_of_nonneg_left (hf i S T) (hw i))
  simpa only [weightedObjective, mul_add, sum_add_distrib] using h

/-- Upper bounds on components give an upper bound on the actual optimum. -/
theorem weightedObjective_optimum_le {n k : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) (R : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i S, f i S ≤ R i) : optimum k (weightedObjective w f) ≤ ∑ i, w i * R i := by
  unfold optimum
  apply sup'_le
  intro S _
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i S) (hw i)

/-- A shared set of clean carriers yields the lower optimum bound.
The premise records its component values explicitly; it does not assert the
existence or counts of the transfer construction. -/
theorem weightedObjective_optimum_ge {n k : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (f : ι → Objective n) (v : ι → ℝ) (S : Finset (Fin n))
    (hS : S.card ≤ k) (hf : ∀ i, f i S = v i) :
    (∑ i, w i * v i) ≤ optimum k (weightedObjective w f) := by
  have h := le_optimum k (weightedObjective w f) S hS
  simpa [weightedObjective, hf] using h

end SubmodularSecretary.Transfer
end

/-! ## Transfer.TimedHistory -/
section
/-! Actual timestamp-policy locality used in deletion couplings. -/
namespace SubmodularSecretary.Transfer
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

/-- Erasing an invisible atom does not change any subset oracle value in a
prefix containing that atom and otherwise contained in its rank-increasing past. -/
theorem matroidObjective_invisible_erase {a : ℕ} (M : TwoBases a)
    {T S : Finset (Fin a)} {b : Fin a} (hb : b ∈ M.bad)
    (hr : M.rank T < M.rank (insert b T)) (hS : S ⊆ insert b T) :
    matroidObjective M S = matroidObjective M (S.erase b) := by
  by_cases hbS : b ∈ S
  · have hsub : S.erase b ⊆ T := by
      intro e he
      have h := hS (mem_of_mem_erase he)
      rcases mem_insert.mp h with rfl | ht
      · exact False.elim ((mem_erase.mp he).1 rfl)
      · exact ht
    have h := matroidObjective_invisible M hsub hb hr
    rwa [insert_erase hbS] at h
  · rw [erase_eq_of_notMem hbS]

/-- Pulling the atom deletion back to items preserves every observed oracle
answer. Other components can be added without changing the equality. -/
theorem invisible_carrier_oracle {a n : ℕ} (M : TwoBases a) (carrier : Fin a → Fin n)
    (U : Finset (Fin n)) (T : Finset (Fin a)) (b : Fin a)
    (hb : b ∈ M.bad) (hr : M.rank T < M.rank (insert b T))
    (hU : carriedAtoms carrier U ⊆ insert b T) :
    ∀ S, S ⊆ U → matroidObjective M (carriedAtoms carrier S) =
      matroidObjective M ((carriedAtoms carrier S).erase b) := by
  intro S hS
  apply matroidObjective_invisible_erase M hb hr
  intro a ha
  apply hU
  exact (mem_carriedAtoms _ _ _).mpr (hS ((mem_carriedAtoms _ _ _).mp ha))

/-- Actual policy histories agree after deleting an invisible atom from one
weighted component. This is valid for every seed and fixed timestamp vector. -/
theorem invisible_component_history {Ω : Type} {a n : ℕ} (P : TimedPolicy Ω n)
    (k : ℕ) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (M : TwoBases a) (carrier : Fin a → Fin n) (T : Finset (Fin a)) (b : Fin a)
    (w : ℝ) (other : Objective n) (hb : b ∈ M.bad)
    (hr : M.rank T < M.rank (insert b T))
    (hU : carriedAtoms carrier l.toFinset ⊆ insert b T) :
    timedRunList P k (fun S => other S + w * matroidObjective M (carriedAtoms carrier S)) seed times l =
      timedRunList P k (fun S => other S + w * matroidObjective M ((carriedAtoms carrier S).erase b))
        seed times l := by
  apply timedRunList_congr_on
  intro S hS
  rw [invisible_carrier_oracle M carrier l.toFinset T b hb hr hU S hS]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.InvisiblePolicy -/
section
/-! Lift predictable sampling to actual timestamp-policy executions. The
remaining construction premise is an oracle determined by the strict role
prefix, agreeing with the true arrived-subset table whenever the current role
is not bad. Domination and the changed-decision count are proved here. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def timedRejection {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (e : Fin n) : ℝ := if e ∈ (timedRunList P k f seed times history).accepted then 0 else 1

theorem timedRejection_bounds {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n)) (e : Fin n) :
    0 ≤ timedRejection P k f seed times history e ∧
      timedRejection P k f seed times history e ≤ 1 := by
  unfold timedRejection
  split <;> norm_num

theorem timedRejection_congr {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f g : Objective n) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n)) (e : Fin n)
    (hfg : ∀ S, S ⊆ history.toFinset → f S = g S) :
    timedRejection P k f seed times history e = timedRejection P k g seed times history e := by
  unfold timedRejection
  rw [timedRunList_congr_on P k f g seed times history hfg]

/-- Equality of the entire table the algorithm has observed through a decision. -/
def OracleAgrees {n : ℕ} (f g : Objective n) (history : List (Fin n)) : Prop :=
  ∀ S, S ⊆ history.toFinset → f S = g S

/-- A timestamp-policy form of `lem:invisible`. All private seeds and clocks
are fixed here, as in its conditional proof. `reference j l` is supplied only
the strict role prefix l. The hypothesis asks for oracle agreement on nonbad
roles; on bad roles, the left side counts precisely the invisible ones. This
is not yet an instantiation for the full sparse matroid construction. -/
theorem timed_invisible_sampling {Ω : Type} {n ν : ℕ} (hν : 0 < ν)
    (P : TimedPolicy Ω n) (k : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (history : Fin ν → List (Fin n)) (item : Fin ν → Fin n)
    (F : Equiv.Perm (Fin ν) → Objective n)
    (reference : Fin ν → List (Fin ν) → Objective n) (B W : Finset (Fin ν))
    (houtside : ∀ π j, π j ∉ B →
      OracleAgrees (F π) (reference j (arrivalPrefix π j.val)) (history j)) :
    permutationAverage (fun π => ∑ j : Fin ν,
      if π j ∈ W ∧ OracleAgrees (F π) (reference j (arrivalPrefix π j.val)) (history j)
      then timedRejection P k (F π) seed times (history j) (item j) else 0) ≤
      (W.card : ℝ)/ν * permutationAverage (fun π => ∑ j : Fin ν,
        timedRejection P k (F π) seed times (history j) (item j)) +
      (W.card : ℝ)/ν * B.card + 2*Real.sqrt (W.card : ℝ) := by
  classical
  let D : Fin ν → List (Fin ν) → ℝ := fun j l =>
    timedRejection P k (reference j l) seed times (history j) (item j)
  have hD : ∀ j l, 0 ≤ D j l ∧ D j l ≤ 1 := fun j l =>
    timedRejection_bounds P k (reference j l) seed times (history j) (item j)
  apply invisible_sampling_bound hν W D hD
  · intro π
    apply sum_le_sum
    intro j _
    by_cases h : π j ∈ W ∧
        OracleAgrees (F π) (reference j (arrivalPrefix π j.val)) (history j)
    · rw [if_pos h, if_pos h.1, one_mul]
      exact (timedRejection_congr P k _ _ seed times (history j) (item j) h.2).le
    · rw [if_neg h]
      exact mul_nonneg (by split <;> norm_num) (hD j _).1
  · intro π
    have hstep (j : Fin ν) : D j (arrivalPrefix π j.val) ≤
        timedRejection P k (F π) seed times (history j) (item j) +
          (if π j ∈ B then (1 : ℝ) else 0) := by
      by_cases hj : π j ∈ B
      · rw [if_pos hj]
        have hb := timedRejection_bounds P k (F π) seed times (history j) (item j)
        linarith [(hD j (arrivalPrefix π j.val)).2]
      · rw [if_neg hj, add_zero]
        exact (timedRejection_congr P k _ _ seed times (history j) (item j)
          (houtside π j hj)).symm.le
    have hsum := sum_le_sum (fun j (_ : j ∈ univ) => hstep j)
    rw [sum_add_distrib] at hsum
    have hcount : (∑ j : Fin ν, if π j ∈ B then (1 : ℝ) else 0) = B.card := by
      rw [Equiv.sum_comp π (fun e => if e ∈ B then (1 : ℝ) else 0)]
      simp
    rwa [hcount] at hsum

end SubmodularSecretary.Transfer
end

/-! ## Transfer.DecisionPrefixes -/
section
/-! Connect a decision-time rejection to the final accepted set. Later
arrivals cannot change membership of an already processed item. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Processing a suffix in which e never occurs preserves its membership. -/
theorem timedFold_membership_absent {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (e : Fin n) (l : List (Fin n))
    (he : e ∉ l) (s : TimedState P) :
    e ∈ (l.foldl (timedAdvance P k f times) s).accepted ↔ e ∈ s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    have heb : e ≠ b := fun h => he (by simp [h])
    have hel : e ∉ l := fun h => he (by simp [h])
    rw [List.foldl_cons, ih hel]
    constructor
    · intro h
      exact (mem_insert.mp (timedAdvance_no_recall P k f times s b h)).resolve_left heb
    · exact fun h => timedAdvance_irrevocable P k f times s b h

theorem timedRunList_membership_append {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (e : Fin n)
    (l tail : List (Fin n)) (he : e ∉ tail) :
    e ∈ (timedRunList P k f seed times (l ++ tail)).accepted ↔
      e ∈ (timedRunList P k f seed times l).accepted := by
  unfold timedRunList
  rw [List.foldl_append]
  exact timedFold_membership_absent P k f times e tail he _

/-- The actual chronological prefix through the current item's decision. -/
def historyThrough {n : ℕ} (l : List (Fin n)) (e : Fin n) : List (Fin n) :=
  l.take (l.idxOf e+1)

theorem mem_historyThrough {n : ℕ} (l : List (Fin n)) (e : Fin n) (he : e ∈ l) :
    e ∈ historyThrough l e := by
  exact (List.mem_take_iff_idxOf_lt he).mpr (Nat.lt_succ_self _)

theorem not_mem_after_history {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (e : Fin n) (he : e ∈ l) : e ∉ l.drop (l.idxOf e+1) := by
  have hd := List.disjoint_take_drop hl (le_rfl : l.idxOf e+1 ≤ l.idxOf e+1)
  exact List.disjoint_left.mp hd (mem_historyThrough l e he)

/-- The prefix decision is exactly the item's final rejection indicator. -/
theorem rejection_historyThrough {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (e : Fin n) (he : e ∈ l) :
    timedRejection P k f seed times (historyThrough l e) e =
      if e ∈ (timedRunList P k f seed times l).accepted then (0 : ℝ) else 1 := by
  have h := timedRunList_membership_append P k f seed times e (historyThrough l e)
    (l.drop (l.idxOf e+1)) (not_mem_after_history l hl e he)
  have heq : historyThrough l e ++ l.drop (l.idxOf e+1) = l := List.take_append_drop _ _
  rw [heq] at h
  unfold timedRejection
  simp only [h]

/-- No later item in the same level occurs in the current observed prefix. -/
theorem historyThrough_no_future {n ν : ℕ} (l : List (Fin n)) (item : Fin ν → Fin n)
    (horder : StrictMono (fun i => l.idxOf (item i))) (j i : Fin ν)
    (hi : item i ∈ historyThrough l (item j)) : i ≤ j := by
  have hmem : item i ∈ l := List.mem_of_mem_take hi
  have hindex := (List.mem_take_iff_idxOf_lt hmem).mp hi
  exact horder.le_iff_le.mp (Nat.lt_succ_iff.mp hindex)

/-- Specialization to the actual timestamp runner and its final output. -/
theorem rejection_timestamp_prefix {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (e : Fin n) :
    timedRejection P k f seed times (historyThrough (timedArrivals univ times) e) e =
      if e ∈ timedOutput P k f seed times then (0 : ℝ) else 1 := by
  exact rejection_historyThrough P k f seed times (timedArrivals univ times)
    (timedArrivals_nodup univ times) e (by simp)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ClockPrefixes -/
section
/-! A level's own clock order agrees with its positions in the global
chronological history. This supplies the no-future-item premise of the
adaptive sampling theorem for actual timestamp histories. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

 theorem timedArrivals_idxOf {n : ℕ} (times : Fin n → ℝ) (e : Fin n) :
    (timedArrivals univ times).idxOf e = ((arrivalEquiv times).symm e).val := by
  have hn : (List.ofFn (arrivalEquiv times)).Nodup := by
    rw [arrivalEquiv_ofFn]
    exact timedArrivals_nodup univ times
  have h := hn.idxOf_getElem ((arrivalEquiv times).symm e).val
    (by simpa using ((arrivalEquiv times).symm e).isLt)
  simp only [List.getElem_ofFn, Fin.eta, Equiv.apply_symm_apply] at h
  simpa only [arrivalEquiv_ofFn] using h

 theorem clock_order_indices {n ν : ℕ} (item : Fin ν → Fin n)
    (hi : Function.Injective item) (times : Fin n → ℝ) (ht : Function.Injective times) :
    StrictMono (fun i => (timedArrivals univ times).idxOf
      (item (arrivalEquiv (times ∘ item) i))) := by
  have hmono : StrictMono (fun i => times (item (arrivalEquiv (times ∘ item) i))) :=
    (arrivalEquiv_monotone (times ∘ item)).strictMono_of_injective
      (ht.comp (hi.comp (arrivalEquiv (times ∘ item)).injective))
  intro i j hij
  simp only [timedArrivals_idxOf]
  have hlt := hmono hij
  have hr : (arrivalEquiv times).symm (item (arrivalEquiv (times ∘ item) i)) <
      (arrivalEquiv times).symm (item (arrivalEquiv (times ∘ item) j)) := by
    by_contra hn
    have h := arrivalEquiv_monotone times (le_of_not_gt hn)
    simp only [Equiv.apply_symm_apply] at h
    linarith
  exact hr

/-- No later level item appears in the actual history through its current item. -/
theorem clock_prefix_no_future {n ν : ℕ} (item : Fin ν → Fin n)
    (hi : Function.Injective item) (times : Fin n → ℝ) (ht : Function.Injective times)
    (j i : Fin ν)
    (hmem : item (arrivalEquiv (times ∘ item) i) ∈ historyThrough (timedArrivals univ times)
      (item (arrivalEquiv (times ∘ item) j))) : i ≤ j :=
  historyThrough_no_future _ _ (clock_order_indices item hi times ht) j i hmem

 theorem clock_prefix_no_future_ae {n ν : ℕ} (item : Fin ν → Fin n)
    (hi : Function.Injective item) :
    ∀ᵐ times ∂uniformClocks n, ∀ j i : Fin ν,
      item (arrivalEquiv (times ∘ item) i) ∈ historyThrough (timedArrivals univ times)
        (item (arrivalEquiv (times ∘ item) j)) → i ≤ j := by
  filter_upwards [uniform_timestamps_distinct n] with times ht
  exact clock_prefix_no_future item hi times ht

end SubmodularSecretary.Transfer
end

/-! ## Transfer.StrictPrefixDecisions -/
section
/-! The actual accepted prefix strictly before an owner equals the final
accepted set restricted to earlier clocks. -/
namespace SubmodularSecretary.Transfer
open Finset

 def historyBefore {n : ℕ} (l : List (Fin n)) (e : Fin n) : List (Fin n) := l.take (l.idxOf e)

 theorem not_mem_historyBefore {n : ℕ} (l : List (Fin n)) (e : Fin n) : e ∉ historyBefore l e := by
  intro h
  have he := List.mem_of_mem_take h
  exact Nat.lt_irrefl _ ((List.mem_take_iff_idxOf_lt he).mp h)

 theorem timedFold_accepted_subset {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (times : Fin n → ℝ) (l : List (Fin n)) (s : TimedState P) :
    (l.foldl (timedAdvance P k f times) s).accepted ⊆ s.accepted ∪ l.toFinset := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
    intro a ha
    have h := ih (timedAdvance P k f times s e) ha
    rcases mem_union.mp h with h | h
    · rcases mem_insert.mp (timedAdvance_no_recall P k f times s e h) with h | h
      · subst a; simp
      · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr (by simp [h]))

 theorem timedRunList_accepted_in_history {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) :
    (timedRunList P k f seed times l).accepted ⊆ l.toFinset := by
  simpa only [timedRunList, empty_union] using timedFold_accepted_subset P k f times l
    (⟨P.initial seed (f ∅),∅,∅⟩ : TimedState P)

 theorem timedRunList_take_accepted {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n))
    (hl : l.Nodup) (i : ℕ) :
    (timedRunList P k f seed times (l.take i)).accepted =
      (timedRunList P k f seed times l).accepted ∩ (l.take i).toFinset := by
  ext e
  rw [mem_inter]
  have hprefix := timedRunList_accepted_in_history P k f seed times (l.take i)
  have hmem (he : e ∈ (l.take i).toFinset) :
      e ∈ (timedRunList P k f seed times l).accepted ↔
        e ∈ (timedRunList P k f seed times (l.take i)).accepted := by
    have hn : e ∉ l.drop i := List.disjoint_left.mp (List.disjoint_take_drop hl le_rfl)
      (List.mem_toFinset.mp he)
    have h := timedRunList_membership_append P k f seed times e (l.take i) (l.drop i) hn
    rwa [List.take_append_drop] at h
  constructor
  · intro he
    exact ⟨(hmem (hprefix he)).mpr he,hprefix he⟩
  · rintro ⟨he,hp⟩
    exact (hmem hp).mp he

 theorem mem_historyBefore_clocks {n : ℕ} (times : Fin n → ℝ) (ht : Function.Injective times)
    (e b : Fin n) : b ∈ historyBefore (timedArrivals univ times) e ↔ times b < times e := by
  have hm : b ∈ timedArrivals univ times := by simp
  rw [historyBefore, List.mem_take_iff_idxOf_lt hm, timedArrivals_idxOf, timedArrivals_idxOf]
  have hmono : StrictMono (fun i => times (arrivalEquiv times i)) :=
    (arrivalEquiv_monotone times).strictMono_of_injective (ht.comp (arrivalEquiv times).injective)
  have h := hmono.lt_iff_lt (a := (arrivalEquiv times).symm b) (b := (arrivalEquiv times).symm e)
  simpa only [Equiv.apply_symm_apply, Fin.lt_def] using h.symm

/-- The strict prefix needed by the pair law is exactly the strict accepted
step process used by the analytic control theorem. -/
theorem timed_before_accepted {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (k : ℕ)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (ht : Function.Injective times) (e : Fin n) :
    (timedRunList P k f seed times (historyBefore (timedArrivals univ times) e)).accepted =
      (timedOutput P k f seed times).filter (fun b => times b < times e) := by
  rw [historyBefore, timedRunList_take_accepted P k f seed times _ (timedArrivals_nodup univ times)]
  ext b
  simp only [mem_inter, List.mem_toFinset, mem_filter]
  exact and_congr_right (fun _ => mem_historyBefore_clocks times ht e b)

end SubmodularSecretary.Transfer
end

/-! ## FanGlue.PaddingCore -/
section
namespace SubmodularSecretary.FanGlue
open Finset

/-- Real clocks override the unused private coordinates; only dummy
coordinates come from the independent private clock vector. -/
def paddedClocks {n k : ℕ} (hnk : n ≤ k) (dummy : Fin k → ℝ)
    (real : Fin n → ℝ) (i : Fin k) : ℝ :=
  if hi : i.val < n then real ⟨i.val, hi⟩ else dummy i

@[simp] theorem paddedClocks_real {n k : ℕ} (hnk : n ≤ k)
    (dummy : Fin k → ℝ) (real : Fin n → ℝ) (i : Fin n) :
    paddedClocks hnk dummy real (Fin.castLE hnk i) = real i := by
  simp [paddedClocks, i.isLt]

/-- All known real items and the dummy arrivals strictly before the current
real timestamp. This is an online active set, with no future real clock. -/
noncomputable def paddingActive {n k : ℕ} (hnk : n ≤ k) (dummy : Fin k → ℝ)
    (seen : Finset (Fin n)) (t : ℝ) : Finset (Fin k) :=
  seen.image (Fin.castLE hnk) ∪ univ.filter (fun i => n ≤ i.val ∧ dummy i < t)

/-- Recompute the original policy on the known prefix. Every oracle call
is projected onto observed real items by `Observation.value`; dummy clocks
are private randomness fixed at initialization. Computation is unrestricted. -/
noncomputable def paddedTimedPolicy {Ω : Type} {n k : ℕ} (hnk : n ≤ k)
    (P : TimedPolicy Ω k) : TimedPolicy (Ω × (Fin k → ℝ)) n where
  State := (Ω × (Fin k → ℝ)) × (Fin n → ℝ)
  initial := fun seed _ => (seed, fun _ => 0)
  step := fun s t o =>
    let real := Function.update s.2 o.current t
    let clock := paddedClocks hnk s.1.2 real
    let active := paddingActive hnk s.1.2 o.seen t
    let result := timedRun P k (FanBound.paddedObjective hnk o.value) s.1.1 clock active
    ((s.1, real), decide (Fin.castLE hnk o.current ∈ result.accepted))

/-- A timestamp execution only uses clock coordinates and oracle values
from the active set. -/
theorem timedRun_local {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n) (cap : ℕ)
    (f g : Objective n) (seed : Ω) (t u : Fin n → ℝ) (S : Finset (Fin n))
    (ht : ∀ i ∈ S, t i = u i) (hf : ∀ X, X ⊆ S → f X = g X) :
    timedRun P cap f seed t S = timedRun P cap g seed u S := by
  have hfold (l : List (Fin n)) (hl : l.toFinset ⊆ S) (s : TimedState P)
      (hs : s.seen ⊆ S) :
      l.foldl (timedAdvance P cap f t) s = l.foldl (timedAdvance P cap g u) s := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih =>
      have hi : i ∈ S := hl (by simp)
      have hl' : l.toFinset ⊆ S := fun j hj => hl (by simp [hj])
      have hstep := timedAdvance_congr P cap f g t u s i (ht i hi)
        (fun X hX => hf X (hX.trans (insert_subset hi hs)))
      rw [List.foldl_cons, List.foldl_cons, hstep]
      apply ih hl'
      simp only [timedAdvance]
      split <;> exact insert_subset hi hs
  unfold timedRun timedRunList
  rw [← timedArrivals_eq_of_eqOn S t u ht, hf ∅ (empty_subset S)]
  apply hfold _ _ _ (empty_subset S)
  intro i hi
  exact (mem_timedArrivals _ _ _).mp (List.mem_toFinset.mp hi)

/-- Projecting a prefix oracle to its arrived real items preserves all
queries made in the simulated active set. -/
theorem padding_oracle_local {n k : ℕ} (hnk : n ≤ k) (dummy : Fin k → ℝ)
    (seen acc : Finset (Fin n)) (current : Fin n) (f : Objective n) (t : ℝ)
    (X : Finset (Fin k)) (hX : X ⊆ paddingActive hnk dummy seen t) :
    FanBound.paddedObjective hnk
      (Observation.value ⟨seen,acc,current,fun A => f A.val⟩) X =
      FanBound.paddedObjective hnk f X := by
  have hsub : FanBound.paddingPullback hnk X ⊆ seen := by
    intro i hi
    have hmem : Fin.castLE hnk i ∈ X := (mem_filter.mp hi).2
    rcases mem_union.mp (hX hmem) with hr | hd
    · obtain ⟨j,hj,he⟩ := mem_image.mp hr
      have he' : j = i := Fin.ext (congrArg (fun x : Fin k => x.val) he)
      simpa only [he'] using hj
    · have hbad := (mem_filter.mp hd).2.1
      exact False.elim (Nat.not_le_of_gt i.isLt hbad)
  exact congrArg f (inter_eq_left.mpr hsub)

/-- An item's final decision is already fixed after its inclusive clock prefix. -/
theorem timedOutput_prefix_membership {Ω : Type} {n : ℕ} (P : TimedPolicy Ω n)
    (cap : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ)
    (ht : Function.Injective times) (e : Fin n) :
    e ∈ timedOutput P cap f seed times ↔
      e ∈ (timedRun P cap f seed times (univ.filter (fun i => times i ≤ times e))).accepted := by
  classical
  let l := timedArrivals univ times
  have hpart := sorted_filter_partition times l (timedArrivals_sorted univ times) (times e)
  have hn : e ∉ l.filter (fun i => times e < times i) := by simp
  have hh := Transfer.timedRunList_membership_append P cap f seed times e
    (l.filter (fun i => times i ≤ times e)) (l.filter (fun i => times e < times i)) hn
  rw [hpart] at hh
  simpa only [timedOutput, timedRun, timedArrivals_filter _ _ ht] using hh

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PaddingLaw -/
section
namespace SubmodularSecretary.FanGlue
open MeasureTheory

/-- The combined real and private dummy clocks have exactly the original
independent uniform law, including n=0 and n=k. -/
theorem paddedClocks_preserving {n k : ℕ} (hnk : n ≤ k) :
    MeasurePreserving (fun z : (Fin k → ℝ) × (Fin n → ℝ) => paddedClocks hnk z.1 z.2)
      ((uniformClocks k).prod (uniformClocks n)) (uniformClocks k) := by
  classical
  let f : Fin k → Fin k ⊕ Fin n := fun i =>
    if hi : i.val < n then .inr ⟨i.val,hi⟩ else .inl i
  have hf : Function.Injective f := by
    intro i j h
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [f, dif_pos hi, dif_pos hj, Sum.inr.injEq] at h
      exact Fin.ext (congrArg (fun x : Fin n => x.val) h)
    · simp only [f, dif_pos hi, dif_neg hj] at h
      cases h
    · simp only [f, dif_neg hi, dif_pos hj] at h
      cases h
    · simpa only [f, dif_neg hi, dif_neg hj, Sum.inl.injEq] using h
  have hsum : MeasurePreserving
      (fun z : (Fin k → ℝ) × (Fin n → ℝ) => Sum.elim z.1 z.2)
      ((uniformClocks k).prod (uniformClocks n))
      (Measure.pi (fun _ : Fin k ⊕ Fin n => FanBound.clockLaw)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin n => FanBound.clockLaw)
  have hsel : MeasurePreserving (fun z : (Fin k ⊕ Fin n) → ℝ => fun i => z (f i))
      (Measure.pi (fun _ : Fin k ⊕ Fin n => FanBound.clockLaw)) (uniformClocks k) :=
    ⟨by fun_prop, FanBound.finite_clock_sampling_law f hf⟩
  convert hsel.comp hsum using 1
  funext z i
  by_cases hi : i.val < n <;> simp [paddedClocks, Function.comp_apply, f, hi]

/-- Private seeds retain their original law and remain independent of the
combined clock vector. -/
theorem paddingSeed_preserving {Ω : Type} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] {n k : ℕ} (hnk : n ≤ k) :
    MeasurePreserving
      (fun z : (Ω × (Fin k → ℝ)) × (Fin n → ℝ) =>
        (z.1.1, paddedClocks hnk z.1.2 z.2))
      ((law.prod (uniformClocks k)).prod (uniformClocks n))
      (law.prod (uniformClocks k)) := by
  exact ((MeasurePreserving.id law).prod (paddedClocks_preserving hnk)).comp
    (measurePreserving_prodAssoc law (uniformClocks k) (uniformClocks n))

/-- The remaining deterministic obligation for the explicit online simulator.
This is a supporting interface, not a claimed theorem. -/
def PaddingOutputIdentity : Prop :=
  ∀ n k : ℕ, ∀ hnk : n ≤ k, ∀ (Ω : Type) (P : TimedPolicy Ω k)
    (f : Objective n) (seed : Ω) (dummy : Fin k → ℝ) (real : Fin n → ℝ),
    Function.Injective (paddedClocks hnk dummy real) →
    timedOutput (paddedTimedPolicy hnk P) k f (seed,dummy) real =
      FanBound.paddingPullback hnk
        (timedOutput P k (FanBound.paddedObjective hnk f) seed (paddedClocks hnk dummy real))

/-- Once the pointwise execution identity is supplied, the exact W6 padding
simulation follows, including admissibility for every objective. No separate
measurability of decisions or policy memory is assumed. -/
theorem paddingSimulation_of_output (hout : PaddingOutputIdentity) : PaddingSimulation := by
  intro n k hnk Ω ms law hlaw P hP
  letI := ms
  letI := hlaw
  let Q := paddedTimedPolicy hnk P
  have hp := paddingSeed_preserving law hnk
  have he (f : Objective n) :
      (fun z : (Ω × (Fin k → ℝ)) × (Fin n → ℝ) => f (timedOutput Q k f z.1 z.2)) =ᵐ[
        (law.prod (uniformClocks k)).prod (uniformClocks n)]
      (fun z => FanBound.paddedObjective hnk f
        (timedOutput P k (FanBound.paddedObjective hnk f) z.1.1
          (paddedClocks hnk z.1.2 z.2))) := by
    have ht := hp.quasiMeasurePreserving.ae
      ((measurePreserving_snd (μ := law) (ν := uniformClocks k)).quasiMeasurePreserving.ae
        (uniform_timestamps_distinct k))
    filter_upwards [ht] with z hz
    exact congrArg f (hout n k hnk Ω P f z.1.1 z.1.2 z.2 hz)
  refine ⟨Q,?_,?_⟩
  · intro f
    exact (hp.integrable_comp_of_integrable (hP (FanBound.paddedObjective hnk f))).congr (he f).symm
  · intro f
    unfold FanBound.timedValue
    rw [integral_congr_ae (he f)]
    exact (preserving_integral hp _ (hP (FanBound.paddedObjective hnk f)).aestronglyMeasurable).symm

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PaddingExecution -/
section
namespace SubmodularSecretary.FanGlue
open Finset

/-- Exact simulator memory on a duplicate-free prefix. Because n≤k, the
outer runner never suppresses a real arrival before it updates the clock log. -/
theorem padding_prefix_state {Ω : Type} {n k : ℕ} (hnk : n ≤ k) (P : TimedPolicy Ω k)
    (f : Objective n) (seed : Ω × (Fin k → ℝ)) (real : Fin n → ℝ)
    (l : List (Fin n)) (hl : l.Nodup) :
    let s := timedRunList (paddedTimedPolicy hnk P) k f seed real l
    s.seen = l.toFinset ∧ s.memory.1 = seed ∧ ∀ i ∈ l, s.memory.2 i = real i := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [timedRunList, paddedTimedPolicy]
  | append_singleton l e ih =>
    have hn : l.Nodup := (List.nodup_append.mp hl).1
    have he : e ∉ l := by
      intro he
      exact (List.nodup_append.mp hl).2.2 e he e (by simp) rfl
    obtain ⟨hseen,hseed,hclock⟩ := ih hn
    let s := timedRunList (paddedTimedPolicy hnk P) k f seed real l
    have hacc := Transfer.timedRunList_accepted_in_history (paddedTimedPolicy hnk P) k f seed real l
    have hcard := card_le_card hacc
    have hsize := card_le_univ (insert e l.toFinset)
    rw [card_insert_of_notMem (by simpa using he)] at hsize
    simp only [Fintype.card_fin] at hsize
    have hc : s.accepted.card < k := by dsimp [s]; omega
    have hstep : (timedAdvance (paddedTimedPolicy hnk P) k f real s e).memory =
        (s.memory.1, Function.update s.memory.2 e (real e)) := by
      simp only [timedAdvance, if_pos hc, paddedTimedPolicy]
    have hrun : timedRunList (paddedTimedPolicy hnk P) k f seed real (l++[e]) =
        timedAdvance (paddedTimedPolicy hnk P) k f real s e := by
      simp [timedRunList, List.foldl_append, s]
    dsimp only
    rw [hrun]
    refine ⟨?_,?_,?_⟩
    · simp only [timedAdvance, if_pos hc]
      change insert e s.seen = (l++[e]).toFinset
      rw [show s.seen = l.toFinset from hseen]
      simp
    · rw [hstep]
      exact hseed
    · intro i hi
      rw [hstep]
      dsimp only
      rcases List.mem_append.mp hi with hi | hi
      · have hie : i ≠ e := by intro h; subst i; exact he hi
        rw [Function.update_of_ne hie]
        exact hclock i hi
      · have hie : i = e := by simpa using hi
        subst i
        exact Function.update_self _ _ _

/-- The active set at a real arrival is precisely the inclusive prefix of
the full padded clock vector. -/
theorem paddingActive_prefix {n k : ℕ} (hnk : n ≤ k) (dummy : Fin k → ℝ)
    (real : Fin n → ℝ) (e : Fin n)
    (ht : Function.Injective (paddedClocks hnk dummy real)) :
    paddingActive hnk dummy (univ.filter (fun i => real i ≤ real e)) (real e) =
      univ.filter (fun i => paddedClocks hnk dummy real i ≤ real e) := by
  classical
  ext i
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val,hi⟩
    have hij : Fin.castLE hnk j = i := Fin.ext rfl
    have hh : paddedClocks hnk dummy real i = real j := by rw [← hij]; simp
    simp only [paddingActive, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨a,ha,hai⟩ | hbad)
      · have hja : a = j := Fin.ext (congrArg (fun x : Fin k => x.val) hai)
        simpa only [hh, hja] using ha
      · exact False.elim (Nat.not_le_of_gt hi hbad.1)
    · intro h
      exact Or.inl ⟨j, by simpa only [hh] using h, hij⟩
  · have hh : paddedClocks hnk dummy real i = dummy i := by simp [paddedClocks, hi]
    have hne : dummy i ≠ real e := by
      intro heq
      have hx : i = Fin.castLE hnk e := ht (by rw [hh, paddedClocks_real, heq])
      exact hi (hx ▸ e.isLt)
    simp only [paddingActive, mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨a,_,hai⟩ | hbad)
      · exact False.elim (hi (hai ▸ a.isLt))
      · simpa only [hh] using hbad.2.le
    · intro h
      exact Or.inr ⟨Nat.le_of_not_gt hi, lt_of_le_of_ne (by simpa only [hh] using h) hne⟩

/-- The explicit online simulator has exactly the original accepted real
items, pathwise whenever the combined clocks are distinct. -/
theorem paddingOutputIdentity : PaddingOutputIdentity := by
  intro n k hnk Ω P f seed dummy real ht
  classical
  let Q := paddedTimedPolicy hnk P
  let full := paddedClocks hnk dummy real
  have hreal : Function.Injective real := by
    intro i j h
    have hh : Fin.castLE hnk i = Fin.castLE hnk j := ht (by simpa using h)
    exact Fin.ext (congrArg (fun x : Fin k => x.val) hh)
  ext e
  simp only [FanBound.paddingPullback, mem_filter, mem_univ, true_and]
  change e ∈ timedOutput Q k f (seed,dummy) real ↔
    Fin.castLE hnk e ∈ timedOutput P k (FanBound.paddedObjective hnk f) seed full
  obtain ⟨pre,post,hlist,hprior,hpast,hepre,hepost⟩ :=
    timedArrivals_split_at univ real hreal e (mem_univ _)
  have hnpre : pre.Nodup := by
    have hh := timedArrivals_nodup univ real
    rw [hlist] at hh
    exact (List.nodup_append.mp hh).1
  let s := timedRunList Q k f (seed,dummy) real pre
  obtain ⟨hseen,hseed,hclock⟩ := padding_prefix_state hnk P f (seed,dummy) real pre hnpre
  have hacc := Transfer.timedRunList_accepted_in_history Q k f (seed,dummy) real pre
  have heacc : e ∉ s.accepted := fun h => hepre (List.mem_toFinset.mp (hacc h))
  have hcard := card_le_card hacc
  have hsize := card_le_univ (insert e pre.toFinset)
  rw [card_insert_of_notMem (by simpa using hepre)] at hsize
  simp only [Fintype.card_fin] at hsize
  have hc : s.accepted.card < k := by dsimp [s]; omega
  have hseen' : insert e s.seen = univ.filter (fun i => real i ≤ real e) := by
    rw [show s.seen = pre.toFinset from hseen, ← hprior]
    ext i
    simp only [mem_insert, List.mem_toFinset, List.mem_filter, mem_timedArrivals,
      mem_univ, true_and, decide_eq_true_eq, mem_filter]
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
    · intro h
      rcases eq_or_ne i e with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr (lt_of_le_of_ne h (fun hh => hne (hreal hh)))
  let record := Function.update s.memory.2 e (real e)
  have hrecord : ∀ i ∈ insert e s.seen, record i = real i := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Function.update_self _ _ _
    · by_cases hie : i = e
      · subst i; exact Function.update_self _ _ _
      · rw [show record i = s.memory.2 i from Function.update_of_ne hie _ _]
        exact hclock i (List.mem_toFinset.mp (hseen ▸ hi))
  let active := paddingActive hnk dummy (insert e s.seen) (real e)
  have hactive : active = univ.filter (fun i => full i ≤ full (Fin.castLE hnk e)) := by
    dsimp [active,full]
    simp only [hseen', paddedClocks_real]
    exact paddingActive_prefix hnk dummy real e ht
  let o : Observation n := ⟨insert e s.seen, s.accepted, e, fun A => f A.val⟩
  have hrun : timedRun P k (FanBound.paddedObjective hnk o.value) seed
      (paddedClocks hnk dummy record) active =
      timedRun P k (FanBound.paddedObjective hnk f) seed full
        (univ.filter (fun i => full i ≤ full (Fin.castLE hnk e))) := by
    rw [← hactive]
    apply timedRun_local
    · intro i hi
      by_cases hin : i.val < n
      · let j : Fin n := ⟨i.val,hin⟩
        have hcast : Fin.castLE hnk j = i := Fin.ext rfl
        have hj : j ∈ insert e s.seen := by
          rcases mem_union.mp hi with hr | hd
          · obtain ⟨a,ha,hai⟩ := mem_image.mp hr
            have haj : a = j := Fin.ext (congrArg (fun x : Fin k => x.val) hai)
            simpa only [haj] using ha
          · exact False.elim (Nat.not_le_of_gt hin (mem_filter.mp hd).2.1)
        rw [← hcast, paddedClocks_real]
        simpa only [full, paddedClocks_real] using hrecord j hj
      · simp [paddedClocks, hin, full]
    · intro X hX
      exact padding_oracle_local hnk dummy (insert e s.seen) s.accepted e f (real e) X hX
  have hdec : e ∈ (timedAdvance Q k f real s e).accepted ↔
      Fin.castLE hnk e ∈ (timedRun P k (FanBound.paddedObjective hnk o.value) seed
        (paddedClocks hnk dummy record) active).accepted := by
    simp only [timedAdvance, if_pos hc, Q, paddedTimedPolicy]
    change (e ∈ if decide (Fin.castLE hnk e ∈ (timedRun P k
      (FanBound.paddedObjective hnk o.value) s.memory.1.1
      (paddedClocks hnk s.memory.1.2 record)
      (paddingActive hnk s.memory.1.2 o.seen (real e))).accepted) = true
      then insert e s.accepted else s.accepted) ↔ _
    rw [show s.memory.1 = (seed,dummy) from hseed]
    simp only [decide_eq_true_eq]
    change (e ∈ if Fin.castLE hnk e ∈ (timedRun P k (FanBound.paddedObjective hnk o.value)
      seed (paddedClocks hnk dummy record) active).accepted
      then insert e s.accepted else s.accepted) ↔ _
    split_ifs with h <;> simp [h, heacc]
  have hfinal := Transfer.timedRunList_membership_append Q k f (seed,dummy) real e
    (pre++[e]) post hepost
  have hlist' : (pre++[e])++post = timedArrivals univ real := by simp [hlist]
  rw [hlist'] at hfinal
  change e ∈ (timedRunList Q k f (seed,dummy) real (timedArrivals univ real)).accepted ↔ _
  rw [hfinal]
  have hpref : timedRunList Q k f (seed,dummy) real (pre++[e]) =
      timedAdvance Q k f real s e := by simp [timedRunList, List.foldl_append, s]
  rw [hpref, hdec, hrun]
  exact (timedOutput_prefix_membership P k (FanBound.paddedObjective hnk f) seed full ht
    (Fin.castLE hnk e)).symm

/-- Discharges the exact timestamp-padding obligation, for every policy,
private probability space, objective, and pair of sizes n≤k. -/
theorem paddingSimulation : PaddingSimulation :=
  paddingSimulation_of_output paddingOutputIdentity

end SubmodularSecretary.FanGlue
end


/-! ## FanBound.GroupedLevelExceptional -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

lemma grouped_boundary_integral_le_cb {n : ℕ} (hn : 1 ≤ n) (t : Fin n → FanTime)
    (Z : Finset (Fin n)) :
    (∫ u, chiBlock (u : ℝ)-gammaBlock (u : ℝ) ∂rejectionMeasure t Z) ≤ cb := by
  have hcb : 0 ≤ cb := by rw [cb_exact]; norm_num
  rw [← rejection_step_sum_integral t Z (fun u : FanTime => chiBlock u-gammaBlock u)]
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    mul_le_mul_of_nonneg_left (grouped_scalar.2.2 (t i) (t i).property).2.2.2.2
      (rejectionStepWeights_bounds Z i).1)
  rw [← sum_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right (rejectionStepWeights_sum_le hn Z) hcb).trans_eq (one_mul _))

lemma isolationInteraction_nonneg {m N : ℕ} (L : Fin m → ℕ)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) (j : Fin m) :
    0 ≤ isolationInteraction N L t Z j := by
  unfold isolationInteraction
  exact sum_nonneg (fun i _ => mul_nonneg
    (mul_nonneg (rejectionStepWeights_bounds _ _).1 (sq_nonneg _))
    (rejection_levelKernel_nonneg L t Z j _))

/-- A uniform coarse bound away from the empirical-discrepancy event.
It holds for every rejected-set choice, with no regularity requirement. -/
theorem grouped_level_score_coarse {m : ℕ} (N : ℕ) (L : Fin m → ℕ)
    (hL : ∀ j, 1 ≤ L j) (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j))) :
    groupedLevelScore N L t Z ≤ (m : ℝ)*(1/4+beta/2+cb/2) := by
  have hb : (∑ j, ∫ u, chiBlock (u : ℝ)-gammaBlock (u : ℝ) ∂rejectionMeasure (t j) (Z j)) ≤ (m : ℝ)*cb := by
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => grouped_boundary_integral_le_cb (hL j) (t j) (Z j))
  have hs : 0 ≤ ∑ j : Fin m, sigma (∑ i, rejectionStepWeights (Z j) i) :=
    sum_nonneg (fun j _ => shared_sigma_nonneg (rejection_mass_bounds (hL j) (Z j)))
  have hi : 0 ≤ ∑ j : Fin m, if N ≤ j.val then isolationInteraction N L t Z j else 0 := by
    apply sum_nonneg
    intro j _
    split
    · exact isolationInteraction_nonneg L t Z j
    · exact le_rfl
  have hsq := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (sq_nonneg (arrivalTerminalMean L (fun j => rejectionStepWeights (Z j))))
  unfold groupedLevelScore
  dsimp only
  nlinarith

lemma Cblk_ge_zero_profile : 1/4+beta/2 ≤ Cblk := by
  have hh := phi_le_Cblk (x := 0) (y := fun _ => 0) (by norm_num)
    (by intro k; exact ⟨le_rfl,le_rfl⟩) monotone_const
  simpa [Phi,sigma] using hh

/-- The analytic score is bounded by a clock-only exceptional-event charge,
uniformly over every rejected-set choice. This form is suitable for a final
objective bound without requiring measurable intermediate policy decisions. -/
theorem grouped_level_score_exception (hcontrol : TransferStepControl)
    (m N : ℕ) (hN : 1 ≤ N) (hm : 2*N < m) (L : Fin m → ℕ) (hL : ∀ j, 1 ≤ L j)
    (t : ∀ j, Fin (L j) → FanTime) (Z : ∀ j, Finset (Fin (L j)))
    (ht : ∀ j i, (t j i : ℝ) < 1) (η : ℝ) (hη : 0 ≤ η) :
    groupedLevelScore N L t Z ≤ (m : ℝ)*Cblk+
      (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*η)+
      (if ∀ j, empiricalError (t j) ≤ η then 0 else (m : ℝ)*cb/2) := by
  classical
  by_cases hg : ∀ j, empiricalError (t j) ≤ η
  · rw [if_pos hg,add_zero]
    exact grouped_level_score_bound hcontrol m N hN hm L hL t Z ht η hη hg
  · rw [if_neg hg]
    have hh := grouped_level_score_coarse N L hL t Z
    have hc := mul_le_mul_of_nonneg_left Cblk_ge_zero_profile (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have he : 0 ≤ (11/96 : ℝ)*(9*m/(8*harmonicMass N)+N+4*m*η) := by
      have hH := (harmonicMass_pos hN).le
      positivity
    nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.GroupedFamilyBoundaryExpected -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset
namespace GroupedLevelFamily

/-- Complete expected-value estimate for the actual common grouped family,
conditional on the exact raw pair-model input with an explicit early-level
charge N. This boundary charge is absorbed by the parameter choice. All fan-specific estimates,
clock errors and analytic parameter choices are proved here. The theorem
does not assert construction existence, objective validity, or hardness. -/
theorem expected_bound_with_boundary (sampling : TransferInternalPoolSampling) (control : TransferStepControl)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N m n0 Q : ℕ, ∃ δ : ℝ,
      1 ≤ N ∧ 2*N < m ∧ 1 ≤ n0 ∧ 1 ≤ Q ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ q r g : ℕ, Q ≤ q → ∀ D : GroupedLevelFamily m N q r g,
      (∀ j, n0 ≤ D.size j) → D.HasLoads δ δ →
    ∀ error : ℝ, D.RawPairBound ((N : ℝ)+error) →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ (policy : TimedPolicy Ω g) (cap : ℕ), TimedAdmissible law policy cap →
    uniformAverage (fun τ => uniformAverage (fun π => timedValue law policy cap (D.objective τ π))) ≤
      (m : ℝ)*(Cblk+ε)+error := by
  obtain ⟨N,m,K,ns,hN,hm,hK,hns,hs⟩ := combined_envelope_small (ε/2) (by positivity)
  obtain ⟨nf,Q,δ,hnf,hQ,hδ,hδhalf,hf⟩ := fan_error_small N hN (ε/2) (by positivity)
  refine ⟨N,m,max ns nf,Q,δ,hN,hm,hns.trans (le_max_left _ _),hQ,hδ,hδhalf,?_⟩
  intro q r g hq D hsize hload error hpair Ω inst law hlaw policy cap hadm
  letI := hlaw
  let pairError := fun z : Ω × (Fin g → ℝ) => D.pairEnvelope K z.2+((N : ℝ)+error)
  have hp := measurePreserving_snd (μ := law) (ν := uniformClocks g)
  have hiPE : Integrable (fun z : Ω × (Fin g → ℝ) => D.pairEnvelope K z.2)
      (law.prod (uniformClocks g)) := hp.integrable_comp_of_integrable (D.pair_envelope_integrable K)
  have hiPair : Integrable pairError (law.prod (uniformClocks g)) := hiPE.add (integrable_const _)
  have hpairAE : ∀ᵐ z ∂law.prod (uniformClocks g),
      uniformAverage (fun τ => uniformAverage (fun π =>
        let out := timedOutput policy cap (D.objective τ π) z.1 z.2
        D.remainder τ π out-D.pairScalar out)) ≤ pairError z := by
    filter_upwards [hp.quasiMeasurePreserving.ae (uniform_timestamps_distinct g),
      hp.quasiMeasurePreserving.ae (uniformClocks_mem_Icc g),
      hp.quasiMeasurePreserving.ae (uniformClocks_lt_one g)] with z ht hcc hlt
    exact D.remainder_pair_scalar_bound control hN hm hK z.2 hcc hlt
      (fun τ π => timedOutput policy cap (D.objective τ π) z.1 z.2) ((N : ℝ)+error)
      (hpair Ω policy cap z.1 z.2 ht hcc hlt)
  have hv := D.objective_prior_integral_bound sampling control hN hm (hQ.trans hq) hK
    law policy cap hadm pairError hiPair hpairAE
  have hs' := hs q r g D (fun j => (le_max_left _ _).trans (hsize j))
  have hf' := hf m q r g hq hm D (fun j _ => (le_max_right _ _).trans (hsize j)) hload
  have hePair : (∫ z, pairError z ∂law.prod (uniformClocks g))=
      (∫ times, D.pairEnvelope K times ∂uniformClocks g)+((N : ℝ)+error) := by
    dsimp only [pairError]
    rw [integral_add hiPE (integrable_const _),
      preserving_integral hp (D.pairEnvelope K) (D.pair_envelope_integrable K).aestronglyMeasurable]
    simp only [integral_const,probReal_univ,one_smul]
  rw [hePair] at hv
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  linarith

end GroupedLevelFamily
end SubmodularSecretary.FanBound
end

/-! ## FanBound.FamilyExtraction -/
section
namespace SubmodularSecretary.FanBound
open Finset

/-- Generic finite-average extraction, adapted from W2
Transfer/AverageExtraction.lean. No measurability or independence is needed. -/
theorem exists_le_of_uniformAverage_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (c : ℝ) (h : uniformAverage f ≤ c) : ∃ x, f x ≤ c := by
  classical
  by_contra hn
  push_neg at hn
  have hs : (∑ x : α, c) < ∑ x : α, f x :=
    sum_lt_sum_of_nonempty univ_nonempty (fun x _ => hn x)
  have hp : 0 < (Fintype.card α : ℝ)⁻¹ := by
    apply inv_pos.mpr
    exact_mod_cast Fintype.card_pos
  have hh := mul_lt_mul_of_pos_left hs hp
  change uniformAverage (fun _ : α => c) < uniformAverage f at hh
  rw [uniformAverage_const] at hh
  linarith

lemma optimum_le_of_budget_le {n k l : ℕ} (hkl : k ≤ l) (f : Objective n) :
    optimum k f ≤ optimum l f := by
  unfold optimum
  apply sup'_le
  intro S hS
  exact le_optimum l f S ((by simpa using hS : S.card ≤ k).trans hkl)

/-- Numerical precision for converting an absolute expected-value bound
into an instancewise ratio and a small-singleton guarantee. -/
theorem family_ratio_parameters (C ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ 1/(4*(Y : ℝ)^2) ≤ 1/2 ∧
      1/(4*(Y : ℝ)^2)+1/(Y : ℝ) ≤ ε/4 ∧
      (C+ε)*(1/(4*(Y : ℝ)^2)) ≤ ε/4 ∧ 1/(Y : ℝ) ≤ ε/4 := by
  have hi := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have he (Y : ℕ) : 1/(4*(Y : ℝ)^2)=(1/(Y : ℝ))^2/4 := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow,one_mul]
  have ha : Filter.Tendsto (fun Y : ℕ => 1/(4*(Y : ℝ)^2)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [he,zero_pow (by decide : 2 ≠ 0),zero_div] using (hi.pow 2).div_const 4
  have hb := ha.add hi
  have hc := ha.const_mul (C+ε)
  simp only [zero_add,mul_zero] at hb hc
  have hAll := (ha.eventually_lt_const (by norm_num : (0 : ℝ)<1/2)).and
    ((hb.eventually_lt_const (show (0 : ℝ)<ε/4 by positivity)).and
      ((hc.eventually_lt_const (show (0 : ℝ)<ε/4 by positivity)).and
        (hi.eventually_lt_const (show (0 : ℝ)<ε/4 by positivity))))
  obtain ⟨Y0,hY0⟩ := Filter.eventually_atTop.mp hAll
  have h := hY0 (max 1 Y0) (le_max_right _ _)
  exact ⟨max 1 Y0,le_max_left _ _,h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockHardness -/
section
namespace SubmodularSecretary.FanBound
open Finset MeasureTheory
set_option maxHeartbeats 800000

/-- `bu3:thm`, conditional precisely on W2's generic pool/control laws and
explicit construction/validity/pair-model interface. The family precedes
all policies and private probability spaces; all fan analysis and finite
instance extraction are proved here. -/
theorem block_hardness (sampling : TransferInternalPoolSampling) (control : TransferStepControl)
    (construction : TransferGroupedConstruction) : BlockHardness := by
  intro ε hε
  obtain ⟨Y,hY,ha,herr,hloss,hsingle⟩ := family_ratio_parameters Cblk ε hε
  obtain ⟨N,m,n0,Q,δ,hN,hm,hn0,hQ,hδ,hδhalf,hbound⟩ :=
    GroupedLevelFamily.expected_bound_with_boundary sampling control (ε/4) (by positivity)
  obtain ⟨q,r,g,D,hq,hg,hsize,hload,hpair,hvalid⟩ := construction m N n0 Q hN hm hn0 hQ δ hδ Y hY
  let F : Finset (Objective g) := univ.image (fun p : D.TokenPrior × D.RolePrior => D.objective p.1 p.2)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := by linarith
  have hopt τ π : 0 < optimum g (D.objective τ π) := by
    have hv := (hvalid τ π).2.2.2.2.1
    nlinarith
  have hs τ π a : D.objective τ π {a} ≤ ε*optimum g (D.objective τ π) := by
    have hv := (hvalid τ π).2.2.2.2.1
    have hlow : (1/2 : ℝ) ≤ optimum g (D.objective τ π) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hlow hε.le
    exact ((hvalid τ π).2.2.2.1 a).trans (hsingle.trans (by linarith))
  refine ⟨g,F,hg,?_,?_,?_⟩
  · exact Finset.image_nonempty.mpr univ_nonempty
  · intro f hf
    obtain ⟨⟨τ,π⟩,_,rfl⟩ := mem_image.mp hf
    exact ⟨(hvalid τ π).1,(hvalid τ π).2.1,(hvalid τ π).2.2.1,hopt τ π,hs τ π⟩
  · intro cap hcap Ω inst law hlaw policy hadm
    have hb := hbound q r g hq D hsize hload
      ((m : ℝ)*(1/(4*(Y : ℝ)^2)+1/(Y : ℝ))) hpair Ω inst law hlaw policy cap hadm
    obtain ⟨τ,hτ⟩ := exists_le_of_uniformAverage_le _ _ hb
    obtain ⟨π,hπ⟩ := exists_le_of_uniformAverage_le _ _ hτ
    refine ⟨D.objective τ π,mem_image.mpr ⟨(τ,π),mem_univ _,rfl⟩,?_⟩
    have hC : 0 ≤ Cblk := by
      have hβ := beta_enclosure.1
      have hc := Cblk_ge_zero_profile
      linarith
    have hCe : 0 ≤ Cblk+ε := by linarith
    have hcapopt := optimum_le_of_budget_le hcap (D.objective τ π)
    have hop := (hvalid τ π).2.2.2.2.1
    have hscaled := mul_le_mul_of_nonneg_left herr hm0.le
    have hscaledLoss := mul_le_mul_of_nonneg_left hloss hm0.le
    have hopscaled := mul_le_mul_of_nonneg_left (hop.trans hcapopt) hCe
    nlinarith

end SubmodularSecretary.FanBound
end

/-! ## FanGlue.Sampling -/
section
namespace SubmodularSecretary.FanGlue

/-- Discharges the exact internal-pool sampling obligation of `bu3:joint`. -/
theorem internalPoolSampling : InternalPoolSampling := by
  intro ν B Q hQ
  exact Transfer.exists_pair_pool_sampling B Q hQ

end SubmodularSecretary.FanGlue
end
