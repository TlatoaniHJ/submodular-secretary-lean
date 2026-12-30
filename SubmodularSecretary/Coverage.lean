import Mathlib
import SubmodularSecretary.Cardinality
import SubmodularSecretary.Model
import SubmodularSecretary.Shared

/-! ## Hardness -/
section
/-! Finite deterministic ingredients of the sparse-group lower bound.
The random-injection sampling argument is not assumed by these lemmas. -/
namespace SubmodularSecretary.Hardness
open Finset

/-- Weighted coverage functions obey all three objective assumptions. -/
theorem coverage_properties {n : ℕ} {f : Objective n} (hf : Coverage f) :
    Normalized f ∧ Nonnegative f ∧ MonotoneObjective f ∧ Submodular f := by
  obtain ⟨m, w, c, hw, hf⟩ := hf
  have hm : MonotoneObjective f := by
    intro A B h
    rw [hf, hf]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨a, ha, hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨a, h ha, hx⟩
    · intro i _ _; exact hw i
  refine ⟨?_, ?_, hm, ?_⟩
  · simp [Normalized, hf]
  · intro A; rw [hf]; exact sum_nonneg (fun i _ => hw i)
  · intro A B
    rw [hf, hf, hf, hf, union_biUnion]
    have hi : (A ∩ B).biUnion c ⊆ A.biUnion c ∩ B.biUnion c := by
      intro x hx
      simp only [mem_biUnion, mem_inter] at *
      obtain ⟨a, ⟨ha, hb⟩, hx⟩ := hx
      exact ⟨⟨a, ha, hx⟩, ⟨a, hb, hx⟩⟩
    have hs : ∑ i ∈ (A ∩ B).biUnion c, w i ≤
        ∑ i ∈ A.biUnion c ∩ B.biUnion c, w i :=
      sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => hw i)
    have he : (∑ i ∈ A.biUnion c ∪ B.biUnion c, w i) +
        (∑ i ∈ A.biUnion c ∩ B.biUnion c, w i) =
        (∑ i ∈ A.biUnion c, w i) + (∑ i ∈ B.biUnion c, w i) := sum_union_inter
    linarith

/-- Extraction of a fixed hard instance from finite average bounds; this does
not interchange expectation of a ratio with ratio of expectations. -/
theorem fixed_instance_of_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (A O : ι → ℝ) (q : ℝ) (hO : ∀ i, 0 < O i)
    (h : ∑ i, A i ≤ q * ∑ i, O i) : ∃ i, A i / O i ≤ q := by
  by_contra! hn
  have hp : ∀ i, q * O i < A i := fun i => (lt_div_iff₀ (hO i)).mp (hn i)
  have hs : ∑ i, q * O i < ∑ i, A i :=
    sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hp i)
  rw [← mul_sum] at hs
  linarith

/-- The elementary error estimate used after setting R = r³. -/
theorem sparse_error_algebra (g p u δ : ℝ)
    (hg0 : 0 ≤ g) (hg : g ≤ 3/4) (hp0 : 0 ≤ p) (hp : p ≤ δ)
    (hu0 : 0 ≤ u) (hu : u ≤ δ) (hd0 : 0 ≤ δ) (hd : δ ≤ 1/4) :
    (g+p)*(1+u) ≤ g+2*δ := by
  have h1 : (g+p)*(1+u) ≤ (g+δ)*(1+δ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [mul_nonneg hd0 (show 0 ≤ 3/4-g by linarith),
    mul_nonneg hd0 (show 0 ≤ 1/4-δ by linarith)]

/-- Sampling-without-replacement fraction decreases with observation count. -/
theorem future_fraction (m U t : ℝ) (hm : m ≤ U) (ht : 1 ≤ t)
    (htU : t < U) : (m-t)/(U-t) ≤ (m-1)/(U-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)]

/-- The rounded block count gives the claimed upper bound on actual arrivals. -/
theorem polynomial_input_size (k r : ℕ) (h : r^(3*r) ≤ k) :
    (k / r) * r^(3*r+1) ≤ k^2 := by
  calc
    (k / r) * r^(3*r+1) = ((k/r)*r) * r^(3*r) := by rw [pow_succ]; ring
    _ ≤ k * k := Nat.mul_le_mul (Nat.div_mul_le_self k r) h
    _ = k^2 := by ring

/-- Finite second-moment method, in raw sums. For a uniform sample space,
P is its size, S the sum of X, and Q the sum of X². This is the offline
complete-group step once the sampling calculation gives Q ≤ S²/P + S. -/
theorem second_moment_support {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i)
    (hS : 0 < ∑ i, X i)
    (hQ : ∑ i, (X i)^2 ≤ (∑ i, X i)^2 / Fintype.card ι + ∑ i, X i) :
    (∑ i, X i) / ((Fintype.card ι : ℝ) + ∑ i, X i) ≤
      ((univ.filter (fun i => 0 < X i)).card : ℝ) / Fintype.card ι := by
  classical
  let a : ι → ℝ := fun i => if 0 < X i then 1 else 0
  have ha (i : ι) : X i * a i = X i := by
    dsimp [a]
    split_ifs with h
    · simp
    · have hz : X i = 0 := le_antisymm (le_of_not_gt h) (hX i)
      simp [hz]
  have hcount : (∑ i, (a i)^2) = ((univ.filter (fun i => 0 < X i)).card : ℝ) := by
    simp [a]
  have hc := sum_mul_sq_le_sq_mul_sq univ X a
  simp only [ha] at hc
  rw [hcount] at hc
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hP : (0 : ℝ) ≤ ((univ.filter (fun i => 0 < X i)).card : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hQ hP
  apply (div_le_div_iff₀ (by positivity) hN).mpr
  have hQ' := (le_div_iff₀ hN).mp
    (show (∑ i, (X i)^2) - ∑ i, X i ≤ (∑ i, X i)^2 / Fintype.card ι by linarith)
  have hcs : (∑ i, X i)^2 * Fintype.card ι ≤
      (((∑ i, X i)^2) + (∑ i, X i)*Fintype.card ι) *
        ((univ.filter (fun i => 0 < X i)).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hc hN.le,
      mul_le_mul_of_nonneg_right hQ' hP]
  nlinarith

end SubmodularSecretary.Hardness
end

/-! ## InjectionCounting -/
section
/-! Finite sampling without replacement. A revealed prefix is represented by a
set of coordinates and their values. All probabilities below are cardinality
identities or inequalities on the finite space of injections. -/
namespace SubmodularSecretary.Hardness
open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- All injections extending the revealed partial assignment. -/
noncomputable def extensions (s : Finset α) (f : α ↪ β) : Finset (α ↪ β) :=
  univ.filter (fun φ => ∀ a ∈ s, φ a = f a)

@[simp] theorem mem_extensions (s : Finset α) (f φ : α ↪ β) :
    φ ∈ extensions s f ↔ ∀ a ∈ s, φ a = f a := by
  simp [extensions]

/-- Relabel two unseen types. This is an involution of the extension space. -/
def swapTypes (b c : β) (φ : α ↪ β) : α ↪ β :=
  φ.trans (Equiv.swap b c).toEmbedding

omit [Fintype α] [Fintype β] [DecidableEq α] in
@[simp] theorem swapTypes_apply (b c : β) (φ : α ↪ β) (a : α) :
    swapTypes b c φ a = Equiv.swap b c (φ a) := rfl

omit [Fintype α] [Fintype β] [DecidableEq α] in
@[simp] theorem swapTypes_involutive (b c : β) (φ : α ↪ β) :
    swapTypes b c (swapTypes b c φ) = φ := by
  ext a
  simp [swapTypes]

theorem swapTypes_mem_extensions (s : Finset α) (f φ : α ↪ β) (b c : β)
    (hb : b ∉ s.image f) (hc : c ∉ s.image f) (hφ : φ ∈ extensions s f) :
    swapTypes b c φ ∈ extensions s f := by
  rw [mem_extensions] at hφ ⊢
  intro a ha
  rw [swapTypes_apply, hφ a ha]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h; exact hb (mem_image.mpr ⟨a, ha, h⟩)
  · intro h; exact hc (mem_image.mpr ⟨a, ha, h⟩)

/-- Every unseen type occurs equally often at any fixed unrevealed coordinate.
No conditioning operation or independence assumption is hidden here. -/
theorem extension_fiber_card_eq (s : Finset α) (f : α ↪ β) (e : α) (b c : β)
    (hb : b ∉ s.image f) (hc : c ∉ s.image f) :
    ((extensions s f).filter (fun φ => φ e = b)).card =
      ((extensions s f).filter (fun φ => φ e = c)).card := by
  apply card_nbij' (swapTypes b c) (swapTypes b c)
  · intro φ hφ
    obtain ⟨hφ, he⟩ := mem_filter.mp hφ
    exact mem_filter.mpr ⟨swapTypes_mem_extensions s f φ b c hb hc hφ, by simp [he]⟩
  · intro φ hφ
    obtain ⟨hφ, he⟩ := mem_filter.mp hφ
    exact mem_filter.mpr ⟨swapTypes_mem_extensions s f φ b c hb hc hφ, by simp [he]⟩
  · intro φ _; exact swapTypes_involutive b c φ
  · intro φ _; exact swapTypes_involutive b c φ

/-- An unrevealed coordinate cannot use a revealed type. -/
theorem extension_value_unseen (s : Finset α) (f φ : α ↪ β) (e : α)
    (he : e ∉ s) (hφ : φ ∈ extensions s f) : φ e ∉ s.image f := by
  intro h
  obtain ⟨a, ha, hval⟩ := mem_image.mp h
  have hφa := (mem_extensions s f φ).mp hφ a ha
  have : a = e := φ.injective (hφa.trans hval)
  exact he (this ▸ ha)

/-- Exact denominator for sampling an unseen type. The identity also covers
empty fibers; no division by zero or nonempty conditioning is required. -/
theorem extension_fiber_card (s : Finset α) (f : α ↪ β) (e : α) (he : e ∉ s)
    (b : β) (hb : b ∉ s.image f) :
    (Fintype.card β - s.card) * ((extensions s f).filter (fun φ => φ e = b)).card =
      (extensions s f).card := by
  let unseen : Finset β := univ \ s.image f
  have hsum : ∑ c ∈ unseen, ((extensions s f).filter (fun φ => φ e = c)).card =
      (extensions s f).card := by
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    apply filter_true_of_mem
    intro φ hφ
    exact mem_sdiff.mpr ⟨mem_univ _, extension_value_unseen s f φ e he hφ⟩
  have heq : ∀ c ∈ unseen,
      ((extensions s f).filter (fun φ => φ e = c)).card =
        ((extensions s f).filter (fun φ => φ e = b)).card := by
    intro c hc
    exact extension_fiber_card_eq s f e c b (mem_sdiff.mp hc).2 hb
  rw [sum_congr rfl heq, sum_const, nsmul_eq_mul] at hsum
  have hcard : unseen.card = Fintype.card β - s.card := by
    simp [unseen, card_sdiff_of_subset (subset_univ _), card_image_of_injective _ f.injective]
  simpa [hcard] using hsum

/-- A finite union bound for future coordinates and a set of unseen types.
Multiplication by the exact denominator keeps this statement purely finite. -/
theorem extension_hits_card_le (s t : Finset α) (f : α ↪ β) (B : Finset β)
    (ht : Disjoint t s) (hB : Disjoint B (s.image f)) :
    (Fintype.card β - s.card) *
      ((extensions s f).filter (fun φ => ∃ e ∈ t, φ e ∈ B)).card ≤
        t.card * B.card * (extensions s f).card := by
  classical
  have one (e : α) (he : e ∈ t) :
      (Fintype.card β - s.card) *
        ((extensions s f).filter (fun φ => φ e ∈ B)).card =
          B.card * (extensions s f).card := by
    rw [← sum_card_fiberwise_eq_card_filter (extensions s f) B (fun φ => φ e), mul_sum]
    have he' : e ∉ s := fun hs => Finset.disjoint_left.mp ht he hs
    rw [sum_congr rfl (fun b hb => extension_fiber_card s f e he' b
      (fun h => Finset.disjoint_left.mp hB hb h))]
    simp
  have hset : (extensions s f).filter (fun φ => ∃ e ∈ t, φ e ∈ B) =
      t.biUnion (fun e => (extensions s f).filter (fun φ => φ e ∈ B)) := by
    ext φ
    simp only [mem_filter, mem_biUnion]
    aesop
  rw [hset]
  calc
    _ ≤ (Fintype.card β - s.card) *
        ∑ e ∈ t, ((extensions s f).filter (fun φ => φ e ∈ B)).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = t.card * B.card * (extensions s f).card := by
      rw [mul_sum, sum_congr rfl one, sum_const, nsmul_eq_mul]
      simp [mul_assoc]

/-- Counting the injections in which a revealed item has a later group mate. -/
theorem extension_later_mate_card_le {M r : ℕ} (s t : Finset α)
    (f : α ↪ (Fin M × Fin r)) (i : α) (hi : i ∈ s) (ht : Disjoint t s) :
    (M*r - s.card) * ((extensions s f).filter
      (fun φ => ∃ e ∈ t, (φ e).1 = (φ i).1)).card ≤
        t.card * (r-1) * (extensions s f).card := by
  classical
  let G : Finset (Fin M × Fin r) := univ.image (fun v => ((f i).1, v))
  let B := G \ s.image f
  have hG : G.card = r := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    simp
  have hiG : f i ∈ G := mem_image.mpr ⟨(f i).2, mem_univ _, Prod.eta _⟩
  have hB : B.card ≤ r-1 := by
    have hb : B ⊆ G.erase (f i) := by
      intro b hb
      obtain ⟨hb, hnot⟩ := mem_sdiff.mp hb
      apply mem_erase.mpr
      refine ⟨?_, hb⟩
      intro h
      exact hnot (h ▸ mem_image.mpr ⟨i, hi, rfl⟩)
    exact (card_le_card hb).trans_eq (by rw [card_erase_of_mem hiG, hG])
  have heq : (extensions s f).filter (fun φ => ∃ e ∈ t, (φ e).1 = (φ i).1) =
      (extensions s f).filter (fun φ => ∃ e ∈ t, φ e ∈ B) := by
    apply filter_congr
    intro φ hφ
    have hφi := (mem_extensions s f φ).mp hφ i hi
    constructor
    · rintro ⟨e, he, hm⟩
      refine ⟨e, he, mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · apply mem_image.mpr
        exact ⟨(φ e).2, mem_univ _, Prod.ext (by simpa [hφi] using hm.symm) rfl⟩
      · exact extension_value_unseen s f φ e
          (fun hs => Finset.disjoint_left.mp ht he hs) hφ
    · rintro ⟨e, he, hmem⟩
      obtain ⟨v, _, hv⟩ := mem_image.mp (mem_sdiff.mp hmem).1
      exact ⟨e, he, by rw [hφi, ← hv]⟩
  rw [heq]
  have h := extension_hits_card_le s t f B ht sdiff_disjoint
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB))

/-- Averaging a fiberwise counting bound remains valid for nonnegative weights
chosen from the revealed history. This is the finite adaptive-conditioning step. -/
theorem predictable_counting_bound {Ω H : Type*} [Fintype Ω] [DecidableEq H]
    (hist : Ω → H) (weight : Ω → ℝ) (bad : Ω → Prop) [DecidablePred bad]
    (d c : ℝ) (hw : ∀ ω, 0 ≤ weight ω)
    (hpredictable : ∀ ω ω', hist ω = hist ω' → weight ω = weight ω')
    (hcount : ∀ ω,
      d * ((univ.filter (fun ω' => hist ω' = hist ω ∧ bad ω')).card : ℝ) ≤
        c * ((univ.filter (fun ω' => hist ω' = hist ω)).card : ℝ)) :
    d * ∑ ω, (if bad ω then weight ω else 0) ≤ c * ∑ ω, weight ω := by
  classical
  let histories := (univ : Finset Ω).image hist
  have hfiber (h : H) (hh : h ∈ histories) :
      d * ∑ ω ∈ univ.filter (fun ω => hist ω = h), (if bad ω then weight ω else 0) ≤
        c * ∑ ω ∈ univ.filter (fun ω => hist ω = h), weight ω := by
    obtain ⟨ω₀, _, rfl⟩ := mem_image.mp hh
    have hw' (ω : Ω) (hω : ω ∈ univ.filter (fun ω => hist ω = hist ω₀)) :
        weight ω = weight ω₀ := hpredictable ω ω₀ (mem_filter.mp hω).2
    have hbad : (∑ ω ∈ univ.filter (fun ω => hist ω = hist ω₀),
        if bad ω then weight ω else 0) =
        ((univ.filter (fun ω => hist ω = hist ω₀ ∧ bad ω)).card : ℝ) * weight ω₀ := by
      rw [← sum_filter]
      rw [sum_congr rfl (fun ω hω => hw' ω (mem_filter.mp hω).1)]
      simp [filter_filter]
    rw [hbad, sum_congr rfl hw', sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right (hcount ω₀) (hw ω₀)]
  have hsum (v : Ω → ℝ) :
      ∑ h ∈ histories, ∑ ω ∈ univ.filter (fun ω => hist ω = h), v ω = ∑ ω, v ω := by
    apply sum_fiberwise_of_maps_to
    intro ω _
    exact mem_image.mpr ⟨ω, mem_univ _, rfl⟩
  calc
    _ = ∑ h ∈ histories, d * ∑ ω ∈ univ.filter (fun ω => hist ω = h),
        (if bad ω then weight ω else 0) := by rw [← mul_sum, hsum]
    _ ≤ ∑ h ∈ histories, c * ∑ ω ∈ univ.filter (fun ω => hist ω = h), weight ω :=
      sum_le_sum hfiber
    _ = _ := by rw [← mul_sum, hsum]

end SubmodularSecretary.Hardness
end

/-! ## InjectionInclusion -/
section
/-! Exact finite inclusion counts for the offline half of sparse hardness. -/
namespace SubmodularSecretary.Hardness
open Finset
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def containing (B : Finset β) : Finset (α ↪ β) :=
  univ.filter (fun φ => B ⊆ univ.image φ)

omit [DecidableEq α] in
@[simp] theorem mem_containing (B : Finset β) (φ : α ↪ β) :
    φ ∈ containing B ↔ B ⊆ univ.image φ := by simp [containing]

omit [DecidableEq α] in
theorem containing_insert (B : Finset β) (b : β) :
    (containing (insert b B) : Finset (α ↪ β)) =
      (containing B : Finset (α ↪ β)).filter (fun (φ : α ↪ β) => b ∈ univ.image φ) := by
  ext φ
  simp [insert_subset_iff, and_comm]

omit [DecidableEq α] in
theorem swapTypes_mem_containing (B : Finset β) (b c : β)
    (hb : b ∉ B) (hc : c ∉ B) (φ : α ↪ β) (hφ : φ ∈ containing B) :
    swapTypes b c φ ∈ containing B := by
  rw [mem_containing] at hφ ⊢
  intro a ha
  obtain ⟨e, _, he⟩ := mem_image.mp (hφ ha)
  refine mem_image.mpr ⟨e, mem_univ _, ?_⟩
  rw [swapTypes_apply, he]
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ ha)) (fun h => hc (h ▸ ha))

omit [DecidableEq α] in
/-- When a specified set of types is already required, every further type has
the same number of containing injections. -/
theorem containing_insert_card_eq (B : Finset β) (b c : β) (hb : b ∉ B) (hc : c ∉ B) :
    (containing (insert b B) : Finset (α ↪ β)).card = (containing (insert c B) : Finset (α ↪ β)).card := by
  rw [containing_insert, containing_insert]
  apply card_nbij' (swapTypes b c) (swapTypes b c)
  · intro φ hφ
    obtain ⟨hφ, he⟩ := mem_filter.mp hφ
    obtain ⟨e, _, he⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨swapTypes_mem_containing B b c hb hc φ hφ,
      mem_image.mpr ⟨e, mem_univ _, ?_⟩⟩
    simp [he]
  · intro φ hφ
    obtain ⟨hφ, he⟩ := mem_filter.mp hφ
    obtain ⟨e, _, he⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨swapTypes_mem_containing B b c hb hc φ hφ,
      mem_image.mpr ⟨e, mem_univ _, ?_⟩⟩
    simp [he]
  · intro φ _; exact swapTypes_involutive b c φ
  · intro φ _; exact swapTypes_involutive b c φ

omit [DecidableEq α] in
/-- The exact recurrence for the probability that a specified collection of
latent types is realized. It holds even when too many types are required. -/
theorem containing_insert_card (B : Finset β) (b : β) (hb : b ∉ B) :
    (Fintype.card β-B.card) * (containing (insert b B) : Finset (α ↪ β)).card =
      (Fintype.card α-B.card) * (containing B : Finset (α ↪ β)).card := by
  classical
  let unused := univ \ B
  have hsum : (∑ c ∈ unused, (containing (insert c B) : Finset (α ↪ β)).card) =
      ∑ φ ∈ (containing B : Finset (α ↪ β)), (univ.image φ \ B).card := by
    simp_rw [containing_insert, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro φ hφ
    have heq : unused.filter (fun c => c ∈ univ.image φ) = univ.image φ \ B := by
      ext c
      simp only [unused, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [← sum_filter, heq]
  have hleft : (∑ c ∈ unused, (containing (insert c B) : Finset (α ↪ β)).card) =
      (Fintype.card β-B.card) * (containing (insert b B) : Finset (α ↪ β)).card := by
    rw [sum_congr rfl (fun c hc => containing_insert_card_eq B c b (mem_sdiff.mp hc).2 hb)]
    simp [card_sdiff_of_subset]
  have hright : (∑ φ ∈ (containing B : Finset (α ↪ β)), (univ.image φ \ B).card) =
      (Fintype.card α-B.card) * (containing B : Finset (α ↪ β)).card := by
    have hc (φ : α ↪ β) (hφ : φ ∈ containing B) :
        (univ.image φ \ B).card = Fintype.card α-B.card := by
      rw [card_sdiff_of_subset ((mem_containing B φ).mp hφ),
        card_image_of_injective _ φ.injective, card_univ]
    rw [sum_congr rfl hc]
    simp [mul_comm]
  rw [hleft, hright] at hsum
  exact hsum

/-- Probability that a fixed set of t types is realized by a uniform injection.
Natural subtraction deliberately covers t > m without special cases. -/
noncomputable def inclusionProb (m U t : ℕ) : ℝ :=
  ∏ a ∈ range t, ((m-a : ℕ) : ℝ) / (U-a : ℕ)

theorem inclusionProb_succ (m U t : ℕ) :
    inclusionProb m U (t+1) = inclusionProb m U t * ((m-t : ℕ) : ℝ) / (U-t : ℕ) := by
  unfold inclusionProb
  rw [prod_range_succ]
  ring

omit [DecidableEq α] in
/-- Exact count of injections containing a specified finite set of types. -/
theorem containing_card (B : Finset β) :
    ((containing B : Finset (α ↪ β)).card : ℝ) =
      Fintype.card (α ↪ β) * inclusionProb (Fintype.card α) (Fintype.card β) B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [containing, inclusionProb]
  | @insert b B hb ih =>
    have hc := containing_insert_card (α := α) B b hb
    have hsize : B.card < Fintype.card β := by
      have h := card_le_univ (insert b B)
      rw [card_insert_of_notMem hb] at h
      omega
    have hd : (0 : ℝ) < (Fintype.card β-B.card : ℕ) := by
      exact_mod_cast Nat.sub_pos_of_lt hsize
    have hc' : ((Fintype.card β-B.card : ℕ) : ℝ) *
        ((containing (insert b B) : Finset (α ↪ β)).card : ℝ) =
        ((Fintype.card α-B.card : ℕ) : ℝ) *
          ((containing B : Finset (α ↪ β)).card : ℝ) := by exact_mod_cast hc
    have hratio : ((containing (insert b B) : Finset (α ↪ β)).card : ℝ) =
        ((Fintype.card α-B.card : ℕ) : ℝ) *
          ((containing B : Finset (α ↪ β)).card : ℝ) / (Fintype.card β-B.card : ℕ) := by
      apply (eq_div_iff hd.ne').mpr
      nlinarith [hc']
    rw [hratio, ih, card_insert_of_notMem hb, inclusionProb_succ]
    ring

theorem inclusionProb_nonneg (m U t : ℕ) : 0 ≤ inclusionProb m U t := by
  unfold inclusionProb
  exact prod_nonneg (fun _ _ => by positivity)

/-- Drawing without replacement decreases the probability of a further success. -/
theorem inclusion_fraction_antitone (m U a b : ℕ) (hm : m ≤ U) (hab : a ≤ b)
    (hb : b < U) :
    ((m-b : ℕ) : ℝ) / (U-b : ℕ) ≤ ((m-a : ℕ) : ℝ) / (U-a : ℕ) := by
  by_cases hbm : b ≤ m
  · have ham := hab.trans hbm
    have haU := hab.trans_lt hb
    rw [Nat.cast_sub hbm, Nat.cast_sub ham, Nat.cast_sub hb.le, Nat.cast_sub haU.le]
    apply (div_le_div_iff₀ (by
      have : (b : ℝ) < U := by exact_mod_cast hb
      linarith)
      (by
      have : (a : ℝ) < U := by exact_mod_cast haU
      linarith)).mpr
    have hprod : (0 : ℝ) ≤ ((U : ℝ)-m) * ((b : ℝ)-a) :=
      mul_nonneg (by
        have : (m : ℝ) ≤ U := by exact_mod_cast hm
        linarith)
        (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        linarith)
    nlinarith
  · have hzero : m-b = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hbm)
    simp only [hzero, Nat.cast_zero, zero_div]
    positivity

/-- Negative correlation for two disjoint prescribed type sets. -/
theorem inclusionProb_add_le_mul (m U a b : ℕ) (hm : m ≤ U) (hab : a+b ≤ U) :
    inclusionProb m U (a+b) ≤ inclusionProb m U a * inclusionProb m U b := by
  unfold inclusionProb
  rw [prod_range_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro j hj
  have hjb := mem_range.mp hj
  apply inclusion_fraction_antitone m U j (a+j) hm (by omega) (by omega)

/-- Uniform lower bound on the probability of a prescribed complete group. -/
theorem inclusionProb_lower (m U t : ℕ) (ht : t ≤ m) (hm : m ≤ U) (hU : 0 < U) :
    (((m-t+1 : ℕ) : ℝ) / U)^t ≤ inclusionProb m U t := by
  unfold inclusionProb
  have heq : (((m-t+1 : ℕ) : ℝ) / U)^t =
      ∏ _a ∈ range t, (((m-t+1 : ℕ) : ℝ) / U) := by simp [div_pow]
  rw [heq]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro a ha
  have hat := mem_range.mp ha
  have haU : a < U := hat.trans_le (ht.trans hm)
  have hden : (0 : ℝ) < (U-a : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt haU
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  apply (div_le_div_iff₀ hU' hden).mpr
  have hn : m-t+1 ≤ m-a := by omega
  have hn' : ((m-t+1 : ℕ) : ℝ) ≤ (m-a : ℕ) := by exact_mod_cast hn
  have hd' : ((U-a : ℕ) : ℝ) ≤ U := by exact_mod_cast Nat.sub_le U a
  nlinarith [mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (m-t+1)),
    mul_le_mul_of_nonneg_right hn' hU'.le]

theorem inclusionProb_pos (m U t : ℕ) (htm : t ≤ m) (htU : t ≤ U) :
    0 < inclusionProb m U t := by
  apply prod_pos
  intro a ha
  have hat := mem_range.mp ha
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt (hat.trans_le htm))
    (by exact_mod_cast Nat.sub_pos_of_lt (hat.trans_le htU))

end SubmodularSecretary.Hardness
end

/-! ## SparseConstruction -/
section
/-! The single-block probability-coverage instance on r^M universe points.
Latent types are not arrivals. Only n fixed labels form the ground set. -/
namespace SubmodularSecretary.Hardness
open Finset

abbrev SparseUniverse (r M : ℕ) := Fin M → Fin r

noncomputable def sparseCovers (n r M : ℕ) (φ : Fin n → Fin M × Fin r)
    (e : Fin n) : Finset (Fin (Fintype.card (SparseUniverse r M))) :=
  univ.filter (fun u => (Fintype.equivFin (SparseUniverse r M)).symm u (φ e).1 = (φ e).2)

noncomputable def sparseObjective (n r M : ℕ) (φ : Fin n → Fin M × Fin r) : Objective n :=
  fun S => ∑ _u ∈ S.biUnion (sparseCovers n r M φ), (1 : ℝ) / (r : ℝ)^M

theorem sparseObjective_coverage (n r M : ℕ) (φ : Fin n → Fin M × Fin r) :
    Coverage (sparseObjective n r M φ) := by
  refine ⟨Fintype.card (SparseUniverse r M), fun _ => 1/(r : ℝ)^M,
    sparseCovers n r M φ, fun _ => by positivity, fun _ => rfl⟩

theorem sparseObjective_properties (n r M : ℕ) (φ : Fin n → Fin M × Fin r) :
    Normalized (sparseObjective n r M φ) ∧ Nonnegative (sparseObjective n r M φ) ∧
    MonotoneObjective (sparseObjective n r M φ) ∧ Submodular (sparseObjective n r M φ) :=
  coverage_properties (sparseObjective_coverage n r M φ)

/-- A complete latent group covers every universe point. -/
theorem complete_group_covers (n r M : ℕ) (φ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) (g : Fin M)
    (hcomplete : ∀ v : Fin r, ∃ e ∈ S, φ e = (g,v)) :
    S.biUnion (sparseCovers n r M φ) = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨e, he, hφ⟩ := hcomplete ((Fintype.equivFin (SparseUniverse r M)).symm u g)
  apply mem_biUnion.mpr
  refine ⟨e, he, ?_⟩
  simp [sparseCovers, hφ]

/-- A block containing a complete group has value one. -/
theorem complete_group_value (n r M : ℕ) (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (S : Finset (Fin n)) (g : Fin M)
    (hcomplete : ∀ v : Fin r, ∃ e ∈ S, φ e = (g,v)) :
    sparseObjective n r M φ S = 1 := by
  unfold sparseObjective
  rw [complete_group_covers n r M φ S g hcomplete]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : Fintype.card (SparseUniverse r M) = r^M := by
    simp [SparseUniverse]
  rw [hc, Nat.cast_pow]
  have h : (r : ℝ)^M ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hr)
  field_simp

/-- Every block value is at most one, regardless of the chosen set size. -/
theorem sparseObjective_le_one (n r M : ℕ) (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (S : Finset (Fin n)) :
    sparseObjective n r M φ S ≤ 1 := by
  unfold sparseObjective
  have h : ∑ _u ∈ S.biUnion (sparseCovers n r M φ), (1 : ℝ)/(r : ℝ)^M ≤
      ∑ _u : Fin (Fintype.card (SparseUniverse r M)), (1 : ℝ)/(r : ℝ)^M :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hc : Fintype.card (SparseUniverse r M) = r^M := by simp [SparseUniverse]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc, Nat.cast_pow] at h
  have hn : (r : ℝ)^M ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.ne_of_gt hr)
  simpa [hn] using h

end SubmodularSecretary.Hardness

namespace SubmodularSecretary.Hardness
open Finset

/-- A complete group can be selected using at most r actual ground labels. -/
theorem complete_group_feasible (n r M : ℕ) (φ : Fin n → Fin M × Fin r)
    (g : Fin M) (h : ∀ v : Fin r, ∃ e : Fin n, φ e = (g,v)) :
    ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ v : Fin r, ∃ e ∈ S, φ e = (g,v) := by
  classical
  choose item hitem using h
  refine ⟨univ.image item, ?_, ?_⟩
  · exact (card_image_le).trans (by simp)
  · intro v
    exact ⟨item v, mem_image.mpr ⟨v, mem_univ _, rfl⟩, hitem v⟩

/-- Every successful single-block instance has OPT=1, as required for fixed-k
hardness extraction. No random-instance assertion is used here. -/
theorem complete_group_optimum (n r M k : ℕ) (hr : 0 < r) (hrk : r ≤ k)
    (φ : Fin n → Fin M × Fin r) (g : Fin M)
    (h : ∀ v : Fin r, ∃ e : Fin n, φ e = (g,v)) :
    optimum k (sparseObjective n r M φ) = 1 := by
  obtain ⟨S, hS, hc⟩ := complete_group_feasible n r M φ g h
  have hv := complete_group_value n r M hr φ S g hc
  apply le_antisymm
  · unfold optimum
    apply Finset.sup'_le
    intro S _
    exact sparseObjective_le_one n r M hr φ S
  · simpa [hv] using le_optimum k (sparseObjective n r M φ) S (hS.trans hrk)

end SubmodularSecretary.Hardness
end

/-! ## OfflineCounting -/
section
/-! First and second moments of complete groups in the finite injection space. -/
namespace SubmodularSecretary.Hardness
open Finset

noncomputable def groupTypes {M : ℕ} (r : ℕ) (g : Fin M) : Finset (Fin M × Fin r) :=
  univ.image (fun v => (g,v))

@[simp] theorem groupTypes_card {M r : ℕ} (g : Fin M) : (groupTypes r g).card = r := by
  rw [groupTypes, card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

theorem groupTypes_disjoint {M r : ℕ} {g h : Fin M} (hne : g ≠ h) :
    Disjoint (groupTypes r g) (groupTypes r h) := by
  apply disjoint_left.mpr
  intro v hg hh
  obtain ⟨a, _, ha⟩ := mem_image.mp hg
  obtain ⟨b, _, hb⟩ := mem_image.mp hh
  exact hne (Prod.mk.inj (ha.trans hb.symm)).1

noncomputable def completeIndicator {n M r : ℕ} (φ : Fin n ↪ (Fin M × Fin r))
    (g : Fin M) : ℝ := if groupTypes r g ⊆ univ.image φ then 1 else 0

noncomputable def completeCount {n M r : ℕ} (φ : Fin n ↪ (Fin M × Fin r)) : ℝ :=
  ∑ g, completeIndicator φ g

theorem completeIndicator_nonneg {n M r : ℕ} (φ : Fin n ↪ (Fin M × Fin r)) (g : Fin M) :
    0 ≤ completeIndicator φ g := by unfold completeIndicator; split_ifs <;> norm_num

theorem completeCount_nonneg {n M r : ℕ} (φ : Fin n ↪ (Fin M × Fin r)) :
    0 ≤ completeCount φ := sum_nonneg (fun g _ => completeIndicator_nonneg φ g)

theorem completeIndicator_sum {n M r : ℕ} (g : Fin M) :
    (∑ φ : Fin n ↪ (Fin M × Fin r), completeIndicator φ g) =
      Fintype.card (Fin n ↪ (Fin M × Fin r)) * inclusionProb n (M*r) r := by
  have heq : (∑ φ : Fin n ↪ (Fin M × Fin r), completeIndicator φ g) =
      ((containing (groupTypes r g) : Finset (Fin n ↪ (Fin M × Fin r))).card : ℝ) := by
    simp [completeIndicator, containing]
  rw [heq, containing_card, groupTypes_card]
  simp

theorem completeCount_sum {n M r : ℕ} :
    (∑ φ : Fin n ↪ (Fin M × Fin r), completeCount φ) =
      Fintype.card (Fin n ↪ (Fin M × Fin r)) * (M * inclusionProb n (M*r) r) := by
  unfold completeCount
  rw [sum_comm]
  simp_rw [completeIndicator_sum]
  simp
  ring

/-- Different complete-group indicators are negatively correlated. -/
theorem completeIndicator_pair_le {n M r : ℕ} (hn : n ≤ M*r) (hM : 2 ≤ M)
    (g h : Fin M) :
    (∑ φ : Fin n ↪ (Fin M × Fin r), completeIndicator φ g * completeIndicator φ h) ≤
      Fintype.card (Fin n ↪ (Fin M × Fin r)) * (inclusionProb n (M*r) r)^2 +
        if g = h then Fintype.card (Fin n ↪ (Fin M × Fin r)) * inclusionProb n (M*r) r else 0 := by
  classical
  by_cases hgh : g = h
  · subst h
    have heq (φ : Fin n ↪ (Fin M × Fin r)) :
        completeIndicator φ g * completeIndicator φ g = completeIndicator φ g := by
      unfold completeIndicator
      split_ifs <;> norm_num
    simp_rw [heq]
    rw [completeIndicator_sum]
    simp only [ite_true]
    have : 0 ≤ (Fintype.card (Fin n ↪ (Fin M × Fin r)) : ℝ) * (inclusionProb n (M*r) r)^2 := by positivity
    linarith
  · have heq (φ : Fin n ↪ (Fin M × Fin r)) :
        completeIndicator φ g * completeIndicator φ h =
          if groupTypes r g ∪ groupTypes r h ⊆ univ.image φ then (1 : ℝ) else 0 := by
      simp only [completeIndicator, union_subset_iff]
      split_ifs <;> simp_all
    simp_rw [heq]
    have hsum : (∑ φ : Fin n ↪ (Fin M × Fin r),
        if groupTypes r g ∪ groupTypes r h ⊆ univ.image φ then (1 : ℝ) else 0) =
        ((containing (groupTypes r g ∪ groupTypes r h) : Finset (Fin n ↪ (Fin M × Fin r))).card : ℝ) := by
      simp [containing]
    rw [hsum, containing_card, card_union_of_disjoint (groupTypes_disjoint hgh)]
    simp only [groupTypes_card, Fintype.card_prod, Fintype.card_fin, hgh, ite_false, add_zero]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa [pow_two] using inclusionProb_add_le_mul n (M*r) r r hn
      (by have := Nat.mul_le_mul_right r hM; omega)

/-- The second-moment estimate, still as finite raw sums. -/
theorem completeCount_second_moment {n M r : ℕ} (hn : n ≤ M*r) (hM : 2 ≤ M) :
    (∑ φ : Fin n ↪ (Fin M × Fin r), (completeCount φ)^2) ≤
      Fintype.card (Fin n ↪ (Fin M × Fin r)) * (M * inclusionProb n (M*r) r)^2 +
      Fintype.card (Fin n ↪ (Fin M × Fin r)) * (M * inclusionProb n (M*r) r) := by
  classical
  have heq : (∑ φ : Fin n ↪ (Fin M × Fin r), (completeCount φ)^2) =
      ∑ g : Fin M, ∑ h : Fin M, ∑ φ : Fin n ↪ (Fin M × Fin r),
        completeIndicator φ g * completeIndicator φ h := by
    simp only [completeCount, pow_two, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sum_comm]
  rw [heq]
  calc
    _ ≤ ∑ g : Fin M, ∑ h : Fin M,
        ((Fintype.card (Fin n ↪ (Fin M × Fin r)) : ℝ) * (inclusionProb n (M*r) r)^2 +
          if g = h then Fintype.card (Fin n ↪ (Fin M × Fin r)) * inclusionProb n (M*r) r else 0) :=
      sum_le_sum (fun g _ => sum_le_sum (fun h _ => completeIndicator_pair_le hn hM g h))
    _ = _ := by simp [sum_add_distrib]; ring

theorem completeCount_pos_iff {n M r : ℕ} (φ : Fin n ↪ (Fin M × Fin r)) :
    0 < completeCount φ ↔ ∃ g : Fin M, groupTypes r g ⊆ univ.image φ := by
  classical
  rw [completeCount, sum_pos_iff_of_nonneg (fun g _ => completeIndicator_nonneg φ g)]
  simp only [mem_univ, true_and]
  apply exists_congr
  intro g
  unfold completeIndicator
  split_ifs <;> simp_all

/-- A successful sampled block really has a feasible complete group on the
fixed ground labels, and therefore optimum one. -/
theorem completeCount_optimum {n M r k : ℕ} (hr : 0 < r) (hrk : r ≤ k)
    (φ : Fin n ↪ (Fin M × Fin r)) (hφ : 0 < completeCount φ) :
    optimum k (sparseObjective n r M φ) = 1 := by
  obtain ⟨g, hg⟩ := (completeCount_pos_iff φ).mp hφ
  apply complete_group_optimum n r M k hr hrk φ g
  intro v
  obtain ⟨e, _, he⟩ := mem_image.mp (hg (mem_image.mpr ⟨v, mem_univ _, rfl⟩))
  exact ⟨e, he⟩

/-- Cauchy--Schwarz gives the paper's success probability χ/(1+χ). -/
theorem complete_group_probability {n M r : ℕ} (_hr : 0 < r) (hrn : r ≤ n)
    (hn : n ≤ M*r) (hM : 2 ≤ M) :
    (M * inclusionProb n (M*r) r) / (1 + M * inclusionProb n (M*r) r) ≤
      ((univ.filter (fun φ : Fin n ↪ (Fin M × Fin r) => 0 < completeCount φ)).card : ℝ) /
        Fintype.card (Fin n ↪ (Fin M × Fin r)) := by
  classical
  have : Nonempty (Fin n ↪ (Fin M × Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have hN : (0 : ℝ) < Fintype.card (Fin n ↪ (Fin M × Fin r)) := by
    exact_mod_cast Fintype.card_pos
  have hq := inclusionProb_pos n (M*r) r hrn (hrn.trans hn)
  have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hS : 0 < ∑ φ : Fin n ↪ (Fin M × Fin r), completeCount φ := by
    rw [completeCount_sum]
    positivity
  have hQ : (∑ φ : Fin n ↪ (Fin M × Fin r), (completeCount φ)^2) ≤
      (∑ φ : Fin n ↪ (Fin M × Fin r), completeCount φ)^2 /
        Fintype.card (Fin n ↪ (Fin M × Fin r)) +
      ∑ φ : Fin n ↪ (Fin M × Fin r), completeCount φ := by
    rw [completeCount_sum]
    convert completeCount_second_moment hn hM using 1 <;> field_simp
  have h := second_moment_support completeCount completeCount_nonneg hS hQ
  rw [completeCount_sum] at h
  convert h using 1 <;> field_simp

end SubmodularSecretary.Hardness
end

/-! ## SparseValue -/
section
/-! Exact finite coverage counts for the sparse-group construction. -/
namespace SubmodularSecretary.Hardness
open Finset

noncomputable def selectedValues {n r M : ℕ} (φ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) (g : Fin M) : Finset (Fin r) :=
  (S.filter (fun e => (φ e).1 = g)).image (fun e => (φ e).2)

noncomputable def rawCovered {n r M : ℕ} (φ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) : Finset (SparseUniverse r M) :=
  univ.filter (fun u => ∃ e ∈ S, u (φ e).1 = (φ e).2)

theorem sparseObjective_card {n r M : ℕ} (φ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) :
    sparseObjective n r M φ S = (rawCovered φ S).card / (r : ℝ)^M := by
  classical
  have heq : S.biUnion (sparseCovers n r M φ) =
      (rawCovered φ S).map (Fintype.equivFin (SparseUniverse r M)).toEmbedding := by
    ext u
    simp [sparseCovers, rawCovered]
  simp [sparseObjective, heq, div_eq_mul_inv]

theorem uncovered_product {n r M : ℕ} (φ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) :
    (univ \ rawCovered φ S).card = ∏ g : Fin M, (r-(selectedValues φ S g).card) := by
  classical
  have heq : univ \ rawCovered φ S =
      Fintype.piFinset (fun g => univ \ selectedValues φ S g) := by
    ext u
    simp only [mem_sdiff, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h g hg
      obtain ⟨e, he, hv⟩ := mem_image.mp hg
      obtain ⟨he, hg⟩ := mem_filter.mp he
      apply h
      apply mem_filter.mpr
      exact ⟨mem_univ _, e, he, by simpa [hg] using hv.symm⟩
    · intro h hu
      obtain ⟨_, e, he, hv⟩ := mem_filter.mp hu
      apply h (φ e).1
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, rfl⟩, hv.symm⟩
  rw [heq, Fintype.card_piFinset]
  apply prod_congr rfl
  intro g _
  simp [card_sdiff_of_subset (subset_univ _)]

/-- The product formula is a count of uncovered points, not an independence
assumption about the online algorithm. -/
theorem sparseObjective_product {n r M : ℕ} (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (S : Finset (Fin n)) :
    sparseObjective n r M φ S =
      1 - ∏ g : Fin M, (1 - (selectedValues φ S g).card / (r : ℝ)) := by
  classical
  have hc : (rawCovered φ S).card + (univ \ rawCovered φ S).card = r^M := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have hle := card_le_card (subset_univ (rawCovered φ S))
    simp only [card_univ] at hle
    rw [Nat.add_sub_of_le hle]
    simp [SparseUniverse]
  rw [uncovered_product] at hc
  have hc' : ((rawCovered φ S).card : ℝ) +
      ∏ g : Fin M, ((r : ℝ) - (selectedValues φ S g).card) = (r : ℝ)^M := by
    have hn (g : Fin M) : (selectedValues φ S g).card ≤ r :=
      (card_le_card (subset_univ _)).trans_eq (by simp)
    have hc' := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at hc'
    simpa only [Nat.cast_sub (hn _)] using hc' 
  have hp : (∏ g : Fin M, (1 - (selectedValues φ S g).card / (r : ℝ))) =
      (∏ g : Fin M, ((r : ℝ) - (selectedValues φ S g).card)) / (r : ℝ)^M := by
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have he (g : Fin M) : 1 - (selectedValues φ S g).card / (r : ℝ) =
        ((r : ℝ) - (selectedValues φ S g).card) / r := by
      rw [sub_div, div_self hr']
    simp_rw [he]
    rw [prod_div_distrib]
    simp
  rw [sparseObjective_card, hp]
  have hn : (r : ℝ)^M ≠ 0 := by positivity
  field_simp
  linarith

/-- One selected element per group has exactly the benchmark coverage. -/
theorem distinct_groups_value {n r M : ℕ} (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (S : Finset (Fin n))
    (hinj : Set.InjOn (fun e => (φ e).1) S) :
    sparseObjective n r M φ S = 1 - (1-1/(r : ℝ))^S.card := by
  classical
  let G := S.image (fun e => (φ e).1)
  have hc (g : Fin M) : (selectedValues φ S g).card = if g ∈ G then 1 else 0 := by
    by_cases hg : g ∈ G
    · obtain ⟨e, he, heg⟩ := mem_image.mp hg
      have hf : S.filter (fun a => (φ a).1 = g) = {e} := by
        ext a
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨ha, hag⟩; exact hinj ha he (hag.trans heg.symm)
        · rintro rfl; exact ⟨he, heg⟩
      simp [selectedValues, hf, hg]
    · have hf : S.filter (fun a => (φ a).1 = g) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro a ha hag
        exact hg (mem_image.mpr ⟨a, ha, hag⟩)
      simp [selectedValues, hf, hg]
  rw [sparseObjective_product hr]
  have hp : (∏ g : Fin M, (1 - (selectedValues φ S g).card / (r : ℝ))) =
      ∏ g : Fin M, if g ∈ G then (1-1/(r : ℝ)) else 1 := by
    apply prod_congr rfl
    intro g _
    rw [hc]
    split_ifs <;> norm_num
  rw [hp, prod_ite_mem_eq, prod_const]
  rw [show G.card = S.card from card_image_of_injOn hinj]

/-- In particular every singleton has value 1/r. -/
theorem sparse_singleton_value {n r M : ℕ} (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (e : Fin n) :
    sparseObjective n r M φ {e} = 1/(r : ℝ) := by
  rw [distinct_groups_value hr φ {e} (by
    intro a ha b hb _
    have ha' : a = e := mem_singleton.mp ha
    have hb' : b = e := mem_singleton.mp hb
    exact ha'.trans hb'.symm)]
  simp

end SubmodularSecretary.Hardness
end

/-! ## OnlineCounting -/
section
/-! Finite averaging of the later-mate bound over adaptive decisions. -/
namespace SubmodularSecretary.Hardness
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The revealed type vector, with no information about other coordinates. -/
def prefixView {β : Type*} (s : Finset α) (φ : α ↪ β) : s → β :=
  fun a => φ a.val

theorem prefixView_eq_iff {β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (φ f : α ↪ β) :
    prefixView s φ = prefixView s f ↔ φ ∈ extensions s f := by
  rw [mem_extensions]
  constructor
  · intro h a ha; exact congrFun h ⟨a, ha⟩
  · intro h; funext a; exact h a.val a.property

/-- The finite coupling for an adaptive acceptance: any nonnegative selection
weight determined by the revealed types obeys the later-mate bound. -/
theorem predictable_later_mate_bound {M r : ℕ} (s t : Finset α) (i : α)
    (hi : i ∈ s) (ht : Disjoint t s) (hs : s.card < M*r)
    (a : (α ↪ (Fin M × Fin r)) → ℝ) (ha : ∀ φ, 0 ≤ a φ)
    (hp : ∀ φ ψ, (∀ e ∈ s, φ e = ψ e) → a φ = a ψ)
    (ρ : ℝ) (hρ : (t.card : ℝ) * (r-1 : ℕ) ≤ ρ * (M*r-s.card : ℕ)) :
    (∑ φ, if ∃ e ∈ t, (φ e).1 = (φ i).1 then a φ else 0) ≤ ρ * ∑ φ, a φ := by
  classical
  let bad (φ : α ↪ (Fin M × Fin r)) := ∃ e ∈ t, (φ e).1 = (φ i).1
  have hc := predictable_counting_bound (prefixView s) a bad
    (M*r-s.card : ℕ) (t.card * (r-1) : ℕ) ha
    (fun φ ψ h => hp φ ψ ((mem_extensions s ψ φ).mp ((prefixView_eq_iff s φ ψ).mp h)))
  have hc' : (M*r-s.card : ℕ) * ∑ φ, (if bad φ then a φ else 0) ≤
      (t.card * (r-1) : ℕ) * ∑ φ, a φ := by
    apply hc
    intro φ
    have h := extension_later_mate_card_le s t φ i hi ht
    have hcast : ((M*r-s.card : ℕ) : ℝ) *
        (((extensions s φ).filter bad).card : ℝ) ≤
        ((t.card * (r-1) : ℕ) : ℝ) * ((extensions s φ).card : ℝ) := by
      exact_mod_cast h
    have heq : univ.filter (fun ψ => prefixView s ψ = prefixView s φ) = extensions s φ := by
      ext ψ
      simp only [mem_filter, mem_univ, true_and, prefixView_eq_iff]
    rw [← filter_filter, heq]
    exact hcast
  have hd : (0 : ℝ) < (M*r-s.card : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hs
  have ha' : 0 ≤ ∑ φ, a φ := sum_nonneg (fun φ _ => ha φ)
  have hmul := mul_le_mul_of_nonneg_right hρ ha'
  simp only [Nat.cast_mul] at hc'
  apply (mul_le_mul_iff_right₀ hd).mp
  dsimp [bad] at hc'
  nlinarith

/-- The prefix-independent probability used in Section 6. It follows from the
monotonicity of the sampling-without-replacement fraction. -/
theorem prefix_mate_fraction (m U r x : ℕ) (hx : 1 ≤ x) (hxm : x ≤ m)
    (hmU : m < U) :
    ((m-x : ℕ) : ℝ) * (r-1 : ℕ) ≤
      (((r-1 : ℕ) : ℝ) * (m-1 : ℕ) / (U-1 : ℕ)) * (U-x : ℕ) := by
  have hm : 1 ≤ m := hx.trans hxm
  have hU : 1 ≤ U := hm.trans hmU.le
  have hxU : x < U := hxm.trans_lt hmU
  have h := future_fraction (m : ℝ) U x (by exact_mod_cast hmU.le)
    (by exact_mod_cast hx) (by exact_mod_cast hxU)
  have hd : (0 : ℝ) < (U : ℝ)-x := by
    have : (x : ℝ) < U := by exact_mod_cast hxU
    linarith
  have h' := (div_le_iff₀ hd).mp h
  rw [Nat.cast_sub hxm, Nat.cast_sub hm, Nat.cast_sub hU, Nat.cast_sub hxU.le]
  have hr : (0 : ℝ) ≤ (r-1 : ℕ) := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h' hr
  convert this using 1 <;> push_cast <;> ring

/-- An item has a later mate even if the algorithm does not select that mate. -/
def LaterMate {M r : ℕ} (pos : α → ℕ) (φ : α ↪ (Fin M × Fin r)) (i : α) : Prop :=
  ∃ e, pos i < pos e ∧ (φ e).1 = (φ i).1

instance laterMateDecidable {M r : ℕ} (pos : α → ℕ) (φ : α ↪ (Fin M × Fin r)) (i : α) :
    Decidable (LaterMate pos φ i) := by
  unfold LaterMate
  infer_instance

/-- Total expected number of selected items with a later mate, in raw finite
sums. This allows all correlations introduced by adaptive choices. -/
theorem selected_later_mates_le_selected {M r : ℕ} (pos : α → ℕ)
    (hsize : Fintype.card α < M*r)
    (A : (α ↪ (Fin M × Fin r)) → Finset α)
    (hp : ∀ i φ ψ, (∀ e, pos e ≤ pos i → φ e = ψ e) →
      (i ∈ A φ ↔ i ∈ A ψ)) :
    (∑ φ, (((A φ).filter (LaterMate pos φ)).card : ℝ)) ≤
      (((r-1 : ℕ) : ℝ) * (Fintype.card α-1 : ℕ) / (M*r-1 : ℕ)) *
        ∑ φ : α ↪ (Fin M × Fin r), ((A φ).card : ℝ) := by
  classical
  let ρ : ℝ := ((r-1 : ℕ) : ℝ) * (Fintype.card α-1 : ℕ) / (M*r-1 : ℕ)
  have one (i : α) :
      (∑ φ : α ↪ (Fin M × Fin r), if LaterMate pos φ i then
        (if i ∈ A φ then (1 : ℝ) else 0) else 0) ≤
        ρ * ∑ φ : α ↪ (Fin M × Fin r), if i ∈ A φ then (1 : ℝ) else 0 := by
    let s : Finset α := univ.filter (fun e => pos e ≤ pos i)
    let t : Finset α := univ \ s
    have hi : i ∈ s := by simp [s]
    have hs : s.card ≤ Fintype.card α := card_le_univ _
    have ht : t.card = Fintype.card α-s.card := by simp [t, card_sdiff_of_subset]
    have hc := predictable_later_mate_bound s t i hi sdiff_disjoint (hs.trans_lt hsize)
      (fun φ => if i ∈ A φ then (1 : ℝ) else 0)
      (fun φ => by split_ifs <;> norm_num)
      (fun φ ψ h => by simp only [hp i φ ψ (fun e he => h e (by simp [s, he]))])
      ρ
    have hparam : (t.card : ℝ) * (r-1 : ℕ) ≤ ρ * (M*r-s.card : ℕ) := by
      rw [ht]
      exact prefix_mate_fraction (Fintype.card α) (M*r) r s.card
        (card_pos.mpr ⟨i, hi⟩) hs hsize
    have hc' := hc hparam
    simpa only [t, s, mem_sdiff, mem_univ, mem_filter, true_and, not_le,
      LaterMate] using hc'
  have htotal := sum_le_sum (fun i (_ : i ∈ (univ : Finset α)) => one i)
  rw [← mul_sum, sum_comm] at htotal
  have left (φ : α ↪ (Fin M × Fin r)) :
      (∑ i, if LaterMate pos φ i then (if i ∈ A φ then (1 : ℝ) else 0) else 0) =
        (((A φ).filter (LaterMate pos φ)).card : ℝ) := by
    simp only [← ite_and]
    simpa [and_comm] using
      (show (∑ i : α, if i ∈ A φ ∧ LaterMate pos φ i then (1 : ℝ) else 0) =
        (((A φ).filter (LaterMate pos φ)).card : ℝ) by simp [← mem_filter])
  simp_rw [left] at htotal
  have right : (∑ i : α, ∑ φ : α ↪ (Fin M × Fin r), if i ∈ A φ then (1 : ℝ) else 0) =
      ∑ φ : α ↪ (Fin M × Fin r), ((A φ).card : ℝ) := by
    rw [sum_comm]
    simp
  rw [right] at htotal
  exact htotal

/-- Apply the hard cardinality cap to the stronger selection-count estimate. -/
theorem selected_later_mates_bound {M r k : ℕ} (pos : α → ℕ)
    (hsize : Fintype.card α < M*r)
    (A : (α ↪ (Fin M × Fin r)) → Finset α)
    (hcap : ∀ φ, (A φ).card ≤ k)
    (hp : ∀ i φ ψ, (∀ e, pos e ≤ pos i → φ e = ψ e) →
      (i ∈ A φ ↔ i ∈ A ψ)) :
    (∑ φ, (((A φ).filter (LaterMate pos φ)).card : ℝ)) ≤
      (((r-1 : ℕ) : ℝ) * (Fintype.card α-1 : ℕ) / (M*r-1 : ℕ)) *
        k * Fintype.card (α ↪ (Fin M × Fin r)) := by
  have h := selected_later_mates_le_selected pos hsize A hp
  have hsum : (∑ φ : α ↪ (Fin M × Fin r), ((A φ).card : ℝ)) ≤
      (k : ℝ) * Fintype.card (α ↪ (Fin M × Fin r)) := by
    calc
      _ ≤ ∑ _φ : α ↪ (Fin M × Fin r), (k : ℝ) :=
        sum_le_sum (fun φ _ => by exact_mod_cast hcap φ)
      _ = _ := by simp [mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hsum
    (show (0 : ℝ) ≤ ((r-1 : ℕ) : ℝ) * (Fintype.card α-1 : ℕ) / (M*r-1 : ℕ) by positivity)
  exact h.trans (by simpa only [mul_assoc] using hmul)

omit [Fintype α] [DecidableEq α] in
/-- After removing selected elements with later mates, group coordinates are
pairwise distinct. This is pathwise and requires no probability assumptions. -/
theorem retained_groups_injective {M r : ℕ} (pos : α → ℕ)
    (hpos : Function.Injective pos) (φ : α ↪ (Fin M × Fin r)) (A : Finset α) :
    Set.InjOn (fun i => (φ i).1) {i | i ∈ A ∧ ¬LaterMate pos φ i} := by
  intro i hi j hj heq
  apply hpos
  apply le_antisymm
  · by_contra h
    exact hj.2 ⟨i, lt_of_not_ge h, heq⟩
  · by_contra h
    exact hi.2 ⟨j, lt_of_not_ge h, heq.symm⟩

end SubmodularSecretary.Hardness
end

/-! ## PolicyHistory -/
section
/-! Deterministic prefix dependence of arbitrary policies. These lemmas connect
the finite counting argument to the actual revealed-subset oracle model. -/
namespace SubmodularSecretary
open Finset

/-- A complete execution on a prefix only depends on objective values on that
prefix. Private seeds and all state, including unrestricted computation, remain
arbitrary. -/
theorem runList_congr {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f g : Objective n) (seed : Ω) (l : List (Fin n))
    (h : ∀ S, S ⊆ l.toFinset → f S = g S) :
    runList P k f seed l = runList P k g seed l := by
  have aux (Q : Finset (Fin n)) (hQ : ∀ S, S ⊆ Q → f S = g S) :
      ∀ (l : List (Fin n)) (s : ExecutionState P),
      l.toFinset ⊆ Q → s.seen ⊆ Q →
      l.foldl (advance P k f) s = l.foldl (advance P k g) s := by
    intro l
    induction l with
    | nil => intro s _ _; rfl
    | cons e l ih =>
      intro s hl hs
      have he : e ∈ Q := hl (by simp)
      have hl' : l.toFinset ⊆ Q := fun x hx => hl (by simp [hx])
      have hs' : insert e s.seen ⊆ Q := insert_subset he hs
      simp only [List.foldl_cons]
      rw [advance_congr P k f g s e (fun S hS => hQ S (hS.trans hs'))]
      exact ih _ hl' hs'
  unfold runList
  rw [h ∅ (empty_subset _)]
  exact aux l.toFinset h l _ Subset.rfl (empty_subset _)

/-- Future arrivals cannot change membership of an element that does not
arrive again. This combines irrevocability with the no-recall property. -/
theorem foldl_membership_of_absent {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f : Objective n) (e : Fin n) (l : List (Fin n)) (s : ExecutionState P)
    (he : e ∉ l) :
    e ∈ (l.foldl (advance P k f) s).accepted ↔ e ∈ s.accepted := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have hne : e ≠ a := by simpa using (by simpa only [List.mem_cons, not_or] using he : e ≠ a ∧ e ∉ l).1
    rw [List.foldl_cons, ih _ (by simpa only [List.mem_cons, not_or] using he : e ≠ a ∧ e ∉ l).2]
    constructor
    · intro h
      have hm := advance_no_recall P k f s a h
      exact (mem_insert.mp hm).resolve_left hne
    · exact fun h => advance_irrevocable P k f s a h

/-- An accepted-item indicator depends only on its inclusive arrival prefix,
including when subsequent policies make different decisions on other items. -/
theorem accepted_prefix_congr {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (f g : Objective n) (seed : Ω) (pre post : List (Fin n)) (e : Fin n)
    (he : e ∉ post)
    (h : ∀ S, S ⊆ pre.toFinset → f S = g S) :
    e ∈ (runList P k f seed (pre ++ post)).accepted ↔
      e ∈ (runList P k g seed (pre ++ post)).accepted := by
  simp only [runList, List.foldl_append]
  change e ∈ (post.foldl (advance P k f) (runList P k f seed pre)).accepted ↔
    e ∈ (post.foldl (advance P k g) (runList P k g seed pre)).accepted
  rw [foldl_membership_of_absent P k f e post _ he,
    foldl_membership_of_absent P k g e post _ he,
    runList_congr P k f g seed pre h]

/-- Prefix dependence indexed by positions in an arbitrary arrival permutation.
This discharges the hypothesis of the finite adaptive counting theorem for the
actual policy, for each fixed private random seed. -/
theorem output_prefix_congr {Ω : Type} {n : ℕ}
    (P : Policy Ω n) (k : ℕ) (seed : Ω) (π : Equiv.Perm (Fin n))
    (f g : Objective n) (i : Fin n)
    (h : ∀ S, (∀ e ∈ S, (π.symm e).val ≤ (π.symm i).val) → f S = g S) :
    i ∈ output P k f seed π ↔
      i ∈ output P k g seed π := by
  let j := π.symm i
  let pre := ((List.finRange n).take (j.val+1)).map π
  let post := ((List.finRange n).drop (j.val+1)).map π
  have hj : j ∈ (List.finRange n).take (j.val+1) := by
    rw [List.mem_take_iff_idxOf_lt (by simp), List.idxOf_finRange]
    omega
  have hnot : i ∉ post := by
    intro hi
    obtain ⟨a, ha, hai⟩ := List.mem_map.mp hi
    have haj : a = j := π.injective (hai.trans (π.apply_symm_apply i).symm)
    subst a
    exact List.disjoint_take_drop (List.nodup_finRange n) (le_refl (j.val+1)) hj ha
  have harr : pre ++ post = (List.finRange n).map π := by
    rw [← List.map_append, List.take_append_drop]
  unfold output
  rw [← harr]
  apply accepted_prefix_congr P k f g seed pre post i hnot
  intro S hS
  apply h
  intro e he
  have he' : e ∈ pre := List.mem_toFinset.mp (hS he)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he'
  simp only [Equiv.symm_apply_apply]
  have ha' := (List.mem_take_iff_idxOf_lt (by simp : a ∈ List.finRange n)).mp ha
  simp only [List.idxOf_finRange] at ha'
  change a.val ≤ j.val
  omega

namespace Hardness

/-- Revealed types determine all allowed coverage queries, including arbitrary
adaptive queries on subsets of the prefix. -/
theorem sparseObjective_congr {n r M : ℕ} (φ ψ : Fin n → Fin M × Fin r)
    (S : Finset (Fin n)) (h : ∀ e ∈ S, φ e = ψ e) :
    sparseObjective n r M φ S = sparseObjective n r M ψ S := by
  unfold sparseObjective
  congr 1
  apply biUnion_congr rfl
  intro e he
  simp only [sparseCovers, h e he]

/-- The real policy's selection indicator is constant on injection fibers
having the same revealed types. -/
theorem sparse_accepted_prefix_congr {Ω : Type} {n r M : ℕ}
    (P : Policy Ω n) (k : ℕ) (seed : Ω) (φ ψ : Fin n → Fin M × Fin r)
    (pre post : List (Fin n)) (e : Fin n) (he : e ∉ post)
    (h : ∀ a ∈ pre, φ a = ψ a) :
    e ∈ (runList P k (sparseObjective n r M φ) seed (pre ++ post)).accepted ↔
      e ∈ (runList P k (sparseObjective n r M ψ) seed (pre ++ post)).accepted := by
  apply accepted_prefix_congr P k _ _ seed pre post e he
  intro S hS
  exact sparseObjective_congr φ ψ S (fun a ha => h a (List.mem_toFinset.mp (hS ha)))

/-- Prefix dependence indexed by positions in an arbitrary arrival permutation.
This discharges the hypothesis of the finite adaptive counting theorem for the
actual policy, for each fixed private random seed. -/
theorem sparse_output_predictable {Ω : Type} {n r M : ℕ}
    (P : Policy Ω n) (k : ℕ) (seed : Ω) (π : Equiv.Perm (Fin n))
    (φ ψ : Fin n → Fin M × Fin r) (i : Fin n)
    (h : ∀ e, (π.symm e).val ≤ (π.symm i).val → φ e = ψ e) :
    i ∈ output P k (sparseObjective n r M φ) seed π ↔
      i ∈ output P k (sparseObjective n r M ψ) seed π := by
  let j := π.symm i
  let pre := ((List.finRange n).take (j.val+1)).map π
  let post := ((List.finRange n).drop (j.val+1)).map π
  have hj : j ∈ (List.finRange n).take (j.val+1) := by
    rw [List.mem_take_iff_idxOf_lt (by simp), List.idxOf_finRange]
    omega
  have hnot : i ∉ post := by
    intro hi
    obtain ⟨a, ha, hai⟩ := List.mem_map.mp hi
    have haj : a = j := π.injective (hai.trans (π.apply_symm_apply i).symm)
    subst a
    exact List.disjoint_take_drop (List.nodup_finRange n) (le_refl (j.val+1)) hj ha
  have harr : pre ++ post = (List.finRange n).map π := by
    rw [← List.map_append, List.take_append_drop]
  unfold output
  rw [← harr]
  apply sparse_accepted_prefix_congr P k seed φ ψ pre post i hnot
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  apply h
  simp only [Equiv.symm_apply_apply]
  have ha' := (List.mem_take_iff_idxOf_lt (by simp : a ∈ List.finRange n)).mp ha
  simp only [List.idxOf_finRange] at ha'
  change a.val ≤ j.val
  omega

end Hardness
end SubmodularSecretary
end

/-! ## Submodularity -/
section
namespace SubmodularSecretary
open Finset

/-- Diminishing returns, derived from the lattice definition. -/
theorem diminishing_returns {n : ℕ} {f : Objective n} (hf : Submodular f)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) {e : Fin n} (he : e ∉ B) :
    f (insert e B) - f B ≤ f (insert e A) - f A := by
  have hu : insert e A ∪ B = insert e B := by ext x; simp; grind
  have hi : insert e A ∩ B = A := by ext x; simp; grind
  have h := hf (insert e A) B
  rw [hu, hi] at h
  linarith

/-- Positive residual marginals decrease as the accepted set grows. -/
theorem positive_marginal_antitone {n : ℕ} {f : Objective n} (hf : Submodular f)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (e : Fin n) :
    max (f (insert e B) - f B) 0 ≤ max (f (insert e A) - f A) 0 := by
  by_cases he : e ∈ B
  · simp only [insert_eq_of_mem he, sub_self, max_self]
    exact le_max_right _ _
  · exact max_le_max (diminishing_returns hf hAB he) le_rfl

/-- The deterministic residual inequality used in both analyses. -/
theorem union_gain_le_positive_marginals {n : ℕ} {f : Objective n} (hf : Submodular f)
    (A O : Finset (Fin n)) :
    f (A ∪ O) - f A ≤ ∑ e ∈ O, max (f (insert e A) - f A) 0 := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert e O he ih =>
    rw [sum_insert he, union_insert]
    have h := positive_marginal_antitone hf (subset_union_left : A ⊆ A ∪ O) e
    have h' := le_max_left (f (insert e (A ∪ O)) - f (A ∪ O)) 0
    linarith

/-- Monotonicity removes the positive part in the usual optimum residual. -/
theorem monotone_residual {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hm : MonotoneObjective f) (A O : Finset (Fin n)) :
    f O - f A ≤ ∑ e ∈ O, (f (insert e A) - f A) := by
  have h := union_gain_le_positive_marginals hf A O
  have hz (e : Fin n) : max (f (insert e A) - f A) 0 = f (insert e A) - f A :=
    max_eq_left (sub_nonneg.mpr (hm A (insert e A) (subset_insert _ _)))
  simp only [hz] at h
  have ho := hm O (A ∪ O) subset_union_right
  linarith

/-- The pathwise excess-gain inequality (the stochastic rate step is separate). -/
theorem excess_gain {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hm : MonotoneObjective f) (A O : Finset (Fin n)) (θ : ℝ) :
    f O - f A - O.card * θ ≤ ∑ e ∈ O, max (f (insert e A) - f A - θ) 0 := by
  have h := monotone_residual hf hm A O
  have hsum : ∑ e ∈ O, (f (insert e A) - f A - θ) ≤
      ∑ e ∈ O, max (f (insert e A) - f A - θ) 0 :=
    sum_le_sum (fun _ _ => le_max_left _ _)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  linarith

/-- A rejected item's later positive marginal is bounded by its historical
price. The only hypotheses are set growth and its rejection inequality. -/
theorem historical_price_bound {n : ℕ} {f : Objective n} (hf : Submodular f)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (e : Fin n) {θ : ℝ}
    (hθ : 0 ≤ θ) (hreject : f (insert e A) - f A ≤ θ) :
    max (f (insert e B) - f B) 0 ≤ θ :=
  (positive_marginal_antitone hf hAB e).trans (max_le hreject hθ)

/-- Nonnegative submodularity implies subadditivity, without normalization. -/
theorem subadditive {n : ℕ} {f : Objective n} (hf : Submodular f)
    (hn : Nonnegative f) (A B : Finset (Fin n)) : f (A ∪ B) ≤ f A + f B := by
  have h := hf A B
  have h' := hn (A ∩ B)
  linarith

end SubmodularSecretary
end

/-! ## OnlineValue -/
section
/-! The one-block online value bound, including the connection to arbitrary
policies in the official model. -/
namespace SubmodularSecretary.Hardness
open Finset MeasureTheory

/-- Adding any set costs at most its cardinality times the singleton value. -/
theorem sparse_union_le {n r M : ℕ} (hr : 0 < r)
    (φ : Fin n → Fin M × Fin r) (A B : Finset (Fin n)) :
    sparseObjective n r M φ (A ∪ B) ≤ sparseObjective n r M φ A + B.card / (r : ℝ) := by
  obtain ⟨_, hn, _, hs⟩ := sparseObjective_properties n r M φ
  induction B using Finset.induction_on with
  | empty => simp
  | @insert e B he ih =>
    have h := subadditive hs hn {e} (A ∪ B)
    rw [sparse_singleton_value hr, singleton_union] at h
    rw [union_insert, card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_div]
    linarith

/-- The pathwise online value inequality after deleting later-mate items. -/
theorem sparse_pathwise_bound {n r M k : ℕ} (hr : 0 < r)
    (pos : Fin n → ℕ) (hpos : Function.Injective pos) (φ : Fin n ↪ (Fin M × Fin r))
    (A : Finset (Fin n)) (hA : A.card ≤ k) :
    sparseObjective n r M φ A ≤ 1-(1-1/(r : ℝ))^k +
      ((A.filter (LaterMate pos φ)).card : ℝ) / r := by
  classical
  let B := A.filter (LaterMate pos φ)
  let C := A.filter (fun e => ¬LaterMate pos φ e)
  have heq : C ∪ B = A := by ext e; simp only [C, B, mem_union, mem_filter]; tauto
  have h := sparse_union_le hr φ C B
  rw [heq] at h
  have hinj : Set.InjOn (fun i => (φ i).1) C := by
    simpa only [C, coe_filter, coe_univ, Set.mem_ofPred_eq] using
      retained_groups_injective pos hpos φ A
  rw [distinct_groups_value hr φ C hinj] at h
  have hC : C.card ≤ k := (card_filter_le _ _).trans hA
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq0 : 0 ≤ 1-1/(r : ℝ) := by
    have := (div_le_one (by positivity : (0 : ℝ) < r)).mpr hr'
    linarith
  have hq1 : 1-1/(r : ℝ) ≤ 1 := by
    have hz : (0 : ℝ) ≤ 1/r := by positivity
    linarith
  have hp := pow_le_pow_of_le_one hq0 hq1 hC
  linarith

/-- Online value summed over all injections, for every fixed arrival permutation
and private seed. This is the fully finite policy bound used before Yao. -/
theorem policy_online_sum {Ω : Type} {n r M k : ℕ} (hr : 0 < r) (hsize : n < M*r)
    (P : Policy Ω n) (seed : Ω) (π : Equiv.Perm (Fin n)) :
    (∑ φ : Fin n ↪ (Fin M × Fin r),
      sparseObjective n r M φ (output P k (sparseObjective n r M φ) seed π)) ≤
      (1-(1-1/(r : ℝ))^k +
        k * (((r-1 : ℕ) : ℝ) * (n-1 : ℕ) / (M*r-1 : ℕ)) / r) *
          Fintype.card (Fin n ↪ (Fin M × Fin r)) := by
  classical
  let pos (e : Fin n) := (π.symm e).val
  let A (φ : Fin n ↪ (Fin M × Fin r)) := output P k (sparseObjective n r M φ) seed π
  let ρ : ℝ := ((r-1 : ℕ) : ℝ) * (n-1 : ℕ) / (M*r-1 : ℕ)
  have hpos : Function.Injective pos := fun _ _ h => π.symm.injective (Fin.ext h)
  have hcap (φ : Fin n ↪ (Fin M × Fin r)) : (A φ).card ≤ k := output_cap _ _ _ _ _
  have hp : ∀ i φ ψ, (∀ e, pos e ≤ pos i → φ e = ψ e) → (i ∈ A φ ↔ i ∈ A ψ) := by
    intro i φ ψ h
    exact sparse_output_predictable P k seed π φ ψ i h
  have hz := selected_later_mates_bound pos (by simpa using hsize) A hcap hp
  simp only [Fintype.card_fin] at hz
  have hsum := sum_le_sum (fun φ (_ : φ ∈ (univ : Finset (Fin n ↪ (Fin M × Fin r)))) =>
    sparse_pathwise_bound hr pos hpos φ (A φ) (hcap φ))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div] at hsum
  have hdiv := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ r)
  dsimp [A, ρ] at *
  calc
    _ ≤ (Fintype.card (Fin n ↪ (Fin M × Fin r)) : ℝ) * (1-(1-1/(r : ℝ))^k) +
        ((((r-1 : ℕ) : ℝ) * (n-1 : ℕ) / (M*r-1 : ℕ)) * k *
          Fintype.card (Fin n ↪ (Fin M × Fin r))) / r := hsum.trans (add_le_add le_rfl hdiv)
    _ = _ := by ring

/-- Yao's averaging step for arbitrary private probability spaces. The only
integrals here are the official policy's admissible expected values. -/
theorem randomized_policy_online_sum {Ω : Type} [MeasurableSpace Ω]
    {n r M k : ℕ} (hr : 0 < r) (hsize : n < M*r)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (ha : Admissible law P k) :
    (∑ φ : Fin n ↪ (Fin M × Fin r), expectedValue law P k (sparseObjective n r M φ)) ≤
      (1-(1-1/(r : ℝ))^k +
        k * (((r-1 : ℕ) : ℝ) * (n-1 : ℕ) / (M*r-1 : ℕ)) / r) *
          Fintype.card (Fin n ↪ (Fin M × Fin r)) := by
  classical
  let C : ℝ := (1-(1-1/(r : ℝ))^k +
    k * (((r-1 : ℕ) : ℝ) * (n-1 : ℕ) / (M*r-1 : ℕ)) / r) *
      Fintype.card (Fin n ↪ (Fin M × Fin r))
  have hπ (π : Equiv.Perm (Fin n)) :
      (∑ φ : Fin n ↪ (Fin M × Fin r), ∫ seed,
        sparseObjective n r M φ (output P k (sparseObjective n r M φ) seed π) ∂law) ≤ C := by
    rw [← integral_finsetSum _ (fun φ _ => ha _ π)]
    have hi := integrable_finsetSum _ (fun φ (_ : φ ∈ (univ : Finset (Fin n ↪ (Fin M × Fin r)))) =>
      ha (sparseObjective n r M φ) π)
    calc
      _ ≤ ∫ _seed : Ω, C ∂law :=
        integral_mono hi (integrable_const C) (fun seed => policy_online_sum hr hsize P seed π)
      _ = C := by simp
  unfold expectedValue
  rw [← mul_sum, sum_comm]
  have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ _π : Equiv.Perm (Fin n), C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => hπ π)) (by positivity)
    _ = C := by simp [hN]

end SubmodularSecretary.Hardness
end

/-! ## HardnessExtraction -/
section
/-! Extracting a successful fixed coverage instance from the finite random
construction, with arbitrary private randomization in the policy. -/
namespace SubmodularSecretary.Hardness
open Finset MeasureTheory

/-- Conditioning on the good instances costs at most 1+1/χ. -/
theorem good_instance_of_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Finset ι) (A : ι → ℝ) (C χ : ℝ) (hC : 0 ≤ C) (hχ : 0 < χ)
    (hA : ∀ i, 0 ≤ A i)
    (hmean : ∑ i, A i ≤ C * Fintype.card ι)
    (hgood : χ/(1+χ) ≤ (G.card : ℝ)/Fintype.card ι) :
    ∃ i ∈ G, A i ≤ C*(1+1/χ) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hcard := (div_le_div_iff₀ (by positivity : (0 : ℝ) < 1+χ) hN).mp hgood
  have hGpos : (0 : ℝ) < G.card := by
    by_contra h
    have hG0 : (G.card : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hG0] at hcard
    nlinarith
  have hG : G.Nonempty := card_pos.mp (by exact_mod_cast hGpos)
  have hcharge : C * Fintype.card ι ≤ C*(1+1/χ) * G.card := by
    apply (mul_le_mul_iff_left₀ hχ).mp
    have h := mul_le_mul_of_nonneg_left hcard hC
    calc
      _ ≤ C * (G.card * (1+χ)) := by nlinarith [h]
      _ = _ := by field_simp; ring
  by_contra! h
  have hstrict : ∑ _i ∈ G, C*(1+1/χ) < ∑ i ∈ G, A i :=
    sum_lt_sum_of_nonempty hG h
  have hsubset : ∑ i ∈ G, A i ≤ ∑ i, A i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hA i)
  simp only [sum_const, nsmul_eq_mul] at hstrict
  nlinarith

/-- The full one-block hardness construction, before the choice of sparse
parameters. This theorem quantifies over actual randomized online policies. -/
theorem single_block_hard_instance {Ω : Type} [MeasurableSpace Ω]
    {n r M k : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hrk : r ≤ k)
    (hsize : n < M*r) (hM : 2 ≤ M)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (ha : Admissible law P k) :
    ∃ f : Objective n, Coverage f ∧ optimum k f = 1 ∧
      expectedValue law P k f ≤
        (1-(1-1/(r : ℝ))^k + k * (((r-1 : ℕ) : ℝ)*(n-1 : ℕ)/(M*r-1 : ℕ))/r) *
          (1+1/(M * inclusionProb n (M*r) r)) := by
  classical
  have : Nonempty (Fin n ↪ (Fin M × Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize.le)
  let A (φ : Fin n ↪ (Fin M × Fin r)) := expectedValue law P k (sparseObjective n r M φ)
  let C : ℝ := 1-(1-1/(r : ℝ))^k + k * (((r-1 : ℕ) : ℝ)*(n-1 : ℕ)/(M*r-1 : ℕ))/r
  let χ : ℝ := M * inclusionProb n (M*r) r
  let G := univ.filter (fun φ : Fin n ↪ (Fin M × Fin r) => 0 < completeCount φ)
  have hχ : 0 < χ := by
    have hq := inclusionProb_pos n (M*r) r hrn (hrn.trans hsize.le)
    have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    exact mul_pos hM' hq
  have hC : 0 ≤ C := by
    have hq0 : (0 : ℝ) ≤ 1-1/(r : ℝ) := by
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hdiv : 1/(r : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hr'
      linarith
    have hq1 : 1-1/(r : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1/r := by positivity
      linarith
    have hpow := pow_le_one₀ (n := k) hq0 hq1
    have hrest : (0 : ℝ) ≤ k * (((r-1 : ℕ) : ℝ)*(n-1 : ℕ)/(M*r-1 : ℕ))/r := by positivity
    dsimp [C]
    linarith
  have hA (φ : Fin n ↪ (Fin M × Fin r)) : 0 ≤ A φ := by
    unfold A expectedValue
    apply mul_nonneg (by positivity)
    apply sum_nonneg
    intro π _
    apply integral_nonneg
    intro seed
    exact (sparseObjective_properties n r M φ).2.1 _
  obtain ⟨φ, hφ, hbound⟩ := good_instance_of_sum_bound G A C χ hC hχ hA
    (randomized_policy_online_sum hr hsize law P ha)
    (complete_group_probability hr hrn hsize.le hM)
  exact ⟨sparseObjective n r M φ, sparseObjective_coverage n r M φ,
    completeCount_optimum hr hrk φ (mem_filter.mp hφ).2, hbound⟩

end SubmodularSecretary.Hardness
end

/-! ## SparseParameters -/
section
/-! Integer parameters and explicit complete-group probability for Section 6. -/
namespace SubmodularSecretary.Hardness
open Finset

/-- The elementary exponential estimate used in the complete-group lower bound. -/
theorem two_mul_pred_le_pow (r : ℕ) : 2*(r-1) ≤ 2^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ]
    by_cases hr : r = 0
    · subst r; norm_num
    · have : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr
      have hp : 2 ≤ 2^r := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) this
      omega

theorem sparse_size_parameters (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    r ≤ r*R^r ∧ r*R^r < R^(r+1)*r ∧ 2 ≤ R^(r+1) := by
  have hp : 1 ≤ R^r := Nat.one_le_pow _ _ (by omega)
  have hRpos : 0 < R := by omega
  have hpow : 0 < R^r := pow_pos hRpos _
  have hstrict : R^r < R^r*R := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith

/-- Expected complete groups are at least R/2 for the paper's sparse sampling
parameters m=r R^r and M=R^(r+1). -/
theorem sparse_complete_mean_lower (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    (R : ℝ)/2 ≤ (R^(r+1) : ℕ) * inclusionProb (r*R^r) (R^(r+1)*r) r := by
  have hs := sparse_size_parameters r R hr hR
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hpow : (0 : ℝ) < (R : ℝ)^r := pow_pos hR0 _
  have hlow := inclusionProb_lower (r*R^r) (R^(r+1)*r) r hs.1 hs.2.1.le
    (by have := hs.2.1; omega)
  have hlow' := mul_le_mul_of_nonneg_left hlow
    (show (0 : ℝ) ≤ (R^(r+1) : ℕ) by positivity)
  have hn : r ≤ r*R^r := hs.1
  have hnum : ((r*R^r-r+1 : ℕ) : ℝ) = (r : ℝ)*(R : ℝ)^r-(r-1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_sub hn, Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  have hbase : ((r*R^r-r+1 : ℕ) : ℝ) / (R^(r+1)*r : ℕ) =
      (1/(R : ℝ)) * (1-((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r)) := by
    rw [hnum]
    push_cast
    rw [pow_succ]
    field_simp
  rw [hbase, mul_pow] at hlow'
  have hid : ((R^(r+1) : ℕ) : ℝ) * (1/(R : ℝ))^r = R := by
    push_cast
    rw [pow_succ, one_div_pow]
    field_simp
  rw [← mul_assoc, hid] at hlow'
  have hpred : (r-1 : ℕ) ≤ r*R^r := by omega
  have hz : (0 : ℝ) ≤ ((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r) := by positivity
  have hz1 : ((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast hpred
  have hbern := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ -(((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r)) by linarith) r
  have hsmall : 2*(r-1) ≤ R^r := (two_mul_pred_le_pow r).trans (Nat.pow_le_pow_left hR r)
  have hsmall' : (2 : ℝ)*(r-1 : ℕ) ≤ (R : ℝ)^r := by exact_mod_cast hsmall
  have hhalf : (r : ℝ) * (((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r)) ≤ 1/2 := by
    field_simp
    nlinarith
  have hbern' : (1 : ℝ)/2 ≤ (1-((r-1 : ℕ) : ℝ)/((r : ℝ)*(R : ℝ)^r))^r := by
    simp only [← sub_eq_add_neg, mul_neg] at hbern
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hbern' hR0.le]

/-- The later-mate probability for the sparse parameters. -/
theorem sparse_mate_fraction_le (r R : ℕ) (hr : 2 ≤ r) (hR : 2 ≤ R) :
    (((r-1 : ℕ) : ℝ) * (r*R^r-1 : ℕ) / (R^(r+1)*r-1 : ℕ)) ≤
      ((r-1 : ℕ) : ℝ) / R := by
  have hs := sparse_size_parameters r R hr hR
  have hm : 1 ≤ r*R^r := by omega
  have hU : 1 < R^(r+1)*r := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hd : (0 : ℝ) < (R^(r+1)*r-1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hU
  apply (div_le_div_iff₀ hd hR0).mpr
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  rw [Nat.cast_sub hm, Nat.cast_sub hU.le]
  push_cast
  rw [pow_succ]
  have hp : (0 : ℝ) ≤ (r-1 : ℕ) := Nat.cast_nonneg _
  nlinarith

/-- A convenient error bound using g ≤ 1. The sharper monotonicity estimate
g_r(r) ≤ 3/4 is unnecessary for either fixed-budget assertion. -/
theorem single_block_error_bound (g ρ χ r R : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (r-1)/R)
    (hr : 2 ≤ r) (hR : 2 ≤ R) (hχ : R/2 ≤ χ) :
    (g+ρ)*(1+1/χ) ≤ g+2*r/R := by
  have hR0 : 0 < R := by linarith
  have hχ0 : 0 < χ := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have hinv : 1/χ ≤ 2/R := by
    apply (div_le_div_iff₀ hχ0 hR0).mpr
    linarith
  have hupper : (g+ρ)*(1+1/χ) ≤ (g+(r-1)/R)*(1+2/R) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have ht : 2/R ≤ 1 := (div_le_one hR0).mpr hR
  have ha : 0 ≤ (r-1)/R := by positivity
  have hprod := mul_nonneg ha (sub_nonneg.mpr ht)
  have hprod' := mul_nonneg (sub_nonneg.mpr hg1) (show 0 ≤ 2/R by positivity)
  have hid : g+2*r/R - (g+(r-1)/R)*(1+2/R) =
      ((r-1)/R)*(1-2/R) + (1-g)*(2/R) := by ring
  linarith

theorem sparse_power_ge_two_mul (r : ℕ) (hr : 2 ≤ r) : 2*r ≤ r^(3*r) := by
  have hpow : r^2 ≤ r^(3*r) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- Rounded block counts retain at least half the budget and give enough
actual arrivals. These are integer inequalities, before real division. -/
theorem rounded_blocks (k r : ℕ) (hr : 2 ≤ r) (hk : r^(3*r) ≤ k) :
    0 < k/r ∧ (k/r)*r ≤ k ∧ k ≤ 2*((k/r)*r) ∧
      k-(k/r)*r < r ∧ k ≤ (k/r)*r^(3*r+1) := by
  have hr0 : 0 < r := by omega
  have hkr : 2*r ≤ k := (sparse_power_ge_two_mul r hr).trans hk
  have hL : 2 ≤ k/r := (Nat.le_div_iff_mul_le hr0).mpr hkr
  have hrem := Nat.mod_lt k hr0
  have hdiv := Nat.mod_add_div k r
  rw [Nat.mul_comm r (k/r)] at hdiv
  have hcap := Nat.div_mul_le_self k r
  have hLr : r ≤ (k/r)*r := by nlinarith
  have hhalf : k ≤ 2*((k/r)*r) := by omega
  refine ⟨by omega, hcap, hhalf, by omega, ?_⟩
  have hpow : 2 ≤ r^(3*r) := by have := sparse_power_ge_two_mul r hr; omega
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left ((k/r)*r) hpow]

/-- The small-error multiplier needed when the budget is not divisible by r. -/
theorem sparse_error_multiplier (r : ℕ) (hr : 2 ≤ r) (ρ χ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ((r : ℝ)-1)/(r : ℝ)^3)
    (hχ : (r : ℝ)^3/2 ≤ χ) : (1+ρ)*(1+1/χ) ≤ 2 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hc : (8 : ℝ) ≤ (r : ℝ)^3 := by nlinarith [sq_nonneg ((r : ℝ)-2)]
  have hχ0 : 0 < χ := by linarith
  have hρquarter : ρ ≤ 1/4 := by
    have hnum : ((r : ℝ)-1)/(r : ℝ)^3 ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sq_nonneg (r : ℝ))]
    exact hρ.trans hnum
  have hχquarter : 1/χ ≤ 1/4 := by
    apply (div_le_div_iff₀ hχ0 (by norm_num : (0 : ℝ) < 4)).mpr
    linarith
  have h := mul_le_mul (by linarith : 1+ρ ≤ (5 : ℝ)/4)
    (by linarith : 1+1/χ ≤ (5 : ℝ)/4) (by positivity) (by norm_num)
  linarith

/-- Real arithmetic in the rounded-budget ratio bound. -/
theorem rounded_ratio_bound (g v ρ χ r k L : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hr : 2 ≤ r) (hL : 0 < L) (hk : 0 < k)
    (hd : 0 ≤ (k-L*r)/(L*r)) (hδ : (k-L*r)/(L*r) ≤ 2*r/k)
    (hv : v ≤ g+(k-L*r)/(L*r))
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (r-1)/r^3) (hχ : r^3/2 ≤ χ)
    (hmult : (1+ρ)*(1+1/χ) ≤ 2) :
    (v+k*ρ/(L*r))*(1+1/χ) ≤ g+2/r^2+4*r/k := by
  have hr0 : 0 < r := by linarith
  have hR : 2 ≤ r^3 := by nlinarith [mul_nonneg (show 0 ≤ r-2 by linarith) (sq_nonneg r)]
  have hχ0 : 0 < χ := by linarith
  have hbase := single_block_error_bound g ρ χ r (r^3) hg0 hg1 hρ0 hρ hr hR hχ
  have heq : 2*r/r^3 = 2/r^2 := by field_simp
  rw [heq] at hbase
  have hv' : v+k*ρ/(L*r) ≤ g+ρ+((k-L*r)/(L*r))*(1+ρ) := by
    have heq : g+(k-L*r)/(L*r)+k*ρ/(L*r) = g+ρ+((k-L*r)/(L*r))*(1+ρ) := by
      field_simp
      <;> ring
    rw [← heq]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hv' (show 0 ≤ 1+1/χ by positivity)
  have herror := mul_le_mul_of_nonneg_left hmult hd
  have hid : (g+ρ+((k-L*r)/(L*r))*(1+ρ))*(1+1/χ) =
      (g+ρ)*(1+1/χ) + ((k-L*r)/(L*r))*((1+ρ)*(1+1/χ)) := by ring
  rw [hid] at hmul
  have heq' : 2*(2*r/k) = 4*r/k := by ring
  nlinarith

end SubmodularSecretary.Hardness
end

/-! ## FixedHardness -/
section
/-! The fixed-budget assertions of Theorem 6.1(a). -/
namespace SubmodularSecretary.Hardness
open Finset MeasureTheory

/-- A fixed hard instance for every sparse parameter R, with error 2k/R. -/
theorem fixed_budget_sparse {Ω : Type} [MeasurableSpace Ω] (k R : ℕ)
    (hk : 2 ≤ k) (hR : 2 ≤ R) (law : Measure Ω) [IsProbabilityMeasure law]
    (P : Policy Ω (k*R^k)) (ha : Admissible law P k) :
    ∃ f : Objective (k*R^k), Coverage f ∧ optimum k f = 1 ∧
      expectedValue law P k f ≤ 1-(1-1/(k : ℝ))^k + 2*k/R := by
  have hs := sparse_size_parameters k R hk hR
  have hk0 : 0 < k := by omega
  obtain ⟨f, hf, hopt, hval⟩ := single_block_hard_instance hk0 hs.1 le_rfl hs.2.1 hs.2.2 law P ha
  refine ⟨f, hf, hopt, hval.trans ?_⟩
  let ρ : ℝ := ((k-1 : ℕ) : ℝ)*(k*R^k-1 : ℕ)/(R^(k+1)*k-1 : ℕ)
  let χ : ℝ := (R^(k+1) : ℕ) * inclusionProb (k*R^k) (R^(k+1)*k) k
  have hg0 : 0 ≤ 1-(1-1/(k : ℝ))^k := by
    have hq0 : (0 : ℝ) ≤ 1-1/(k : ℝ) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := (div_le_one (by positivity : (0 : ℝ) < k)).mpr hk'
      linarith
    have hq1 : 1-1/(k : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1/k := by positivity
      linarith
    linarith [pow_le_one₀ (n := k) hq0 hq1]
  have hg1 : 1-(1-1/(k : ℝ))^k ≤ 1 := by
    have hq0 : (0 : ℝ) ≤ 1-1/(k : ℝ) := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := (div_le_one (by positivity : (0 : ℝ) < k)).mpr hk'
      linarith
    linarith [pow_nonneg hq0 k]
  have hρ : ρ ≤ ((k : ℝ)-1)/R := by
    have h := sparse_mate_fraction_le k R hk hR
    simpa only [ρ, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] using h
  have hχ : (R : ℝ)/2 ≤ χ := sparse_complete_mean_lower k R hk hR
  have h := single_block_error_bound (1-(1-1/(k : ℝ))^k) ρ χ k R hg0 hg1
    (by dsimp [ρ]; positivity) hρ (by exact_mod_cast hk) (by exact_mod_cast hR) hχ
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have heq : (k : ℝ)*ρ/k = ρ := by field_simp
  simpa only [ρ, χ, heq] using h

end Hardness
open MeasureTheory

/-- Theorem 6.1(a), explicit input size and error. -/
theorem explicitBudgetHardness : ExplicitBudgetHardness := by
  intro k hk Ω _ law hlaw
  have : IsProbabilityMeasure law := hlaw
  have hR : 2 ≤ k^3 := by nlinarith [Nat.pow_le_pow_left hk 3]
  have hn : k*(k^3)^k = k^(3*k+1) := by rw [← pow_mul, pow_succ]; ring
  rw [← hn]
  intro P ha
  obtain ⟨f, hf, ho, hv⟩ := Hardness.fixed_budget_sparse k (k^3) hk hR law P ha
  refine ⟨f, hf, ho, ?_⟩
  unfold competitiveRatio
  rw [ho, div_one]
  have heq : (2 : ℝ)*k/(k^3 : ℕ) = 2/(k : ℝ)^2 := by
    push_cast
    field_simp
    <;> ring
  simpa only [heq] using hv

/-- Theorem 6.1(a), arbitrarily small error at each fixed budget. -/
theorem fixedBudgetHardness : FixedBudgetHardness := by
  intro k hk ε hε Ω _ law hlaw P ha
  have : IsProbabilityMeasure law := hlaw
  obtain ⟨R, hR⟩ := exists_nat_gt (max (2 : ℝ) (2*k/ε))
  have hR2 : 2 ≤ R := by
    have : (2 : ℝ) < R := (le_max_left _ _).trans_lt hR
    exact_mod_cast this.le
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have herr : (2 : ℝ)*k/R ≤ ε := by
    have h := (le_max_right (2 : ℝ) (2*k/ε)).trans_lt hR
    apply (div_le_iff₀ hR0).mpr
    have := (div_lt_iff₀ hε).mp h
    nlinarith
  obtain ⟨f, hf, ho, hv⟩ := Hardness.fixed_budget_sparse k R hk hR2 law (P (k*R^k)) (ha _)
  refine ⟨k*R^k, f, (Hardness.sparse_size_parameters k R hk hR2).1, hf, ho, ?_⟩
  unfold competitiveRatio
  rw [ho, div_one]
  linarith

end SubmodularSecretary
end

/-! ## HardnessRate.Statements -/
section
namespace SubmodularSecretary.HardnessRate
open MeasureTheory

/-- `thm:hardness`(b): “r = Theta(log k / log log k)”. Explicit constants
1/6 and 2, valid for every k ≥ 64 and its largest sparse parameter. -/
def ParameterRate : Prop :=
  ∀ k r : ℕ, 64 ≤ k → LargestSparseParameter k r →
    Real.log k / (6 * Real.log (Real.log k)) ≤ (r : ℝ) ∧
    (r : ℝ) ≤ 2 * Real.log k / Real.log (Real.log k)

/-- `thm:hardness`(b): “g_r(r) ≤ 1 − 1/e + 1/(2e(r−1))”. -/
def BenchmarkRate : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    1 - (1 - 1 / (r : ℝ)) ^ r ≤
      1 - Real.exp (-1) + Real.exp (-1) / (2 * ((r : ℝ) - 1))

/-- `thm:hardness`(b) and `thm:hardness-intro`(b): “For every k ≥ 64,
there is a monotone coverage instance ... ratio at most
1 − 1/e + O(log log k / log k)”. The absolute constant precedes every
budget and algorithm; as in the paper, the instance may depend on the algorithm.
The restricted observed-set oracle and independent random seed are inherited
unchanged from Policy and Admissible. -/
def ExplicitRateHardness : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 64 ≤ k →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (law : Measure Ω), IsProbabilityMeasure law →
    ∀ (P : (n : ℕ) → Policy Ω n), (∀ n, Admissible law (P n) k) →
      ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧ 0 < optimum k f ∧
        competitiveRatio law (P n) k f ≤
          1 - Real.exp (-1) + C * Real.log (Real.log k) / Real.log k

end SubmodularSecretary.HardnessRate
end

/-! ## Parameters -/
section
namespace SubmodularSecretary
open Finset

theorem epochWidth_pos (k : ℕ) (hk : 1 ≤ k) : 0 < epochWidth k := by
  unfold epochWidth
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hk))

theorem priceLambda_pos (k : ℕ) (hk : 1 ≤ k) : 0 < priceLambda k := by
  have hb : (0 : ℝ) < epochWidth k := by exact_mod_cast epochWidth_pos k hk
  have hL : 0 < logBudget k := Real.log_pos (by exact_mod_cast Nat.lt_add_of_pos_left hk)
  unfold priceLambda
  positivity

theorem priceNu_ge_one (k : ℕ) (hk : 1 ≤ k) : 1 ≤ priceNu k := by
  have h := priceLambda_pos k hk
  unfold priceNu
  apply (le_div_iff₀ h).mpr
  have h' := Real.add_one_le_exp (priceLambda k)
  linarith

theorem pricingStop_lt_one (k : ℕ) (hk : 1 ≤ k) : pricingStop k < 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hν := priceNu_ge_one k hk
  have hb : (0 : ℝ) ≤ epochWidth k := by positivity
  have hm : (0 : ℝ) ≤ resetAllowance k := by positivity
  have hd : 0 < priceNu k * k := by positivity
  unfold pricingStop
  apply (div_lt_iff₀ hd).mpr
  nlinarith [mul_le_mul_of_nonneg_right hν hk'.le]

/-- The parameter r in the polynomial hardness statement really exists for
all k ≥ 64; the statement is not vacuous. -/
theorem exists_largestSparseParameter (k : ℕ) (hk : 64 ≤ k) :
    ∃ r, LargestSparseParameter k r := by
  let s := (range (k+1)).filter (fun r => 2 ≤ r ∧ r^(3*r) ≤ k)
  have h2 : 2 ∈ s := by simp [s]; omega
  have hs : s.Nonempty := ⟨2,h2⟩
  refine ⟨s.max' hs, ?_⟩
  have hm := mem_filter.mp (max'_mem s hs)
  refine ⟨hm.2.1, hm.2.2, ?_⟩
  intro r hr hrk
  have hrle : r ≤ r^(3*r) := le_self_pow (by omega) (by omega)
  apply le_max' s r
  simp [s, hr, hrk]
  omega

end SubmodularSecretary
end

/-! ## HardnessRate.Parameter -/
section
namespace SubmodularSecretary.HardnessRate

/-- Logarithmic inequalities at the largest admissible integer. -/
theorem parameter_log_bounds (k r : ℕ) (hp : LargestSparseParameter k r) :
    3 * (r : ℝ) * Real.log r ≤ Real.log k ∧
    Real.log k < 3 * ((r : ℝ) + 1) * Real.log ((r : ℝ) + 1) := by
  have hr : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have hk : 0 < k := (pow_pos hr _).trans_le hp.2.1
  have hnext : k < (r+1)^(3*(r+1)) := by
    by_contra h
    have := hp.2.2 (r+1) (by omega) (by omega)
    omega
  constructor
  · have h := Real.log_le_log (by positivity : (0 : ℝ) < (r : ℝ)^(3*r))
      (show (r : ℝ)^(3*r) ≤ k by exact_mod_cast hp.2.1)
    simpa [Real.log_pow, Nat.cast_mul, mul_assoc] using h
  · have h := Real.log_lt_log (by positivity : (0 : ℝ) < k)
      (show (k : ℝ) < ((r : ℝ)+1)^(3*(r+1)) by exact_mod_cast hnext)
    simpa [Real.log_pow, Nat.cast_mul, Nat.cast_add, mul_assoc] using h

/-- Explicit two-sided form of the parameter estimate in `thm:hardness`(b). -/
theorem parameterRate : ParameterRate := by
  intro k r hk hp
  have hr : (2 : ℝ) ≤ r := by exact_mod_cast hp.1
  have hr0 : (0 : ℝ) < r := by linarith
  have hs0 : 0 < (r : ℝ)+1 := by positivity
  obtain ⟨hlow, hupp⟩ := parameter_log_bounds k r hp
  have hlogr : (1/2 : ℝ) ≤ Real.log r := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hr
    norm_num at h
    linarith
  have hL : (r : ℝ)+1 ≤ Real.log k := by
    have := mul_le_mul_of_nonneg_left hlogr (by positivity : 0 ≤ 3*(r : ℝ))
    nlinarith
  have hL0 : 0 < Real.log k := by linarith
  have hLL0 : 0 < Real.log (Real.log k) := Real.log_pos (by linarith)
  have hsL := Real.log_le_log hs0 hL
  have hlower : Real.log k ≤ 6*(r : ℝ)*Real.log (Real.log k) := by
    have hm := mul_le_mul_of_nonneg_left hsL (by positivity : 0 ≤ 3*((r : ℝ)+1))
    have hn := mul_nonneg (show 0 ≤ (r : ℝ)-1 by linarith) hLL0.le
    nlinarith
  have hlogS := Real.log_le_sub_one_of_pos hs0
  have hpoly : 3*((r : ℝ)+1)*Real.log ((r : ℝ)+1) ≤ ((r : ℝ)+1)^3 := by
    have hm := mul_le_mul_of_nonneg_left hlogS (by positivity : 0 ≤ 3*((r : ℝ)+1))
    have hn := mul_nonneg (sq_nonneg ((r : ℝ)-1)) (show 0 ≤ (r : ℝ)+1 by positivity)
    nlinarith
  have hLL := Real.log_le_log hL0 (hupp.le.trans hpoly)
  rw [Real.log_pow] at hLL
  have hsquare : (r : ℝ)+1 ≤ (r : ℝ)^2 := by nlinarith
  have hlogsq := Real.log_le_log hs0 hsquare
  rw [Real.log_pow] at hlogsq
  have hLLr : Real.log (Real.log k) ≤ 6*Real.log r := by norm_num at hLL hlogsq; linarith
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 6*Real.log (Real.log k))).mpr
    nlinarith
  · apply (le_div_iff₀ hLL0).mpr
    have := mul_le_mul_of_nonneg_left hLLr hr0.le
    nlinarith

end SubmodularSecretary.HardnessRate
end

/-! ## GreedyHarmonic -/
section
namespace SubmodularSecretary
open Finset

/-- Elementary trapezoid bound for the logarithm, proved by differentiation. -/
theorem log_le_half_sub_inv (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ (x-x⁻¹)/2 := by
  let g : ℝ → ℝ := fun y => y-y⁻¹-2*Real.log y
  have hd (y : ℝ) (hy : 1 ≤ y) :
      HasDerivAt g (1 - -(y^2)⁻¹ - 2*y⁻¹) y := by
    have hy0 : y ≠ 0 := by linarith
    convert ((hasDerivAt_id y).sub ((hasDerivAt_id y).inv hy0)).sub
      ((Real.hasDerivAt_log hy0).const_mul 2) using 1 <;> simp [g, div_eq_mul_inv]
    rfl
  have hm : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    intro y hy
    have hy0 : y ≠ 0 := by have := interior_subset hy; simp only [Set.mem_Ici] at this; linarith
    have he : 1 - -(y^2)⁻¹ - 2*y⁻¹ = (1-y⁻¹)^2 := by field_simp; ring
    rw [he]; positivity
  have h := hm (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
  dsimp [g] at h
  norm_num at h
  linarith

theorem log_step_trapezoid (l : ℕ) (hl : 1 ≤ l) :
    Real.log ((l+1 : ℕ) : ℝ)-Real.log (l : ℝ) ≤
      ((1 : ℝ)/l+1/(l+1 : ℕ))/2 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hp : (0 : ℝ) < (l+1 : ℕ) := by positivity
  have h := log_le_half_sub_inv (((l+1 : ℕ) : ℝ)/l)
    ((le_div_iff₀ hl0).mpr (by push_cast; linarith))
  rw [Real.log_div (ne_of_gt hp) (ne_of_gt hl0)] at h
  convert h using 1 <;> push_cast <;> field_simp <;> ring

/-- Trapezoid improvement over the ordinary harmonic-integral estimate. -/
theorem harmonic_trapezoid (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    Real.log (n : ℝ)-Real.log (s : ℝ)+(1/(s : ℝ)-1/(n : ℝ))/2 ≤
      ∑ l ∈ Ico s n, (1 : ℝ)/l := by
  induction n, hsn using Nat.le_induction with
  | base => simp
  | succ n hsn ih =>
    have hn : 1 ≤ n := hs.trans hsn
    have h := log_step_trapezoid n hn
    rw [sum_Ico_succ_top hsn]
    push_cast at h ⊢
    linarith

theorem greedyBeta_log_lower (n s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    (s : ℝ)/n*Real.log ((n : ℝ)/s) ≤ greedyBeta n s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hn0 : (0 : ℝ) < n := hs0.trans_le (by exact_mod_cast hsn)
  have hr : 0 ≤ 1/(s : ℝ)-1/(n : ℝ) := sub_nonneg.mpr
    (one_div_le_one_div_of_le hs0 (by exact_mod_cast hsn))
  have h := harmonic_trapezoid n s hs hsn
  rw [Real.log_div (ne_of_gt hn0) (ne_of_gt hs0)]
  exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hs0.le hn0.le)

end SubmodularSecretary
end

/-! ## HardnessRate.Benchmark -/
section
namespace SubmodularSecretary.HardnessRate

/-- The exact benchmark correction asserted in `thm:hardness`(b). -/
theorem benchmarkRate : BenchmarkRate := by
  intro r hr
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hm0 : 0 < (r : ℝ)-1 := by linarith
  have hx : 0 < 1-1/(r : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hr0).mpr (by linarith)
  have ht := log_le_half_sub_inv ((r : ℝ)/((r : ℝ)-1))
    ((le_div_iff₀ hm0).mpr (by linarith))
  have heq : (r : ℝ)/((r : ℝ)-1) = (1-1/(r : ℝ))⁻¹ := by field_simp
  rw [heq, Real.log_inv, inv_inv] at ht
  have hlog : -1-1/(2*((r : ℝ)-1)) ≤ (r : ℝ)*Real.log (1-1/(r : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left ht hr0.le
    have halg : (r : ℝ)*(((1-1/(r : ℝ))⁻¹-(1-1/(r : ℝ)))/2) =
        1+1/(2*((r : ℝ)-1)) := by
      rw [← heq]
      field_simp
      <;> ring
    nlinarith
  have hp : Real.exp ((r : ℝ)*Real.log (1-1/(r : ℝ))) = (1-1/(r : ℝ))^r := by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  have hexp := Real.add_one_le_exp (-1/(2*((r : ℝ)-1)))
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-1)).le
  have hsplit : Real.exp (-1-1/(2*((r : ℝ)-1))) =
      Real.exp (-1)*Real.exp (-1/(2*((r : ℝ)-1))) := by rw [← Real.exp_add]; congr 1; ring
  have he' := Real.exp_le_exp.mpr hlog
  rw [hp, hsplit] at he'
  have hfinal : Real.exp (-1) - Real.exp (-1)/(2*((r : ℝ)-1)) ≤
      (1-1/(r : ℝ))^r := by
    calc
      _ = Real.exp (-1)*(-1/(2*((r : ℝ)-1))+1) := by ring
      _ ≤ _ := hmul.trans he'
  linarith

end SubmodularSecretary.HardnessRate
end

/-! ## CoverageClosure -/
section
namespace SubmodularSecretary.Hardness
open Finset

/-- Coverage may be presented on any finite universe and then encoded by Fin. -/
theorem coverage_of_fintype {n : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (w : U → ℝ) (c : Fin n → Finset U) (hw : ∀ u, 0 ≤ w u) :
    Coverage (fun S => ∑ u ∈ S.biUnion c, w u) := by
  classical
  let e := Fintype.equivFin U
  refine ⟨Fintype.card U, fun u => w (e.symm u), fun i => (c i).map e.toEmbedding,
    fun u => hw _, ?_⟩
  intro S
  have heq : S.biUnion (fun i => (c i).map e.toEmbedding) = (S.biUnion c).map e.toEmbedding := by
    ext u
    simp only [mem_biUnion, mem_map, Equiv.toEmbedding_apply]
    aesop
  rw [heq, sum_map]
  simp

/-- Disjoint coverage universes realize a sum of finitely many coverage terms. -/
theorem coverage_block_sum {n L U : ℕ} (w : Fin L → Fin U → ℝ)
    (c : Fin L → Fin n → Finset (Fin U)) (hw : ∀ b u, 0 ≤ w b u) :
    Coverage (fun S => ∑ b, ∑ u ∈ S.biUnion (c b), w b u) := by
  classical
  let C (e : Fin n) : Finset (Fin L × Fin U) := univ.filter (fun p => p.2 ∈ c p.1 e)
  have hf := coverage_of_fintype (fun p : Fin L × Fin U => w p.1 p.2) C
    (fun p => hw p.1 p.2)
  convert hf using 1
  funext S
  have heq : S.biUnion C = univ.filter (fun p => p.2 ∈ S.biUnion (c p.1)) := by
    ext p
    simp [C]
  rw [heq, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [← sum_filter]
  congr 1
  ext u
  simp

end SubmodularSecretary.Hardness
end

/-! ## MultiConstruction -/
section
/-! Disjoint sparse blocks on a single fixed ground set of L*m labels. -/
namespace SubmodularSecretary.Hardness
open Finset

noncomputable def blockSelected {L m : ℕ} (b : Fin L) (S : Finset (Fin (L*m))) : Finset (Fin m) :=
  univ.filter (fun e => finProdFinEquiv (b,e) ∈ S)

noncomputable def multiObjective (L m r M : ℕ)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) : Objective (L*m) :=
  fun S => ∑ b, sparseObjective m r M (φ b) (blockSelected b S)

theorem multiObjective_coverage (L m r M : ℕ)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) : Coverage (multiObjective L m r M φ) := by
  classical
  let C (b : Fin L) (e : Fin (L*m)) :=
    (univ.filter (fun a : Fin m => finProdFinEquiv (b,a) = e)).biUnion (sparseCovers m r M (φ b))
  have hC (S : Finset (Fin (L*m))) (b : Fin L) :
      S.biUnion (C b) = (blockSelected b S).biUnion (sparseCovers m r M (φ b)) := by
    ext u
    simp only [C, blockSelected, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, he, a, ha, hu⟩
      exact ⟨a, ha ▸ he, hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨finProdFinEquiv (b,a), ha, a, rfl, hu⟩
  have h := coverage_block_sum (fun (_b : Fin L) (_u : Fin (Fintype.card (SparseUniverse r M))) =>
    (1 : ℝ)/(r : ℝ)^M) C (fun _ _ => by positivity)
  unfold multiObjective sparseObjective
  simpa only [hC] using h

theorem blockSelected_card_sum {L m : ℕ} (S : Finset (Fin (L*m))) :
    ∑ b : Fin L, (blockSelected b S).card = S.card := by
  classical
  have h := finProdFinEquiv.sum_comp (fun e : Fin (L*m) => if e ∈ S then (1 : ℕ) else 0)
  rw [Fintype.sum_prod_type] at h
  simpa [blockSelected] using h

theorem blockSelected_mono {L m : ℕ} {A B : Finset (Fin (L*m))} (h : A ⊆ B) (b : Fin L) :
    blockSelected b A ⊆ blockSelected b B := by
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, h (mem_filter.mp he).2⟩

theorem multiObjective_nonnegative (L m r M : ℕ)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) : Nonnegative (multiObjective L m r M φ) :=
  (coverage_properties (multiObjective_coverage L m r M φ)).2.1

/-- Agreement of revealed block types suffices for every query on that prefix. -/
theorem multiObjective_congr {L m r M : ℕ}
    (φ ψ : Fin L → (Fin m ↪ (Fin M × Fin r))) (S : Finset (Fin (L*m)))
    (h : ∀ b e, finProdFinEquiv (b,e) ∈ S → φ b e = ψ b e) :
    multiObjective L m r M φ S = multiObjective L m r M ψ S := by
  apply sum_congr rfl
  intro b _
  exact sparseObjective_congr (φ b) (ψ b) (blockSelected b S)
    (fun e he => h b e (mem_filter.mp he).2)

def blockEmbedding {L m : ℕ} (b : Fin L) : Fin m ↪ Fin (L*m) where
  toFun a := finProdFinEquiv (b,a)
  inj' := fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2

noncomputable def assembleBlocks {L m : ℕ} (S : Fin L → Finset (Fin m)) : Finset (Fin (L*m)) :=
  univ.biUnion (fun b => (S b).map (blockEmbedding b))

@[simp] theorem blockSelected_assemble {L m : ℕ} (S : Fin L → Finset (Fin m)) (b : Fin L) :
    blockSelected b (assembleBlocks S) = S b := by
  classical
  ext a
  simp only [blockSelected, mem_filter, mem_univ, true_and, assembleBlocks,
    mem_biUnion, mem_map, blockEmbedding, true_and]
  constructor
  · rintro ⟨c, d, hd, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
    exact hd
  · exact fun h => ⟨b, a, h, rfl⟩

theorem assembleBlocks_card_le {L m : ℕ} (S : Fin L → Finset (Fin m)) :
    (assembleBlocks S).card ≤ ∑ b, (S b).card := by
  unfold assembleBlocks
  exact card_biUnion_le.trans_eq (by simp)

@[simp] theorem blockSelected_singleton {L m : ℕ} (b c : Fin L) (a : Fin m) :
    blockSelected b {finProdFinEquiv (c,a)} = if b = c then {a} else ∅ := by
  classical
  ext d
  simp only [blockSelected, mem_filter, mem_univ, true_and, mem_singleton]
  have heq : finProdFinEquiv (b,d) = finProdFinEquiv (c,a) ↔ b = c ∧ d = a := by
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  rw [heq]
  by_cases h : b = c <;> simp [h]

theorem multiObjective_singleton {L m r M : ℕ} (hr : 0 < r)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) (b : Fin L) (a : Fin m) :
    multiObjective L m r M φ {finProdFinEquiv (b,a)} = 1/(r : ℝ) := by
  unfold multiObjective
  simp_rw [blockSelected_singleton]
  have heq (c : Fin L) : sparseObjective m r M (φ c) (if c = b then {a} else ∅) =
      if c = b then 1/(r : ℝ) else 0 := by
    split_ifs
    · exact sparse_singleton_value hr (φ c) a
    · simp [sparseObjective]
  simp_rw [heq]
  simp

theorem multi_optimum_positive {L m r M k : ℕ} (hL : 0 < L) (hm : 0 < m)
    (hr : 0 < r) (hk : 1 ≤ k) (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) :
    0 < optimum k (multiObjective L m r M φ) := by
  let b : Fin L := ⟨0, hL⟩
  let a : Fin m := ⟨0, hm⟩
  have h := le_optimum k (multiObjective L m r M φ) {finProdFinEquiv (b,a)} (by simpa using hk)
  rw [multiObjective_singleton hr φ b a] at h
  exact (by positivity : (0 : ℝ) < 1/r).trans_le h

end SubmodularSecretary.Hardness
end

/-! ## FiniteCoordinates -/
section
/-! Splitting one coordinate of a finite product by an explicit involution.
These sum identities are the finite counterpart of the later Fubini step. -/
namespace SubmodularSecretary.Hardness
open Finset

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B]

/-- Exchange the selected coordinate with an additional independent draw. -/
def exchangeCoordinate (b : B) : ((B → I) × I) ≃ ((B → I) × I) where
  toFun p := (Function.update p.1 b p.2, p.1 b)
  invFun p := (Function.update p.1 b p.2, p.1 b)
  left_inv := by rintro ⟨φ, ψ⟩; simp
  right_inv := by rintro ⟨φ, ψ⟩; simp

/-- Resampling one coordinate preserves the full uniform finite sum. -/
theorem sum_update_coordinate (b : B) (F : (B → I) → ℝ) :
    (∑ φ : B → I, ∑ ψ : I, F (Function.update φ b ψ)) =
      Fintype.card I * ∑ φ : B → I, F φ := by
  classical
  have h := (exchangeCoordinate (I := I) b).sum_comp (fun p => F p.1)
  simp only [Fintype.sum_prod_type, exchangeCoordinate] at h
  change (∑ φ : B → I, ∑ ψ : I, F (Function.update φ b ψ)) = ∑ φ : B → I, ∑ _ψ : I, F φ at h
  rw [h]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]

/-- Any inequality proved after fixing all but one coordinate can be summed
without introducing a conditional probability space. -/
theorem sum_coordinate_bound [Nonempty I] (b : B) (F G : (B → I) → ℝ) (c : ℝ)
    (h : ∀ φ, (∑ ψ : I, F (Function.update φ b ψ)) ≤
      c * ∑ ψ : I, G (Function.update φ b ψ)) :
    ∑ φ : B → I, F φ ≤ c * ∑ φ : B → I, G φ := by
  have hh := sum_le_sum (fun φ (_ : φ ∈ (univ : Finset (B → I))) => h φ)
  rw [← mul_sum, sum_update_coordinate, sum_update_coordinate] at hh
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hN).mp
  nlinarith

/-- The marginal of each coordinate is uniform, expressed without division. -/
theorem sum_coordinate_function (b : B) (f : I → ℝ) :
    (Fintype.card I : ℝ) * ∑ φ : B → I, f (φ b) =
      Fintype.card (B → I) * ∑ ψ : I, f ψ := by
  have h := sum_update_coordinate b (fun φ => f (φ b))
  simpa only [Function.update_self, sum_const, card_univ, nsmul_eq_mul] using h.symm

end SubmodularSecretary.Hardness
end

/-! ## SparseConcavity -/
section
/-! Analytic inequalities used only for allocating the budget across blocks.
The random instance and the adaptive coupling themselves remain finite. -/
namespace SubmodularSecretary.Hardness
open Finset

noncomputable def coverageCurve (r x : ℝ) : ℝ := 1-Real.exp (x*Real.log (1-1/r))

theorem exp_supporting_line (x y : ℝ) : Real.exp y * (1+(x-y)) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [← Real.exp_add] at h
  have heq : y+(x-y) = x := by ring
  simpa [heq, add_comm] using h

theorem coverageCurve_nat (r : ℝ) (hr : 1 < r) (b : ℕ) :
    coverageCurve r b = 1-(1-1/r)^b := by
  have hq : 0 < 1-1/r := by
    have := (div_lt_one (by linarith : 0 < r)).mpr hr
    linarith
  rw [coverageCurve, Real.exp_nat_mul, Real.exp_log hq]

/-- Jensen's inequality for the coverage curve, proved by summing supporting
lines of exp. The budget enters only as a bound on the sum of block counts. -/
theorem coverageCurve_sum_le {L : ℕ} (hL : 0 < L) (r k : ℝ) (hr : 1 < r)
    (x : Fin L → ℝ) (hx : ∑ i, x i ≤ k) :
    ∑ i, coverageCurve r (x i) ≤ L * coverageCurve r (k/L) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  let a := Real.log (1-1/r)
  let t := k/(L : ℝ)
  let c := Real.exp (t*a)
  have ha : a ≤ 0 := Real.log_nonpos (by
    have : 1/r < 1 := (div_lt_one (by linarith)).mpr hr
    linarith) (by
      have : 0 ≤ 1/r := by positivity
      linarith)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have ht : (L : ℝ)*t = k := by dsimp [t]; field_simp
  have hpoint (i : Fin L) : c+c*a*x i-c*a*t ≤ Real.exp (x i*a) := by
    convert exp_supporting_line (x i*a) (t*a) using 1 <;> dsimp [c] <;> ring
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin L))) => hpoint i)
  have heq : (∑ i : Fin L, (c+c*a*x i-c*a*t)) =
      L*c+c*a*((∑ i, x i)-L*t) := by
    rw [sum_sub_distrib, sum_add_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  rw [heq, ht] at hsum
  have hpos := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc ha) (sub_nonpos.mpr hx)
  have hsum' : (L : ℝ)*c ≤ ∑ i, Real.exp (x i*a) := by nlinarith
  unfold coverageCurve
  rw [sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change (L : ℝ) - ∑ i, Real.exp (x i*a) ≤ L*(1-c)
  nlinarith

/-- Beyond r selections in a block the coverage curve has slope at most 1/r. -/
theorem coverageCurve_increment (r : ℕ) (hr : 2 ≤ r) (x : ℝ) (hx : r ≤ x) :
    coverageCurve r x ≤ (1-(1-1/(r : ℝ))^r) + (x-r)/r := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hr0 : (0 : ℝ) < r := by linarith
  let q : ℝ := 1-1/(r : ℝ)
  have hq0 : 0 < q := by
    have := (div_lt_one hr0).mpr hr1
    dsimp [q]
    linarith
  have hq1 : q ≤ 1 := by
    have : (0 : ℝ) ≤ 1/r := by positivity
    dsimp [q]
    linarith
  have hlog : -Real.log q ≤ 1/((r : ℝ)-1) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq0)
    rw [Real.log_inv] at h
    have heq : q⁻¹-1 = 1/((r : ℝ)-1) := by
      dsimp [q]
      field_simp [show (r : ℝ)-1 ≠ 0 by linarith]
      <;> ring
    rwa [heq] at h
  have hpow : q^r ≤ q := by
    simpa using pow_le_pow_of_le_one hq0.le hq1 (by omega : 1 ≤ r)
  have hlog0 : 0 ≤ -Real.log q := neg_nonneg.mpr (Real.log_nonpos hq0.le hq1)
  have hslope : q^r * (-Real.log q) ≤ 1/(r : ℝ) := by
    have h := mul_le_mul hpow hlog hlog0 hq0.le
    have heq : q * (1/((r : ℝ)-1)) = 1/(r : ℝ) := by
      dsimp [q]
      field_simp [show (r : ℝ)-1 ≠ 0 by linarith]
      <;> ring
    rwa [heq] at h
  have hs := exp_supporting_line (x*Real.log q) ((r : ℝ)*Real.log q)
  rw [Real.exp_nat_mul, Real.exp_log hq0] at hs
  have hmul := mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hx)
  unfold coverageCurve
  change 1-Real.exp (x*Real.log q) ≤ (1-q^r)+(x-r)/r
  have heq : (x-(r : ℝ))/r = (1/(r : ℝ))*(x-r) := by ring
  rw [heq]
  nlinarith

theorem coverageCurve_nonnegative (r x : ℝ) (hr : 1 < r) (hx : 0 ≤ x) :
    0 ≤ coverageCurve r x := by
  have hq0 : 0 ≤ 1-1/r := by
    have h := (div_lt_one (by linarith : 0 < r)).mpr hr
    linarith
  have hq1 : 1-1/r ≤ 1 := by
    have h : 0 ≤ 1/r := by positivity
    linarith
  have hlog := Real.log_nonpos hq0 hq1
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hlog)
  exact sub_nonneg.mpr he

end SubmodularSecretary.Hardness
end

/-! ## MultiOnline -/
section
namespace SubmodularSecretary.Hardness
open Finset MeasureTheory

noncomputable def multiBadCount {L m r M : ℕ} (pos : Fin (L*m) → ℕ)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) (A : Finset (Fin (L*m))) : ℕ :=
  ∑ b, ((blockSelected b A).filter (LaterMate (fun e => pos (finProdFinEquiv (b,e))) (φ b))).card

/-- The policy remains predictable when one block's injection is varied and
all other block assignments are held fixed. -/
theorem multi_block_predictable {Ω : Type} {L m r M k : ℕ}
    (P : Policy Ω (L*m)) (seed : Ω) (π : Equiv.Perm (Fin (L*m)))
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) (b : Fin L)
    (ψ ψ' : Fin m ↪ (Fin M × Fin r)) (i : Fin m)
    (h : ∀ e, (π.symm (finProdFinEquiv (b,e))).val ≤
      (π.symm (finProdFinEquiv (b,i))).val → ψ e = ψ' e) :
    i ∈ blockSelected b (output P k (multiObjective L m r M (Function.update φ b ψ)) seed π) ↔
      i ∈ blockSelected b (output P k (multiObjective L m r M (Function.update φ b ψ')) seed π) := by
  simp only [blockSelected, mem_filter, mem_univ, true_and]
  apply output_prefix_congr P k seed π _ _ (finProdFinEquiv (b,i))
  intro S hS
  apply multiObjective_congr
  intro c e he
  by_cases hc : c = b
  · subst c
    simp only [Function.update_self]
    exact h e (hS _ he)
  · simp [Function.update_of_ne hc]

/-- One block's later-mate charge, averaged over the entire product of
injections, is at most ρ times its expected number of accepted elements. -/
theorem multi_block_mate_bound {Ω : Type} {L m r M k : ℕ} (hsize : m < M*r)
    (P : Policy Ω (L*m)) (seed : Ω) (π : Equiv.Perm (Fin (L*m))) (b : Fin L) :
    (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
      (((blockSelected b (output P k (multiObjective L m r M φ) seed π)).filter
        (LaterMate (fun e => (π.symm (finProdFinEquiv (b,e))).val) (φ b))).card : ℝ)) ≤
      (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ)) *
        ∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
          ((blockSelected b (output P k (multiObjective L m r M φ) seed π)).card : ℝ) := by
  classical
  have : Nonempty (Fin m ↪ (Fin M × Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize.le)
  apply sum_coordinate_bound b
  intro φ
  let A (ψ : Fin m ↪ (Fin M × Fin r)) :=
    blockSelected b (output P k (multiObjective L m r M (Function.update φ b ψ)) seed π)
  have h := selected_later_mates_le_selected
    (fun e : Fin m => (π.symm (finProdFinEquiv (b,e))).val) (by simpa using hsize) A
    (fun i ψ ψ' h => multi_block_predictable P seed π φ b ψ ψ' i h)
  simpa only [Function.update_self, Fintype.card_fin, A] using h

/-- Summing blocks charges each accepted element once, so the total is kρ. -/
theorem multi_total_mate_bound {Ω : Type} {L m r M k : ℕ} (hsize : m < M*r)
    (P : Policy Ω (L*m)) (seed : Ω) (π : Equiv.Perm (Fin (L*m))) :
    (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
      (multiBadCount (fun e => (π.symm e).val) φ
        (output P k (multiObjective L m r M φ) seed π) : ℝ)) ≤
      (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ)) * k *
        Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) := by
  have h := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin L))) =>
    multi_block_mate_bound (k := k) hsize P seed π b)
  rw [← mul_sum, sum_comm] at h
  have hcard (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) :
      (∑ b : Fin L,
        ((blockSelected b (output P k (multiObjective L m r M φ) seed π)).card : ℝ)) =
      ((output P k (multiObjective L m r M φ) seed π).card : ℝ) := by
    exact_mod_cast blockSelected_card_sum (output P k (multiObjective L m r M φ) seed π)
  rw [sum_comm (f := fun b φ => ((blockSelected b
    (output P k (multiObjective L m r M φ) seed π)).card : ℝ))] at h
  simp_rw [hcard] at h
  have hleft : (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
      (multiBadCount (fun e => (π.symm e).val) φ
        (output P k (multiObjective L m r M φ) seed π) : ℝ)) =
      ∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)), ∑ b : Fin L,
        (((blockSelected b (output P k (multiObjective L m r M φ) seed π)).filter
          (LaterMate (fun e => (π.symm (finProdFinEquiv (b,e))).val) (φ b))).card : ℝ) := by
    simp only [multiBadCount, Nat.cast_sum]
  rw [hleft]
  have hcap : (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
      ((output P k (multiObjective L m r M φ) seed π).card : ℝ)) ≤
      (k : ℝ) * Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) := by
    calc
      _ ≤ ∑ _φ : Fin L → (Fin m ↪ (Fin M × Fin r)), (k : ℝ) :=
        sum_le_sum (fun φ _ => by exact_mod_cast output_cap P k (multiObjective L m r M φ) seed π)
      _ = _ := by simp [mul_comm]
  have hmul := mul_le_mul_of_nonneg_left hcap
    (show (0 : ℝ) ≤ (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ)) by positivity)
  exact h.trans (by simpa only [mul_assoc] using hmul)

/-- The deterministic value bound after removing later-mate elements in every
block, using the single total budget in Jensen's inequality. -/
theorem multi_pathwise_bound {L m r M k : ℕ} (hL : 0 < L) (hr : 2 ≤ r)
    (pos : Fin (L*m) → ℕ) (hpos : Function.Injective pos)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) (A : Finset (Fin (L*m))) (hA : A.card ≤ k) :
    multiObjective L m r M φ A ≤ L * coverageCurve r ((k : ℝ)/L) +
      (multiBadCount pos φ A : ℝ)/r := by
  classical
  let C (b : Fin L) := (blockSelected b A).filter
    (fun e => ¬LaterMate (fun e => pos (finProdFinEquiv (b,e))) (φ b) e)
  let B (b : Fin L) := (blockSelected b A).filter
    (LaterMate (fun e => pos (finProdFinEquiv (b,e))) (φ b))
  have hpoint (b : Fin L) :
      sparseObjective m r M (φ b) (blockSelected b A) ≤
        coverageCurve r (C b).card + (B b).card/(r : ℝ) := by
    have hbpos : Function.Injective (fun e : Fin m => pos (finProdFinEquiv (b,e))) := by
      intro e e' he
      exact (Prod.mk.inj (finProdFinEquiv.injective (hpos he))).2
    have hinj : Set.InjOn (fun e => (φ b e).1) (C b) := by
      simpa only [C, coe_filter, Set.mem_ofPred_eq] using
        retained_groups_injective (fun e => pos (finProdFinEquiv (b,e))) hbpos (φ b) (blockSelected b A)
    have heq : C b ∪ B b = blockSelected b A := by
      ext e
      simp only [C, B, mem_union, mem_filter]
      tauto
    have h := sparse_union_le (by omega : 0 < r) (φ b) (C b) (B b)
    rw [heq, distinct_groups_value (by omega : 0 < r) (φ b) (C b) hinj] at h
    rw [coverageCurve_nat (r : ℝ) (by exact_mod_cast (by omega : 1 < r))]
    exact h
  have hcounts : (∑ b : Fin L, ((C b).card : ℝ)) ≤ k := by
    have hnat : (∑ b : Fin L, (C b).card) ≤ k := by
      calc
        _ ≤ ∑ b : Fin L, (blockSelected b A).card := sum_le_sum (fun b _ => card_filter_le _ _)
        _ ≤ k := by rw [blockSelected_card_sum]; exact hA
    exact_mod_cast hnat
  have hj := coverageCurve_sum_le hL (r : ℝ) k
    (by exact_mod_cast (by omega : 1 < r)) (fun b => ((C b).card : ℝ)) hcounts
  have hs := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin L))) => hpoint b)
  rw [sum_add_distrib, ← sum_div] at hs
  have hz : (∑ b : Fin L, ((B b).card : ℝ)) = multiBadCount pos φ A := by
    simp only [multiBadCount, B, Nat.cast_sum]
  rw [hz] at hs
  exact hs.trans (add_le_add hj le_rfl)

/-- Multi-block online bound for every seed and arrival permutation. -/
theorem multi_policy_online_sum {Ω : Type} {L m r M k : ℕ} (hL : 0 < L) (hr : 2 ≤ r)
    (hsize : m < M*r) (P : Policy Ω (L*m)) (seed : Ω) (π : Equiv.Perm (Fin (L*m))) :
    (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
      multiObjective L m r M φ (output P k (multiObjective L m r M φ) seed π)) ≤
      (L * coverageCurve r ((k : ℝ)/L) +
        k * (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ))/r) *
          Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) := by
  have hpos : Function.Injective (fun e : Fin (L*m) => (π.symm e).val) :=
    fun _ _ h => π.symm.injective (Fin.ext h)
  have hs := sum_le_sum (fun φ (_ : φ ∈ (univ : Finset (Fin L → (Fin m ↪ (Fin M × Fin r))))) =>
    multi_pathwise_bound hL hr _ hpos φ _ (output_cap P k (multiObjective L m r M φ) seed π))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div] at hs
  have hz := multi_total_mate_bound (k := k) hsize P seed π
  have hdiv := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ r)
  calc
    _ ≤ (Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) : ℝ) *
        (L * coverageCurve r ((k : ℝ)/L)) +
        ((((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ)) * k *
          Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r)))) / r := hs.trans (add_le_add le_rfl hdiv)
    _ = _ := by ring

theorem multi_randomized_online_sum {Ω : Type} [MeasurableSpace Ω] {L m r M k : ℕ}
    (hL : 0 < L) (hr : 2 ≤ r) (hsize : m < M*r)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω (L*m)) (ha : Admissible law P k) :
    (∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)), expectedValue law P k (multiObjective L m r M φ)) ≤
      (L * coverageCurve r ((k : ℝ)/L) +
        k * (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ))/r) *
          Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) :=
  expectedValue_sum_le law P ha (multiObjective L m r M) _
    (fun seed π => multi_policy_online_sum hL hr hsize P seed π)

end SubmodularSecretary.Hardness
end

/-! ## MultiOffline -/
section
namespace SubmodularSecretary.Hardness
open Finset

/-- Every successful block contributes one to a feasible offline solution. -/
theorem multi_optimum_ge_successes {L m r M k : ℕ} (hr : 0 < r) (hk : L*r ≤ k)
    (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) :
    (∑ b : Fin L, if 0 < completeCount (φ b) then (1 : ℝ) else 0) ≤
      optimum k (multiObjective L m r M φ) := by
  classical
  have hex (b : Fin L) : ∃ S : Finset (Fin m), S.card ≤ r ∧
      (if 0 < completeCount (φ b) then (1 : ℝ) else 0) ≤ sparseObjective m r M (φ b) S := by
    by_cases hb : 0 < completeCount (φ b)
    · obtain ⟨g, hg⟩ := (completeCount_pos_iff (φ b)).mp hb
      have hgroup : ∀ v : Fin r, ∃ e : Fin m, φ b e = (g,v) := by
        intro v
        obtain ⟨e, _, he⟩ := mem_image.mp (hg (mem_image.mpr ⟨v, mem_univ _, rfl⟩))
        exact ⟨e, he⟩
      obtain ⟨S, hS, hcomp⟩ := complete_group_feasible m r M (φ b) g hgroup
      exact ⟨S, hS, by rw [if_pos hb, complete_group_value m r M hr (φ b) S g hcomp]⟩
    · exact ⟨∅, by simp, by simp [hb, sparseObjective]⟩
  choose S hS hval using hex
  have hcard : (assembleBlocks S).card ≤ k := by
    calc
      _ ≤ ∑ b, (S b).card := assembleBlocks_card_le S
      _ ≤ ∑ _b : Fin L, r := sum_le_sum (fun b _ => hS b)
      _ ≤ k := by simpa using hk
  have hopt := le_optimum k (multiObjective L m r M φ) (assembleBlocks S) hcard
  unfold multiObjective at hopt
  simp only [blockSelected_assemble] at hopt
  exact (sum_le_sum (fun b _ => hval b)).trans hopt

/-- Average offline optimum, with independent block injections represented by
the finite product space. -/
theorem multi_optimum_sum_lower {L m r M k : ℕ} (hr : 0 < r) (hrm : r ≤ m)
    (hm : m ≤ M*r) (hM : 2 ≤ M) (hk : L*r ≤ k) :
    (Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) : ℝ) * L *
      ((M * inclusionProb m (M*r) r)/(1+M * inclusionProb m (M*r) r)) ≤
      ∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)), optimum k (multiObjective L m r M φ) := by
  classical
  have : Nonempty (Fin m ↪ (Fin M × Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  have hN : (0 : ℝ) < Fintype.card (Fin m ↪ (Fin M × Fin r)) := by exact_mod_cast Fintype.card_pos
  let q : ℝ := (M * inclusionProb m (M*r) r)/(1+M * inclusionProb m (M*r) r)
  have hg := complete_group_probability hr hrm hm hM
  have hcount : q * Fintype.card (Fin m ↪ (Fin M × Fin r)) ≤
      ∑ ψ : Fin m ↪ (Fin M × Fin r), if 0 < completeCount ψ then (1 : ℝ) else 0 := by
    have h := (le_div_iff₀ hN).mp hg
    simpa only [sum_boole] using h
  have one (b : Fin L) :
      (Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) : ℝ)*q ≤
        ∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)),
          if 0 < completeCount (φ b) then (1 : ℝ) else 0 := by
    have heq := sum_coordinate_function b
      (fun ψ : Fin m ↪ (Fin M × Fin r) => if 0 < completeCount ψ then (1 : ℝ) else 0)
    have hmul := mul_le_mul_of_nonneg_left hcount
      (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r)))))
    apply (mul_le_mul_iff_right₀ hN).mp
    nlinarith
  have hsum := sum_le_sum (fun b (_ : b ∈ (univ : Finset (Fin L))) => one b)
  rw [sum_comm] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h := sum_le_sum (fun φ (_ : φ ∈ (univ : Finset (Fin L → (Fin m ↪ (Fin M × Fin r))))) =>
    multi_optimum_ge_successes hr hk φ)
  dsimp [q] at hsum
  nlinarith

end SubmodularSecretary.Hardness
end

/-! ## MultiExtraction -/
section
namespace SubmodularSecretary.Hardness
open Finset MeasureTheory

theorem fixed_instance_of_two_sum_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (A O : ι → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 < D)
    (hO : ∀ i, 0 < O i) (hA : ∑ i, A i ≤ C * Fintype.card ι)
    (hopt : D * Fintype.card ι ≤ ∑ i, O i) :
    ∃ i, A i / O i ≤ C/D := by
  apply fixed_instance_of_sum_bound A O (C/D) hO
  calc
    _ ≤ C * Fintype.card ι := hA
    _ = (C/D) * (D * Fintype.card ι) := by field_simp
    _ ≤ (C/D) * ∑ i, O i := mul_le_mul_of_nonneg_left hopt (by positivity)

/-- The master ratio bound of Section 6, for actual randomized online policies. -/
theorem multi_block_hard_instance {Ω : Type} [MeasurableSpace Ω]
    {L m r M k : ℕ} (hL : 0 < L) (hr : 2 ≤ r) (hrm : r ≤ m)
    (hsize : m < M*r) (hM : 2 ≤ M) (hk : L*r ≤ k)
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω (L*m)) (ha : Admissible law P k) :
    ∃ f : Objective (L*m), Coverage f ∧ 0 < optimum k f ∧
      competitiveRatio law P k f ≤
        (coverageCurve r ((k : ℝ)/L) +
          k * (((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ))/(L*r)) *
            (1+1/(M * inclusionProb m (M*r) r)) := by
  classical
  have : Nonempty (Fin m ↪ (Fin M × Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsize.le)
  let χ : ℝ := M * inclusionProb m (M*r) r
  let ρ : ℝ := ((r-1 : ℕ) : ℝ)*(m-1 : ℕ)/(M*r-1 : ℕ)
  let C : ℝ := L * coverageCurve r ((k : ℝ)/L) + k*ρ/r
  let D : ℝ := L * (χ/(1+χ))
  have hχ : 0 < χ := by
    have hM' : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    exact mul_pos hM' (inclusionProb_pos m (M*r) r hrm (hrm.trans hsize.le))
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hC : 0 ≤ C := by
    have hg := coverageCurve_nonnegative (r : ℝ) ((k : ℝ)/L)
      (by exact_mod_cast (by omega : 1 < r)) (by positivity)
    dsimp [C, ρ]
    positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hopt (φ : Fin L → (Fin m ↪ (Fin M × Fin r))) :
      0 < optimum k (multiObjective L m r M φ) := by
    apply multi_optimum_positive hL (by omega) (by omega) _ φ
    have : 0 < L*r := Nat.mul_pos hL (by omega)
    omega
  have hmean : D * Fintype.card (Fin L → (Fin m ↪ (Fin M × Fin r))) ≤
      ∑ φ : Fin L → (Fin m ↪ (Fin M × Fin r)), optimum k (multiObjective L m r M φ) := by
    have h := multi_optimum_sum_lower (L := L) (k := k) (by omega : 0 < r) hrm hsize.le hM hk
    dsimp [D, χ]
    nlinarith [h]
  obtain ⟨φ, hφ⟩ := fixed_instance_of_two_sum_bounds
    (fun φ => expectedValue law P k (multiObjective L m r M φ))
    (fun φ => optimum k (multiObjective L m r M φ)) C D hC hD hopt
    (multi_randomized_online_sum hL hr hsize law P ha) hmean
  refine ⟨multiObjective L m r M φ, multiObjective_coverage L m r M φ, hopt φ, ?_⟩
  unfold competitiveRatio
  convert hφ using 1
  change (coverageCurve r ((k : ℝ)/L) + k*ρ/((L : ℝ)*r))*(1+1/χ) = C/D
  dsimp [C, D]
  field_simp
  <;> ring

end SubmodularSecretary.Hardness
end

/-! ## PolynomialHardness -/
section
namespace SubmodularSecretary.Hardness
open MeasureTheory

/-- The finite polynomial-size bound holds for every admissible sparse
parameter, including the largest one selected in Theorem 6.1(b). -/
theorem polynomial_sparse_hardness {Ω : Type} [MeasurableSpace Ω] (k r : ℕ)
    (hr : 2 ≤ r) (hk : r^(3*r) ≤ k)
    (law : Measure Ω) [IsProbabilityMeasure law]
    (P : (n : ℕ) → Policy Ω n) (ha : ∀ n, Admissible law (P n) k) :
    ∃ (n : ℕ) (f : Objective n), k ≤ n ∧ n ≤ k^2 ∧ Coverage f ∧ 0 < optimum k f ∧
      competitiveRatio law (P n) k f ≤ 1-(1-1/(r : ℝ))^r + 2/(r : ℝ)^2 + 4*r/k := by
  let L := k/r
  let R := r^3
  have hR : 2 ≤ R := by dsimp [R]; nlinarith [Nat.pow_le_pow_left hr 3]
  have hs := sparse_size_parameters r R hr hR
  have hb := rounded_blocks k r hr hk
  have hL : 0 < L := hb.1
  have hbudget : L*r ≤ k := hb.2.1
  have hmk : r*R^r = r^(3*r+1) := by dsimp [R]; rw [← pow_mul, pow_succ]; ring
  obtain ⟨f, hf, ho, hv⟩ := multi_block_hard_instance hL hr hs.1 hs.2.1 hs.2.2 hbudget
    law (P (L*(r*R^r))) (ha _)
  refine ⟨L*(r*R^r), f, ?_, ?_, hf, ho, hv.trans ?_⟩
  · rw [hmk]; exact hb.2.2.2.2
  · rw [hmk]; exact polynomial_input_size k r hk
  let ρ : ℝ := ((r-1 : ℕ) : ℝ)*(r*R^r-1 : ℕ)/(R^(r+1)*r-1 : ℕ)
  let χ : ℝ := (R^(r+1) : ℕ) * inclusionProb (r*R^r) (R^(r+1)*r) r
  let g : ℝ := 1-(1-1/(r : ℝ))^r
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hk0 : (0 : ℝ) < k := by
    have : 0 < L*r := Nat.mul_pos hL (by omega)
    exact_mod_cast this.trans_le hbudget
  have hbudget' : (L : ℝ)*r ≤ k := by exact_mod_cast hbudget
  have hg0 : 0 ≤ g := by
    have h := coverageCurve_nonnegative (r : ℝ) r (by linarith) hr0.le
    rwa [coverageCurve_nat (r : ℝ) (by linarith)] at h
  have hg1 : g ≤ 1 := by
    have h := Real.exp_pos ((r : ℝ)*Real.log (1-1/(r : ℝ)))
    have heq := coverageCurve_nat (r : ℝ) (by linarith) r
    unfold coverageCurve at heq
    dsimp [g]
    linarith
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ : ρ ≤ ((r : ℝ)-1)/(r : ℝ)^3 := by
    have h := sparse_mate_fraction_le r R hr hR
    simpa only [ρ, R, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, Nat.cast_pow] using h
  have hχ : (r : ℝ)^3/2 ≤ χ := by
    have h := sparse_complete_mean_lower r R hr hR
    simpa only [χ, R, Nat.cast_pow] using h
  have hd : 0 ≤ ((k : ℝ)-L*r)/(L*r) := div_nonneg (by linarith) (by positivity)
  have hδ : ((k : ℝ)-L*r)/(L*r) ≤ 2*r/k := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ)*r) hk0).mpr
    have hrem : (k : ℝ)-L*r ≤ r := by
      have h : ((k-L*r : ℕ) : ℝ) < r := by exact_mod_cast hb.2.2.2.1
      rw [Nat.cast_sub hbudget, Nat.cast_mul] at h
      linarith
    have hhalf : (k : ℝ) ≤ 2*((L : ℝ)*r) := by exact_mod_cast hb.2.2.1
    have hmul := mul_le_mul hrem hhalf hk0.le hr0.le
    nlinarith
  have hcurve : coverageCurve r ((k : ℝ)/L) ≤ g+((k : ℝ)-L*r)/(L*r) := by
    have hx : (r : ℝ) ≤ (k : ℝ)/L := (le_div_iff₀ hL').mpr (by nlinarith)
    have h := coverageCurve_increment r hr ((k : ℝ)/L) hx
    convert h using 1 <;> dsimp [g] <;> field_simp <;> ring
  have herr := rounded_ratio_bound g (coverageCurve r ((k : ℝ)/L)) ρ χ r k L
    hg0 hg1 hr' hL' hk0 hd hδ hcurve hρ0 hρ hχ (sparse_error_multiplier r hr ρ χ hρ0 hρ hχ)
  exact herr

end Hardness
open MeasureTheory

/-- Theorem 6.1(b), with the largest sparse parameter and n ≤ k². -/
theorem polynomialSizeHardness : PolynomialSizeHardness := by
  intro k r _ hparam Ω _ law hlaw P ha
  have : IsProbabilityMeasure law := hlaw
  exact Hardness.polynomial_sparse_hardness k r hparam.1 hparam.2.1 law P ha

end SubmodularSecretary
end

/-! ## HardnessRate.Hardness -/
section
namespace SubmodularSecretary.HardnessRate
open MeasureTheory

/-- The finite source expression is at most the explicit rate, with C = 36. -/
theorem finite_error_bound (k r : ℕ) (hk : 64 ≤ k)
    (hp : LargestSparseParameter k r) :
    1-(1-1/(r : ℝ))^r + 2/(r : ℝ)^2 + 4*r/k ≤
      1-Real.exp (-1)+36*Real.log (Real.log k)/Real.log k := by
  have hrnat : 2 ≤ r := hp.1
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hrnat
  have hr0 : (0 : ℝ) < r := by linarith
  have hm0 : 0 < (r : ℝ)-1 := by linarith
  have hk' : (64 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL0 : 0 < Real.log k := Real.log_pos (by linarith)
  have hl := (parameterRate k r hk hp).1
  have hlogr : (1/2 : ℝ) ≤ Real.log r := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hm := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hr'
    norm_num at h
    linarith
  have hL := (parameter_log_bounds k r hp).1
  have hLL0 : 0 < Real.log (Real.log k) := by
    apply Real.log_pos
    have := mul_le_mul_of_nonneg_left hlogr (by positivity : 0 ≤ 3*(r : ℝ))
    nlinarith
  have hinv : 1/(r : ℝ) ≤ 6*Real.log (Real.log k)/Real.log k := by
    have hl' := (div_le_iff₀ (by positivity : 0 < 6*Real.log (Real.log k))).mp hl
    apply (div_le_div_iff₀ hr0 hL0).mpr
    nlinarith
  have he : Real.exp (-1) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (by norm_num)
  have hbench := benchmarkRate r hp.1
  have hfirst : Real.exp (-1)/(2*((r : ℝ)-1)) ≤ 1/(r : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*((r : ℝ)-1)) hr0).mpr
    have := mul_le_mul_of_nonneg_right he hr0.le
    nlinarith
  have hsecond : 2/(r : ℝ)^2 ≤ 1/(r : ℝ) := by
    apply (div_le_div_iff₀ (by positivity : 0 < (r : ℝ)^2) hr0).mpr
    nlinarith
  have hpow : r^2 ≤ k :=
    (Nat.pow_le_pow_right (by omega : 0 < r) (by omega : 2 ≤ 3*r)).trans hp.2.1
  have hpow' : (r : ℝ)^2 ≤ k := by exact_mod_cast hpow
  have hthird : 4*(r : ℝ)/k ≤ 4/(r : ℝ) := by
    apply (div_le_div_iff₀ hk0 hr0).mpr
    nlinarith
  have hsum : 1-(1-1/(r : ℝ))^r + 2/(r : ℝ)^2 + 4*r/k ≤
      1-Real.exp (-1)+6/(r : ℝ) := by
    calc
      _ ≤ (1-Real.exp (-1)+1/(r : ℝ))+1/(r : ℝ)+4/(r : ℝ) :=
        add_le_add (add_le_add (hbench.trans (add_le_add le_rfl hfirst)) hsecond) hthird
      _ = _ := by ring
  calc
    _ ≤ 1-Real.exp (-1)+6/(r : ℝ) := hsum
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 6)
      convert add_le_add_left hm (1-Real.exp (-1)) using 1 <;> ring

/-- `thm:hardness`(b) and `thm:hardness-intro`(b), with the absolute
constant 36, uniformly over all admissible randomized algorithm families. -/
theorem explicitRateHardness : ExplicitRateHardness := by
  refine ⟨36, by norm_num, ?_⟩
  intro k hk Ω _ law hlaw P ha
  obtain ⟨r, hr⟩ := exists_largestSparseParameter k hk
  obtain ⟨n, f, hkn, hnk, hf, ho, hv⟩ :=
    polynomialSizeHardness k r hk hr Ω _ law hlaw P ha
  exact ⟨n, f, hkn, hnk, hf, ho, hv.trans (finite_error_bound k r hk hr)⟩

end SubmodularSecretary.HardnessRate
end

/-! ## DigonCoupling -/
section
namespace SubmodularSecretary
open Finset

/-- The first endpoint cannot distinguish adjacent scales with opposite orientations. -/
theorem digon_first_decision {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (seed : Ω) (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : (π.symm a).val < (π.symm b).val) (μ K : ℝ) (j : ℕ) :
    a ∈ output P k (muDigon μ K a b (j+1)) seed π ↔
      a ∈ output P k (muDigon μ K b a j) seed π := by
  apply output_prefix_congr
  intro S hS
  have hb : b ∉ S := by intro h; have := hS b h; omega
  simp [muDigon, hb]

/-- If the first endpoint is selected, its light-instance value is at most
(μ+1/K) times optimum; if rejected, the heavy-instance value is at most 1/K. -/
theorem digon_paired_value {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (seed : Ω) (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : (π.symm a).val < (π.symm b).val) (μ K : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hK : 1 ≤ K) (j : ℕ) :
    muDigon μ K a b (j+1) (output P k (muDigon μ K a b (j+1)) seed π)/K^(j+2) +
      muDigon μ K b a j (output P k (muDigon μ K b a j) seed π)/K^(j+1) ≤ 1+μ+1/K := by
  have hK0 : 0 < K := by linarith
  have hKne : K ≠ 0 := ne_of_gt hK0
  have hp : 0 < K^(j+1) := pow_pos hK0 _
  have hq : 0 < K^(j+2) := pow_pos hK0 _
  have hratio : K^(j+1)/K^(j+2) = 1/K := by rw [show j+2 = (j+1)+1 by omega, pow_succ]; field_simp <;> ring
  have hratio' : K^j/K^(j+1) = 1/K := by rw [pow_succ]; field_simp <;> ring
  have hsame := digon_first_decision P k seed π a b hab μ K j
  have hL := div_le_one_of_le₀
    (muDigon_le μ K hμ1 hK a b (j+1) (output P k (muDigon μ K a b (j+1)) seed π)) hq.le
  have hH := div_le_one_of_le₀
    (muDigon_le μ K hμ1 hK b a j (output P k (muDigon μ K b a j) seed π)) hp.le
  by_cases ha : a ∈ output P k (muDigon μ K a b (j+1)) seed π
  · have ha' := hsame.mp ha
    have hbnd : muDigon μ K a b (j+1) (output P k (muDigon μ K a b (j+1)) seed π)/K^(j+2) ≤ μ+1/K := by
      simp only [muDigon, if_pos ha]
      split_ifs
      · rw [show j+1+1 = j+2 by omega, mul_div_cancel_right₀ μ (ne_of_gt hq)]
        exact le_add_of_nonneg_right (by positivity)
      · rw [hratio]; linarith
    linarith
  · have ha' : a ∉ output P k (muDigon μ K b a j) seed π := fun h => ha (hsame.mpr h)
    have hbnd : muDigon μ K b a j (output P k (muDigon μ K b a j) seed π)/K^(j+1) ≤ 1/K := by
      simp only [muDigon, if_neg ha']
      split_ifs
      · exact hratio'.le
      · simp; positivity
    linarith

end SubmodularSecretary
end

/-! ## RatioAverages -/
section
namespace SubmodularSecretary
open Finset MeasureTheory

theorem competitiveRatio_average {Ω : Type} [MeasurableSpace Ω] {n k : ℕ}
    (law : Measure Ω) (P : Policy Ω n) (f : Objective n) :
    competitiveRatio law P k f =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ∑ π, ∫ seed, f (output P k f seed π)/optimum k f ∂law := by
  unfold competitiveRatio expectedValue
  simp_rw [integral_div]
  rw [← sum_div]
  ring

/-- Ratios, not unnormalized values, are averaged over the hidden instances. -/
theorem competitiveRatio_sum_le {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {n k : ℕ}
    (law : Measure Ω) [IsProbabilityMeasure law] (P : Policy Ω n) (ha : Admissible law P k)
    (f : ι → Objective n) (C : ℝ)
    (h : ∀ seed π, (∑ i, f i (output P k (f i) seed π)/optimum k (f i)) ≤ C) :
    ∑ i, competitiveRatio law P k (f i) ≤ C := by
  classical
  have hπ (π : Equiv.Perm (Fin n)) :
      (∑ i, ∫ seed, f i (output P k (f i) seed π)/optimum k (f i) ∂law) ≤ C := by
    have hi (i : ι) := (ha (f i) π).div_const (optimum k (f i))
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ ≤ ∫ _seed : Ω, C ∂law := integral_mono
        (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const C) (fun seed => h seed π)
      _ = C := by simp
  simp_rw [competitiveRatio_average]
  rw [← mul_sum, sum_comm]
  have hN : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ _π : Equiv.Perm (Fin n), C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => hπ π)) (by positivity)
    _ = C := by simp [hN]

end SubmodularSecretary
end

/-! ## DigonCounting -/
section
namespace SubmodularSecretary
open Finset MeasureTheory

/-- Pair adjacent levels, leaving exactly two boundary cases. -/
theorem adjacent_pair_sum (N : ℕ) (hN : 1 ≤ N) (x y : ℕ → ℝ) (C : ℝ)
    (hx : ∀ j, x j ≤ 1) (hy : ∀ j, y j ≤ 1)
    (hp : ∀ j, x (j+1)+y j ≤ C) :
    (∑ j ∈ range N, (x j+y j)) ≤ (N-1 : ℕ)*C+2 := by
  cases N with
  | zero => omega
  | succ N =>
    have hs : (∑ j ∈ range N, (x (j+1)+y j)) ≤ N*C := by
      calc
        _ ≤ ∑ _j ∈ range N, C := sum_le_sum (fun j _ => hp j)
        _ = _ := by simp
    rw [sum_add_distrib, sum_range_succ', sum_range_succ]
    rw [sum_add_distrib] at hs
    simp only [Nat.add_one_sub_one]
    linarith [hx 0, hy N]

theorem digon_ordered_sum {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ)
    (seed : Ω) (π : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : (π.symm a).val < (π.symm b).val) (μ K : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (∑ j ∈ range N,
      (muDigon μ K a b j (output P k (muDigon μ K a b j) seed π)/K^(j+1) +
       muDigon μ K b a j (output P k (muDigon μ K b a j) seed π)/K^(j+1))) ≤
      (N-1 : ℕ)*(1+μ+1/K)+2 := by
  apply adjacent_pair_sum N hN
  · intro j
    exact div_le_one_of_le₀ (muDigon_le μ K hμ1 hK a b j _) (by positivity)
  · intro j
    exact div_le_one_of_le₀ (muDigon_le μ K hμ1 hK b a j _) (by positivity)
  · intro j
    exact digon_paired_value P k seed π a b hab μ K hμ0 hμ1 hK j

/-- Fixing two labels suffices; the family in the statement also contains all
other label pairs. This bound holds separately for every seed and permutation. -/
theorem digon_pathwise_sum {Ω : Type} {n : ℕ} (P : Policy Ω n) (k : ℕ) (hk : 1 ≤ k)
    (seed : Ω) (π : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) (μ K : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hK : 1 ≤ K) (N : ℕ) (hN : 1 ≤ N) :
    (∑ p : Bool × Fin N,
      let f := if p.1 then muDigon μ K a b p.2.val else muDigon μ K b a p.2.val
      f (output P k f seed π)/optimum k f) ≤ (N-1 : ℕ)*(1+μ+1/K)+2 := by
  have heq : (π.symm a).val ≠ (π.symm b).val := by
    intro h; exact hab (π.symm.injective (Fin.ext h))
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true]
  simp_rw [muDigon_optimum k hk μ K hμ1 hK b a hab.symm,
    muDigon_optimum k hk μ K hμ1 hK a b hab]
  rw [← sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (f := fun j =>
    muDigon μ K a b j (output P k (muDigon μ K a b j) seed π)/K^(j+1) +
    muDigon μ K b a j (output P k (muDigon μ K b a j) seed π)/K^(j+1))]
  rcases lt_or_gt_of_ne heq with hlt | hgt
  · have h := digon_ordered_sum P k seed π a b hlt μ K hμ0 hμ1 hK N hN
    simpa only [add_comm] using h
  · simpa only [add_comm] using digon_ordered_sum P k seed π b a hgt μ K hμ0 hμ1 hK N hN

end SubmodularSecretary
end

/-! ## DigonBarrier -/
section
namespace SubmodularSecretary
open Finset MeasureTheory

theorem digon_error_bound (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 ≤ μ) :
    ((digonLevels ε-1 : ℕ) : ℝ)*(1+μ+1/(digonLevels ε+1 : ℝ))+2 ≤
      2*digonLevels ε*((1+μ)/2+ε) := by
  let N := digonLevels ε
  have hN : 1 ≤ N := le_max_left _ _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hceil : 1/ε ≤ (N : ℝ) :=
    (Nat.le_ceil (1/ε)).trans (by exact_mod_cast (le_max_right 1 ⌈1/ε⌉₊))
  have hεN : 1 ≤ (N : ℝ)*ε := (div_le_iff₀ hε).mp hceil
  have hfrac : ((N : ℝ)-1)*(1/((N : ℝ)+1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    apply div_le_one_of_le₀ <;> linarith
  change ((N-1 : ℕ) : ℝ)*(1+μ+1/(N+1 : ℝ))+2 ≤ 2*N*((1+μ)/2+ε)
  rw [Nat.cast_sub hN, Nat.cast_one]
  nlinarith

/-- The finite family is fixed in HalfStatements.lean; no policy-specific
objective construction or information assumption is hidden in this theorem. -/
theorem muDigonBarrier : MuDigonBarrier := by
  classical
  intro n k hn hk μ hμ0 hμ1 ε hε Ω _ law hlaw P ha
  haveI := hlaw
  let N := digonLevels ε
  let K : ℝ := N+1
  have hN : 1 ≤ N := le_max_left _ _
  haveI : NeZero N := ⟨by omega⟩
  have hK : 1 ≤ K := by dsimp [K]; have := Nat.cast_nonneg (α := ℝ) N; linarith
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  let family : Bool × Fin N → Objective n := fun p =>
    if p.1 then muDigon μ K a b p.2.val else muDigon μ K b a p.2.val
  have hs := competitiveRatio_sum_le law P ha family
    ((N-1 : ℕ)*(1+μ+1/K)+2)
    (fun seed π => digon_pathwise_sum P k hk seed π a b hab μ K hμ0 hμ1 hK N hN)
  have herr := digon_error_bound ε μ hε hμ0
  have hs' : (∑ p, competitiveRatio law P k (family p)) ≤
      ((1+μ)/2+ε) * ∑ _p : Bool × Fin N, (1 : ℝ) := by
    calc
      _ ≤ (N-1 : ℕ)*(1+μ+1/K)+2 := hs
      _ ≤ 2*N*((1+μ)/2+ε) := herr
      _ = _ := by simp [Fintype.card_prod]; ring
  obtain ⟨p,hp⟩ := Hardness.fixed_instance_of_sum_bound
    (fun p => competitiveRatio law P k (family p)) (fun _ => (1 : ℝ))
    ((1+μ)/2+ε) (fun _ => by norm_num) hs'
  simp only [div_one] at hp
  have good (u v : Fin n) (huv : u ≠ v) (j : Fin N) :
      muDigon μ K u v j.val ∈ muDigonFamily n μ ε ∧
      Nonnegative (muDigon μ K u v j.val) ∧ Submodular (muDigon μ K u v j.val) ∧
      Normalized (muDigon μ K u v j.val) ∧ MonotonicityRatio μ (muDigon μ K u v j.val) ∧
      0 < optimum k (muDigon μ K u v j.val) := by
    refine ⟨?_, muDigon_nonnegative μ K hμ0 (by linarith) u v _,
      muDigon_submodular μ K hμ0 hμ1 (by linarith) u v _,
      muDigon_normalized μ K u v _, muDigon_monotonicity μ K hμ0 hμ1 hK u v _, ?_⟩
    · apply mem_biUnion.mpr
      refine ⟨(u,v), by simp [huv], ?_⟩
      exact mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, rfl⟩
    · rw [muDigon_optimum k hk μ K hμ1 hK u v huv]
      exact pow_pos (by linarith) _
  refine ⟨family p, ?_⟩
  rcases p with ⟨bit,j⟩
  cases bit
  · exact ⟨(good b a hab.symm j).1, (good b a hab.symm j).2.1,
      (good b a hab.symm j).2.2.1, (good b a hab.symm j).2.2.2.1,
      (good b a hab.symm j).2.2.2.2.1, (good b a hab.symm j).2.2.2.2.2, hp⟩
  · exact ⟨(good a b hab j).1, (good a b hab j).2.1,
      (good a b hab j).2.2.1, (good a b hab j).2.2.2.1,
      (good a b hab j).2.2.2.2.1, (good a b hab j).2.2.2.2.2, hp⟩

end SubmodularSecretary
end
