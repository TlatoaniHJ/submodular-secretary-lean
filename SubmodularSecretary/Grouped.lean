import SubmodularSecretary.FanAnalysis
import SubmodularSecretary.FanConstruction
import SubmodularSecretary.FanModel
import SubmodularSecretary.Model
import SubmodularSecretary.Pricing

/-! ## Transfer.GadgetObjective -/
section
/-! Rank-minus-bad objectives allowing a smaller independent bad set, so the
modular initial levels and pair/matroid sums use one interface. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- A good basis and an independent bad set partition the atoms. Unlike
`TwoBases`, the bad set need not span; this includes modular components. -/
structure Gadget (a : ℕ) extends RankMatroid a where
  good : Finset (Fin a)
  bad : Finset (Fin a)
  disjoint : Disjoint good bad
  cover : good ∪ bad = univ
  good_indep : rank good = good.card
  good_spans : rank good = rank univ
  bad_indep : rank bad = bad.card

noncomputable def gadgetObjective {a : ℕ} (M : Gadget a) : Objective a :=
  fun S => (M.rank S : ℝ) - (S ∩ M.bad).card

def TwoBases.toGadget {a : ℕ} (M : TwoBases a) : Gadget a where
  toRankMatroid := M.toRankMatroid
  good := M.good
  bad := M.bad
  disjoint := M.disjoint
  cover := M.cover
  good_indep := M.good_rank.trans M.good_card.symm
  good_spans := M.good_rank
  bad_indep := M.bad_rank.trans M.bad_card.symm

@[simp] theorem gadgetObjective_twoBases {a : ℕ} (M : TwoBases a) :
    gadgetObjective M.toGadget = matroidObjective M := rfl

theorem gadgetObjective_normalized {a : ℕ} (M : Gadget a) :
    Normalized (gadgetObjective M) := by
  simp [Normalized, gadgetObjective, rank_empty M.toRankMatroid]

theorem gadgetObjective_nonnegative {a : ℕ} (M : Gadget a) :
    Nonnegative (gadgetObjective M) := by
  intro S
  have h := M.rank_mono (S ∩ M.bad) S inter_subset_left
  rw [rank_eq_card_of_subset M.toRankMatroid inter_subset_right M.bad_indep] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

theorem gadgetObjective_submodular {a : ℕ} (M : Gadget a) :
    Submodular (gadgetObjective M) := by
  intro S T
  have h : (M.rank (S ∪ T) : ℝ) + M.rank (S ∩ T) ≤ M.rank S + M.rank T := by
    exact_mod_cast M.rank_submodular S T
  have hc := card_union_add_card_inter (S ∩ M.bad) (T ∩ M.bad)
  have hu : (S ∩ M.bad) ∪ (T ∩ M.bad) = (S ∪ T) ∩ M.bad := by
    ext e; simp only [mem_union, mem_inter]; tauto
  have hi : (S ∩ M.bad) ∩ (T ∩ M.bad) = (S ∩ T) ∩ M.bad := by
    ext e; simp only [mem_inter]; tauto
  rw [hu, hi] at hc
  have hc' : (((S ∪ T) ∩ M.bad).card : ℝ) + ((S ∩ T) ∩ M.bad).card =
      (S ∩ M.bad).card + (T ∩ M.bad).card := by exact_mod_cast hc
  simp only [gadgetObjective]
  linarith

theorem gadgetObjective_le_rank {a : ℕ} (M : Gadget a) (S : Finset (Fin a)) :
    gadgetObjective M S ≤ M.rank univ := by
  have h : (M.rank S : ℝ) ≤ M.rank univ := by
    exact_mod_cast M.rank_mono S univ (subset_univ S)
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans h

theorem gadgetObjective_eq_card_of_good {a : ℕ} (M : Gadget a)
    {S : Finset (Fin a)} (hS : S ⊆ M.good) : gadgetObjective M S = S.card := by
  have hi : S ∩ M.bad = ∅ := disjoint_iff_inter_eq_empty.mp (M.disjoint.mono_left hS)
  simp [gadgetObjective, hi, rank_eq_card_of_subset M.toRankMatroid hS M.good_indep]

theorem gadgetObjective_eq_zero_of_bad {a : ℕ} (M : Gadget a)
    {S : Finset (Fin a)} (hS : S ⊆ M.bad) : gadgetObjective M S = 0 := by
  simp [gadgetObjective, inter_eq_left.mpr hS,
    rank_eq_card_of_subset M.toRankMatroid hS M.bad_indep]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.DirectSum -/
section
/-! Constructive finite direct sums of the atom gadgets. These let the modular,
pair, and matroid components be assembled without postulating a rank function. -/
namespace SubmodularSecretary.Transfer
open Finset

abbrev SumAtoms {c : ℕ} (a : Fin c → ℕ) := (j : Fin c) × Fin (a j)
noncomputable abbrev sumIndex {c : ℕ} (a : Fin c → ℕ) :
    SumAtoms a ≃ Fin (Fintype.card (SumAtoms a)) := Fintype.equivFin _
noncomputable abbrev componentCarrier {c : ℕ} (a : Fin c → ℕ) (j : Fin c) (e : Fin (a j)) :
    Fin (Fintype.card (SumAtoms a)) := sumIndex a ⟨j,e⟩

noncomputable def sliceEquiv {c : ℕ} (a : Fin c → ℕ)
    (S : Finset (Fin (Fintype.card (SumAtoms a)))) :
    ((j : Fin c) × {e : Fin (a j) // componentCarrier a j e ∈ S}) ≃
      {e : Fin (Fintype.card (SumAtoms a)) // e ∈ S} where
  toFun x := ⟨componentCarrier a x.1 x.2.val, x.2.property⟩
  invFun x := ⟨((sumIndex a).symm x.val).1,
    ⟨((sumIndex a).symm x.val).2, by
      change (sumIndex a) ((sumIndex a).symm x.val) ∈ S
      rw [(sumIndex a).apply_symm_apply]
      exact x.property⟩⟩
  left_inv := by
    rintro ⟨j,⟨e,he⟩⟩
    have hi : Function.Injective (fun x : ((j : Fin c) ×
        {e : Fin (a j) // componentCarrier a j e ∈ S}) =>
        (⟨x.1, x.2.val⟩ : SumAtoms a)) := by
      rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ h
      obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.mp h
      have heq : x = y := eq_of_heq hxy
      subst y
      rfl
    apply hi
    exact (sumIndex a).symm_apply_apply ⟨j,e⟩
  right_inv := by
    intro x
    apply Subtype.ext
    exact (sumIndex a).apply_symm_apply x.val

theorem sum_card_components {c : ℕ} (a : Fin c → ℕ)
    (S : Finset (Fin (Fintype.card (SumAtoms a)))) :
    (∑ j, (carriedAtoms (componentCarrier a j) S).card) = S.card := by
  have h := Fintype.card_congr (sliceEquiv a S)
  simpa [Fintype.card_sigma, Fintype.card_subtype, carriedAtoms] using h

noncomputable def sumGood {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, Gadget (a j)) :
    Finset (Fin (Fintype.card (SumAtoms a))) :=
  univ.filter (fun e => ((sumIndex a).symm e).2 ∈ (M ((sumIndex a).symm e).1).good)
noncomputable def sumBad {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, Gadget (a j)) :
    Finset (Fin (Fintype.card (SumAtoms a))) :=
  univ.filter (fun e => ((sumIndex a).symm e).2 ∈ (M ((sumIndex a).symm e).1).bad)

@[simp] theorem component_sumGood {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, Gadget (a j)) (j : Fin c) :
    carriedAtoms (componentCarrier a j) (sumGood M) = (M j).good := by
  ext e
  simp only [carriedAtoms, mem_filter, mem_univ, true_and, sumGood]
  exact Iff.of_eq (congrArg (fun x : SumAtoms a => x.2 ∈ (M x.1).good)
    ((sumIndex a).symm_apply_apply ⟨j,e⟩))

@[simp] theorem component_sumBad {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, Gadget (a j)) (j : Fin c) :
    carriedAtoms (componentCarrier a j) (sumBad M) = (M j).bad := by
  ext e
  simp only [carriedAtoms, mem_filter, mem_univ, true_and, sumBad]
  exact Iff.of_eq (congrArg (fun x : SumAtoms a => x.2 ∈ (M x.1).bad)
    ((sumIndex a).symm_apply_apply ⟨j,e⟩))

@[simp] theorem carriedAtoms_univ {a n : ℕ} (carrier : Fin a → Fin n) :
    carriedAtoms carrier univ = univ := by ext e; simp

noncomputable def directSumRank {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, RankMatroid (a j)) :
    RankMatroid (Fintype.card (SumAtoms a)) where
  rank S := ∑ j, (M j).rank (carriedAtoms (componentCarrier a j) S)
  rank_le_card S := by
    calc
      _ ≤ ∑ j, (carriedAtoms (componentCarrier a j) S).card :=
        sum_le_sum fun j _ => (M j).rank_le_card _
      _ = _ := sum_card_components a S
  rank_mono S T hST := by
    apply sum_le_sum
    intro j _
    apply (M j).rank_mono
    intro e he
    exact (mem_carriedAtoms _ _ _).mpr (hST ((mem_carriedAtoms _ _ _).mp he))
  rank_submodular S T := by
    simp only [carriedAtoms_union, carriedAtoms_inter, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    exact (M j).rank_submodular _ _

/-- The direct sum is constructed from genuine rank axioms and disjoint atom
sets. In particular, no submodularity or optimum conclusion is assumed. -/
noncomputable def directSumGadget {c : ℕ} {a : Fin c → ℕ} (M : ∀ j, Gadget (a j)) :
    Gadget (Fintype.card (SumAtoms a)) where
  toRankMatroid := directSumRank (fun j => (M j).toRankMatroid)
  good := sumGood M
  bad := sumBad M
  disjoint := by
    apply disjoint_left.mpr
    intro e he hb
    simp only [sumGood, sumBad, mem_filter, mem_univ, true_and] at he hb
    exact disjoint_left.mp (M ((sumIndex a).symm e).1).disjoint he hb
  cover := by
    ext e
    simp only [mem_union, sumGood, sumBad, mem_filter, mem_univ, true_and, iff_true]
    have h : ((sumIndex a).symm e).2 ∈
        (M ((sumIndex a).symm e).1).good ∪ (M ((sumIndex a).symm e).1).bad := by
      rw [(M ((sumIndex a).symm e).1).cover]
      exact mem_univ _
    exact mem_union.mp h
  good_indep := by
    simp only [directSumRank, component_sumGood]
    have h := sum_card_components a (sumGood M)
    simp only [component_sumGood] at h
    simpa only [fun j => (M j).good_indep] using h
  good_spans := by
    simp only [directSumRank, component_sumGood, carriedAtoms_univ]
    apply sum_congr rfl
    intro j _
    exact (M j).good_spans
  bad_indep := by
    simp only [directSumRank, component_sumBad]
    have h := sum_card_components a (sumBad M)
    simp only [component_sumBad] at h
    simpa only [fun j => (M j).bad_indep] using h

/-- The modular initial levels fit the same gadget interface. -/
def modularGadget (a : ℕ) : Gadget a where
  rank := Finset.card
  rank_le_card _ := le_rfl
  rank_mono _ _ h := card_le_card h
  rank_submodular S T := (card_union_add_card_inter S T).le
  good := univ
  bad := ∅
  disjoint := disjoint_empty_right _
  cover := union_empty _
  good_indep := rfl
  good_spans := rfl
  bad_indep := rfl

end SubmodularSecretary.Transfer
end

/-! ## Transfer.DirectSumCoordinates -/
section
/-! Coordinates and value decomposition for the actual finite direct sum. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- The good atoms in a direct sum are precisely the tagged component good atoms. -/
noncomputable def directSumGoodEquiv {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) :
    {e // e ∈ (directSumGadget M).good} ≃ ((j : Fin c) × {e // e ∈ (M j).good}) :=
  (sliceEquiv a (sumGood M)).symm.trans (Equiv.sigmaCongrRight fun j =>
    Equiv.subtypeEquivRight fun e => by
      have h := congrArg (fun S => e ∈ S) (component_sumGood M j)
      simpa only [mem_carriedAtoms] using Iff.of_eq h)

/-- The bad atoms have the analogous component coordinates. -/
noncomputable def directSumBadEquiv {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) :
    {e // e ∈ (directSumGadget M).bad} ≃ ((j : Fin c) × {e // e ∈ (M j).bad}) :=
  (sliceEquiv a (sumBad M)).symm.trans (Equiv.sigmaCongrRight fun j =>
    Equiv.subtypeEquivRight fun e => by
      have h := congrArg (fun S => e ∈ S) (component_sumBad M j)
      simpa only [mem_carriedAtoms] using Iff.of_eq h)

/-- The global rank-minus-bad value is exactly the sum of component values. -/
theorem directSum_objective {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) (S : Finset (Fin (Fintype.card (SumAtoms a)))) :
    gadgetObjective (directSumGadget M) S =
      ∑ j, gadgetObjective (M j) (carriedAtoms (componentCarrier a j) S) := by
  have hc := sum_card_components a (S ∩ sumBad M)
  simp only [carriedAtoms_inter, component_sumBad] at hc
  have hc' : (∑ j, ((carriedAtoms (componentCarrier a j) S ∩ (M j).bad).card : ℝ)) =
      ((S ∩ sumBad M).card : ℝ) := by exact_mod_cast hc
  simp only [gadgetObjective, directSumGadget, directSumRank, Nat.cast_sum, sum_sub_distrib]
  rw [hc']

/-- A basis is coordinatized by the rank, with no choice of a representable matroid. -/
noncomputable def goodBasisEquiv {a r : ℕ} (M : Gadget a) (hr : M.rank univ = r) :
    {e // e ∈ M.good} ≃ Fin r :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, ← M.good_indep, M.good_spans, hr])

/-- Explicit one-to-one coordinates for either basis of a two-basis matroid. -/
noncomputable def badBasisEquiv {a r : ℕ} (M : TwoBases a) (hr : M.rank univ = r) :
    {e // e ∈ M.bad} ≃ Fin r :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, M.bad_card, hr])

end SubmodularSecretary.Transfer
end

/-! ## Transfer.FiberPlacement -/
section
/-! Injective placement in disjoint finite level pools from exact capacity
bounds. This supplies the deterministic base injection before level shuffles. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def fiberSlot {α : Type*} [Fintype α] {m : ℕ}
    (ν : Fin m → ℕ) (dest : α → Fin m)
    (hcap : ∀ j, Fintype.card {x // dest x = j} ≤ ν j) (j : Fin m) :
    {x // dest x = j} ↪ Fin (ν j) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hcap j))

noncomputable def fiberPlacement {α : Type*} [Fintype α] {m : ℕ}
    (ν : Fin m → ℕ) (dest : α → Fin m)
    (hcap : ∀ j, Fintype.card {x // dest x = j} ≤ ν j) : α ↪ SumAtoms ν :=
  (Equiv.sigmaFiberEquiv dest).symm.toEmbedding.trans
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) (fiberSlot ν dest hcap))

@[simp] theorem fiberPlacement_level {α : Type*} [Fintype α] {m : ℕ}
    (ν : Fin m → ℕ) (dest : α → Fin m)
    (hcap : ∀ j, Fintype.card {x // dest x = j} ≤ ν j) (x : α) :
    (fiberPlacement ν dest hcap x).1 = dest x := rfl

noncomputable def flatPlacement {α : Type*} [Fintype α] {m : ℕ}
    (ν : Fin m → ℕ) (dest : α → Fin m)
    (hcap : ∀ j, Fintype.card {x // dest x = j} ≤ ν j) :
    α ↪ Fin (Fintype.card (SumAtoms ν)) :=
  (fiberPlacement ν dest hcap).trans (sumIndex ν).toEmbedding

@[simp] theorem flatPlacement_level {α : Type*} [Fintype α] {m : ℕ}
    (ν : Fin m → ℕ) (dest : α → Fin m)
    (hcap : ∀ j, Fintype.card {x // dest x = j} ≤ ν j) (x : α) :
    ((sumIndex ν).symm (flatPlacement ν dest hcap x)).1 = dest x := by
  change ((sumIndex ν).symm ((sumIndex ν) (fiberPlacement ν dest hcap x))).1 = _
  rw [Equiv.symm_apply_apply, fiberPlacement_level]

/-- Every level contains exactly its specified number of items. -/
noncomputable def levelFiberEquiv {m : ℕ} (ν : Fin m → ℕ) (j : Fin m) :
    {e : Fin (Fintype.card (SumAtoms ν)) // ((sumIndex ν).symm e).1 = j} ≃ Fin (ν j) := by
  let f : Fin (ν j) → {e : Fin (Fintype.card (SumAtoms ν)) //
      ((sumIndex ν).symm e).1 = j} := fun i =>
    ⟨componentCarrier ν j i, congrArg Sigma.fst ((sumIndex ν).symm_apply_apply ⟨j,i⟩)⟩
  apply (Equiv.ofBijective f ?_).symm
  constructor
  · intro i k h
    have hh := (sumIndex ν).injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · intro e
    obtain ⟨k,i,h⟩ := Sigma.exists.mp (show ∃ x : SumAtoms ν, (sumIndex ν).symm e.val = x from
      ⟨_,rfl⟩)
    have hk : k = j := by
      have he := e.property
      rw [h] at he
      exact he
    subst k
    refine ⟨i,Subtype.ext ?_⟩
    change (sumIndex ν) ⟨j,i⟩ = e.val
    rw [← h, Equiv.apply_symm_apply]

 theorem flat_level_card {m : ℕ} (ν : Fin m → ℕ) (j : Fin m) :
    (univ.filter (fun e : Fin (Fintype.card (SumAtoms ν)) =>
      ((sumIndex ν).symm e).1 = j)).card = ν j := by
  simpa only [Fintype.card_subtype, Fintype.card_fin] using
    Fintype.card_congr (levelFiberEquiv ν j)

end SubmodularSecretary.Transfer
end

/-! ## FanGlue.SlotCapacity -/
section
/-! Descending capacities with an arbitrary minimum size and arbitrarily small
occupied fraction. The fixed allowance K accommodates inactive component slots.
The sizes are chosen before the routing and before any policy. -/
namespace SubmodularSecretary.FanGlue
open Finset

def slotBudgetSize (n₀ K C A : ℕ) (t : ℕ) : ℕ :=
  n₀ + 1 + A * (K + ∑ i : Fin t, C * slotBudgetSize n₀ K C A i.val)
termination_by t

theorem slotBudgetSize_spec (n₀ K C A t : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hA : 1 ≤ ε * A) :
    n₀ ≤ slotBudgetSize n₀ K C A t ∧
    0 < slotBudgetSize n₀ K C A t ∧
    ((K + ∑ i : Fin t, C * slotBudgetSize n₀ K C A i.val : ℕ) : ℝ) ≤
      ε * slotBudgetSize n₀ K C A t := by
  rw [slotBudgetSize]
  refine ⟨by omega, by omega, ?_⟩
  let B := K + ∑ i : Fin t, C * slotBudgetSize n₀ K C A i.val
  change (B : ℝ) ≤ ε * (n₀ + 1 + A * B : ℕ)
  push_cast
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hx := mul_le_mul_of_nonneg_right hA hB
  have hy : (0 : ℝ) ≤ ε * (n₀ + 1) := mul_nonneg hε (by positivity)
  nlinarith

theorem exists_descending_slot_sizes (m n₀ K C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν : Fin m → ℕ, (∀ j, n₀ ≤ ν j ∧ 0 < ν j) ∧
      ∀ j, ((K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i : ℕ) : ℝ) ≤
        ε * ν j := by
  classical
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / ε)
  have hEA : 1 ≤ ε * (A : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp hA
    nlinarith
  let b := slotBudgetSize n₀ K C A
  let ν := fun j : Fin m => b j.rev.val
  refine ⟨ν, ?_, ?_⟩
  · intro j
    exact ⟨(slotBudgetSize_spec n₀ K C A j.rev.val hε.le hEA).1,
      (slotBudgetSize_spec n₀ K C A j.rev.val hε.le hEA).2.1⟩
  · intro j
    let e : {i : Fin m // j < i} → Fin j.rev.val :=
      fun i => ⟨i.val.rev.val, Fin.rev_lt_rev.mpr i.property⟩
    have he : Function.Injective e := by
      intro x y h
      apply Subtype.ext
      apply Fin.rev_injective
      apply Fin.ext
      exact congrArg (fun z : Fin j.rev.val => z.val) h
    have hsum : (∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i) ≤
        ∑ i : Fin j.rev.val, C * b i.val := by
      rw [sum_subtype (p := fun i : Fin m => j < i) (F := inferInstance)
        (univ.filter (fun i : Fin m => j < i)) (by simp)]
      exact sum_le_sum_of_injOn e he.injOn (by simp)
        (fun i _ => le_rfl) (fun _ _ _ => Nat.zero_le _)
    have hs := (slotBudgetSize_spec n₀ K C A j.rev.val hε.le hEA).2.2
    exact (show ((K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i : ℕ) : ℝ) ≤
      (K + ∑ i : Fin j.rev.val, C * b i.val : ℕ) by
        exact_mod_cast Nat.add_le_add_left hsum K).trans hs

theorem descending_destination_count_le {m K C : ℕ}
    (ν R : Fin m → ℕ)
    (dest : (Fin K ⊕ ((i : Fin m) × Fin (R i))) → Fin m)
    (horder : ∀ i a, dest (Sum.inr ⟨i,a⟩) < i)
    (hR : ∀ i, R i ≤ C * ν i) (j : Fin m) :
    Fintype.card {x // dest x = j} ≤
      K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i := by
  classical
  let B := Fin K ⊕ ((i : Fin m) × Fin (R i))
  let P : B → Prop := fun x => match x with
    | Sum.inl _ => True
    | Sum.inr y => j < y.1
  let f : {x : B // dest x = j} ↪ {x : B // P x} :=
    Subtype.impEmbedding _ _ (by
      intro x hx
      cases x with
      | inl a => trivial
      | inr y =>
        change j < y.1
        rw [← hx]
        exact horder y.1 y.2)
  have hc := Fintype.card_le_of_embedding f
  have hcard : Fintype.card {x : B // P x} =
      K + ∑ i : {i : Fin m // j < i}, R i.val := by
    rw [Fintype.card_congr (Equiv.subtypeSum (p := P)), Fintype.card_sum]
    change Fintype.card {a : Fin K // True} +
      Fintype.card {x : ((i : Fin m) × Fin (R i)) // j < x.1} = _
    rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i => Fin (R i)) (fun i => j < i))]
    simp
  rw [hcard] at hc
  calc
    _ ≤ K + ∑ i : {i : Fin m // j < i}, R i.val := hc
    _ ≤ K + ∑ i : {i : Fin m // j < i}, C * ν i.val := by
      gcongr with i
      exact hR i.val
    _ = _ := by
      rw [sum_subtype (p := fun i : Fin m => j < i) (F := inferInstance)
        (univ.filter (fun i : Fin m => j < i)) (by simp)]

theorem exists_sparse_slot_capacities (m n₀ K C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : Fin m → ℕ, (∀ j, n₀ ≤ ν j ∧ 0 < ν j) ∧
      ∀ R : Fin m → ℕ,
      ∀ dest : (Fin K ⊕ ((i : Fin m) × Fin (R i))) → Fin m,
      (∀ i a, dest (Sum.inr ⟨i,a⟩) < i) →
      (∀ i, R i ≤ C * ν i) →
      ∀ j, Fintype.card {x // dest x = j} < ν j ∧
        (Fintype.card {x // dest x = j} : ℝ)/(ν j : ℝ) ≤ δ := by
  classical
  let ε : ℝ := min δ (1/2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  obtain ⟨ν,hν,hbudget⟩ := exists_descending_slot_sizes m n₀ K C hε
  refine ⟨ν,hν,?_⟩
  intro R dest horder hR j
  have hcount := descending_destination_count_le ν R dest horder hR j
  have hcountR : (Fintype.card {x // dest x = j} : ℝ) ≤ ε * ν j :=
    (show (Fintype.card {x // dest x = j} : ℝ) ≤
      (K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i : ℕ) by
        exact_mod_cast hcount).trans (hbudget j)
  have hn : (0 : ℝ) < ν j := by exact_mod_cast (hν j).2
  have hsmall : ε ≤ 1/2 := min_le_right _ _
  have hle : ε ≤ δ := min_le_left _ _
  constructor
  · have hlt : (Fintype.card {x // dest x = j} : ℝ) < ν j := by nlinarith
    exact_mod_cast hlt
  · exact ((div_le_iff₀ hn).mpr hcountR).trans hle

theorem exists_sparse_slot_routing (m n₀ K C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : Fin m → ℕ, (∀ j, n₀ ≤ ν j ∧ 0 < ν j) ∧
      ∀ R : Fin m → ℕ,
      ∀ dest : (Fin K ⊕ ((i : Fin m) × Fin (R i))) → Fin m,
      (∀ i a, dest (Sum.inr ⟨i,a⟩) < i) →
      (∀ i, R i ≤ C * ν i) →
      ∃ place : (Fin K ⊕ ((i : Fin m) × Fin (R i))) ↪
          ((j : Fin m) × Fin (ν j)),
        (∀ x, (place x).1 = dest x) ∧
        ∀ j, Fintype.card {x // (place x).1 = j} < ν j ∧
          (Fintype.card {x // (place x).1 = j} : ℝ)/(ν j : ℝ) ≤ δ := by
  classical
  obtain ⟨ν,hν,hcap⟩ := exists_sparse_slot_capacities m n₀ K C hδ
  refine ⟨ν,hν,?_⟩
  intro R dest horder hR
  let place := Transfer.fiberPlacement ν dest (fun j => (hcap R dest horder hR j).1.le)
  refine ⟨place, (fun _ => rfl), ?_⟩
  intro j
  exact hcap R dest horder hR j


/-- Inactive components may have a fixed number of slots even at the bottom
level. Counting them separately avoids imposing an impossible strict ordering
on those placeholders. -/
theorem descending_destination_count_with_placeholders {m K C : ℕ}
    (ν R : Fin m → ℕ) (active : Fin m → Prop)
    (dest : ((i : Fin m) × Fin (R i)) → Fin m)
    (horder : ∀ x, active x.1 → dest x < x.1)
    (hactive : ∀ i, active i → R i ≤ C * ν i)
    (hinactive : ∀ i, ¬active i → R i ≤ K) (j : Fin m) :
    Fintype.card {x // dest x = j} ≤
      m*K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C * ν i := by
  classical
  let B := (i : Fin m) × Fin (R i)
  let P := fun i => ¬active i ∨ j < i
  let f : {x : B // dest x = j} ↪ {x : B // P x.1} :=
    Subtype.impEmbedding _ _ (by
      intro x hx
      by_cases ha : active x.1
      · exact Or.inr (hx ▸ horder x ha)
      · exact Or.inl ha)
  have hc := Fintype.card_le_of_embedding f
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i => Fin (R i)) P),
    Fintype.card_sigma] at hc
  simp only [Fintype.card_fin] at hc
  rw [← sum_subtype (p := P) (F := inferInstance) (univ.filter P) (by simp),
    sum_filter] at hc
  calc
    _ ≤ ∑ i, if P i then R i else 0 := hc
    _ ≤ ∑ i, (K + if j < i then C*ν i else 0) := by
      apply sum_le_sum
      intro i _
      by_cases ha : active i
      · by_cases hi : j < i
        · simp only [P,ha,not_true_eq_false,false_or,hi,ite_true]
          exact (hactive i ha).trans (Nat.le_add_left _ _)
        · simp [P,ha,hi]
      · have hh := hinactive i ha
        simp only [P,ha,true_or]
        exact hh.trans (Nat.le_add_right _ _)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter]
      simp

/-- Sizes and a globally injective placement for arbitrary row components,
including fixed-size inactive rows. -/
theorem exists_sparse_component_routing (m n₀ K C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ν : Fin m → ℕ, (∀ j, n₀ ≤ ν j ∧ 0 < ν j) ∧
      ∀ (R : Fin m → ℕ) (active : Fin m → Prop),
      ∀ dest : ((i : Fin m) × Fin (R i)) → Fin m,
      (∀ x, active x.1 → dest x < x.1) →
      (∀ i, active i → R i ≤ C*ν i) →
      (∀ i, ¬active i → R i ≤ K) →
      ∃ place : ((i : Fin m) × Fin (R i)) ↪ ((j : Fin m) × Fin (ν j)),
        (∀ x, (place x).1 = dest x) ∧
        ∀ j, Fintype.card {x // (place x).1 = j} < ν j ∧
          (Fintype.card {x // (place x).1 = j} : ℝ)/(ν j : ℝ) ≤ δ := by
  classical
  let ε : ℝ := min δ (1/2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  obtain ⟨ν,hν,hbudget⟩ := exists_descending_slot_sizes m n₀ (m*K) C hε
  refine ⟨ν,hν,?_⟩
  intro R active dest horder hactive hinactive
  have hcap (j : Fin m) :
      Fintype.card {x // dest x = j} < ν j ∧
      (Fintype.card {x // dest x = j} : ℝ)/(ν j : ℝ) ≤ δ := by
    have hc := descending_destination_count_with_placeholders ν R active dest horder hactive hinactive j
    have hcR : (Fintype.card {x // dest x = j} : ℝ) ≤ ε*ν j :=
      (show (Fintype.card {x // dest x = j} : ℝ) ≤
        (m*K + ∑ i ∈ univ.filter (fun i : Fin m => j < i), C*ν i : ℕ) by
          exact_mod_cast hc).trans (hbudget j)
    have hn : (0 : ℝ) < ν j := by exact_mod_cast (hν j).2
    have hhalf : ε ≤ 1/2 := min_le_right _ _
    constructor
    · have hlt : (Fintype.card {x // dest x = j} : ℝ) < ν j := by nlinarith
      exact_mod_cast hlt
    · exact ((div_le_iff₀ hn).mpr hcR).trans (min_le_left _ _)
  let place := Transfer.fiberPlacement ν dest (fun j => (hcap j).1.le)
  exact ⟨place,(fun _ => rfl),hcap⟩

end SubmodularSecretary.FanGlue
end

/-! ## Transfer.HarmonicTail -/
section
/-! Finite Abel bounds for the harmonic shift kernel in `lem:control`.
This route uses only finite sums, avoiding an infinite logarithmic series. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Abel's bound for nonnegative decreasing weights and bounded partial sums. -/
theorem norm_weighted_sum_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ℝ) (z : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i, 0 ≤ f i) (hmono : Antitone f)
    (hz : ∀ N, ‖∑ i ∈ range N, z i‖ ≤ C) (N : ℕ) :
    ‖∑ i ∈ range N, f i • z i‖ ≤ f 0*C := by
  cases N with
  | zero => simpa using mul_nonneg (hf 0) hC
  | succ L =>
    rw [sum_range_by_parts, Nat.add_sub_cancel]
    calc
      _ ≤ ‖f L • ∑ i ∈ range (L+1), z i‖ +
          ‖∑ i ∈ range L, (f (i+1)-f i) • ∑ j ∈ range (i+1), z j‖ := norm_sub_le _ _
      _ ≤ f L*C + ∑ i ∈ range L, (f i-f (i+1))*C := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf L)]
          exact mul_le_mul_of_nonneg_left (hz _) (hf L)
        · apply (norm_sum_le _ _).trans
          apply sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hmono (Nat.le_succ i))), neg_sub]
          exact mul_le_mul_of_nonneg_left (hz _) (sub_nonneg.mpr (hmono (Nat.le_succ i)))
      _ = f 0*C := by
        rw [← sum_mul]
        have ht : (∑ i ∈ range L, (f i-f (i+1))) = f 0-f L := by
          calc
            _ = -(∑ i ∈ range L, (f (i+1)-f i)) := by
              rw [← sum_neg_distrib]
              apply sum_congr rfl
              intro i _
              ring
            _ = _ := by rw [sum_range_sub f L]; ring
        rw [ht]
        ring

theorem norm_geometric_partial {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) (a N : ℕ) :
    ‖∑ i ∈ range N, z^(a+i)‖ ≤ 2/‖z-1‖ := by
  have hd : 0 < ‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have he : (∑ i ∈ range N, z^(a+i)) = z^a * ∑ i ∈ range N, z^i := by
    simp only [pow_add, mul_sum]
  rw [he, norm_mul, norm_pow, hz, one_pow, one_mul, geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    ‖z^N-1‖ ≤ ‖z^N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- A harmonic tail starting at a>0, of any finite length. -/
theorem norm_harmonic_tail {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (a N : ℕ) (ha : 0 < a) :
    ‖∑ i ∈ range N, (1 / ((a+i : ℕ) : ℝ)) • z^(a+i)‖ ≤
      2 / ((a : ℝ)*‖z-1‖) := by
  have h := norm_weighted_sum_le (fun i => 1 / ((a+i : ℕ) : ℝ))
    (fun i => z^(a+i)) (2/‖z-1‖) (by positivity)
    (fun i => by positivity) (fun i j hij => by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < a+i by omega)
      · exact_mod_cast Nat.add_le_add_left hij a)
    (norm_geometric_partial hz hne a) N
  simpa only [Nat.add_zero, one_div, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc, one_mul, mul_one] using h

/-- A finite tail is bounded by pi once the starting phase is at least one. -/
theorem norm_trigonometric_tail (θ : ℝ) (hθ : 0 < θ) (hθπ : θ ≤ Real.pi)
    (a N : ℕ) (haθ : 1 ≤ (a : ℝ)*θ) :
    ‖∑ i ∈ range N, (1 / ((a+i : ℕ) : ℝ)) •
      Complex.exp (Complex.I * θ)^ (a+i)‖ ≤ Real.pi := by
  have ha : 0 < a := by
    by_contra h
    have hzero : a = 0 := by omega
    subst a
    norm_num at haθ
  have hsin : θ/Real.pi ≤ Real.sin (θ/2) := by
    have h := Real.mul_le_sin (show 0 ≤ θ/2 by positivity) (show θ/2 ≤ Real.pi/2 by linarith)
    convert h using 1 <;> ring
  have hnorm : ‖Complex.exp (Complex.I * θ) - 1‖ = 2*Real.sin (θ/2) := by
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [div_pos hθ Real.pi_pos])]
  have hnormpos : 0 < ‖Complex.exp (Complex.I * θ) - 1‖ := by
    rw [hnorm]
    have := div_pos hθ Real.pi_pos
    linarith
  have hne : Complex.exp (Complex.I * θ) ≠ 1 :=
    sub_ne_zero.mp (norm_pos_iff.mp hnormpos)
  have hz : ‖Complex.exp (Complex.I * θ)‖ = 1 := by simp
  have htail := norm_harmonic_tail hz hne a N ha
  apply htail.trans
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast ha) hnormpos)).mpr
  rw [hnorm]
  have hmul := mul_le_mul_of_nonneg_left hsin (show 0 ≤ (a : ℝ)*Real.pi by positivity)
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have he : (a : ℝ)*Real.pi*(θ/Real.pi) = (a : ℝ)*θ := by field_simp
  rw [he] at hmul
  nlinarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.HarmonicTrigonometry -/
section
/-! Uniform finite trigonometric estimates for `lem:control`.
The proof splits at phase one and bounds the remaining finite tail by Abel
summation; it does not assume convergence of a logarithmic Fourier series. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def harmonicTrigSum (θ : ℝ) (N : ℕ) : ℂ :=
  ∑ i ∈ range N, (1 / ((i+1 : ℕ) : ℝ)) • Complex.exp (Complex.I*θ)^(i+1)

theorem harmonic_term_re (θ : ℝ) (d : ℕ) :
    ((1 / (d : ℝ)) • Complex.exp (Complex.I*θ)^d).re = Real.cos ((d : ℝ)*θ)/d := by
  rw [← Complex.exp_nat_mul]
  simp [Complex.exp_re]
  ring

theorem harmonic_term_im (θ : ℝ) (d : ℕ) :
    ((1 / (d : ℝ)) • Complex.exp (Complex.I*θ)^d).im = Real.sin ((d : ℝ)*θ)/d := by
  rw [← Complex.exp_nat_mul]
  simp [Complex.exp_im]
  ring

theorem harmonicTrigSum_re (θ : ℝ) (N : ℕ) :
    (harmonicTrigSum θ N).re = ∑ i ∈ range N, Real.cos (((i+1 : ℕ) : ℝ)*θ)/(i+1 : ℕ) := by
  simp only [harmonicTrigSum, Complex.re_sum, harmonic_term_re]

theorem harmonicTrigSum_im (θ : ℝ) (N : ℕ) :
    (harmonicTrigSum θ N).im = ∑ i ∈ range N, Real.sin (((i+1 : ℕ) : ℝ)*θ)/(i+1 : ℕ) := by
  simp only [harmonicTrigSum, Complex.im_sum, harmonic_term_im]

theorem harmonicTrigSum_head (θ : ℝ) (hθ : 0 ≤ θ) (N : ℕ) (hphase : (N : ℝ)*θ ≤ 1) :
    0 ≤ (harmonicTrigSum θ N).re ∧ |(harmonicTrigSum θ N).im| ≤ 1 := by
  have hterm (i : ℕ) (hi : i ∈ range N) : ((i+1 : ℕ) : ℝ)*θ ≤ 1 := by
    have hin : (i+1 : ℝ) ≤ N := by exact_mod_cast (show i+1 ≤ N by simpa using mem_range.mp hi)
    have h := mul_le_mul_of_nonneg_right hin hθ
    norm_cast at h ⊢
    exact h.trans hphase
  constructor
  · rw [harmonicTrigSum_re]
    apply sum_nonneg
    intro i hi
    apply div_nonneg
    · apply Real.cos_nonneg_of_mem_Icc
      exact ⟨by nlinarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) (i+1)) hθ],
        (hterm i hi).trans (by linarith [Real.pi_gt_three])⟩
    · positivity
  · rw [harmonicTrigSum_im]
    calc
      _ ≤ ∑ i ∈ range N, |Real.sin (((i+1 : ℕ) : ℝ)*θ)/(i+1 : ℕ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range N, θ := by
        apply sum_le_sum
        intro i _
        have hd : (0 : ℝ) < (i+1 : ℕ) := by positivity
        rw [abs_div, abs_of_pos hd]
        apply (div_le_iff₀ hd).mpr
        have h := Real.abs_sin_le_abs (x := ((i+1 : ℕ) : ℝ)*θ)
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (i+1)) hθ)] at h
        simpa [mul_comm] using h
      _ ≤ 1 := by simpa using hphase

theorem harmonicTrigSum_split (θ : ℝ) (J N : ℕ) (hJN : J ≤ N) :
    harmonicTrigSum θ N = harmonicTrigSum θ J +
      ∑ i ∈ range (N-J), (1 / ((J+1+i : ℕ) : ℝ)) • Complex.exp (Complex.I*θ)^(J+1+i) := by
  unfold harmonicTrigSum
  conv_lhs => rw [show N = J+(N-J) by omega, sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The source's constants -4 and 5, for the representative phase [0,pi].
The stronger intermediate estimates are -pi and 1+pi. -/
theorem harmonicTrigSum_bounds (θ : ℝ) (hθ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (N : ℕ) :
    -4 ≤ (harmonicTrigSum θ N).re ∧ |(harmonicTrigSum θ N).im| ≤ 5 := by
  by_cases hsmall : (N : ℝ)*θ ≤ 1
  · obtain ⟨hr,hi⟩ := harmonicTrigSum_head θ hθ N hsmall
    constructor <;> linarith
  have hθpos : 0 < θ := by
    by_contra h
    have hz : θ = 0 := le_antisymm (le_of_not_gt h) hθ
    simp [hz] at hsmall
  let J : ℕ := ⌊1/θ⌋₊
  have hJ : (J : ℝ)*θ ≤ 1 := by
    have hf := Nat.floor_le (show 0 ≤ 1/θ by positivity)
    exact (le_div_iff₀ hθpos).mp hf
  have hJnext : 1 ≤ ((J+1 : ℕ) : ℝ)*θ := by
    have hf := Nat.lt_floor_add_one (1/θ)
    have h := (div_lt_iff₀ hθpos).mp hf
    exact le_of_lt (by simpa [J, Nat.cast_add, Nat.cast_one, mul_comm] using h)
  have hJN : J ≤ N := by
    by_contra h
    have hh : (N : ℝ) ≤ J := by exact_mod_cast (show N ≤ J by omega)
    exact hsmall ((mul_le_mul_of_nonneg_right hh hθ).trans hJ)
  have hhead := harmonicTrigSum_head θ hθ J hJ
  have htail := norm_trigonometric_tail θ hθpos hθπ (J+1) (N-J) hJnext
  rw [harmonicTrigSum_split θ J N hJN]
  set z : ℂ := ∑ i ∈ range (N-J), (1 / ((J+1+i : ℕ) : ℝ)) • Complex.exp (Complex.I*θ)^(J+1+i)
  change ‖z‖ ≤ Real.pi at htail
  constructor
  · simp only [Complex.add_re]
    have hreal := Complex.abs_re_le_norm z
    have hlow := (abs_le.mp (hreal.trans htail)).1
    linarith [Real.pi_lt_four]
  · simp only [Complex.add_im]
    have himag := Complex.abs_im_le_norm z
    have htri := abs_add_le (harmonicTrigSum θ J).im z.im
    linarith [Real.pi_lt_four]

theorem harmonicTrigSum_signed_bounds (θ : ℝ) (hθ : |θ| ≤ Real.pi) (N : ℕ) :
    -4 ≤ (harmonicTrigSum θ N).re ∧ |(harmonicTrigSum θ N).im| ≤ 5 := by
  by_cases hpos : 0 ≤ θ
  · exact harmonicTrigSum_bounds θ hpos ((le_abs_self θ).trans hθ) N
  · have h := harmonicTrigSum_bounds (-θ) (by linarith)
      ((neg_le_abs θ).trans hθ) N
    have hre : (harmonicTrigSum (-θ) N).re = (harmonicTrigSum θ N).re := by
      simp [harmonicTrigSum_re, mul_neg]
    have him : (harmonicTrigSum (-θ) N).im = -(harmonicTrigSum θ N).im := by
      simp [harmonicTrigSum_im, mul_neg, neg_div, sum_neg_distrib]
    simpa only [hre, him, abs_neg] using h

/-- Uniform bounds for every point on the unit circle, including z=1. -/
theorem harmonic_unit_circle_bounds (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    -4 ≤ (∑ i ∈ range N, (1 / ((i+1 : ℕ) : ℝ)) • z^(i+1)).re ∧
      |(∑ i ∈ range N, (1 / ((i+1 : ℕ) : ℝ)) • z^(i+1)).im| ≤ 5 := by
  have he : Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    simpa [hz, mul_comm] using h
  simpa only [harmonicTrigSum, he] using
    harmonicTrigSum_signed_bounds (Complex.arg z) (Complex.abs_arg_le_pi z) N

end SubmodularSecretary.Transfer
end

/-! ## Transfer.FourierPairing -/
section
/-! Finite Fourier pairing and shift identities needed to turn the harmonic
scalar bounds into quadratic and operator bounds. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Fourier transformation is symmetric for the bilinear (unconjugated) pairing. -/
theorem dft_pairing {m : ℕ} [NeZero m] (x y : ZMod m → ℂ) :
    (∑ k, ZMod.dft x k * y k) = ∑ j, x j * ZMod.dft y j := by
  simp only [ZMod.dft_apply, smul_eq_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  rw [mul_comm k j]
  ring

/-- Fourier inversion yields the finite Parseval pairing before conjugation. -/
theorem dft_reverse_pairing {m : ℕ} [NeZero m] (x y : ZMod m → ℂ) :
    (∑ k, ZMod.dft x (-k) * ZMod.dft y k) = (m : ℂ) * ∑ j, x j*y j := by
  have h := dft_pairing (fun j => x (-j)) (ZMod.dft y)
  simp only [ZMod.dft_comp_neg, ZMod.dft_dft, smul_eq_mul] at h
  rw [h]
  calc
    _ = (m : ℂ) * ∑ j, x (-j)*y (-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      congr 1
      simpa only [Equiv.neg_apply] using Equiv.sum_comp (Equiv.neg (ZMod m)) (fun j => x j*y j)

theorem stdAddChar_conj {m : ℕ} [NeZero m] (j : ZMod m) :
    starRingEnd ℂ (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) := by
  have hn : ‖ZMod.stdAddChar j‖ = 1 := by simp [ZMod.stdAddChar_apply]
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hn]

theorem dft_real_neg {m : ℕ} [NeZero m] (x : ZMod m → ℝ) (k : ZMod m) :
    ZMod.dft (fun j => (x j : ℂ)) (-k) =
      starRingEnd ℂ (ZMod.dft (fun j => (x j : ℂ)) k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, stdAddChar_conj,
    Complex.conj_ofReal, mul_neg, neg_neg]

/-- Parseval in real scalar form, with the unnormalized transform. -/
theorem dft_real_energy {m : ℕ} [NeZero m] (x : ZMod m → ℝ) :
    (∑ k, ‖ZMod.dft (fun j => (x j : ℂ)) k‖^2) = (m : ℝ) * ∑ j, (x j)^2 := by
  have h := dft_reverse_pairing (fun j => (x j : ℂ)) (fun j => (x j : ℂ))
  simp_rw [dft_real_neg] at h
  have he (z : ℂ) : (starRingEnd ℂ z*z).re = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.mul_re, Complex.normSq_apply]
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum, he, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, pow_two] using hr

/-- Exact Fourier multiplier of a cyclic shift. -/
theorem dft_shift {m : ℕ} [NeZero m] (x : ZMod m → ℂ) (d k : ZMod m) :
    ZMod.dft (fun j => x (j-d)) k = ZMod.stdAddChar (-(d*k)) * ZMod.dft x k := by
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight d)
    (fun j : ZMod m => ZMod.stdAddChar (-(j*k)) * x (j-d))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.HarmonicKernel -/
section
/-! The paper's normalized harmonic cyclic convolution and its multipliers. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def harmonicMass (N : ℕ) : ℝ := ∑ i ∈ range N, 1 / ((i+1 : ℕ) : ℝ)
noncomputable def harmonicWeight (N i : ℕ) : ℝ := (1 / ((i+1 : ℕ) : ℝ)) / harmonicMass N

noncomputable def harmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℂ) : ZMod m → ℂ :=
  ∑ i ∈ range N, (harmonicWeight N i : ℂ) • (fun j => x (j-(i+1 : ℕ)))

noncomputable def harmonicMultiplier {m : ℕ} [NeZero m] (N : ℕ) (k : ZMod m) : ℂ :=
  ((harmonicMass N)⁻¹ : ℝ) • ∑ i ∈ range N, ((1 / ((i+1 : ℕ) : ℝ)) : ℝ) • (ZMod.stdAddChar (-k))^(i+1)

noncomputable def realHarmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) : ZMod m → ℝ :=
  fun j => (harmonicOperator N (fun a => (x a : ℂ)) j).re

theorem harmonicMass_pos {N : ℕ} (hN : 0 < N) : 0 < harmonicMass N := by
  apply sum_pos'
  · intro i _; positivity
  · exact ⟨0, mem_range.mpr hN, by norm_num⟩

theorem harmonicWeight_sum {N : ℕ} (hN : 0 < N) : ∑ i ∈ range N, harmonicWeight N i = 1 := by
  unfold harmonicWeight
  rw [← sum_div]
  exact div_self (harmonicMass_pos hN).ne'

theorem stdAddChar_nat_shift {m : ℕ} [NeZero m] (k : ZMod m) (d : ℕ) :
    ZMod.stdAddChar (-((d : ZMod m)*k)) = (ZMod.stdAddChar (-k))^d := by
  rw [← AddChar.map_nsmul_eq_pow]
  congr 1
  simp [nsmul_eq_mul]

theorem harmonicMultiplier_eq_sum {m : ℕ} [NeZero m] (N : ℕ) (k : ZMod m) :
    harmonicMultiplier N k =
      ∑ i ∈ range N, (harmonicWeight N i : ℂ) * ZMod.stdAddChar (-(((i+1 : ℕ) : ZMod m)*k)) := by
  unfold harmonicMultiplier
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  rw [stdAddChar_nat_shift]
  simp [harmonicWeight, smul_smul, Complex.real_smul, div_eq_mul_inv, mul_comm] <;> ring

theorem dft_harmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℂ) (k : ZMod m) :
    ZMod.dft (harmonicOperator N x) k = harmonicMultiplier N k * ZMod.dft x k := by
  unfold harmonicOperator
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dft_shift]
  rw [harmonicMultiplier_eq_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  ring

/-- Scalar multiplier bounds are uniform in m, N, and frequency. -/
theorem harmonicMultiplier_bounds {m N : ℕ} [NeZero m] (hN : 0 < N) (k : ZMod m) :
    -(4 / harmonicMass N) ≤ (harmonicMultiplier N k).re ∧
      |(harmonicMultiplier N k).im| ≤ 5 / harmonicMass N := by
  have hz : ‖ZMod.stdAddChar (-k)‖ = 1 := by simp [ZMod.stdAddChar_apply]
  obtain ⟨hr,hi⟩ := harmonic_unit_circle_bounds (ZMod.stdAddChar (-k)) hz N
  have hH := harmonicMass_pos hN
  constructor
  · have h := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hH.le)
    rw [harmonicMultiplier, Complex.smul_re, smul_eq_mul]
    simpa only [div_eq_mul_inv, mul_neg, neg_mul, mul_comm] using h
  · have h := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hH.le)
    rw [harmonicMultiplier, Complex.smul_im, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hH)]
    simpa only [div_eq_mul_inv, mul_comm] using h

theorem harmonicOperator_real {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) (j : ZMod m) :
    harmonicOperator N (fun a => (x a : ℂ)) j = (realHarmonicOperator N x j : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [harmonicOperator, realHarmonicOperator]

theorem realHarmonicOperator_formula {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) (j : ZMod m) :
    realHarmonicOperator N x j = ∑ i ∈ range N, harmonicWeight N i * x (j-(i+1 : ℕ)) := by
  simp [realHarmonicOperator, harmonicOperator]

/-- The actual cyclic kernel has row sums one. -/
theorem realHarmonicOperator_one {m N : ℕ} [NeZero m] (hN : 0 < N) (j : ZMod m) :
    realHarmonicOperator N (fun _ : ZMod m => 1) j = 1 := by
  simpa [realHarmonicOperator_formula] using harmonicWeight_sum hN

/-- Quadratic spectral lower bound for the actual harmonic kernel. -/
theorem harmonic_quadratic_lower {m N : ℕ} [NeZero m] (hN : 0 < N) (x : ZMod m → ℝ) :
    -(4 / harmonicMass N) * (∑ j, (x j)^2) ≤ ∑ j, x j * realHarmonicOperator N x j := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have he := dft_reverse_pairing (fun j => (x j : ℂ)) (harmonicOperator N (fun j => (x j : ℂ)))
  simp_rw [dft_real_neg, dft_harmonicOperator, harmonicOperator_real] at he
  have hterm (z a : ℂ) : (starRingEnd ℂ z * (a*z)).re = a.re * ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hre := congrArg Complex.re he
  simp only [Complex.re_sum, hterm, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] at hre
  have hl : (∑ k, -(4/harmonicMass N) * ‖ZMod.dft (fun j => (x j : ℂ)) k‖^2) ≤
      ∑ k, (harmonicMultiplier N k).re * ‖ZMod.dft (fun j => (x j : ℂ)) k‖^2 := by
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (harmonicMultiplier_bounds hN k).1 (sq_nonneg _)
  rw [← mul_sum, dft_real_energy, hre] at hl
  apply (mul_le_mul_iff_right₀ hm).mp
  nlinarith only [hl]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.KernelAlgebra -/
section
/-! Row/column mass and transpose identities for the actual cyclic kernel. -/
namespace SubmodularSecretary.Transfer
open Finset

theorem cyclic_sum_shift {m : ℕ} [NeZero m] (x : ZMod m → ℝ) (d : ZMod m) :
    (∑ j, x (j-d)) = ∑ j, x j := by
  simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
    Equiv.sum_comp (Equiv.addRight (-d)) x

theorem cyclic_pairing_shift {m : ℕ} [NeZero m] (u v : ZMod m → ℝ) (d : ZMod m) :
    (∑ j, u j*v (j+d)) = ∑ j, v j*u (j-d) := by
  have h := Equiv.sum_comp (Equiv.addRight (-d)) (fun j => u j*v (j+d))
  simpa [Equiv.coe_addRight, sub_eq_add_neg, add_assoc, mul_comm] using h.symm

theorem realHarmonicOperator_const {m N : ℕ} [NeZero m] (hN : 0 < N) (c : ℝ) (j : ZMod m) :
    realHarmonicOperator N (fun _ : ZMod m => c) j = c := by
  rw [realHarmonicOperator_formula, ← sum_mul, harmonicWeight_sum hN, one_mul]

theorem realHarmonicOperator_sub {m : ℕ} [NeZero m] (N : ℕ) (u v : ZMod m → ℝ) (j : ZMod m) :
    realHarmonicOperator N (fun a => u a-v a) j =
      realHarmonicOperator N u j - realHarmonicOperator N v j := by
  simp only [realHarmonicOperator_formula, mul_sub, sum_sub_distrib]

theorem realHarmonicOperator_sum {m N : ℕ} [NeZero m] (hN : 0 < N) (x : ZMod m → ℝ) :
    (∑ j, realHarmonicOperator N x j) = ∑ j, x j := by
  simp only [realHarmonicOperator_formula]
  rw [sum_comm]
  simp_rw [← mul_sum, cyclic_sum_shift]
  rw [← sum_mul, harmonicWeight_sum hN, one_mul]

theorem harmonic_transpose_pairing {m : ℕ} [NeZero m] (N : ℕ) (u v : ZMod m → ℝ) :
    (∑ j, u j * realHarmonicOperator N (fun a => v (-a)) (-j)) =
      ∑ j, v j * realHarmonicOperator N u j := by
  calc
    _ = ∑ i ∈ range N, harmonicWeight N i * ∑ j, u j*v (j+(i+1 : ℕ)) := by
      simp only [realHarmonicOperator_formula, mul_sum, neg_sub, sub_neg_eq_add]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [add_comm (↑(i+1) : ZMod m) j]
      ring
    _ = ∑ i ∈ range N, harmonicWeight N i * ∑ j, v j*u (j-(i+1 : ℕ)) := by
      simp_rw [cyclic_pairing_shift]
    _ = _ := by
      simp only [realHarmonicOperator_formula, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

/-- Box constraints give the exact centered squared-norm estimate. -/
theorem centered_box_energy {ι : Type} [Fintype ι] (x : ι → ℝ) (t : ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ t) :
    (∑ j, (x j-t/2)^2) ≤ (Fintype.card ι : ℝ)*t^2/4 := by
  calc
    _ ≤ ∑ _j : ι, t^2/4 := by
      apply sum_le_sum
      intro j _
      have h := mul_nonneg (hx j).1 (sub_nonneg.mpr (hx j).2)
      nlinarith
    _ = _ := by simp; ring

/-- The mean-centered endpoint variance bound from the proof of lem:control. -/
theorem endpoint_variance {ι : Type} [Fintype ι] (x : ι → ℝ) (P : ℝ)
    (hmean : ∑ j, x j = (Fintype.card ι : ℝ)*P)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    (∑ j, (x j-P)^2) ≤ (Fintype.card ι : ℝ)/4 := by
  have hsq : (∑ j, (x j)^2) ≤ ∑ j, x j := by
    apply sum_le_sum
    intro j _
    nlinarith [(hx j).1,(hx j).2]
  have he : (∑ j, (x j-P)^2) = (∑ j, (x j)^2) - (Fintype.card ι : ℝ)*P^2 := by
    calc
      _ = ∑ j, ((x j)^2 - 2*P*x j + P^2) := by apply sum_congr rfl; intro j _; ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmean]; simp; ring
  rw [he, hmean] at *
  have hpos : 0 ≤ (Fintype.card ι : ℝ) := by positivity
  nlinarith [mul_nonneg hpos (sq_nonneg (P-1/2))]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.HarmonicSkew -/
section
/-! The skew part of the actual harmonic cyclic operator, in Euclidean norm. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def skewHarmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℂ) : ZMod m → ℂ :=
  (1/2 : ℂ) • (harmonicOperator N x - fun j => harmonicOperator N (fun a => x (-a)) (-j))

noncomputable def realSkewHarmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) : ZMod m → ℝ :=
  fun j => (skewHarmonicOperator N (fun a => (x a : ℂ)) j).re

theorem harmonicMultiplier_neg {m : ℕ} [NeZero m] (N : ℕ) (k : ZMod m) :
    harmonicMultiplier N (-k) = starRingEnd ℂ (harmonicMultiplier N k) := by
  simp only [harmonicMultiplier_eq_sum, map_sum, map_mul, Complex.conj_ofReal,
    stdAddChar_conj, mul_neg, neg_neg]

theorem dft_skewHarmonicOperator {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℂ) (k : ZMod m) :
    ZMod.dft (skewHarmonicOperator N x) k =
      ((harmonicMultiplier N k).im : ℂ) * Complex.I * ZMod.dft x k := by
  simp only [skewHarmonicOperator, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, ZMod.dft_comp_neg, dft_harmonicOperator, neg_neg, harmonicMultiplier_neg]
  have he (z : ℂ) : (1/2 : ℂ) * (z-starRingEnd ℂ z) = (z.im : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [← sub_mul, ← mul_assoc, he]

theorem skewHarmonicOperator_real {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) (j : ZMod m) :
    skewHarmonicOperator N (fun a => (x a : ℂ)) j = (realSkewHarmonicOperator N x j : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [skewHarmonicOperator, harmonicOperator_real]

/-- Squared Euclidean operator bound, with the paper's coefficient 5/H_N. -/
theorem harmonic_skew_energy {m N : ℕ} [NeZero m] (hN : 0 < N) (x : ZMod m → ℝ) :
    (∑ j, (realSkewHarmonicOperator N x j)^2) ≤
      (5/harmonicMass N)^2 * ∑ j, (x j)^2 := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have hH := harmonicMass_pos hN
  have hp := dft_real_energy (realSkewHarmonicOperator N x)
  have hF : (fun j => (realSkewHarmonicOperator N x j : ℂ)) =
      skewHarmonicOperator N (fun j => (x j : ℂ)) :=
    funext fun j => (skewHarmonicOperator_real N x j).symm
  rw [hF] at hp
  simp_rw [dft_skewHarmonicOperator, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one, mul_pow] at hp
  have hsum : (∑ k, |(harmonicMultiplier N k).im|^2 * ‖ZMod.dft (fun j => (x j : ℂ)) k‖^2) ≤
      (5/harmonicMass N)^2 * ∑ k, ‖ZMod.dft (fun j => (x j : ℂ)) k‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    have hle := (harmonicMultiplier_bounds hN k).2
    have hs : |(harmonicMultiplier N k).im|^2 ≤ (5/harmonicMass N)^2 := by
      nlinarith [abs_nonneg (harmonicMultiplier N k).im]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  rw [hp, dft_real_energy] at hsum
  apply (mul_le_mul_iff_right₀ hm).mp
  nlinarith only [hsum]

/-- Bilinear form version of the skew operator bound. -/
theorem harmonic_skew_bilinear {m N : ℕ} [NeZero m] (hN : 0 < N) (u v : ZMod m → ℝ) :
    |∑ j, u j * realSkewHarmonicOperator N v j| ≤
      (5/harmonicMass N) * Real.sqrt (∑ j, (u j)^2) * Real.sqrt (∑ j, (v j)^2) := by
  have hu : 0 ≤ ∑ j, (u j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ j, (v j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hH := harmonicMass_pos hN
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod m)) u (realSkewHarmonicOperator N v)
  have he := mul_le_mul_of_nonneg_left (harmonic_skew_energy hN v) hu
  have hsq : ((5/harmonicMass N) * Real.sqrt (∑ j, (u j)^2) * Real.sqrt (∑ j, (v j)^2))^2 =
      (5/harmonicMass N)^2 * (∑ j, (u j)^2) * (∑ j, (v j)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hnonneg : 0 ≤ (5/harmonicMass N) * Real.sqrt (∑ j, (u j)^2) * Real.sqrt (∑ j, (v j)^2) := by positivity
  have hlast : (∑ j, u j * realSkewHarmonicOperator N v j)^2 ≤
      ((5/harmonicMass N) * Real.sqrt (∑ j, (u j)^2) * Real.sqrt (∑ j, (v j)^2))^2 := by
    rw [hsq]
    nlinarith only [hc, he]
  nlinarith [sq_abs (∑ j, u j * realSkewHarmonicOperator N v j),
    abs_nonneg (∑ j, u j * realSkewHarmonicOperator N v j)]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ControlAlgebra -/
section
/-! Endpoint and centered skew estimates in the proof of `lem:control`. -/
namespace SubmodularSecretary.Transfer
open Finset

theorem realSkewHarmonicOperator_formula {m : ℕ} [NeZero m] (N : ℕ) (x : ZMod m → ℝ) (j : ZMod m) :
    realSkewHarmonicOperator N x j =
      (realHarmonicOperator N x j - realHarmonicOperator N (fun a => x (-a)) (-j))/2 := by
  simp [realSkewHarmonicOperator, skewHarmonicOperator, harmonicOperator_real]
  ring

theorem skew_pairing_formula {m : ℕ} [NeZero m] (N : ℕ) (u v : ZMod m → ℝ) :
    (∑ j, u j * realSkewHarmonicOperator N v j) =
      ((∑ j, u j*realHarmonicOperator N v j) - (∑ j, v j*realHarmonicOperator N u j))/2 := by
  simp only [realSkewHarmonicOperator_formula, ← mul_div_assoc, mul_sub]
  rw [← sum_div, sum_sub_distrib, harmonic_transpose_pairing]

theorem realSkewHarmonicOperator_sub_const {m N : ℕ} [NeZero m] (hN : 0 < N)
    (v : ZMod m → ℝ) (c : ℝ) (j : ZMod m) :
    realSkewHarmonicOperator N (fun a => v a-c) j = realSkewHarmonicOperator N v j := by
  simp only [realSkewHarmonicOperator_formula, realHarmonicOperator_sub,
    realHarmonicOperator_const hN]
  ring

theorem realSkewHarmonicOperator_sum {m N : ℕ} [NeZero m] (hN : 0 < N) (v : ZMod m → ℝ) :
    (∑ j, realSkewHarmonicOperator N v j) = 0 := by
  have h := skew_pairing_formula N (fun _ => 1) v
  simp only [one_mul, realHarmonicOperator_const hN, mul_one, realHarmonicOperator_sum hN,
    sub_self, zero_div] at h
  exact h

theorem skew_pairing_center {m N : ℕ} [NeZero m] (hN : 0 < N)
    (u v : ZMod m → ℝ) (c d : ℝ) :
    (∑ j, (u j-c)*realSkewHarmonicOperator N (fun a => v a-d) j) =
      ∑ j, u j*realSkewHarmonicOperator N v j := by
  simp only [realSkewHarmonicOperator_sub_const hN, sub_mul, sum_sub_distrib, ← mul_sum,
    realSkewHarmonicOperator_sum hN, mul_zero, sub_zero]

/-- The time-dependent skew integrand bound from the paper. -/
theorem control_skew_pointwise {m N : ℕ} [NeZero m] (hN : 0 < N)
    (p a : ZMod m → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ t) :
    |∑ j, p j * realSkewHarmonicOperator N a j| ≤ 5*(m : ℝ)*t/(4*harmonicMass N) := by
  have hH := harmonicMass_pos hN
  have hpu := centered_box_energy p 1 hp
  have hau := centered_box_energy a t ha
  simp only [ZMod.card, one_pow, mul_one] at hpu hau
  have h := harmonic_skew_bilinear hN (fun j => p j-1/2) (fun j => a j-t/2)
  rw [skew_pairing_center hN p a (1/2) (t/2)] at h
  have hroot : Real.sqrt ((m : ℝ)/4) * Real.sqrt ((m : ℝ)*t^2/4) = (m : ℝ)*t/4 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (m : ℝ)/4*((m : ℝ)*t^2/4) = ((m : ℝ)*t/4)^2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (5/harmonicMass N) * Real.sqrt ((m : ℝ)/4) * Real.sqrt ((m : ℝ)*t^2/4) := by
      apply h.trans
      gcongr
    _ = _ := by rw [mul_assoc, hroot]; ring

/-- Endpoint quadratic bound including the constant Fourier mode. -/
theorem control_endpoint_quadratic {m N : ℕ} [NeZero m] (hN : 0 < N)
    (x : ZMod m → ℝ) (P : ℝ) (hmean : ∑ j, x j = (m : ℝ)*P)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    (m : ℝ)*P^2 - (m : ℝ)/harmonicMass N ≤ ∑ j, x j*realHarmonicOperator N x j := by
  have hH := harmonicMass_pos hN
  have hv := endpoint_variance x P (by simpa only [ZMod.card] using hmean) hx
  simp only [ZMod.card] at hv
  have hq := harmonic_quadratic_lower hN (fun j => x j-P)
  have he : (∑ j, (x j-P)*realHarmonicOperator N (fun a => x a-P) j) =
      (∑ j, x j*realHarmonicOperator N x j) - (m : ℝ)*P^2 := by
    simp only [realHarmonicOperator_sub, realHarmonicOperator_const hN]
    have hexp (j : ZMod m) : (x j-P)*(realHarmonicOperator N x j-P) =
        x j*realHarmonicOperator N x j - P*x j - P*realHarmonicOperator N x j + P^2 := by ring
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      realHarmonicOperator_sum hN, hmean]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [he] at hq
  have hmul := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4/harmonicMass N by positivity)
  have hc : 4/harmonicMass N*((m : ℝ)/4) = (m : ℝ)/harmonicMass N := by ring
  rw [hc] at hmul
  nlinarith only [hq, hmul]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PathPairing -/
section
/-! Integration by parts for merely integrable control rates, using absolute
continuity of their primitives. No differentiability-everywhere assumption. -/
namespace SubmodularSecretary.Transfer
open MeasureTheory Set Finset

noncomputable def primitive (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, p u

theorem primitive_continuousOn {p : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) : ContinuousOn (primitive p) (Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 1 := by norm_num
  have h := (hp.absolutelyContinuousOnInterval_intervalIntegral h0).continuousOn
  unfold primitive
  simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using h

theorem rate_primitive_integrable {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) (hq : IntervalIntegrable q volume 0 1) :
    IntervalIntegrable (fun t => p t * primitive q t) volume 0 1 := by
  apply hp.mul_continuousOn
  simpa only [primitive, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using primitive_continuousOn hq

/-- The symmetric cross interaction is exactly the terminal product. -/
theorem primitive_pairing {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) (hq : IntervalIntegrable q volume 0 1) :
    (∫ t in (0 : ℝ)..1, p t * primitive q t + q t * primitive p t) =
      primitive p 1 * primitive q 1 := by
  have h0 : (0 : ℝ) ∈ Set.uIcc 0 1 := by norm_num
  have hpac := hp.absolutelyContinuousOnInterval_intervalIntegral h0
  have hqac := hq.absolutelyContinuousOnInterval_intervalIntegral h0
  have hprod := (hpac.mul hqac).integral_deriv_eq_sub
  have hderiv :
      (∫ t in (0 : ℝ)..1, deriv (fun t => primitive p t * primitive q t) t) =
        ∫ t in (0 : ℝ)..1, p t * primitive q t + q t * primitive p t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hp.ae_hasDerivAt_integral, hq.ae_hasDerivAt_integral] with t hpt hqt hmem
    have ht : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc hmem
    have hd := (hpt ht 0 h0).mul (hqt ht 0 h0)
    convert! hd.deriv using 1 <;> simp [primitive, mul_comm]
  change (∫ t in (0 : ℝ)..1, deriv (fun t => primitive p t * primitive q t) t) = _ at hprod
  rw [hderiv] at hprod
  simpa [primitive] using hprod

/-- Matrix-weighted symmetric interaction, allowing arbitrary real coefficients. -/
theorem matrix_primitive_pairing {ι : Type} [Fintype ι]
    (M : ι → ι → ℝ) (p : ι → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    (∫ t in (0 : ℝ)..1, ∑ j, ∑ i, M j i *
      (p j t * primitive (p i) t + p i t * primitive (p j) t)) =
        ∑ j, ∑ i, M j i * (primitive (p j) 1 * primitive (p i) 1) := by
  have hi (j i : ι) : IntervalIntegrable
      (fun t => M j i * (p j t * primitive (p i) t + p i t * primitive (p j) t)) volume 0 1 :=
    ((rate_primitive_integrable (hp j) (hp i)).add
      (rate_primitive_integrable (hp i) (hp j))).const_mul _
  have hout (j : ι) : IntervalIntegrable
      (fun t => ∑ i, M j i * (p j t * primitive (p i) t + p i t * primitive (p j) t)) volume 0 1 := by
    convert! IntervalIntegrable.sum univ (fun i _ => hi j i) using 1
    ext t
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum (fun j _ => hout j)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi j i)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, primitive_pairing (hp j) (hp i)]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ControlIntegrals -/
section
/-! Analytic interaction identities for the harmonic control lemma. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

theorem intervalIntegrable_pointwise_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 0 1 := by
  convert! IntervalIntegrable.sum s hf using 1
  ext t
  simp only [Finset.sum_apply]

noncomputable def controlInteraction {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, p j t * realHarmonicOperator N (fun i => primitive (p i) t) j

noncomputable def symmetricInteraction {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ∑ i ∈ range N, harmonicWeight N i *
    (p j t * primitive (p (j-(i+1 : ℕ))) t + p (j-(i+1 : ℕ)) t * primitive (p j) t)

theorem controlInteraction_integrable {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    IntervalIntegrable (controlInteraction N p) volume 0 1 := by
  apply intervalIntegrable_pointwise_sum
  intro j _
  have h := intervalIntegrable_pointwise_sum (range N)
    (fun i t => harmonicWeight N i * (p j t * primitive (p (j-(i+1 : ℕ))) t))
    (fun i _ => (rate_primitive_integrable (hp j) (hp _)).const_mul _)
  convert! h using 1
  ext t
  simp only [realHarmonicOperator_formula, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem symmetricInteraction_integrable {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    IntervalIntegrable (symmetricInteraction N p) volume 0 1 := by
  apply intervalIntegrable_pointwise_sum
  intro j _
  apply intervalIntegrable_pointwise_sum
  intro i _
  exact ((rate_primitive_integrable (hp j) (hp _)).add
    (rate_primitive_integrable (hp _) (hp j))).const_mul _

theorem symmetricInteraction_formula {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) :
    symmetricInteraction N p t = controlInteraction N p t +
      ∑ j, primitive (p j) t * realHarmonicOperator N (fun i => p i t) j := by
  simp only [symmetricInteraction, controlInteraction, realHarmonicOperator_formula, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

theorem integral_symmetricInteraction {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    (∫ t in (0 : ℝ)..1, symmetricInteraction N p t) =
      ∑ j, primitive (p j) 1 * realHarmonicOperator N (fun i => primitive (p i) 1) j := by
  have hi (j : ZMod m) (i : ℕ) : IntervalIntegrable
      (fun t => harmonicWeight N i * (p j t * primitive (p (j-(i+1 : ℕ))) t +
        p (j-(i+1 : ℕ)) t * primitive (p j) t)) volume 0 1 :=
    ((rate_primitive_integrable (hp j) (hp _)).add
      (rate_primitive_integrable (hp _) (hp j))).const_mul _
  unfold symmetricInteraction
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    intervalIntegrable_pointwise_sum _ _ (fun i _ => hi j i))]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi j i), realHarmonicOperator_formula, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, primitive_pairing (hp j) (hp _)]
  ring

noncomputable def skewInteraction {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, p j t * realSkewHarmonicOperator N (fun i => primitive (p i) t) j

theorem skewInteraction_formula {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) :
    skewInteraction N p t = controlInteraction N p t - symmetricInteraction N p t / 2 := by
  rw [skewInteraction, skew_pairing_formula, symmetricInteraction_formula]
  dsimp [controlInteraction]
  ring

theorem skewInteraction_integrable {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    IntervalIntegrable (skewInteraction N p) volume 0 1 := by
  have h := (controlInteraction_integrable N p hp).sub ((symmetricInteraction_integrable N p hp).div_const 2)
  convert! h using 1
  ext t
  exact skewInteraction_formula N p t

theorem integral_controlInteraction {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    (∫ t in (0 : ℝ)..1, controlInteraction N p t) =
      (∑ j, primitive (p j) 1 * realHarmonicOperator N (fun i => primitive (p i) 1) j)/2 +
        ∫ t in (0 : ℝ)..1, skewInteraction N p t := by
  have h : (∫ t in (0 : ℝ)..1, skewInteraction N p t) =
      (∫ t in (0 : ℝ)..1, controlInteraction N p t) -
        (∫ t in (0 : ℝ)..1, symmetricInteraction N p t)/2 := by
    simp_rw [skewInteraction_formula]
    rw [intervalIntegral.integral_sub (controlInteraction_integrable N p hp)
      ((symmetricInteraction_integrable N p hp).div_const 2), intervalIntegral.integral_div]
  rw [integral_symmetricInteraction N p hp] at h
  linarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.StepIntegration -/
section
/-! Exact integration identities for finite acceptance staircases. Strict
steps represent the accepted fraction just before a time. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

noncomputable def stepPath {L : ℕ} (w τ : Fin L → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * (if τ i < t then 1 else 0)

noncomputable def stepScore {L : ℕ} (w τ : Fin L → ℝ) (b : ℝ → ℝ) : ℝ :=
  ∑ i, w i * (1-b (τ i))

theorem tailRate_eq (c : ℝ) (q : ℝ → ℝ) :
    (fun t => if c < t then q t else 0) =
      fun t => q t - (Set.Iic c).indicator q t := by
  ext t
  by_cases ht : c < t
  · simp [ht, not_le.mpr ht]
  · simp [ht, le_of_not_gt ht]

theorem tailRate_integrable {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c : ℝ) :
    IntervalIntegrable (fun t => if c < t then q t else 0) volume 0 1 := by
  rw [tailRate_eq]
  exact hq.sub ⟨hq.1.indicator measurableSet_Iic, hq.2.indicator measurableSet_Iic⟩

theorem integral_tailRate {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, if c < t then q t else 0) = primitive q 1 - primitive q c := by
  rw [tailRate_eq, intervalIntegral.integral_sub hq
    ⟨hq.1.indicator measurableSet_Iic, hq.2.indicator measurableSet_Iic⟩]
  have hi := intervalIntegral.integral_indicator (f := q) (μ := volume) hc
  change (∫ t in (0 : ℝ)..1, (Set.Iic c).indicator q t) = primitive q c at hi
  rw [hi]
  rfl

theorem stepPath_mul_integrable {L : ℕ} (w τ : Fin L → ℝ) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) :
    IntervalIntegrable (fun t => stepPath w τ t * q t) volume 0 1 := by
  have h := intervalIntegrable_pointwise_sum univ
    (fun i t => w i * (if τ i < t then q t else 0))
    (fun i _ => (tailRate_integrable hq (τ i)).const_mul (w i))
  convert! h using 1
  ext t
  simp only [stepPath, sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> ring

theorem integral_stepPath_mul {L : ℕ} (w τ : Fin L → ℝ) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1) (hτ : ∀ i, τ i ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, stepPath w τ t * q t) =
      ∑ i, w i * (primitive q 1-primitive q (τ i)) := by
  have he : (fun t => stepPath w τ t * q t) =
      fun t => ∑ i, w i * (if τ i < t then q t else 0) := by
    ext t
    simp only [stepPath, sum_mul]
    apply sum_congr rfl
    intro i _
    split <;> ring
  rw [he, intervalIntegral.integral_finsetSum
    (fun i _ => (tailRate_integrable hq (τ i)).const_mul (w i))]
  simp_rw [intervalIntegral.integral_const_mul, integral_tailRate hq (hτ _)]

/-- Exact finite summation/integration-by-parts identity. -/
theorem stepScore_identity {L : ℕ} (w τ : Fin L → ℝ) {q : ℝ → ℝ}
    (hq : IntervalIntegrable q volume 0 1)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i < 1) :
    stepScore w τ (primitive q) =
      stepPath w τ 1 * (1-primitive q 1) + ∫ t in (0 : ℝ)..1, stepPath w τ t * q t := by
  rw [integral_stepPath_mul w τ hq (fun i => ⟨(hτ i).1,(hτ i).2.le⟩)]
  simp only [stepPath, (hτ _).2, ite_true, mul_one, stepScore, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The corresponding integration-by-parts identity for continuous primitives. -/
theorem continuousScore_identity {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) (hq : IntervalIntegrable q volume 0 1) :
    (∫ t in (0 : ℝ)..1, p t * (1-primitive q t)) =
      primitive p 1 * (1-primitive q 1) + ∫ t in (0 : ℝ)..1, primitive p t * q t := by
  have hpair := primitive_pairing hp hq
  rw [intervalIntegral.integral_add (rate_primitive_integrable hp hq)
    (rate_primitive_integrable hq hp)] at hpair
  have he : (fun t => p t * (1-primitive q t)) = fun t => p t-p t*primitive q t := by
    ext t; ring
  rw [he, intervalIntegral.integral_sub hp (rate_primitive_integrable hp hq)]
  have hcomm : (∫ t in (0 : ℝ)..1, primitive p t*q t) =
      ∫ t in (0 : ℝ)..1, q t*primitive p t := by
    congr 1
    ext t
    ring
  rw [hcomm]
  change primitive p 1 - _ = _
  nlinarith

/-- A staircase lying at most E above a primitive loses at most E in each
row score. This is stronger than the source's 2E estimate. -/
theorem step_control_comparison {L : ℕ} (w τ : Fin L → ℝ) {p q : ℝ → ℝ}
    (hp : IntervalIntegrable p volume 0 1) (hq : IntervalIntegrable q volume 0 1)
    (hτ : ∀ i, 0 ≤ τ i ∧ τ i < 1)
    (hq0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q t) (hq1 : primitive q 1 ≤ 1)
    (E : ℝ) (herr : ∀ t ∈ Set.Icc (0 : ℝ) 1, stepPath w τ t-primitive p t ≤ E) :
    stepScore w τ (primitive q) ≤
      (∫ t in (0 : ℝ)..1, p t * (1-primitive q t)) + E := by
  have hi : IntervalIntegrable (fun t => primitive p t*q t) volume 0 1 := by
    simpa only [mul_comm] using rate_primitive_integrable hq hp
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (stepPath_mul_integrable w τ hq) (hi.add (hq.const_mul E))
    (fun t ht => by nlinarith [mul_le_mul_of_nonneg_right (herr t ht) (hq0 t ht)])
  rw [intervalIntegral.integral_add hi (hq.const_mul E), intervalIntegral.integral_const_mul] at hmono
  rw [stepScore_identity w τ hq hτ, continuousScore_identity hp hq]
  have hend := mul_le_mul_of_nonneg_right (herr 1 (by norm_num))
    (sub_nonneg.mpr hq1)
  change _ ≤ _ + E*primitive q 1 at hmono
  nlinarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.HarmonicControl -/
section
/-! The harmonic control inequality `lem:control`. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

noncomputable def controlMean {m : ℕ} [NeZero m] (p : ZMod m → ℝ → ℝ) : ℝ :=
  (∑ j, primitive (p j) 1)/(m : ℝ)

noncomputable def controlScore {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, p j t * (1-realHarmonicOperator N (fun i => primitive (p i) t) j)

theorem primitive_bounds {p : ℝ → ℝ} (hp : IntervalIntegrable p volume 0 1)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p t ∧ p t ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ primitive p t ∧ primitive p t ≤ t := by
  have hpt : IntervalIntegrable p volume 0 t := hp.mono_set (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc_right ht.2)
  exact Attenuation.exposure_bounds p t ht.1 hpt
    (fun u hu => (hb u ⟨hu.1,hu.2.trans ht.2⟩).1)
    (fun u hu => (hb u ⟨hu.1,hu.2.trans ht.2⟩).2)

theorem integral_skewInteraction_lower {m N : ℕ} [NeZero m] (hN : 0 < N)
    (p : ZMod m → ℝ → ℝ) (hp : ∀ j, IntervalIntegrable (p j) volume 0 1)
    (hb : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ p j t ∧ p j t ≤ 1) :
    -(5*(m : ℝ)/(8*harmonicMass N)) ≤ ∫ t in (0 : ℝ)..1, skewInteraction N p t := by
  have hcmp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      -(5*(m : ℝ)/(4*harmonicMass N))*t ≤ skewInteraction N p t := by
    intro t ht
    have h := control_skew_pointwise hN (fun j => p j t) (fun j => primitive (p j) t) t ht.1
      (fun j => hb j t ht) (fun j => primitive_bounds (hp j) (hb j) ht)
    have hl := (abs_le.mp h).1
    change -(5*(m : ℝ)/(4*harmonicMass N))*t ≤ ∑ j, p j t * realSkewHarmonicOperator N (fun i => primitive (p i) t) j
    convert hl using 1 <;> ring
  have h := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    (skewInteraction_integrable N p hp) hcmp
  simp only [Pi.mul_apply, id_eq] at h
  rw [intervalIntegral.integral_const_mul] at h
  norm_num at h
  convert h using 1 <;> ring

theorem controlScore_integral {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) :
    (∫ t in (0 : ℝ)..1, controlScore N p t) =
      (m : ℝ)*controlMean p - ∫ t in (0 : ℝ)..1, controlInteraction N p t := by
  have he (t : ℝ) : controlScore N p t = (∑ j, p j t)-controlInteraction N p t := by
    simp [controlScore, controlInteraction, mul_sub, sum_sub_distrib]
  simp_rw [he]
  rw [intervalIntegral.integral_sub (intervalIntegrable_pointwise_sum univ p (fun j _ => hp j))
    (controlInteraction_integrable N p hp), intervalIntegral.integral_finsetSum (fun j _ => hp j)]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  dsimp [controlMean, primitive]
  field_simp

/-- `lem:control`, with an interval-integrable rate formulation. The cyclic
operator is the actual harmonic kernel. The bound holds for every positive m
and N; the source's additional 2N<m restriction is not needed for this lemma.
Measurable [0,1]-valued rates are handled by the wrapper below. -/
theorem harmonic_control_integrable {m N : ℕ} [NeZero m] (hN : 0 < N)
    (p : ZMod m → ℝ → ℝ) (hp : ∀ j, IntervalIntegrable (p j) volume 0 1)
    (hb : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ p j t ∧ p j t ≤ 1) :
    (∫ t in (0 : ℝ)..1, controlScore N p t)/(m : ℝ) ≤
      controlMean p - (controlMean p)^2/2 + 9/(8*harmonicMass N) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (NeZero.pos m)
  have hmean : (∑ j, primitive (p j) 1) = (m : ℝ)*controlMean p := by
    dsimp [controlMean]
    field_simp
  have he := control_endpoint_quadratic hN (fun j => primitive (p j) 1) (controlMean p) hmean
    (fun j => primitive_bounds (hp j) (hb j) (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1))
  have hs := integral_skewInteraction_lower hN p hp hb
  have hlower : (m : ℝ)*(controlMean p)^2/2 - 9*(m : ℝ)/(8*harmonicMass N) ≤
      ∫ t in (0 : ℝ)..1, controlInteraction N p t := by
    rw [integral_controlInteraction N p hp]
    calc
      _ = ((m : ℝ)*(controlMean p)^2 - (m : ℝ)/harmonicMass N)/2 -
          5*(m : ℝ)/(8*harmonicMass N) := by ring
      _ ≤ _ := by linarith
  rw [controlScore_integral N p hp]
  calc
    _ ≤ ((m : ℝ)*controlMean p - ((m : ℝ)*(controlMean p)^2/2 -
        9*(m : ℝ)/(8*harmonicMass N)))/(m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hm.le
    _ = _ := by field_simp; ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ControlTheorem -/
section
/-! The measurable-rate statement of `lem:control`, in the source's
sum-of-row-integrals form. Rates are extended measurably to the real line;
only their values on [0,1] are constrained or used. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

theorem bounded_rate_intervalIntegrable {p : ℝ → ℝ} (hp : Measurable p)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p t ∧ p t ≤ 1) :
    IntervalIntegrable p volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  apply IntegrableOn.of_bound (by simp) hp.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hb t ht).1]
  exact (hb t ht).2

theorem controlRow_integrable {m : ℕ} [NeZero m] (N : ℕ) (p : ZMod m → ℝ → ℝ)
    (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) (j : ZMod m) :
    IntervalIntegrable (fun t => p j t *
      (1-realHarmonicOperator N (fun i => primitive (p i) t) j)) volume 0 1 := by
  have h := intervalIntegrable_pointwise_sum (range N)
    (fun i t => harmonicWeight N i * (p j t * primitive (p (j-(i+1 : ℕ))) t))
    (fun i _ => (rate_primitive_integrable (hp j) (hp _)).const_mul _)
  convert! (hp j).sub h using 1
  ext t
  simp only [realHarmonicOperator_formula, mul_sub, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem harmonicMass_eq_harmonic (N : ℕ) : harmonicMass N = (harmonic N : ℝ) := by
  simp [harmonicMass, harmonic]

/-- `lem:control`: for measurable p_j in [0,1], a_j(t)=integral_0^t p_j,
(1/m) sum_j integral_0^1 p_j(t)(1-(Pi a(t))_j) <=
Pbar-Pbar^2/2+9/(8 H_N). Pi is the actual normalized harmonic cyclic kernel.
The source assumes 2N<m elsewhere in the construction; the control inequality
itself is proved here for all m>0 and N>0. -/
theorem harmonic_control {m N : ℕ} [NeZero m] (hN : 0 < N)
    (p : ZMod m → ℝ → ℝ) (hp : ∀ j, Measurable (p j))
    (hb : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ p j t ∧ p j t ≤ 1) :
    (1/(m : ℝ)) * (∑ j, ∫ t in (0 : ℝ)..1,
      p j t * (1-realHarmonicOperator N (fun i => primitive (p i) t) j)) ≤
        controlMean p - (controlMean p)^2/2 + 9/(8*(harmonic N : ℝ)) := by
  have hi (j : ZMod m) := bounded_rate_intervalIntegrable (hp j) (hb j)
  rw [← intervalIntegral.integral_finsetSum (fun j _ => controlRow_integrable N p hi j)]
  have h := harmonic_control_integrable hN p hi hb
  rw [harmonicMass_eq_harmonic] at h
  simpa only [controlScore, one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using h

end SubmodularSecretary.Transfer
end

/-! ## Transfer.KernelRates -/
section
/-! Positivity and integration of the actual harmonic cyclic kernel. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

theorem harmonicWeight_nonnegative (N i : ℕ) : 0 ≤ harmonicWeight N i := by
  unfold harmonicWeight harmonicMass
  positivity

theorem realHarmonicOperator_mono {m : ℕ} [NeZero m] (N : ℕ)
    {x y : ZMod m → ℝ} (hxy : ∀ j, x j ≤ y j) (j : ZMod m) :
    realHarmonicOperator N x j ≤ realHarmonicOperator N y j := by
  simp only [realHarmonicOperator_formula]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hxy _) (harmonicWeight_nonnegative N i))

theorem realHarmonicOperator_nonnegative {m : ℕ} [NeZero m] (N : ℕ)
    {x : ZMod m → ℝ} (hx : ∀ j, 0 ≤ x j) (j : ZMod m) :
    0 ≤ realHarmonicOperator N x j := by
  rw [realHarmonicOperator_formula]
  exact sum_nonneg (fun i _ => mul_nonneg (harmonicWeight_nonnegative N i) (hx _))

theorem realHarmonicOperator_le_one {m N : ℕ} [NeZero m] (hN : 0 < N)
    {x : ZMod m → ℝ} (hx : ∀ j, x j ≤ 1) (j : ZMod m) :
    realHarmonicOperator N x j ≤ 1 :=
  (realHarmonicOperator_mono N hx j).trans_eq (realHarmonicOperator_one hN j)

noncomputable def harmonicRate {m : ℕ} [NeZero m] (N : ℕ)
    (p : ZMod m → ℝ → ℝ) (j : ZMod m) (t : ℝ) : ℝ :=
  realHarmonicOperator N (fun i => p i t) j

theorem harmonicRate_integrable {m : ℕ} [NeZero m] (N : ℕ)
    (p : ZMod m → ℝ → ℝ) (hp : ∀ j, IntervalIntegrable (p j) volume 0 1) (j : ZMod m) :
    IntervalIntegrable (harmonicRate N p j) volume 0 1 := by
  unfold harmonicRate
  simp only [realHarmonicOperator_formula]
  exact intervalIntegrable_pointwise_sum (range N) _ (fun i _ => (hp _).const_mul _)

theorem primitive_harmonicRate {m : ℕ} [NeZero m] (N : ℕ)
    (p : ZMod m → ℝ → ℝ) (hp : ∀ j, IntervalIntegrable (p j) volume 0 1)
    (j : ZMod m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    primitive (harmonicRate N p j) t =
      realHarmonicOperator N (fun i => primitive (p i) t) j := by
  have hi (i : ZMod m) : IntervalIntegrable (p i) volume 0 t :=
    (hp i).mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc_right ht.2)
  unfold primitive harmonicRate
  simp only [realHarmonicOperator_formula]
  rw [intervalIntegral.integral_finsetSum (fun d _ => (hi _).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.Smoothing -/
section
/-! The deterministic Lipschitz envelope in the smoothing paragraph of
`sec:below-half`. No probabilistic regularity event is assumed implicitly. -/
namespace SubmodularSecretary.Transfer

/-- The infimum ranges over past times only. -/
noncomputable def smoothPath (A : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf ((fun s : ℝ => A s + t-s) '' Set.Icc 0 t)

theorem smoothPath_candidates_nonempty (A : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((fun s : ℝ => A s+t-s) '' Set.Icc 0 t).Nonempty :=
  ⟨A t+t-t, t, ⟨ht,le_rfl⟩, rfl⟩

theorem smoothPath_candidates_bddBelow (A : ℝ → ℝ) {t : ℝ}
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ A s) :
    BddBelow ((fun s : ℝ => A s+t-s) '' Set.Icc 0 t) := by
  refine ⟨0, ?_⟩
  rintro x ⟨s,hs,rfl⟩
  linarith [hA s hs, hs.2]

theorem smoothPath_le {A : ℝ → ℝ} {t s : ℝ}
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ A u) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    smoothPath A t ≤ A s+t-s :=
  csInf_le (smoothPath_candidates_bddBelow A hA) ⟨s,hs,rfl⟩

theorem smoothPath_nonnegative {A : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ A s) : 0 ≤ smoothPath A t := by
  apply le_csInf (smoothPath_candidates_nonempty A ht)
  rintro x ⟨s,hs,rfl⟩
  linarith [hA s hs, hs.2]

theorem smoothPath_le_path {A : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ A s) : smoothPath A t ≤ A t := by
  simpa using smoothPath_le hA ⟨ht,le_rfl⟩

/-- The envelope never falls behind by more than the empirical increment error. -/
theorem smoothPath_error {A : ℝ → ℝ} {t E : ℝ} (ht : 0 ≤ t)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ A s)
    (hinc : ∀ s ∈ Set.Icc (0 : ℝ) t, A t-A s ≤ t-s+E) :
    0 ≤ A t-smoothPath A t ∧ A t-smoothPath A t ≤ E := by
  refine ⟨sub_nonneg.mpr (smoothPath_le_path ht hA), ?_⟩
  have hlow : A t-E ≤ smoothPath A t := by
    apply le_csInf (smoothPath_candidates_nonempty A ht)
    rintro x ⟨s,hs,rfl⟩
    linarith [hinc s hs]
  linarith

theorem smoothPath_mono {A : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) v, 0 ≤ A s)
    (hmono : MonotoneOn A (Set.Icc 0 v)) : smoothPath A u ≤ smoothPath A v := by
  have hAu : ∀ s ∈ Set.Icc (0 : ℝ) u, 0 ≤ A s :=
    fun s hs => hA s ⟨hs.1,hs.2.trans huv⟩
  apply le_csInf (smoothPath_candidates_nonempty A (hu.trans huv))
  rintro x ⟨s,hs,rfl⟩
  by_cases hsu : s ≤ u
  · have h := smoothPath_le hAu ⟨hs.1,hsu⟩
    linarith
  · have h := smoothPath_le_path hu hAu
    have hm := hmono ⟨hu,huv⟩ hs (le_of_not_ge hsu)
    linarith [hs.2]

/-- The envelope is one-Lipschitz in the increasing direction. -/
theorem smoothPath_increment_le {A : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) v, 0 ≤ A s) :
    smoothPath A v-smoothPath A u ≤ v-u := by
  have hAu : ∀ s ∈ Set.Icc (0 : ℝ) u, 0 ≤ A s :=
    fun s hs => hA s ⟨hs.1,hs.2.trans huv⟩
  have hlow : smoothPath A v-(v-u) ≤ smoothPath A u := by
    apply le_csInf (smoothPath_candidates_nonempty A hu)
    rintro x ⟨s,hs,rfl⟩
    have h := smoothPath_le hA ⟨hs.1,hs.2.trans huv⟩
    linarith
  linarith

/-- Lipschitz regularity on [0,1], derived from monotonicity of the original path. -/
theorem smoothPath_lipschitzOn {A : ℝ → ℝ}
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ A s)
    (hmono : MonotoneOn A (Set.Icc 0 1)) :
    LipschitzOnWith 1 (smoothPath A) (Set.Icc 0 1) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog huv : u ≤ v generalizing u v
  · simpa only [abs_sub_comm] using this v hv u hu (le_of_not_ge huv)
  have hAv : ∀ s ∈ Set.Icc (0 : ℝ) v, 0 ≤ A s :=
    fun s hs => hA s ⟨hs.1,hs.2.trans hv.2⟩
  have hmv : MonotoneOn A (Set.Icc 0 v) :=
    hmono.mono (Set.Icc_subset_Icc_right hv.2)
  have hm := smoothPath_mono hu.1 huv hAv hmv
  have hi := smoothPath_increment_le hu.1 huv hAv
  rw [abs_sub_comm (smoothPath A u), abs_of_nonneg (sub_nonneg.mpr hm),
    abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv)]
  exact hi

end SubmodularSecretary.Transfer
end

/-! ## Transfer.SmoothingDensity -/
section
/-! The Lipschitz envelope has an actual measurable rate in [0,1]. This
supplies the analytic interface to `lem:control`; the empirical event and
comparison with the algorithm's staircase score remain separate obligations. -/
namespace SubmodularSecretary.Transfer
open Set MeasureTheory

/-- Extend an interval path constantly to the left and right. -/
noncomputable def extendPath (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  a (projIcc (0 : ℝ) 1 (by norm_num) t)

theorem extendPath_eq {a : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    extendPath a t = a t := by simp [extendPath, projIcc_of_mem, ht]

theorem extendPath_monotone {a : ℝ → ℝ} (ha : MonotoneOn a (Icc 0 1)) :
    Monotone (extendPath a) := by
  intro x y hxy
  exact ha (projIcc _ _ (by norm_num) x).property
    (projIcc _ _ (by norm_num) y).property (monotone_projIcc _ hxy)

theorem extendPath_lipschitz {a : ℝ → ℝ} (ha : LipschitzOnWith 1 a (Icc 0 1)) :
    LipschitzWith 1 (extendPath a) := by
  unfold extendPath
  simpa only [mul_one, Function.comp_def, Set.restrict, Set.domRestrict] using
    ha.to_restrict.comp (LipschitzWith.projIcc (by norm_num : (0 : ℝ) ≤ 1))

/-- Every nondecreasing one-Lipschitz path starting at zero is the primitive
of a measurable [0,1]-valued rate, with pointwise equality on the whole interval. -/
theorem interval_path_density {a : ℝ → ℝ} (ha0 : a 0 = 0)
    (ham : MonotoneOn a (Icc 0 1)) (hal : LipschitzOnWith 1 a (Icc 0 1)) :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, primitive p t = a t := by
  let p := deriv (extendPath a)
  have hm := extendPath_monotone ham
  have hl := extendPath_lipschitz hal
  refine ⟨p, measurable_deriv _, ?_, ?_⟩
  · intro t
    refine ⟨hm.deriv_nonneg, ?_⟩
    have h := norm_deriv_le_of_lipschitz (x₀ := t) hl
    simpa only [Real.norm_eq_abs, abs_of_nonneg hm.deriv_nonneg, NNReal.coe_one] using h
  · intro t ht
    have hac : AbsolutelyContinuousOnInterval (extendPath a) 0 t :=
      hl.lipschitzOnWith.absolutelyContinuousOnInterval
    change (∫ s in (0 : ℝ)..t, deriv (extendPath a) s) = a t
    rw [hac.integral_deriv_eq_sub, extendPath_eq ht,
      extendPath_eq (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1), ha0, sub_zero]

/-- The source's infimum envelope supplies a genuine measurable rate. -/
theorem smoothPath_density {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ A t) (hm : MonotoneOn A (Icc 0 1)) :
    ∃ p : ℝ → ℝ, Measurable p ∧ (∀ t, 0 ≤ p t ∧ p t ≤ 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, primitive p t = smoothPath A t := by
  apply interval_path_density
  · simp [smoothPath, hA0]
  · intro u hu v hv huv
    exact smoothPath_mono hu.1 huv
      (fun t ht => hA t ⟨ht.1, ht.2.trans hv.2⟩)
      (hm.mono (Icc_subset_Icc_right hv.2))
  · exact smoothPath_lipschitzOn hA hm

end SubmodularSecretary.Transfer
end

/-! ## Transfer.Statements -/
section
/-! Statement layer for W2. Definitions of propositions are not proofs.
All objectives and online executions reuse the audited round-1 model. -/
namespace SubmodularSecretary.Transfer
open MeasureTheory

noncomputable def transferConstant (β : ℝ) : ℝ := Real.sqrt (2 - 2 * β) + β - 1

/-- `thm:transfer`: "There is a finite family ... for every algorithm ... even
if it observes the arrival times" with bound C(β)+ε and every singleton at
most ε OPT. Finite integer rank axioms represent the matroid. -/
def TransferTheorem : Prop :=
  ∀ n : ℕ, ∀ M : TwoBases n, retention M < 1/2 →
    AsymptoticFamilyBound (transferConstant (retention M))

/-- Incidence vectors of 01, 02, 03, 01', 12, 23. Parallel edges
remain distinct labels even though their incidence vectors coincide. -/
def sixFanVector (e : Fin 6) : Fin 4 → ℚ :=
  let ends : Fin 6 → Fin 4 × Fin 4 := ![(0,1), (0,2), (0,3), (0,1), (1,2), (2,3)]
  fun v => (if v = (ends e).1 then 1 else 0) - (if v = (ends e).2 then 1 else 0)

/-- Vector rank of the displayed graphic matroid, over the rationals. -/
noncomputable def sixFanRank (S : Finset (Fin 6)) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (sixFanVector '' (S : Set (Fin 6))))

/-- `cor:fan`'s concrete supporting claim: the six labeled edges form two
bases of rank three, and their actual permutation retention is 89/180. -/
def SixFanRetention : Prop :=
  ∃ M : TwoBases 6, M.rank = sixFanRank ∧ M.good = {0,1,2} ∧
    M.bad = {3,4,5} ∧ M.rank Finset.univ = 3 ∧ retention M = 89/180

/-- `cor:fan`: "limsup ... ≤ sqrt(91/90)-91/180 < 0.4999847", and an
 eventual 0.49999 bound. The finite six-edge retention computation is a
 separate supporting obligation, not assumed by this proposition. -/
def SixFanCorollary : Prop :=
  SixFanRetention ∧ AsymptoticFamilyBound (Real.sqrt (91/90) - 91/180) ∧
  Filter.limsup rho Filter.atTop ≤ Real.sqrt (91/90) - 91/180 ∧
  Real.sqrt (91/90) - 91/180 < 0.4999847 ∧
  ∃ K : ℕ, ∀ k, K ≤ k → rho k ≤ 0.49999

noncomputable def fanVarrho (t : ℝ) : ℝ := t / (1 - t + t^2)
noncomputable def fanPsi (t : ℝ) : ℝ := ∫ s in t..1, fanVarrho s
noncomputable def fanOmega (t : ℝ) : ℝ := 1 - fanVarrho t ^ 2 - fanPsi t ^ 2
noncomputable def fanKappa : ℝ := ∫ t in (0 : ℝ)..1, fanVarrho t ^ 2
noncomputable def fanV (x : ℝ) : ℝ :=
  fanKappa + ∫ t in (0 : ℝ)..x, fanOmega t - 2 * t^2 * fanPsi t ^ 2
noncomputable def fanC1 : ℝ := deriv fanV (1/24)
noncomputable def fanC0 : ℝ := fanV (1/24) - fanC1 / 24
noncomputable def fanConstant : ℝ :=
  let δ : ℝ := 37/600
  (1-δ)/2 + δ * fanC0 + δ^2 * fanC1^2 / (2*(1-δ))

/-- `bh:thm`: "For every ε>0 there is a finite family F as in thm:transfer"
with C_fan, and "limsup ... ≤ C_fan < 0.4991366". -/
def FanTheorem : Prop :=
  AsymptoticFamilyBound fanConstant ∧
  Filter.limsup rho Filter.atTop ≤ fanConstant ∧ fanConstant < 0.4991366

noncomputable def blockV (s : ℝ) : ℝ := s / (1 - (1-s)*s^12)
noncomputable def blockBeta : ℝ :=
  11/24 + (1/12) * ∫ s in (0 : ℝ)..1, (1 + 11*(1-s)*s^12) * blockV s ^ 2
noncomputable def blockTheta (t : ℝ) : ℝ :=
  t^15/15 + ∫ s in t..1, (1-s)*s^13
noncomputable def blockCb : ℝ := (1 - 2 * blockTheta (1/2))/12
noncomputable def blockSigma (x : ℝ) : ℝ := 2*x^3/3 - x^4/4
/-- Index 0 stands for τ₁ = 1/2; the preceding τ₀ is also 1/2. -/
noncomputable def blockTau (i : Fin 41) : ℝ := (50 + (i.val : ℝ))/100
noncomputable def blockNu (i : Fin 41) : ℝ :=
  (1/6) * (blockTheta (blockTau i) -
    blockTheta (if i.val = 0 then 1/2 else (49 + (i.val : ℝ))/100))
noncomputable def blockAlpha (i : Fin 41) : ℝ :=
  (1-blockTau i)^2 - (if i.val = 40 then 0 else (1-(51+(i.val : ℝ))/100)^2)
noncomputable def blockPhi (x : ℝ) (y : Fin 41 → ℝ) : ℝ :=
  (1-x^2)/4 + blockBeta/2 +
    (blockCb*x - ∑ i, blockNu i * (x-y i))/2 - blockSigma x/24 -
      (11/48) * ∑ i, blockAlpha i * (y i)^2

def BlockFeasible (x : ℝ) (y : Fin 41 → ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ x) ∧ Monotone y
noncomputable def blockConstant : ℝ :=
  sSup {v : ℝ | ∃ x y, BlockFeasible x y ∧ v = blockPhi x y}

/-- `bu3:thm`: "bh:thm holds with C_fan replaced by C_blk, and
C_blk < 0.4970528". The supremum defines the paper's maximum value. -/
def GroupedSpokesTheorem : Prop :=
  AsymptoticFamilyBound blockConstant ∧
  Filter.limsup rho Filter.atTop ≤ blockConstant ∧ blockConstant < 0.4970528

/-- `thm:half-intro`(b): "For every sufficiently large k ... ratio at most
0.497053 ... every singleton ... at most 10^(-6) OPT", including arrival-time
observations. The finite-family form supplies a common threshold. -/
def HalfIntroB : Prop := FiniteFamilyBound 0.497053 (1/1000000)

/-- Upper half of `cor:general-between`: "limsup ... ≤ 0.497053". -/
def GeneralBetweenUpper : Prop := Filter.limsup rho Filter.atTop ≤ 0.497053

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ScalarControl -/
section
/-! The scalar optimization at the end of the proof of `thm:transfer`.
These are unconditional algebraic facts, not a substitute for the online bound. -/
namespace SubmodularSecretary.Transfer

noncomputable def transferUpper (β δ : ℝ) : ℝ :=
  (1-δ)/2 + δ*β + δ^2/(2*(1-δ))

noncomputable def optimalDelta (β : ℝ) : ℝ := 1 - 1 / Real.sqrt (2-2*β)

theorem transferConstant_lt_half {β : ℝ} (hβ : β < 1/2) :
    transferConstant β < 1/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2-2*β by linarith)
  have hpos := Real.sqrt_nonneg (2-2*β)
  have hd : 0 < (1/2-β)^2 := sq_pos_of_pos (by linarith)
  dsimp [transferConstant]
  nlinarith

theorem transferConstant_nonnegative {β : ℝ} (h0 : 0 ≤ β) (hβ : β < 1/2) :
    0 ≤ transferConstant β := by
  have hs := Real.sq_sqrt (show 0 ≤ 2-2*β by linarith)
  have hpos := Real.sqrt_nonneg (2-2*β)
  dsimp [transferConstant]
  nlinarith [sq_nonneg β]

/-- Completing the square, with no regularity or probabilistic premises. -/
theorem scalar_control {β δ d : ℝ} (hδ : δ < 1) :
    (1-δ)*(1-d^2)/2 + δ*(β+d) ≤ transferUpper β δ := by
  have hden : 0 < 2*(1-δ) := by linarith
  have hfrac : δ^2 / (2*(1-δ)) * (2*(1-δ)) = δ^2 :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  have hs := sq_nonneg ((1-δ)*d-δ)
  dsimp [transferUpper]
  nlinarith

theorem optimalDelta_bounds {β : ℝ} (h0 : 0 ≤ β) (hβ : β < 1/2) :
    0 < optimalDelta β ∧ optimalDelta β < 1/2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 2-2*β by linarith)
  have hpos := Real.sqrt_nonneg (2-2*β)
  have h1 : 1 < Real.sqrt (2-2*β) := by nlinarith
  have h2 : Real.sqrt (2-2*β) < 2 := by nlinarith
  have hi1 : 1 / Real.sqrt (2-2*β) < 1 := (div_lt_one (by positivity)).mpr h1
  have hi2 : 1/2 < 1 / Real.sqrt (2-2*β) :=
    (lt_div_iff₀ (by positivity)).mpr (by linarith)
  dsimp [optimalDelta]
  constructor <;> linarith

theorem transferUpper_optimalDelta {β : ℝ} (hβ : β < 1/2) :
    transferUpper β (optimalDelta β) = transferConstant β := by
  have hpos : 0 < Real.sqrt (2-2*β) := Real.sqrt_pos.mpr (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ 2-2*β by linarith)
  dsimp [transferUpper, optimalDelta, transferConstant]
  generalize hq : Real.sqrt (2-2*β) = q at *
  simp only [sub_sub_cancel]
  field_simp
  nlinarith

/-- The envelope P-P²/2 used after smoothing is increasing on [0,1]. -/
theorem pair_envelope_mono {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) :
    p-p^2/2 ≤ q-q^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (show 0 ≤ 2-p-q by linarith)]

/-- The elementary sparsity estimate underlying eq:sparse. -/
theorem sparse_fraction_bound {Y s ν : ℝ} (hY : 0 < Y) (hs : 0 ≤ s)
    (hν : Y^2*(1+s)^2 ≤ ν) : s/ν ≤ 1/(4*Y^2) := by
  have hνpos : 0 < ν := lt_of_lt_of_le (by positivity) hν
  apply (div_le_div_iff₀ hνpos (by positivity)).mpr
  nlinarith [mul_nonneg (sq_nonneg Y) (sq_nonneg (s-1))]

/-- Rational parameters suffice: the optimal irrational delta can be
approximated without increasing the bound by any prescribed positive epsilon. -/
theorem exists_rational_delta {β ε : ℝ} (h0 : 0 ≤ β) (hβ : β < 1/2) (hε : 0 < ε) :
    ∃ δ : ℚ, 0 < (δ : ℝ) ∧ (δ : ℝ) < 1/2 ∧
      transferUpper β δ < transferConstant β + ε := by
  obtain ⟨hd0, hdhalf⟩ := optimalDelta_bounds h0 hβ
  have hc : ContinuousAt (transferUpper β) (optimalDelta β) := by
    unfold transferUpper
    fun_prop (disch := linarith)
  obtain ⟨η, hη, hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨δ, hdlo, hdhi⟩ := exists_rat_btwn
    (show optimalDelta β < min (1/2) (optimalDelta β + η) by
      exact lt_min hdhalf (by linarith))
  refine ⟨δ, hd0.trans hdlo, (lt_min_iff.mp hdhi).1, ?_⟩
  have hdist : dist (δ : ℝ) (optimalDelta β) < η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hdlo)]
    linarith [(lt_min_iff.mp hdhi).2]
  have h := hclose hdist
  rw [Real.dist_eq, transferUpper_optimalDelta hβ] at h
  linarith [(abs_lt.mp h).2]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PathControl -/
section
/-! Apply `lem:control` to the actual infimum envelopes. The displayed
integrand uses the envelope itself, and the bound uses the original terminal
acceptance mean. No stochastic staircase-to-integral comparison is assumed. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

noncomputable def terminalMean {m : ℕ} [NeZero m] (A : ZMod m → ℝ → ℝ) : ℝ :=
  (∑ j, A j 1)/(m : ℝ)

/-- Analytic smoothing/control bridge from the source proof of `thm:transfer`.
The stochastic error estimate and staircase comparison are not part of this
statement. The returned rates integrate exactly to the source's envelopes. -/
theorem smoothed_path_control {m N : ℕ} [NeZero m] (hN : 0 < N)
    (A : ZMod m → ℝ → ℝ) (hA0 : ∀ j, A j 0 = 0)
    (hA : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ A j t)
    (hmono : ∀ j, MonotoneOn (A j) (Set.Icc 0 1)) (hterm : ∀ j, A j 1 ≤ 1) :
    ∃ p : ZMod m → ℝ → ℝ, (∀ j, Measurable (p j)) ∧
      (∀ j t, 0 ≤ p j t ∧ p j t ≤ 1) ∧
      (∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → primitive (p j) t = smoothPath (A j) t) ∧
      (1/(m : ℝ)) * (∑ j, ∫ t in (0 : ℝ)..1,
        p j t * (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) ≤
        terminalMean A - (terminalMean A)^2/2 + 9/(8*(harmonic N : ℝ)) := by
  choose p hp hb ha using (fun j => smoothPath_density (hA0 j) (hA j) (hmono j))
  refine ⟨p,hp,hb,ha,?_⟩
  have h := harmonic_control hN p hp (fun j t _ => hb j t)
  have he : (∑ j, ∫ t in (0 : ℝ)..1,
      p j t * (1-realHarmonicOperator N (fun i => primitive (p i) t) j)) =
      ∑ j, ∫ t in (0 : ℝ)..1,
      p j t * (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j) := by
    apply sum_congr rfl
    intro j _
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    simp_rw [ha _ t ht']
  rw [he] at h
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hmean : controlMean p ≤ terminalMean A := by
    apply div_le_div_of_nonneg_right _ hmpos.le
    apply sum_le_sum
    intro j _
    rw [ha j 1 (by norm_num)]
    exact smoothPath_le_path (by norm_num) (hA j)
  have hmean1 : terminalMean A ≤ 1 := by
    apply (div_le_iff₀ hmpos).mpr
    calc
      _ ≤ ∑ j : ZMod m, (1 : ℝ) := sum_le_sum fun j _ => hterm j
      _ = _ := by simp
  exact h.trans (by linarith [pair_envelope_mono hmean hmean1])

end SubmodularSecretary.Transfer
end

/-! ## Transfer.StaircaseControl -/
section
/-! A finite-arrival version of the smoothing/control step. It uses strict
staircases (accepted mass before time t), so no diagonal correction or
Stieltjes integral is hidden in the statement. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

theorem stepPath_nonnegative {L : ℕ} (w τ : Fin L → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    0 ≤ stepPath w τ t := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (by split <;> norm_num)

theorem stepPath_monotone {L : ℕ} (w τ : Fin L → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Monotone (stepPath w τ) := by
  intro u v huv
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases hu : τ i < u
  · simp [hu, hu.trans_le huv]
  · simp only [hu, ite_false]
    split <;> norm_num

theorem stepPath_zero {L : ℕ} (w τ : Fin L → ℝ) (hτ : ∀ i, 0 ≤ τ i) :
    stepPath w τ 0 = 0 := by simp [stepPath, not_lt.mpr (hτ _)]

/-- The complete deterministic smoothing/control inequality for finite
acceptance steps. If all empirical increment errors are at most E, the
normalized pair score is at most Pbar-Pbar²/2+9/(8H_N)+E. The source uses
2E. The probability or expected size of E remains a separate obligation. -/
theorem staircase_harmonic_control {m N L : ℕ} [NeZero m] (hN : 0 < N)
    (w : ZMod m → Fin L → ℝ) (τ : Fin L → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hτ : ∀ i, 0 ≤ τ i ∧ τ i < 1)
    (hterm : ∀ j, stepPath (w j) τ 1 ≤ 1) (E : ℝ)
    (hinc : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ s ∈ Set.Icc (0 : ℝ) t,
      stepPath (w j) τ t-stepPath (w j) τ s ≤ t-s+E) :
    let A := fun j t => stepPath (w j) τ t
    (1/(m : ℝ)) * (∑ j, stepScore (w j) τ
      (fun t => realHarmonicOperator N (fun i => A i t) j)) ≤
      terminalMean A-(terminalMean A)^2/2 + 9/(8*(harmonic N : ℝ)) + E := by
  let A := fun j t => stepPath (w j) τ t
  change (1/(m : ℝ)) * (∑ j, stepScore (w j) τ
    (fun t => realHarmonicOperator N (fun i => A i t) j)) ≤ _
  have hA0 (j : ZMod m) : A j 0 = 0 := stepPath_zero _ _ (fun i => (hτ i).1)
  have hA (j : ZMod m) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ A j t :=
    stepPath_nonnegative _ _ (hw j) t
  have hmono (j : ZMod m) : MonotoneOn (A j) (Set.Icc 0 1) :=
    (stepPath_monotone (w j) τ (hw j)).monotoneOn (Set.Icc 0 1)
  obtain ⟨p,hp,hb,ha,hcontrol⟩ := smoothed_path_control hN A hA0 hA hmono hterm
  have hi (j : ZMod m) := bounded_rate_intervalIntegrable (hp j) (fun t _ => hb j t)
  have hqp (j : ZMod m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      primitive (harmonicRate N p j) t =
        realHarmonicOperator N (fun i => smoothPath (A i) t) j := by
    rw [primitive_harmonicRate N p hi j ht]
    congr 1
    ext i
    exact ha i t ht
  have hrow (j : ZMod m) : stepScore (w j) τ
      (fun t => realHarmonicOperator N (fun i => A i t) j) ≤
      (∫ t in (0 : ℝ)..1, p j t *
        (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + E := by
    have hscore : stepScore (w j) τ
        (fun t => realHarmonicOperator N (fun i => A i t) j) ≤
        stepScore (w j) τ (primitive (harmonicRate N p j)) := by
      apply sum_le_sum
      intro i _
      rw [hqp j ⟨(hτ i).1,(hτ i).2.le⟩]
      apply mul_le_mul_of_nonneg_left _ (hw j i)
      have hh := realHarmonicOperator_mono N (fun a =>
        smoothPath_le_path (hτ i).1
          (fun t ht => hA a t ⟨ht.1,ht.2.trans (hτ i).2.le⟩)) j
      linarith
    have hq1 : primitive (harmonicRate N p j) 1 ≤ 1 := by
      rw [hqp j (by norm_num)]
      exact realHarmonicOperator_le_one hN (fun i =>
        (smoothPath_le_path (by norm_num) (hA i)).trans (hterm i)) j
    have herr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        stepPath (w j) τ t-primitive (p j) t ≤ E := by
      rw [ha j t ht]
      exact (smoothPath_error ht.1
        (fun s hs => hA j s ⟨hs.1,hs.2.trans ht.2⟩) (hinc j t ht)).2
    have hc := step_control_comparison (w j) τ (hi j) (harmonicRate_integrable N p hi j)
      hτ (fun t _ => realHarmonicOperator_nonnegative N (fun i => (hb i t).1) j) hq1 E herr
    have he : (∫ t in (0 : ℝ)..1, p j t * (1-primitive (harmonicRate N p j) t)) =
        ∫ t in (0 : ℝ)..1, p j t *
          (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hqp j (t := t) (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)]
    rw [he] at hc
    exact hscore.trans hc
  have hsum := sum_le_sum (fun j (_ : j ∈ univ) => hrow j)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hscale := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/(m : ℝ) by positivity)
  have hcard : Fintype.card (ZMod m) = m := ZMod.card m
  rw [hcard] at hscale
  have he : (1/(m : ℝ)) * ((∑ j, ∫ t in (0 : ℝ)..1,
      p j t*(1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + m*E) =
      (1/(m : ℝ)) * (∑ j, ∫ t in (0 : ℝ)..1,
      p j t*(1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + E := by
    field_simp
  rw [he] at hscale
  exact hscale.trans (by linarith)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LevelStaircaseControl -/
section
/-! The finite-arrival control bound with different population sizes and
arrival vectors at different levels. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

/-- The complete deterministic smoothing/control inequality for finite
acceptance steps. If all empirical increment errors are at most E, the
normalized pair score is at most Pbar-Pbar²/2+9/(8H_N)+E. The source uses
2E. The probability or expected size of E remains a separate obligation. -/
theorem level_staircase_harmonic_control {m N : ℕ} [NeZero m] (hN : 0 < N)
    (L : ZMod m → ℕ) (w : ∀ j, Fin (L j) → ℝ) (τ : ∀ j, Fin (L j) → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hτ : ∀ j i, 0 ≤ τ j i ∧ τ j i < 1)
    (hterm : ∀ j, stepPath (w j) (τ j) 1 ≤ 1) (E : ℝ)
    (hinc : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ s ∈ Set.Icc (0 : ℝ) t,
      stepPath (w j) (τ j) t-stepPath (w j) (τ j) s ≤ t-s+E) :
    let A := fun j t => stepPath (w j) (τ j) t
    (1/(m : ℝ)) * (∑ j, stepScore (w j) (τ j)
      (fun t => realHarmonicOperator N (fun i => A i t) j)) ≤
      terminalMean A-(terminalMean A)^2/2 + 9/(8*(harmonic N : ℝ)) + E := by
  let A := fun j t => stepPath (w j) (τ j) t
  change (1/(m : ℝ)) * (∑ j, stepScore (w j) (τ j)
    (fun t => realHarmonicOperator N (fun i => A i t) j)) ≤ _
  have hA0 (j : ZMod m) : A j 0 = 0 := stepPath_zero _ _ (fun i => (hτ j i).1)
  have hA (j : ZMod m) (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ A j t :=
    stepPath_nonnegative _ _ (hw j) t
  have hmono (j : ZMod m) : MonotoneOn (A j) (Set.Icc 0 1) :=
    (stepPath_monotone (w j) (τ j) (hw j)).monotoneOn (Set.Icc 0 1)
  obtain ⟨p,hp,hb,ha,hcontrol⟩ := smoothed_path_control hN A hA0 hA hmono hterm
  have hi (j : ZMod m) := bounded_rate_intervalIntegrable (hp j) (fun t _ => hb j t)
  have hqp (j : ZMod m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      primitive (harmonicRate N p j) t =
        realHarmonicOperator N (fun i => smoothPath (A i) t) j := by
    rw [primitive_harmonicRate N p hi j ht]
    congr 1
    ext i
    exact ha i t ht
  have hrow (j : ZMod m) : stepScore (w j) (τ j)
      (fun t => realHarmonicOperator N (fun i => A i t) j) ≤
      (∫ t in (0 : ℝ)..1, p j t *
        (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + E := by
    have hscore : stepScore (w j) (τ j)
        (fun t => realHarmonicOperator N (fun i => A i t) j) ≤
        stepScore (w j) (τ j) (primitive (harmonicRate N p j)) := by
      apply sum_le_sum
      intro i _
      rw [hqp j ⟨(hτ j i).1,(hτ j i).2.le⟩]
      apply mul_le_mul_of_nonneg_left _ (hw j i)
      have hh := realHarmonicOperator_mono N (fun a =>
        smoothPath_le_path (hτ j i).1
          (fun t ht => hA a t ⟨ht.1,ht.2.trans (hτ j i).2.le⟩)) j
      linarith
    have hq1 : primitive (harmonicRate N p j) 1 ≤ 1 := by
      rw [hqp j (by norm_num)]
      exact realHarmonicOperator_le_one hN (fun i =>
        (smoothPath_le_path (by norm_num) (hA i)).trans (hterm i)) j
    have herr (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        stepPath (w j) (τ j) t-primitive (p j) t ≤ E := by
      rw [ha j t ht]
      exact (smoothPath_error ht.1
        (fun s hs => hA j s ⟨hs.1,hs.2.trans ht.2⟩) (hinc j t ht)).2
    have hc := step_control_comparison (w j) (τ j) (hi j) (harmonicRate_integrable N p hi j)
      (hτ j) (fun t _ => realHarmonicOperator_nonnegative N (fun i => (hb i t).1) j) hq1 E herr
    have he : (∫ t in (0 : ℝ)..1, p j t * (1-primitive (harmonicRate N p j) t)) =
        ∫ t in (0 : ℝ)..1, p j t *
          (1-realHarmonicOperator N (fun i => smoothPath (A i) t) j) := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hqp j (t := t) (by simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)]
    rw [he] at hc
    exact hscore.trans hc
  have hsum := sum_le_sum (fun j (_ : j ∈ univ) => hrow j)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hmpos : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hscale := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1/(m : ℝ) by positivity)
  have hcard : Fintype.card (ZMod m) = m := ZMod.card m
  rw [hcard] at hscale
  have he : (1/(m : ℝ)) * ((∑ j, ∫ t in (0 : ℝ)..1,
      p j t*(1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + m*E) =
      (1/(m : ℝ)) * (∑ j, ∫ t in (0 : ℝ)..1,
      p j t*(1-realHarmonicOperator N (fun i => smoothPath (A i) t) j)) + E := by
    field_simp
  rw [he] at hscale
  exact hscale.trans (by linarith)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.IntegerCounts -/
section
/-! Exact integer component counts for rational mixtures and harmonic
weights. Counts are constructed by a finite common denominator and can then
be scaled without changing their proportions. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- Simultaneously clear finitely many positive rational denominators. -/
theorem common_integer_counts {ι : Type*} [Fintype ι] (q : ι → ℚ)
    (hq : ∀ i, 0 < q i) :
    ∃ Q : ℕ, ∃ a : ι → ℕ, 0 < Q ∧ (∀ i, 0 < a i) ∧ ∀ i, (a i : ℚ) = q i*Q := by
  classical
  let Q : ℕ := ∏ i, (q i).den
  have hQ : 0 < Q := prod_pos (fun i _ => (q i).den_pos)
  have hd (i : ι) : (q i).den ∣ Q := dvd_prod_of_mem (fun i => (q i).den) (mem_univ i)
  have he (i : ι) : ∃ a : ℕ, (a : ℚ) = q i*Q := by
    obtain ⟨k,hk⟩ := hd i
    refine ⟨(q i).num.toNat*k,?_⟩
    have hn : 0 ≤ (q i).num := Rat.num_nonneg.mpr (hq i).le
    have hnc : ((q i).num.toNat : ℚ) = ((q i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
    have hmul : ((q i).num : ℚ) = q i*((q i).den : ℚ) :=
      (div_eq_iff hden).mp (q i).num_div_den
    rw [Nat.cast_mul, hnc, hmul, hk, Nat.cast_mul]
    ring
  choose a ha using he
  refine ⟨Q,a,hQ,?_,ha⟩
  intro i
  have hpos : (0 : ℚ) < a i := by rw [ha i]; exact mul_pos (hq i) (by exact_mod_cast hQ)
  exact_mod_cast hpos

/-- Integer numbers of pair copies and matroid copies per good-item group,
for each distance. Each matroid copy may send its entire bad basis to that
distance, preserving the source's required per-distance atom counts. -/
structure MixtureCounts (N : ℕ) (δ : ℚ) (π : Fin N → ℚ) where
  copies : ℕ
  copies_pos : 0 < copies
  pair : Fin N → ℕ
  mat : Fin N → ℕ
  pair_pos : ∀ d, 0 < pair d
  mat_pos : ∀ d, 0 < mat d
  pair_eq : ∀ d, (pair d : ℚ) = copies*(1-δ)*π d
  mat_eq : ∀ d, (mat d : ℚ) = copies*δ*π d

theorem exists_mixture_counts {N : ℕ} (δ : ℚ) (π : Fin N → ℚ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hπ : ∀ d, 0 < π d) :
    Nonempty (MixtureCounts N δ π) := by
  let q : Fin N ⊕ Fin N → ℚ := Sum.elim (fun d => (1-δ)*π d) (fun d => δ*π d)
  have hq : ∀ i, 0 < q i := by
    rintro (d | d)
    · exact mul_pos (sub_pos.mpr hδ1) (hπ d)
    · exact mul_pos hδ0 (hπ d)
  obtain ⟨Q,a,hQ,hapos,ha⟩ := common_integer_counts q hq
  refine ⟨⟨Q,hQ,(fun d => a (.inl d)),(fun d => a (.inr d)),
    (fun d => hapos _),(fun d => hapos _),?_,?_⟩⟩
  · intro d
    rw [ha]
    dsimp only [q, Sum.elim_inl]
    ring
  · intro d
    rw [ha]
    dsimp only [q, Sum.elim_inr]
    ring

theorem MixtureCounts.total_pair {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) :
    ((∑ d, D.pair d : ℕ) : ℚ) = D.copies*(1-δ) := by
  rw [Nat.cast_sum]
  simp_rw [D.pair_eq]
  rw [← mul_sum, hπ, mul_one]

theorem MixtureCounts.total_mat {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) :
    ((∑ d, D.mat d : ℕ) : ℚ) = D.copies*δ := by
  rw [Nat.cast_sum]
  simp_rw [D.mat_eq]
  rw [← mul_sum, hπ, mul_one]

theorem MixtureCounts.total {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) :
    (∑ d, D.pair d)+(∑ d, D.mat d) = D.copies := by
  have h : (((∑ d, D.pair d)+(∑ d, D.mat d) : ℕ) : ℚ) = D.copies := by
    rw [Nat.cast_add, D.total_pair hπ, D.total_mat hπ]
    ring
  exact_mod_cast h

/-- Scaling by T preserves every exact mixture proportion. -/
def MixtureCounts.scale {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (T : ℕ) (hT : 0 < T) : MixtureCounts N δ π where
  copies := D.copies*T
  copies_pos := Nat.mul_pos D.copies_pos hT
  pair d := D.pair d*T
  mat d := D.mat d*T
  pair_pos d := Nat.mul_pos (D.pair_pos d) hT
  mat_pos d := Nat.mul_pos (D.mat_pos d) hT
  pair_eq d := by rw [Nat.cast_mul, D.pair_eq, Nat.cast_mul]; ring
  mat_eq d := by rw [Nat.cast_mul, D.mat_eq, Nat.cast_mul]; ring

theorem MixtureCounts.scaled_pair_ge {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (T : ℕ) (hT : 0 < T) (d : Fin N) :
    T ≤ (D.scale T hT).pair d := Nat.le_mul_of_pos_left T (D.pair_pos d)

noncomputable def rationalHarmonicWeight (N : ℕ) (d : Fin N) : ℚ :=
  (1/((d.val+1 : ℕ) : ℚ))/(harmonic N)

theorem rationalHarmonicWeight_pos {N : ℕ} (hN : 0 < N) (d : Fin N) :
    0 < rationalHarmonicWeight N d := by
  unfold rationalHarmonicWeight
  exact div_pos (by positivity) (harmonic_pos hN.ne')

theorem rationalHarmonicWeight_sum {N : ℕ} (hN : 0 < N) :
    (∑ d : Fin N, rationalHarmonicWeight N d) = 1 := by
  unfold rationalHarmonicWeight
  rw [← sum_div, Fin.sum_univ_eq_sum_range (f := fun d : ℕ => (1 : ℚ)/(d+1 : ℕ))]
  simp only [one_div]
  change (harmonic N)/(harmonic N) = 1
  exact div_self (harmonic_pos hN.ne').ne'

theorem rationalHarmonicWeight_cast {N : ℕ} (d : Fin N) :
    (rationalHarmonicWeight N d : ℝ) = harmonicWeight N d.val := by
  unfold rationalHarmonicWeight harmonicWeight
  rw [harmonicMass_eq_harmonic]
  push_cast
  rfl

/-- The harmonic pair/matroid mixture has actual finite integer counts. -/
theorem exists_harmonic_mixture_counts {N : ℕ} (hN : 0 < N) (δ : ℚ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Nonempty (MixtureCounts N δ (rationalHarmonicWeight N)) :=
  exists_mixture_counts δ _ hδ0 hδ1 (rationalHarmonicWeight_pos hN)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.RankRelabel -/
section
/-! Relabel finite rank presentations without changing their rank axioms or
two-base structure. This is used to put pair and matroid copies on compatible
finite atom types. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def RankMatroid.relabel {a b : ℕ} (M : RankMatroid a) (e : Fin a ≃ Fin b) :
    RankMatroid b where
  rank S := M.rank (S.image e.symm)
  rank_le_card S := by
    exact (M.rank_le_card _).trans_eq (card_image_of_injective S e.symm.injective)
  rank_mono S T h := M.rank_mono _ _ (image_subset_image h)
  rank_submodular S T := by
    rw [image_union, image_inter S T e.symm.injective]
    exact M.rank_submodular _ _

noncomputable def TwoBases.relabel {a b : ℕ} (M : TwoBases a) (e : Fin a ≃ Fin b) : TwoBases b where
  toRankMatroid := M.toRankMatroid.relabel e
  good := M.good.image e
  bad := M.bad.image e
  disjoint := by
    apply disjoint_left.mpr
    intro x hx hb
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,he⟩ := mem_image.mp hb
    have hbg := e.injective he
    subst b
    exact disjoint_left.mp M.disjoint hg hb
  cover := by rw [← image_union, M.cover]; exact image_univ_of_surjective e.surjective
  good_card := by
    rw [card_image_of_injective _ e.injective, M.good_card]
    change M.rank univ = M.rank (univ.image e.symm)
    rw [image_univ_of_surjective e.symm.surjective]
  bad_card := by
    rw [card_image_of_injective _ e.injective, M.bad_card]
    change M.rank univ = M.rank (univ.image e.symm)
    rw [image_univ_of_surjective e.symm.surjective]
  good_rank := by
    change M.rank ((M.good.image e).image e.symm) = M.rank (univ.image e.symm)
    simpa [image_image, image_univ_of_surjective e.symm.surjective] using M.good_rank
  bad_rank := by
    change M.rank ((M.bad.image e).image e.symm) = M.rank (univ.image e.symm)
    simpa [image_image, image_univ_of_surjective e.symm.surjective] using M.bad_rank
  rank_pos := by
    change 0 < M.rank (univ.image e.symm)
    simpa only [image_univ_of_surjective e.symm.surjective] using M.rank_pos

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ParallelPairs -/
section
/-! A genuine rank-r matroid consisting of r independent parallel pairs.
The good and bad sides are explicit disjoint bases. -/
namespace SubmodularSecretary.Transfer
open Finset

def pairIndex (r : ℕ) : Fin (r+r) → Fin r := Fin.addCases id id

noncomputable def parallelPairRank (r : ℕ) : RankMatroid (r+r) where
  rank S := (S.image (pairIndex r)).card
  rank_le_card S := card_image_le
  rank_mono S T h := card_le_card (image_subset_image h)
  rank_submodular S T := by
    rw [image_union]
    calc
      _ ≤ ((S.image (pairIndex r)) ∪ (T.image (pairIndex r))).card +
          ((S.image (pairIndex r)) ∩ (T.image (pairIndex r))).card :=
        Nat.add_le_add_left (card_le_card (image_inter_subset _ _ _)) _
      _ = _ := card_union_add_card_inter _ _

noncomputable def pairGood (r : ℕ) : Finset (Fin (r+r)) := univ.image (Fin.castAdd r)
noncomputable def pairBad (r : ℕ) : Finset (Fin (r+r)) := univ.image (Fin.natAdd r)

theorem pairIndex_surjective (r : ℕ) : Function.Surjective (pairIndex r) := by
  intro i
  exact ⟨Fin.castAdd r i, by simp [pairIndex]⟩

theorem pairGood_card (r : ℕ) : (pairGood r).card = r := by
  have hi : Function.Injective (Fin.castAdd r : Fin r → Fin (r+r)) := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin (r+r) => x.val) h
  simp [pairGood, card_image_of_injective _ hi]

theorem pairBad_card (r : ℕ) : (pairBad r).card = r := by
  have hi : Function.Injective (Fin.natAdd r : Fin r → Fin (r+r)) := by
    intro i j h
    apply Fin.ext
    have hh := congrArg Fin.val h
    simp only [Fin.val_natAdd] at hh
    omega
  simp [pairBad, card_image_of_injective _ hi]

theorem pairGood_rank (r : ℕ) : (parallelPairRank r).rank (pairGood r) = r := by
  simp only [parallelPairRank, pairGood, image_image, Function.comp_def, pairIndex, Fin.addCases_left, id_eq]
  simpa using (Fintype.card_fin r)

theorem pairBad_rank (r : ℕ) : (parallelPairRank r).rank (pairBad r) = r := by
  simp only [parallelPairRank, pairBad, image_image, Function.comp_def, pairIndex, Fin.addCases_right, id_eq]
  simpa using (Fintype.card_fin r)

theorem parallelPairRank_univ (r : ℕ) : (parallelPairRank r).rank univ = r := by
  change (univ.image (pairIndex r)).card = r
  rw [image_univ_of_surjective (pairIndex_surjective r)]
  simp

theorem pairGood_bad_disjoint (r : ℕ) : Disjoint (pairGood r) (pairBad r) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,he⟩ := mem_image.mp hy
  have hv := congrArg Fin.val he
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

theorem pairGood_bad_cover (r : ℕ) : pairGood r ∪ pairBad r = univ := by
  ext e
  simp only [pairGood, pairBad, mem_union, mem_image, mem_univ, true_and, iff_true]
  exact Fin.addCases (fun i => Or.inl ⟨i,rfl⟩) (fun i => Or.inr ⟨i,rfl⟩) e

/-- A rank-r presentation of r parallel pairs, with explicit bases. -/
noncomputable def parallelPairs (r : ℕ) (hr : 0 < r) : TwoBases (r+r) where
  toRankMatroid := parallelPairRank r
  good := pairGood r
  bad := pairBad r
  disjoint := pairGood_bad_disjoint r
  cover := pairGood_bad_cover r
  good_card := by rw [pairGood_card, parallelPairRank_univ]
  bad_card := by rw [pairBad_card, parallelPairRank_univ]
  good_rank := by rw [pairGood_rank, parallelPairRank_univ]
  bad_rank := by rw [pairBad_rank, parallelPairRank_univ]
  rank_pos := by rw [parallelPairRank_univ]; exact hr

noncomputable def selectedPairGood {r : ℕ} (S : Finset (Fin (r+r))) : Finset (Fin r) :=
  univ.filter (fun i => Fin.castAdd r i ∈ S)
noncomputable def selectedPairBad {r : ℕ} (S : Finset (Fin (r+r))) : Finset (Fin r) :=
  univ.filter (fun i => Fin.natAdd r i ∈ S)

theorem pairIndex_image {r : ℕ} (S : Finset (Fin (r+r))) :
    S.image (pairIndex r) = selectedPairGood S ∪ selectedPairBad S := by
  ext i
  simp only [mem_image, selectedPairGood, selectedPairBad, mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨e,he,hi⟩
    revert he hi
    refine Fin.addCases ?_ ?_ e
    · intro j hj hji
      simp only [pairIndex, Fin.addCases_left, id_eq] at hji
      subst i
      exact Or.inl hj
    · intro j hj hji
      simp only [pairIndex, Fin.addCases_right, id_eq] at hji
      subst i
      exact Or.inr hj
  · rintro (hi | hi)
    · exact ⟨Fin.castAdd r i,hi,by simp [pairIndex]⟩
    · exact ⟨Fin.natAdd r i,hi,Fin.addCases_right i⟩

theorem selectedPairBad_image {r : ℕ} (S : Finset (Fin (r+r))) :
    (selectedPairBad S).image (Fin.natAdd r) = S ∩ pairBad r := by
  ext e
  simp only [selectedPairBad, pairBad, mem_image, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨hi,⟨i,rfl⟩⟩
  · rintro ⟨he,⟨i,rfl⟩⟩
    exact ⟨i,he,rfl⟩

theorem pairBad_inter_card {r : ℕ} (S : Finset (Fin (r+r))) :
    (S ∩ pairBad r).card = (selectedPairBad S).card := by
  rw [← selectedPairBad_image]
  apply card_image_of_injective
  intro i j h
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [Fin.val_natAdd] at hh
  omega

/-- The rank-minus-bad objective is exactly the sum of the r directed pair
values, one for each good owner. -/
theorem parallelPairs_objective {r : ℕ} (hr : 0 < r) (S : Finset (Fin (r+r))) :
    matroidObjective (parallelPairs r hr) S =
      ∑ i : Fin r, if Fin.castAdd r i ∈ S ∧ Fin.natAdd r i ∉ S then (1 : ℝ) else 0 := by
  classical
  have he : selectedPairGood S \ selectedPairBad S =
      univ.filter (fun i : Fin r => Fin.castAdd r i ∈ S ∧ Fin.natAdd r i ∉ S) := by
    ext i
    simp [selectedPairGood, selectedPairBad]
  have hu : (selectedPairGood S \ selectedPairBad S) ∪ selectedPairBad S =
      selectedPairGood S ∪ selectedPairBad S := by
    ext i
    simp only [mem_union, mem_sdiff]
    tauto
  have hd : Disjoint (selectedPairGood S \ selectedPairBad S) (selectedPairBad S) :=
    sdiff_disjoint
  have hc := card_union_of_disjoint hd
  rw [hu] at hc
  have hcr : ((selectedPairGood S ∪ selectedPairBad S).card : ℝ) =
      ((selectedPairGood S \ selectedPairBad S).card : ℝ)+(selectedPairBad S).card := by
    exact_mod_cast hc
  change ((S.image (pairIndex r)).card : ℝ)-(S ∩ pairBad r).card = _
  rw [pairIndex_image, pairBad_inter_card, sum_boole, ← he]
  linarith

end SubmodularSecretary.Transfer
end

/-! ## Transfer.MixtureComponents -/
section
/-! A finite, explicitly enumerated collection of pair and matroid copies,
with the required rational proportions at each distance. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

abbrev MixtureIndex {N : ℕ} {δ : ℚ} {π : Fin N → ℚ} (D : MixtureCounts N δ π) :=
  ((d : Fin N) × Fin (D.pair d)) ⊕ ((d : Fin N) × Fin (D.mat d))

theorem mixtureIndex_card {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) :
    Fintype.card (MixtureIndex D) = D.copies := by
  simpa only [MixtureIndex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using D.total hπ

noncomputable def mixtureEnumeration {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) : Fin D.copies ≃ MixtureIndex D :=
  (Fintype.equivFinOfCardEq (mixtureIndex_card D hπ)).symm

def mixtureDistance {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    {D : MixtureCounts N δ π} : MixtureIndex D → Fin N := Sum.elim Sigma.fst Sigma.fst

def mixtureIsPair {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    {D : MixtureCounts N δ π} : MixtureIndex D → Prop := Sum.elim (fun _ => True) (fun _ => False)

noncomputable def mixtureComponent {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (M : TwoBases n) : MixtureIndex D → (a : ℕ) × TwoBases a :=
  Sum.elim (fun _ => ⟨M.rank univ + M.rank univ, parallelPairs (M.rank univ) M.rank_pos⟩)
    (fun _ => ⟨n,M⟩)

 theorem mixtureComponent_rank {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (M : TwoBases n) (x : MixtureIndex D) :
    (mixtureComponent D M x).2.rank univ = M.rank univ := by
  rcases x with x | x
  · exact parallelPairRank_univ _
  · rfl

noncomputable def mixturePairFiberEquiv {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (d : Fin N) :
    {x : MixtureIndex D // mixtureDistance x = d ∧ mixtureIsPair x} ≃ Fin (D.pair d) := by
  let f : Fin (D.pair d) → {x : MixtureIndex D // mixtureDistance x = d ∧ mixtureIsPair x} :=
    fun i => ⟨Sum.inl ⟨d,i⟩,rfl,True.intro⟩
  apply (Equiv.ofBijective f ?_).symm
  constructor
  · intro i j h
    have hh := Sum.inl.inj (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · rintro ⟨(⟨e,i⟩ | ⟨e,i⟩),he,ht⟩
    · change e = d at he
      subst e
      exact ⟨i,rfl⟩
    · exact False.elim ht

noncomputable def mixtureMatFiberEquiv {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (d : Fin N) :
    {x : MixtureIndex D // mixtureDistance x = d ∧ ¬mixtureIsPair x} ≃ Fin (D.mat d) := by
  let f : Fin (D.mat d) → {x : MixtureIndex D // mixtureDistance x = d ∧ ¬mixtureIsPair x} :=
    fun i => ⟨Sum.inr ⟨d,i⟩,rfl,not_false⟩
  apply (Equiv.ofBijective f ?_).symm
  constructor
  · intro i j h
    have hh := Sum.inr.inj (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · rintro ⟨(⟨e,i⟩ | ⟨e,i⟩),he,ht⟩
    · exact False.elim (ht True.intro)
    · change e = d at he
      subst e
      exact ⟨i,rfl⟩

/-- The actual finite collection has exactly the specified pair copies. -/
theorem mixture_pair_count {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (d : Fin N) :
    Fintype.card {x : MixtureIndex D // mixtureDistance x = d ∧ mixtureIsPair x} = D.pair d := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (mixturePairFiberEquiv D d)

/-- The actual finite collection has exactly the specified matroid copies. -/
theorem mixture_mat_count {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (d : Fin N) :
    Fintype.card {x : MixtureIndex D // mixtureDistance x = d ∧ ¬mixtureIsPair x} = D.mat d := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (mixtureMatFiberEquiv D d)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.GoodFibers -/
section
/-! Actual good-atom carriers from product coordinates. The good fiber size
is derived from a bijection, rather than assumed as construction data. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def coordinateCarrier {a ν Q : ℕ} (G : Finset (Fin a))
    (E : {e // e ∈ G} ≃ Fin ν × Fin Q) (badCarrier : Fin a → Fin ν) (e : Fin a) : Fin ν :=
  if h : e ∈ G then (E ⟨e,h⟩).1 else badCarrier e

@[simp] theorem coordinateCarrier_good {a ν Q : ℕ} (G : Finset (Fin a))
    (E : {e // e ∈ G} ≃ Fin ν × Fin Q) (badCarrier : Fin a → Fin ν)
    (e : Fin a) (he : e ∈ G) : coordinateCarrier G E badCarrier e = (E ⟨e,he⟩).1 := by
  simp [coordinateCarrier, he]

noncomputable def coordinateFiberEquiv {a ν Q : ℕ} (G : Finset (Fin a))
    (E : {e // e ∈ G} ≃ Fin ν × Fin Q) (badCarrier : Fin a → Fin ν) (i : Fin ν) :
    {e // e ∈ G ∧ coordinateCarrier G E badCarrier e = i} ≃ Fin Q where
  toFun e := (E ⟨e.val,e.property.1⟩).2
  invFun q := ⟨(E.symm (i,q)).val, (E.symm (i,q)).property, by
    rw [coordinateCarrier_good]
    exact congrArg Prod.fst (E.apply_symm_apply (i,q))⟩
  left_inv e := by
    apply Subtype.ext
    have hi : (E ⟨e.val,e.property.1⟩).1 = i := by
      rw [← coordinateCarrier_good G E badCarrier e.val e.property.1]
      exact e.property.2
    have hp : (i,(E ⟨e.val,e.property.1⟩).2) = E ⟨e.val,e.property.1⟩ := by
      ext <;> simp [hi]
    change (E.symm (i,(E ⟨e.val,e.property.1⟩).2)).val = e.val
    rw [hp, E.symm_apply_apply]
  right_inv q := by
    exact congrArg Prod.snd (E.apply_symm_apply (i,q))

/-- Exactly Q good atoms are carried by each good item. -/
theorem coordinateCarrier_fiber {a ν Q : ℕ} (G : Finset (Fin a))
    (E : {e // e ∈ G} ≃ Fin ν × Fin Q) (badCarrier : Fin a → Fin ν) (i : Fin ν) :
    (G.filter (fun e => coordinateCarrier G E badCarrier e = i)).card = Q := by
  have h := Fintype.card_congr (coordinateFiberEquiv G E badCarrier i)
  have hf : (univ.filter (fun e => e ∈ G ∧ coordinateCarrier G E badCarrier e = i)) =
      G.filter (fun e => coordinateCarrier G E badCarrier e = i) := by ext e; simp
  simpa only [Fintype.card_subtype, Fintype.card_fin, hf] using h

/-- Reorder component and basis coordinates into item and copy coordinates. -/
noncomputable def bundleCoordinateEquiv (G Q r : ℕ) :
    Fin (G*Q) × Fin r ≃ Fin (G*r) × Fin Q where
  toFun x := (finProdFinEquiv ((finProdFinEquiv.symm x.1).1,x.2),
    (finProdFinEquiv.symm x.1).2)
  invFun x := (finProdFinEquiv ((finProdFinEquiv.symm x.1).1,x.2),
    (finProdFinEquiv.symm x.1).2)
  left_inv x := by
    rcases x with ⟨j,b⟩
    simp only [Equiv.symm_apply_apply, Prod.mk.eta]
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    rcases x with ⟨i,q⟩
    simp only [Equiv.symm_apply_apply, Prod.mk.eta]
    rw [Equiv.apply_symm_apply]

/-- G groups of Q rank-r gadgets have good atoms indexed by G*r items,
with Q copies per item. Components can have different ground-set sizes. -/
noncomputable def bundleGoodEquiv {G Q r : ℕ} {a : Fin (G*Q) → ℕ}
    (M : ∀ j, Gadget (a j)) (hr : ∀ j, (M j).rank univ = r) :
    {e // e ∈ (directSumGadget M).good} ≃ Fin (G*r) × Fin Q :=
  (directSumGoodEquiv M).trans
    ((Equiv.sigmaEquivProdOfEquiv fun j => goodBasisEquiv (M j) (hr j)).trans
      (bundleCoordinateEquiv G Q r))

end SubmodularSecretary.Transfer
end

/-! ## Transfer.MixtureRows -/
section
/-! Actual direct-sum rows of the harmonic pair/matroid mixture. Boundary
rows are modular. Every row has the same number of good atoms per item. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def rowComponent {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (c : Fin (G*D.copies)) :
    (a : ℕ) × Gadget a :=
  if active then
    let x := mixtureComponent D M (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2)
    ⟨x.1,x.2.toGadget⟩
  else ⟨M.rank univ,modularGadget (M.rank univ)⟩

noncomputable abbrev rowAtomSize {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (c : Fin (G*D.copies)) : ℕ :=
  (rowComponent D hπ M G active c).1

noncomputable abbrev rowGadgets {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (c : Fin (G*D.copies)) :=
  (rowComponent D hπ M G active c).2

 theorem rowComponent_rank {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (c : Fin (G*D.copies)) :
    (rowGadgets D hπ M G active c).rank univ = M.rank univ := by
  cases ‹Decidable active› with
  | isTrue ha =>
    exact mixtureComponent_rank D M (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2)
  | isFalse ha =>
    change (univ : Finset (Fin (M.rank univ))).card = M.rank univ
    simp

noncomputable abbrev mixtureRow {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] :=
  directSumGadget (rowGadgets D hπ M G active)

noncomputable def mixtureRowGoodEquiv {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] :
    {a // a ∈ (mixtureRow D hπ M G active).good} ≃ Fin (G*M.rank univ) × Fin D.copies :=
  bundleGoodEquiv _ (rowComponent_rank D hπ M G active)

 theorem mixtureRow_rank {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] :
    (mixtureRow D hπ M G active).rank univ = (G*M.rank univ)*D.copies := by
  change (∑ c, (rowGadgets D hπ M G active c).rank
    (carriedAtoms (componentCarrier (rowAtomSize D hπ M G active) c) univ)) = _
  simp only [carriedAtoms_univ, rowComponent_rank, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

 theorem mixtureRow_bad_empty {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : ¬active) :
    (mixtureRow D hπ M G active).bad = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a hb
  change a ∈ sumBad (rowGadgets D hπ M G active) at hb
  simp only [sumBad, mem_filter, mem_univ, true_and] at hb
  have hbad (c : Fin (G*D.copies)) : (rowGadgets D hπ M G active c).bad = ∅ := by
    cases ‹Decidable active› with
    | isTrue h => exact False.elim (ha h)
    | isFalse h => rfl
  rw [hbad] at hb
  exact notMem_empty _ hb

/-- The distance assigned to every bad atom is read from its actual component. -/
noncomputable def mixtureRowBadDistance {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active]
    (a : {a // a ∈ (mixtureRow D hπ M G active).bad}) : Fin N :=
  mixtureDistance (mixtureEnumeration D hπ
    (finProdFinEquiv.symm (directSumBadEquiv (rowGadgets D hπ M G active) a).1).2)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.Retention -/
section
/-! Exact permutation interpretation of greedy retention. -/
namespace SubmodularSecretary.Transfer
open Finset

theorem retention_nonnegative {n : ℕ} (M : TwoBases n) : 0 ≤ retention M := by
  unfold retention
  positivity

theorem retention_le_one {n : ℕ} (M : TwoBases n) : retention M ≤ 1 := by
  have hr : (0 : ℝ) < M.rank univ := by exact_mod_cast M.rank_pos
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hs : (∑ π : Equiv.Perm (Fin n), ((greedyBasis M.toRankMatroid π ∩ M.good).card : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * M.rank univ := by
    calc
      _ ≤ ∑ _π : Equiv.Perm (Fin n), (M.rank univ : ℝ) := by
        apply sum_le_sum
        intro π _
        exact_mod_cast (card_le_card inter_subset_right).trans_eq M.good_card
      _ = _ := by simp
  unfold retention
  rw [inv_mul_le_iff₀ (mul_pos hc hr), mul_one]
  exact hs

/-- Relating the paper's definition to the existing permutation averaging. -/
theorem retention_average {n : ℕ} (M : TwoBases n) :
    retention M = permutationAverage (fun π => ((greedyBasis M.toRankMatroid π ∩ M.good).card : ℝ)) /
      M.rank univ := by
  unfold retention permutationAverage
  rw [mul_inv_rev]
  ring

/-- The two-base presentation really has exactly twice as many elements as rank. -/
theorem twoBases_ground_card {n : ℕ} (M : TwoBases n) : n = 2 * M.rank univ := by
  have h := card_union_of_disjoint M.disjoint
  rw [M.cover, card_univ, Fintype.card_fin, M.good_card, M.bad_card] at h
  omega

theorem preceding_eq_prefix {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    preceding π (π j) = (arrivalPrefix π j.val).toFinset := by
  ext e
  have h := mem_arrivalRemaining (π := π) (j := j.val) (i := e)
  simp only [arrivalRemaining, mem_sdiff, mem_univ, true_and] at h
  simp only [preceding, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  constructor
  · intro he
    by_contra hnot
    have hh := h.mp hnot
    exact (not_le_of_gt he) hh
  · intro he
    by_contra hnot
    have hh := h.mpr (le_of_not_gt hnot)
    exact hh he

/-- Each greedy increment is precisely the rank difference of adjacent prefixes. -/
theorem rank_increment_indicator {n : ℕ} (M : RankMatroid n)
    (π : Equiv.Perm (Fin n)) (j : Fin n) :
    (if π j ∈ greedyBasis M π then (1 : ℝ) else 0) =
      (M.rank (arrivalPrefix π (j.val+1)).toFinset : ℝ) -
        M.rank (arrivalPrefix π j.val).toFinset := by
  have hs : (arrivalPrefix π (j.val+1)).toFinset =
      insert (π j) (arrivalPrefix π j.val).toFinset := by
    rw [arrivalPrefix_succ]
    simp
  have hmono := M.rank_mono _ _ (subset_insert (π j) (arrivalPrefix π j.val).toFinset)
  have hstep := rank_insert_le M (arrivalPrefix π j.val).toFinset (π j)
  simp only [greedyBasis, mem_filter, mem_univ, true_and, preceding_eq_prefix, hs]
  split_ifs with h
  · have he : M.rank (insert (π j) (arrivalPrefix π j.val).toFinset) =
        M.rank (arrivalPrefix π j.val).toFinset + 1 := by omega
    rw [he, Nat.cast_add, Nat.cast_one]
    ring
  · have he : M.rank (insert (π j) (arrivalPrefix π j.val).toFinset) =
        M.rank (arrivalPrefix π j.val).toFinset := by omega
    rw [he, sub_self]

/-- Telescoping all greedy rank increments gives exactly the matroid rank. -/
theorem greedyBasis_card {n : ℕ} (M : RankMatroid n) (π : Equiv.Perm (Fin n)) :
    (greedyBasis M π).card = M.rank univ := by
  have hprefix : (arrivalPrefix π n).toFinset = univ := by
    ext e
    simp only [List.mem_toFinset, mem_arrivalPrefix, mem_univ, iff_true]
    exact (π.symm e).isLt
  have hsum : ((greedyBasis M π).card : ℝ) =
      ∑ j : Fin n, (if π j ∈ greedyBasis M π then (1 : ℝ) else 0) := by
    rw [Equiv.sum_comp π (fun e => if e ∈ greedyBasis M π then (1 : ℝ) else 0)]
    simp
  simp_rw [rank_increment_indicator] at hsum
  rw [Fin.sum_univ_eq_sum_range (f := fun j : ℕ =>
    (M.rank (arrivalPrefix π (j+1)).toFinset : ℝ) - M.rank (arrivalPrefix π j).toFinset)] at hsum
  rw [sum_range_sub (fun j : ℕ => (M.rank (arrivalPrefix π j).toFinset : ℝ)) n] at hsum
  rw [hprefix] at hsum
  simp only [arrivalPrefix, List.take_zero, List.map_nil, List.toFinset_nil,
    rank_empty, Nat.cast_zero, sub_zero] at hsum
  exact_mod_cast hsum

/-- Good and bad retained elements partition the greedy basis. -/
theorem greedyBasis_good_bad {n : ℕ} (M : TwoBases n) (π : Equiv.Perm (Fin n)) :
    (greedyBasis M.toRankMatroid π ∩ M.good).card +
      (greedyBasis M.toRankMatroid π ∩ M.bad).card = M.rank univ := by
  have hd : Disjoint (greedyBasis M.toRankMatroid π ∩ M.good)
      (greedyBasis M.toRankMatroid π ∩ M.bad) :=
    M.disjoint.mono inter_subset_right inter_subset_right
  rw [← card_union_of_disjoint hd]
  have hu : (greedyBasis M.toRankMatroid π ∩ M.good) ∪
      (greedyBasis M.toRankMatroid π ∩ M.bad) = greedyBasis M.toRankMatroid π := by
    rw [← inter_union_distrib_left, M.cover, inter_univ]
  rw [hu, greedyBasis_card]

/-- The baseline identity used in eq:baseline, before copying and scaling. -/
theorem expected_bad_retention {n : ℕ} (M : TwoBases n) :
    permutationAverage (fun π => ((greedyBasis M.toRankMatroid π ∩ M.bad).card : ℝ)) =
      (M.rank univ : ℝ) * (1 - retention M) := by
  have he (π : Equiv.Perm (Fin n)) :
      ((greedyBasis M.toRankMatroid π ∩ M.bad).card : ℝ) =
        (M.rank univ : ℝ) - (greedyBasis M.toRankMatroid π ∩ M.good).card := by
    have h : ((greedyBasis M.toRankMatroid π ∩ M.good).card : ℝ) +
      (greedyBasis M.toRankMatroid π ∩ M.bad).card = M.rank univ := by
      exact_mod_cast greedyBasis_good_bad M π
    linarith
  simp_rw [he]
  have hsub : permutationAverage (fun π => (M.rank univ : ℝ) -
      (greedyBasis M.toRankMatroid π ∩ M.good).card) = (M.rank univ : ℝ) -
        permutationAverage (fun π => ((greedyBasis M.toRankMatroid π ∩ M.good).card : ℝ)) := by
    simp [permutationAverage, sum_sub_distrib, mul_sub]
  rw [hsub, retention_average]
  have hr : (M.rank univ : ℝ) ≠ 0 := by exact_mod_cast M.rank_pos.ne'
  field_simp

end SubmodularSecretary.Transfer
end


/-! ## Transfer.MixtureRowMatroids -/
section
/-! Recover the genuine two-basis matroid of each active component without
assuming any retention property for the whole row. Matroid copies retain
the original beta; pair copies remain separate. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def activeRowMatroid {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (c : Fin (G*D.copies)) :
    TwoBases (rowAtomSize D hπ M G active c) := by
  cases ‹Decidable active› with
  | isTrue h => exact (mixtureComponent D M (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2)).2
  | isFalse h => exact False.elim (h ha)

 theorem activeRowMatroid_gadget {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (c : Fin (G*D.copies)) :
    (activeRowMatroid D hπ M G active ha c).toGadget = rowGadgets D hπ M G active c := by
  cases ‹Decidable active› with
  | isTrue h => rfl
  | isFalse h => exact False.elim (h ha)

 theorem activeRowMatroid_sigma {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (c : Fin (G*D.copies)) :
    (⟨rowAtomSize D hπ M G active c,activeRowMatroid D hπ M G active ha c⟩ : (a : ℕ) × TwoBases a) =
      mixtureComponent D M (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2) := by
  cases ‹Decidable active› with
  | isTrue h => rfl
  | isFalse h => exact False.elim (h ha)

 theorem activeRowMatroid_rank {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (c : Fin (G*D.copies)) :
    (activeRowMatroid D hπ M G active ha c).rank univ = M.rank univ := by
  have h := congrArg (fun x : (a : ℕ) × TwoBases a => x.2.rank univ)
    (activeRowMatroid_sigma D hπ M G active ha c)
  exact h.trans (mixtureComponent_rank _ _ _)

 theorem activeRowMatroid_retention {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (c : Fin (G*D.copies))
    (hmat : ¬mixtureIsPair (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2)) :
    retention (activeRowMatroid D hπ M G active ha c) = retention M := by
  have h := congrArg (fun x : (a : ℕ) × TwoBases a => retention x.2)
    (activeRowMatroid_sigma D hπ M G active ha c)
  apply h.trans
  generalize hx : mixtureEnumeration D hπ (finProdFinEquiv.symm c).2 = x at hmat ⊢
  rcases x with x | x
  · exact False.elim (hmat True.intro)
  · rfl

/-- Exact number of matroid components among the G groups of Q copies. -/
theorem row_matroid_count {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (G : ℕ) :
    (univ.filter (fun c : Fin (G*D.copies) =>
      ¬mixtureIsPair (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2))).card =
        G*(∑ d, D.mat d) := by
  rw [card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun x : Fin G × Fin D.copies => if ¬mixtureIsPair (mixtureEnumeration D hπ x.2) then 1 else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  have hq : (∑ q : Fin D.copies, if ¬mixtureIsPair (mixtureEnumeration D hπ q) then 1 else 0) =
      ∑ d, D.mat d := by
    rw [Fintype.sum_equiv (mixtureEnumeration D hπ) _
      (fun x => if ¬mixtureIsPair x then (1 : ℕ) else 0) (fun _ => rfl)]
    simp [MixtureIndex, Fintype.sum_sum_type, Fintype.sum_sigma, mixtureIsPair]
  simp only [hq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ComponentBadCounts -/
section
/-! Exact counts of bad atoms belonging to any designated group of actual
direct-sum components. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def componentBadGroup {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) (C : Finset (Fin c)) : Finset (Fin (Fintype.card (SumAtoms a))) :=
  (sumBad M).filter (fun e => ((sumIndex a).symm e).1 ∈ C)

 theorem componentBadGroup_slice {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) (C : Finset (Fin c)) (j : Fin c) :
    carriedAtoms (componentCarrier a j) (componentBadGroup M C) =
      if j ∈ C then (M j).bad else ∅ := by
  ext e
  have hb : componentCarrier a j e ∈ sumBad M ↔ e ∈ (M j).bad := by
    have h := congrArg (fun A => e ∈ A) (component_sumBad M j)
    simpa only [mem_carriedAtoms] using Iff.of_eq h
  have hi : ((sumIndex a).symm (componentCarrier a j e)).1 = j :=
    congrArg Sigma.fst ((sumIndex a).symm_apply_apply ⟨j,e⟩)
  simp only [mem_carriedAtoms, componentBadGroup, mem_filter, hb, hi]
  split_ifs <;> simp_all

 theorem componentBadGroup_card {c : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) (C : Finset (Fin c)) :
    (componentBadGroup M C).card = ∑ j ∈ C, (M j).bad.card := by
  have h := sum_card_components a (componentBadGroup M C)
  have he (j : Fin c) : (carriedAtoms (componentCarrier a j) (componentBadGroup M C)).card =
      if j ∈ C then (M j).bad.card else 0 := by
    rw [componentBadGroup_slice]
    split_ifs <;> simp
  simp only [he] at h
  rw [← sum_filter] at h
  simpa only [filter_mem_eq_inter, univ_inter] using h.symm

 theorem componentBadGroup_card_of_rank {c r : ℕ} {a : Fin c → ℕ}
    (M : ∀ j, Gadget (a j)) (C : Finset (Fin c)) (hbad : ∀ j ∈ C, (M j).bad.card = r) :
    (componentBadGroup M C).card = C.card*r := by
  rw [componentBadGroup_card, sum_congr rfl hbad]
  simp

end SubmodularSecretary.Transfer
end

/-! ## Transfer.RowDistanceCounts -/
section
/-! Exact copy and bad-atom counts at each harmonic distance in an active
row. These provide the coefficients in the loss sums. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def rowMatroidDistanceIndices {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (G : ℕ) (d : Fin N) : Finset (Fin (G*D.copies)) :=
  univ.filter (fun c => ¬mixtureIsPair (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2) ∧
    mixtureDistance (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2) = d)

noncomputable def rowPairDistanceIndices {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (G : ℕ) (d : Fin N) : Finset (Fin (G*D.copies)) :=
  univ.filter (fun c => mixtureIsPair (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2) ∧
    mixtureDistance (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2) = d)

 theorem row_matroid_distance_count {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (G : ℕ) (d : Fin N) :
    (rowMatroidDistanceIndices D hπ G d).card = G*D.mat d := by
  unfold rowMatroidDistanceIndices
  rw [card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun x : Fin G × Fin D.copies => if ¬mixtureIsPair (mixtureEnumeration D hπ x.2) ∧
      mixtureDistance (mixtureEnumeration D hπ x.2) = d then 1 else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  have hq : (∑ q : Fin D.copies, if ¬mixtureIsPair (mixtureEnumeration D hπ q) ∧
      mixtureDistance (mixtureEnumeration D hπ q) = d then 1 else 0) = D.mat d := by
    rw [Fintype.sum_equiv (mixtureEnumeration D hπ) _
      (fun x => if ¬mixtureIsPair x ∧ mixtureDistance x = d then (1 : ℕ) else 0) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, mixtureIsPair, mixtureDistance, Sum.elim_inl, Sum.elim_inr,
      not_true_eq_false, not_false_eq_true, false_and, true_and, ite_false, sum_const_zero, zero_add, add_zero]
    rw [Fintype.sum_sigma]
    simp [apply_ite]
  simp only [hq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

 theorem row_pair_distance_count {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (G : ℕ) (d : Fin N) :
    (rowPairDistanceIndices D hπ G d).card = G*D.pair d := by
  unfold rowPairDistanceIndices
  rw [card_eq_sum_ones, sum_filter]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _
    (fun x : Fin G × Fin D.copies => if mixtureIsPair (mixtureEnumeration D hπ x.2) ∧
      mixtureDistance (mixtureEnumeration D hπ x.2) = d then 1 else 0)
    (fun _ => rfl), Fintype.sum_prod_type]
  have hq : (∑ q : Fin D.copies, if mixtureIsPair (mixtureEnumeration D hπ q) ∧
      mixtureDistance (mixtureEnumeration D hπ q) = d then 1 else 0) = D.pair d := by
    rw [Fintype.sum_equiv (mixtureEnumeration D hπ) _
      (fun x => if mixtureIsPair x ∧ mixtureDistance x = d then (1 : ℕ) else 0) (fun _ => rfl)]
    simp only [Fintype.sum_sum_type, mixtureIsPair, mixtureDistance, Sum.elim_inl, Sum.elim_inr,
      not_true_eq_false, not_false_eq_true, false_and, true_and, ite_false, sum_const_zero, zero_add, add_zero]
    rw [Fintype.sum_sigma]
    simp [apply_ite]
  simp only [hq, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

 theorem row_matroid_bad_distance_count {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (d : Fin N) :
    (componentBadGroup (rowGadgets D hπ M G active) (rowMatroidDistanceIndices D hπ G d)).card =
      (G*M.rank univ)*D.mat d := by
  have hb (c : Fin (G*D.copies)) : (rowGadgets D hπ M G active c).bad.card = M.rank univ := by
    rw [← activeRowMatroid_gadget D hπ M G active ha c]
    exact (activeRowMatroid D hπ M G active ha c).bad_card.trans
      (activeRowMatroid_rank D hπ M G active ha c)
  rw [componentBadGroup_card_of_rank _ _ (fun c _ => hb c), row_matroid_distance_count]
  ring

 theorem row_pair_bad_distance_count {N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (G : ℕ) (active : Prop) [Decidable active] (ha : active) (d : Fin N) :
    (componentBadGroup (rowGadgets D hπ M G active) (rowPairDistanceIndices D hπ G d)).card =
      (G*M.rank univ)*D.pair d := by
  have hb (c : Fin (G*D.copies)) : (rowGadgets D hπ M G active c).bad.card = M.rank univ := by
    rw [← activeRowMatroid_gadget D hπ M G active ha c]
    exact (activeRowMatroid D hπ M G active ha c).bad_card.trans
      (activeRowMatroid_rank D hπ M G active ha c)
  rw [componentBadGroup_card_of_rank _ _ (fun c _ => hb c), row_pair_distance_count]
  ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.RoleOracle -/
section
/-! A strict-prefix oracle for a uniformly permuted population of hidden roles.
The objective may depend arbitrarily on the set of selected roles. This
encodes the local deletion argument without assuming predictable decisions. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def selectedRoles {n ν : ℕ} (item : Fin ν → Fin n)
    (π : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) : Finset (Fin ν) :=
  (univ.filter (fun i => item i ∈ S)).image π

/-- This expression uses the revealed list only, with no hidden completion. -/
noncomputable def prefixRoles {n ν : ℕ} (item : Fin ν → Fin n)
    (j : Fin ν) (l : List (Fin ν)) (S : Finset (Fin n)) : Finset (Fin ν) :=
  univ.filter (fun a => ∃ i : Fin ν, i < j ∧ item i ∈ S ∧ l[i.val]? = some a)

theorem arrivalPrefix_get {ν : ℕ} (π : Equiv.Perm (Fin ν)) (j i : Fin ν) (hij : i < j) :
    (arrivalPrefix π j.val)[i.val]? = some (π i) := by
  simp only [arrivalPrefix, List.getElem?_map]
  rw [List.getElem?_take_of_lt hij]
  simp

theorem prefixRoles_eq {n ν : ℕ} (item : Fin ν → Fin n)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) (S : Finset (Fin n)) :
    prefixRoles item j (arrivalPrefix π j.val) S =
      (univ.filter (fun i => i < j ∧ item i ∈ S)).image π := by
  ext a
  simp only [prefixRoles, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨i,hij,hi,he⟩
    rw [arrivalPrefix_get π j i hij] at he
    exact ⟨i,⟨hij,hi⟩,Option.some.inj he⟩
  · rintro ⟨i,⟨hij,hi⟩,rfl⟩
    exact ⟨i,hij,hi,arrivalPrefix_get π j i hij⟩

/-- Through the current arrival, the full role set differs from the strict
prefix role set by at most the current role. -/
theorem selectedRoles_decompose {n ν : ℕ} (item : Fin ν → Fin n)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) (S : Finset (Fin n))
    (hseen : ∀ i, item i ∈ S → i ≤ j) :
    selectedRoles item π S =
      if item j ∈ S then insert (π j) (prefixRoles item j (arrivalPrefix π j.val) S)
      else prefixRoles item j (arrivalPrefix π j.val) S := by
  rw [prefixRoles_eq]
  by_cases hj : item j ∈ S
  · rw [if_pos hj]
    ext a
    simp only [selectedRoles, mem_image, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases lt_or_eq_of_le (hseen i hi) with hij | rfl
      · exact Or.inr ⟨i,⟨hij,hi⟩,rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨i,⟨_,hi⟩,rfl⟩)
      · exact ⟨j,hj,rfl⟩
      · exact ⟨i,hi,rfl⟩
  · rw [if_neg hj]
    ext a
    simp only [selectedRoles, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨i,⟨?_,hi⟩,rfl⟩
      exact lt_of_le_of_ne (hseen i hi) (fun he => hj (he ▸ hi))
    · rintro ⟨i,⟨_,hi⟩,rfl⟩
      exact ⟨i,hi,rfl⟩

noncomputable def roleObjective {n ν : ℕ} (item : Fin ν → Fin n)
    (H : Finset (Fin n) → Finset (Fin ν) → ℝ) (π : Equiv.Perm (Fin ν)) : Objective n :=
  fun S => H S (selectedRoles item π S)

noncomputable def roleReference {n ν : ℕ} (item : Fin ν → Fin n)
    (H : Finset (Fin n) → Finset (Fin ν) → ℝ) (j : Fin ν) (l : List (Fin ν)) : Objective n :=
  fun S => H S (prefixRoles item j l S)

/-- Deleting an invisible current role gives exactly the strict-prefix oracle
on every arrived subset, including the current item. -/
theorem roleOracle_agrees_of_delete {n ν : ℕ} (item : Fin ν → Fin n)
    (H : Finset (Fin n) → Finset (Fin ν) → ℝ) (π : Equiv.Perm (Fin ν)) (j : Fin ν)
    (history : List (Fin n)) (hseen : ∀ i, item i ∈ history → i ≤ j)
    (hinvisible : ∀ S, S ⊆ history.toFinset →
      H S (insert (π j) (prefixRoles item j (arrivalPrefix π j.val) S)) =
        H S (prefixRoles item j (arrivalPrefix π j.val) S)) :
    OracleAgrees (roleObjective item H π)
      (roleReference item H j (arrivalPrefix π j.val)) history := by
  intro S hS
  unfold roleObjective roleReference
  rw [selectedRoles_decompose item π j S
    (fun i hi => hseen i (List.mem_toFinset.mp (hS hi)))]
  split
  · exact hinvisible S hS
  · rfl

/-- Dummy roles cannot change the decision, proved from the actual oracle
formula and the absence of future items from the observed history. -/
theorem roleOracle_agrees_nonbad {n ν : ℕ} (item : Fin ν → Fin n)
    (H : Finset (Fin n) → Finset (Fin ν) → ℝ) (B : Finset (Fin ν))
    (hignore : ∀ S T b, b ∉ B → H S (insert b T) = H S T)
    (history : Fin ν → List (Fin n))
    (hseen : ∀ j i, item i ∈ history j → i ≤ j)
    (π : Equiv.Perm (Fin ν)) (j : Fin ν) (hj : π j ∉ B) :
    OracleAgrees (roleObjective item H π)
      (roleReference item H j (arrivalPrefix π j.val)) (history j) := by
  apply roleOracle_agrees_of_delete item H π j (history j) (hseen j)
  intro S _
  exact hignore S _ _ hj

/-- A full timestamp-policy invisible-role bound for the concrete hidden-role
oracle model. Roles outside B are dummy roles by definition. The histories
may interleave arbitrarily many items from other levels; only future items
of the level being sampled must be absent. -/
theorem timed_hidden_role_sampling {Ω : Type} {n ν : ℕ} (hν : 0 < ν)
    (P : TimedPolicy Ω n) (k : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (item : Fin ν → Fin n) (H : Finset (Fin n) → Finset (Fin ν) → ℝ)
    (B W : Finset (Fin ν)) (history : Fin ν → List (Fin n))
    (hseen : ∀ j i, item i ∈ history j → i ≤ j) :
    let F := roleObjective item (fun S T => H S (T ∩ B))
    let reference := roleReference item (fun S T => H S (T ∩ B))
    permutationAverage (fun π => ∑ j : Fin ν,
      if π j ∈ W ∧ OracleAgrees (F π) (reference j (arrivalPrefix π j.val)) (history j)
      then timedRejection P k (F π) seed times (history j) (item j) else 0) ≤
      (W.card : ℝ)/ν * permutationAverage (fun π => ∑ j : Fin ν,
        timedRejection P k (F π) seed times (history j) (item j)) +
      (W.card : ℝ)/ν * B.card + 2*Real.sqrt (W.card : ℝ) := by
  dsimp only
  apply timed_invisible_sampling hν P k seed times history item
  intro π j hj
  apply roleOracle_agrees_nonbad item _ B _ history hseen π j hj
  intro S T b hb
  have he : insert b T ∩ B = T ∩ B := by
    ext a
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | ha,hB⟩
      · exact False.elim (hb hB)
      · exact ⟨ha,hB⟩
    · exact fun ha => ⟨Or.inr ha.1,ha.2⟩
  rw [he]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LevelConstruction -/
section
/-! Deterministic validity of a level construction. The fields describe finite
matroids, carriers and their exact counts, not objective inequalities or online
bounds. Existence with the paper's random injections is a separate obligation. -/
namespace SubmodularSecretary.Transfer
open Finset

structure LevelConstruction (m n : ℕ) where
  size : Fin m → ℕ
  size_pos : ∀ j, 0 < size j
  copies : ℕ
  copies_pos : 0 < copies
  level : Fin n → Fin m
  level_card : ∀ j, (univ.filter (fun e => level e = j)).card = size j
  atomCount : Fin m → ℕ
  gadget : ∀ j, Gadget (atomCount j)
  carrier : ∀ j, Fin (atomCount j) → Fin n
  good_fiber : ∀ j e, ((gadget j).good.filter (fun a => carrier j a = e)).card =
    if level e = j then copies else 0
  bad_other : ∀ j a, a ∈ (gadget j).bad → level (carrier j a) ≠ j
  rank_eq : ∀ j, (gadget j).rank univ = size j * copies

noncomputable def LevelConstruction.objective {m n : ℕ} (D : LevelConstruction m n) : Objective n :=
  fun S => ∑ j, (1 / ((D.size j : ℝ) * D.copies)) *
    gadgetObjective (D.gadget j) (carriedAtoms (D.carrier j) S)

noncomputable def LevelConstruction.badCarriers {m n : ℕ} (D : LevelConstruction m n) :
    Finset (Fin n) := univ.biUnion (fun j => (D.gadget j).bad.image (D.carrier j))

noncomputable def LevelConstruction.clean {m n : ℕ} (D : LevelConstruction m n) :
    Finset (Fin n) := univ \ D.badCarriers

/-- All atoms selected by a clean set are good atoms. -/
theorem clean_atoms_good {m n : ℕ} (D : LevelConstruction m n) (j : Fin m) :
    carriedAtoms (D.carrier j) D.clean ⊆ (D.gadget j).good := by
  intro a ha
  have hc := (mem_carriedAtoms _ _ _).mp ha
  have hn := (mem_sdiff.mp hc).2
  have hu : a ∈ (D.gadget j).good ∪ (D.gadget j).bad := by rw [(D.gadget j).cover]; simp
  rcases mem_union.mp hu with hg | hb
  · exact hg
  · exact False.elim (hn (mem_biUnion.mpr ⟨j, mem_univ j, mem_image.mpr ⟨a, hb, rfl⟩⟩))

theorem own_singleton_atoms_good {m n : ℕ} (D : LevelConstruction m n)
    (j : Fin m) (e : Fin n) (he : D.level e = j) :
    carriedAtoms (D.carrier j) {e} = (D.gadget j).good.filter (fun a => D.carrier j a = e) := by
  ext a
  simp only [mem_carriedAtoms, mem_singleton, mem_filter]
  constructor
  · intro h
    refine ⟨?_, h⟩
    have hu : a ∈ (D.gadget j).good ∪ (D.gadget j).bad := by rw [(D.gadget j).cover]; simp
    rcases mem_union.mp hu with hg | hb
    · exact hg
    · exact False.elim (D.bad_other j a hb (h ▸ he))
  · exact fun h => h.2

theorem other_singleton_atoms_bad {m n : ℕ} (D : LevelConstruction m n)
    (j : Fin m) (e : Fin n) (he : D.level e ≠ j) :
    carriedAtoms (D.carrier j) {e} ⊆ (D.gadget j).bad := by
  intro a ha
  have h := (mem_carriedAtoms _ _ _).mp ha
  simp only [mem_singleton] at h
  have hu : a ∈ (D.gadget j).good ∪ (D.gadget j).bad := by rw [(D.gadget j).cover]; simp
  rcases mem_union.mp hu with hg | hb
  · have hz : (D.gadget j).good.filter (fun a => D.carrier j a = e) = ∅ :=
      card_eq_zero.mp (by simpa [he] using D.good_fiber j e)
    have hm : a ∈ (D.gadget j).good.filter (fun a => D.carrier j a = e) :=
      mem_filter.mpr ⟨hg,h⟩
    rw [hz] at hm
    exact False.elim (notMem_empty a hm)
  · exact hb

theorem levelConstruction_normalized {m n : ℕ} (D : LevelConstruction m n) :
    Normalized D.objective := by
  apply weightedObjective_normalized
  intro j
  exact carriedObjective_normalized _ _ (gadgetObjective_normalized _)

theorem levelConstruction_nonnegative {m n : ℕ} (D : LevelConstruction m n) :
    Nonnegative D.objective := by
  apply weightedObjective_nonnegative
  · intro j; positivity
  · intro j; exact carriedObjective_nonnegative _ _ (gadgetObjective_nonnegative _)

theorem levelConstruction_submodular {m n : ℕ} (D : LevelConstruction m n) :
    Submodular D.objective := by
  apply weightedObjective_submodular
  · intro j; positivity
  · intro j; exact carriedObjective_submodular _ _ (gadgetObjective_submodular _)

/-- Every item has exactly its own level's singleton value, even if it also
carries bad atoms belonging to other levels. -/
theorem levelConstruction_singleton {m n : ℕ} (D : LevelConstruction m n) (e : Fin n) :
    D.objective {e} = 1 / (D.size (D.level e) : ℝ) := by
  unfold LevelConstruction.objective
  rw [sum_eq_single (D.level e)]
  · rw [own_singleton_atoms_good D _ e rfl,
      gadgetObjective_eq_card_of_good _ (filter_subset _ _), D.good_fiber]
    simp only [ite_true]
    have hQ : (D.copies : ℝ) ≠ 0 := by exact_mod_cast (D.copies_pos.ne')
    field_simp
  · intro j _ hj
    rw [gadgetObjective_eq_zero_of_bad _ (other_singleton_atoms_bad D j e (Ne.symm hj)), mul_zero]
  · simp

theorem levelConstruction_value_le {m n : ℕ} (D : LevelConstruction m n) (S : Finset (Fin n)) :
    D.objective S ≤ m := by
  calc
    _ ≤ ∑ j : Fin m, (1 / ((D.size j : ℝ) * D.copies)) * (D.gadget j).rank univ :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (gadgetObjective_le_rank _ _) (by positivity)
    _ = m := by
      have hterm (j : Fin m) : (1 / ((D.size j : ℝ) * D.copies)) * (D.gadget j).rank univ = 1 := by
        rw [D.rank_eq, Nat.cast_mul]
        exact one_div_mul_cancel (by exact_mod_cast (Nat.mul_pos (D.size_pos j) D.copies_pos).ne')
      simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Counting atoms by their unique carrier. -/
theorem good_atoms_card {m n : ℕ} (D : LevelConstruction m n) (j : Fin m)
    (S : Finset (Fin n)) :
    ((D.gadget j).good ∩ carriedAtoms (D.carrier j) S).card =
      D.copies * (S.filter (fun e => D.level e = j)).card := by
  have hc := card_eq_sum_card_fiberwise (f := D.carrier j)
    (s := (D.gadget j).good ∩ carriedAtoms (D.carrier j) S) (t := S)
    (fun a ha => (mem_carriedAtoms _ _ _).mp (mem_inter.mp ha).2)
  rw [hc]
  have hf (e : Fin n) (he : e ∈ S) :
      ((D.gadget j).good ∩ carriedAtoms (D.carrier j) S).filter (fun a => D.carrier j a = e) =
        (D.gadget j).good.filter (fun a => D.carrier j a = e) := by
    ext a
    simp only [mem_filter, mem_inter, mem_carriedAtoms]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨ha, rfl⟩; exact ⟨⟨ha,he⟩,rfl⟩
  calc
    _ = ∑ e ∈ S, if D.level e = j then D.copies else 0 := by
      apply sum_congr rfl
      intro e he
      rw [hf e he, D.good_fiber]
    _ = _ := by rw [← sum_filter]; simp [mul_comm]

/-- Exact value of all clean carriers; no asymptotic notation occurs here. -/
theorem levelConstruction_clean_value {m n : ℕ} (D : LevelConstruction m n) :
    D.objective D.clean = ∑ j : Fin m,
      ((D.clean.filter (fun e => D.level e = j)).card : ℝ) / D.size j := by
  unfold LevelConstruction.objective
  apply sum_congr rfl
  intro j _
  have hg := clean_atoms_good D j
  rw [gadgetObjective_eq_card_of_good _ hg]
  have hi : (D.gadget j).good ∩ carriedAtoms (D.carrier j) D.clean =
      carriedAtoms (D.carrier j) D.clean := inter_eq_right.mpr hg
  rw [← hi, good_atoms_card, Nat.cast_mul]
  have hQ : (D.copies : ℝ) ≠ 0 := by exact_mod_cast D.copies_pos.ne'
  field_simp

/-- The full deterministic validity conclusion under an explicit bound on the
fraction of items carrying bad atoms at each level. This does not establish
that random injections with these parameters have been constructed. -/
theorem levelConstruction_valid {m n k : ℕ} (D : LevelConstruction m n) (hk : n ≤ k)
    (ε : ℝ) (hclean : ∀ j, (1-ε)*(D.size j : ℝ) ≤
      ((D.clean.filter (fun e => D.level e = j)).card : ℝ)) :
    Normalized D.objective ∧ Nonnegative D.objective ∧ Submodular D.objective ∧
      (∀ e, D.objective {e} = 1/(D.size (D.level e) : ℝ)) ∧
      (m : ℝ)*(1-ε) ≤ optimum k D.objective ∧ optimum k D.objective ≤ m := by
  refine ⟨levelConstruction_normalized D, levelConstruction_nonnegative D,
    levelConstruction_submodular D, levelConstruction_singleton D, ?_, ?_⟩
  · have hl := le_optimum k D.objective D.clean
      ((by simpa using card_le_univ D.clean : D.clean.card ≤ n).trans hk)
    rw [levelConstruction_clean_value] at hl
    calc
      _ = ∑ j : Fin m, (1-ε) := by simp; ring
      _ ≤ _ := sum_le_sum fun j _ =>
        (le_div_iff₀ (by exact_mod_cast D.size_pos j)).mpr (hclean j)
      _ ≤ _ := hl
  · unfold optimum
    exact sup'_le _ _ (fun S _ => levelConstruction_value_le D S)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LocalRoleObjective -/
section
/-! An exact local role oracle for weighted gadget objectives. Good atoms
keep their owners; designated bad atoms are assigned to a uniformly permuted
pool, and all other carriers stay fixed. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable

noncomputable def localRoleCarrier {m n ν : ℕ} (D : LevelConstruction m n)
    (item : Fin ν → Fin n) (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (π : Equiv.Perm (Fin ν)) (j : Fin m) (a : Fin (D.atomCount j)) : Fin n :=
  if a ∈ (D.gadget j).bad then
    match role j a with
    | some r => item (π.symm r)
    | none => D.carrier j a
  else D.carrier j a

noncomputable def localRoleAtoms {m n ν : ℕ} (D : LevelConstruction m n)
    (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (S : Finset (Fin n)) (T : Finset (Fin ν)) (j : Fin m) : Finset (Fin (D.atomCount j)) :=
  univ.filter (fun a => if a ∈ (D.gadget j).bad then
    match role j a with
    | some r => r ∈ T
    | none => D.carrier j a ∈ S
  else D.carrier j a ∈ S)

noncomputable def localRoleSupport {m n ν : ℕ} (D : LevelConstruction m n)
    (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν)) : Finset (Fin ν) :=
  univ.filter (fun r => ∃ j a, a ∈ (D.gadget j).bad ∧ role j a = some r)

 theorem localRoleSupport_mem {m n ν : ℕ} (D : LevelConstruction m n)
    (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν)) (j : Fin m)
    (a : Fin (D.atomCount j)) (ha : a ∈ (D.gadget j).bad) (r : Fin ν)
    (hr : role j a = some r) : r ∈ localRoleSupport D role := by
  exact mem_filter.mpr ⟨mem_univ _,j,a,ha,hr⟩

 theorem selectedRoles_mem_iff {n ν : ℕ} (item : Fin ν → Fin n)
    (π : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) (r : Fin ν) :
    r ∈ selectedRoles item π S ↔ item (π.symm r) ∈ S := by
  simp only [selectedRoles, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    simpa only [Equiv.symm_apply_apply] using hi
  · intro h
    exact ⟨π.symm r,h,π.apply_symm_apply r⟩

/-- The set of selected atoms depends exactly on the selected role set. -/
theorem localRole_atoms_eq {m n ν : ℕ} (D : LevelConstruction m n)
    (item : Fin ν → Fin n) (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (π : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) (j : Fin m) :
    carriedAtoms (localRoleCarrier D item role π j) S =
      localRoleAtoms D role S (selectedRoles item π S) j := by
  ext a
  simp only [mem_carriedAtoms, localRoleAtoms, mem_filter, mem_univ, true_and, localRoleCarrier]
  by_cases ha : a ∈ (D.gadget j).bad
  · simp only [if_pos ha]
    cases hr : role j a with
    | none => rfl
    | some r => exact (selectedRoles_mem_iff item π S r).symm
  · simp only [if_neg ha]

/-- Dummy roles are ignored by the actual gadget oracle, not just by its value
on the final output. This is an identity for every query subset S. -/
theorem localRoleAtoms_support {m n ν : ℕ} (D : LevelConstruction m n)
    (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (S : Finset (Fin n)) (T : Finset (Fin ν)) (j : Fin m) :
    localRoleAtoms D role S T j = localRoleAtoms D role S (T ∩ localRoleSupport D role) j := by
  ext a
  simp only [localRoleAtoms, mem_filter, mem_univ, true_and]
  by_cases ha : a ∈ (D.gadget j).bad
  · simp only [if_pos ha]
    cases hr : role j a with
    | none => rfl
    | some r => simp only [mem_inter, localRoleSupport_mem D role j a ha r hr, and_true]
  · simp only [if_neg ha]

noncomputable def localRoleOracle {m n ν : ℕ} (D : LevelConstruction m n)
    (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (S : Finset (Fin n)) (T : Finset (Fin ν)) : ℝ :=
  ∑ j, (1/((D.size j : ℝ)*D.copies))*gadgetObjective (D.gadget j) (localRoleAtoms D role S T j)

noncomputable def localRoleObjective {m n ν : ℕ} (D : LevelConstruction m n)
    (item : Fin ν → Fin n) (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (π : Equiv.Perm (Fin ν)) : Objective n :=
  fun S => ∑ j, (1/((D.size j : ℝ)*D.copies))*gadgetObjective (D.gadget j)
    (carriedAtoms (localRoleCarrier D item role π j) S)

/-- Exact representation in the strict-prefix role-oracle interface already
used to prove `timed_hidden_role_sampling`. -/
theorem localRoleObjective_eq {m n ν : ℕ} (D : LevelConstruction m n)
    (item : Fin ν → Fin n) (role : ∀ j, Fin (D.atomCount j) → Option (Fin ν))
    (π : Equiv.Perm (Fin ν)) :
    localRoleObjective D item role π =
      roleObjective item (fun S T => localRoleOracle D role S (T ∩ localRoleSupport D role)) π := by
  funext S
  unfold localRoleObjective roleObjective localRoleOracle
  apply sum_congr rfl
  intro j _
  rw [localRole_atoms_eq, localRoleAtoms_support]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.Validity -/
section
/-! The numerical form of `lem:transfer-valid` from finite level data.
The sparse injection construction must still supply these data and counts. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def LevelConstruction.badCount {m n : ℕ} (D : LevelConstruction m n)
    (j : Fin m) : ℕ := (D.badCarriers.filter (fun e => D.level e = j)).card

theorem level_clean_bad_count {m n : ℕ} (D : LevelConstruction m n) (j : Fin m) :
    (D.clean.filter (fun e => D.level e = j)).card + D.badCount j = D.size j := by
  have hu : D.clean.filter (fun e => D.level e = j) ∪
      D.badCarriers.filter (fun e => D.level e = j) = univ.filter (fun e => D.level e = j) := by
    ext e
    simp only [LevelConstruction.clean, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hd : Disjoint (D.clean.filter (fun e => D.level e = j))
      (D.badCarriers.filter (fun e => D.level e = j)) := by
    apply disjoint_left.mpr
    intro e he hc
    exact (mem_sdiff.mp (mem_filter.mp he).1).2 (mem_filter.mp hc).1
  rw [LevelConstruction.badCount, ← card_union_of_disjoint hd, hu, D.level_card]

theorem level_clean_fraction {m n : ℕ} (D : LevelConstruction m n) (j : Fin m)
    {ε : ℝ} (hs : (D.badCount j : ℝ)/(D.size j : ℝ) ≤ ε) :
    (1-ε)*(D.size j : ℝ) ≤ ((D.clean.filter (fun e => D.level e = j)).card : ℝ) := by
  have hsize : (0 : ℝ) < D.size j := by exact_mod_cast D.size_pos j
  have h := (div_le_iff₀ hsize).mp hs
  have hc : ((D.clean.filter (fun e => D.level e = j)).card : ℝ) + D.badCount j = D.size j := by
    exact_mod_cast level_clean_bad_count D j
  nlinarith

/-- `lem:transfer-valid`, in explicit finite-data form: normalization,
nonnegativity, submodularity, singleton values 1/n_j <= 1/Y, and
m(1-1/(4Y^2)) <= OPT <= m. The count hypothesis is exactly eq:sparse. -/
theorem transfer_valid {m n k : ℕ} (D : LevelConstruction m n) (hk : n ≤ k)
    (Y : ℝ) (hY : 0 < Y) (hsize : ∀ j, Y ≤ D.size j)
    (hsparse : ∀ j, (D.badCount j : ℝ)/(D.size j : ℝ) ≤ 1/(4*Y^2)) :
    Normalized D.objective ∧ Nonnegative D.objective ∧ Submodular D.objective ∧
      (∀ e, D.objective {e} = 1/(D.size (D.level e) : ℝ) ∧ D.objective {e} ≤ 1/Y) ∧
      (m : ℝ)*(1-1/(4*Y^2)) ≤ optimum k D.objective ∧ optimum k D.objective ≤ m := by
  obtain ⟨hnorm,hnonneg,hsub,hitem,hlo,hhi⟩ :=
    levelConstruction_valid D hk (1/(4*Y^2)) (fun j => level_clean_fraction D j (hsparse j))
  refine ⟨hnorm,hnonneg,hsub,?_,hlo,hhi⟩
  intro e
  refine ⟨hitem e, ?_⟩
  rw [hitem e]
  exact one_div_le_one_div_of_le hY (hsize (D.level e))

/-- The quadratic downward size choice implies the required sparse fraction
whenever s bounds the number of bad carriers at a level. -/
theorem sparse_count_of_quadratic {m n : ℕ} (D : LevelConstruction m n) (j : Fin m)
    (Y s : ℝ) (hY : 0 < Y) (hs : 0 ≤ s) (hbad : (D.badCount j : ℝ) ≤ s)
    (hsize : Y^2*(1+s)^2 ≤ (D.size j : ℝ)) :
    (D.badCount j : ℝ)/(D.size j : ℝ) ≤ 1/(4*Y^2) := by
  exact (div_le_div_of_nonneg_right hbad (Nat.cast_nonneg _)).trans
    (sparse_fraction_bound hY hs hsize)

/-- A concrete sufficient inequality for the relative singleton claim. -/
theorem singleton_relative_of_valid {m n k : ℕ} (D : LevelConstruction m n)
    (Y ε : ℝ) (hY : 0 < Y) (hε : 0 ≤ ε) (hsize : ∀ j, Y ≤ D.size j)
    (hopt : (m : ℝ)*(1-1/(4*Y^2)) ≤ optimum k D.objective)
    (hsmall : 1/Y ≤ ε*((m : ℝ)*(1-1/(4*Y^2)))) :
    ∀ e, D.objective {e} ≤ ε * optimum k D.objective := by
  intro e
  rw [levelConstruction_singleton]
  exact (one_div_le_one_div_of_le hY (hsize (D.level e))).trans
    (hsmall.trans (mul_le_mul_of_nonneg_left hopt hε))

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LayoutConstruction -/
section
/-! Construction of all carrier maps from component good coordinates and
capacity bounds for assigned bad destinations. No objective inequality is
postulated. Harmonic component counts must still instantiate these data. -/
namespace SubmodularSecretary.Transfer
open Finset

structure LevelLayout (m : ℕ) where
  size : Fin m → ℕ
  size_pos : ∀ j, 0 < size j
  copies : ℕ
  copies_pos : 0 < copies
  atomCount : Fin m → ℕ
  gadget : ∀ j, Gadget (atomCount j)
  goodCoordinates : ∀ j, {a // a ∈ (gadget j).good} ≃ Fin (size j) × Fin copies
  destination : ((j : Fin m) × {a // a ∈ (gadget j).bad}) → Fin m
  destination_other : ∀ x, destination x ≠ x.1
  capacity : ∀ j, Fintype.card {x // destination x = j} ≤ size j

abbrev LayoutBadAtoms {m : ℕ} (L : LevelLayout m) :=
  (j : Fin m) × {a // a ∈ (L.gadget j).bad}

noncomputable abbrev LevelLayout.groundSize {m : ℕ} (L : LevelLayout m) :=
  Fintype.card (SumAtoms L.size)

noncomputable def LevelLayout.badPlacement {m : ℕ} (L : LevelLayout m) :
    LayoutBadAtoms L ↪ Fin L.groundSize := flatPlacement L.size L.destination L.capacity

noncomputable def LevelLayout.carrier {m : ℕ} (L : LevelLayout m)
    (j : Fin m) (a : Fin (L.atomCount j)) : Fin L.groundSize :=
  if h : a ∈ (L.gadget j).good then componentCarrier L.size j (L.goodCoordinates j ⟨a,h⟩).1
  else L.badPlacement ⟨j,⟨a, by
    have hu : a ∈ (L.gadget j).good ∪ (L.gadget j).bad := by rw [(L.gadget j).cover]; simp
    exact (mem_union.mp hu).resolve_left h⟩⟩

@[simp] theorem LevelLayout.carrier_good {m : ℕ} (L : LevelLayout m)
    (j : Fin m) (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).good) :
    L.carrier j a = componentCarrier L.size j (L.goodCoordinates j ⟨a,ha⟩).1 := by
  simp [LevelLayout.carrier, ha]

@[simp] theorem LevelLayout.carrier_bad {m : ℕ} (L : LevelLayout m)
    (j : Fin m) (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).bad) :
    L.carrier j a = L.badPlacement ⟨j,⟨a,ha⟩⟩ := by
  have hn : a ∉ (L.gadget j).good := fun hg => disjoint_left.mp (L.gadget j).disjoint hg ha
  simp [LevelLayout.carrier, hn]

@[simp] theorem LevelLayout.good_level {m : ℕ} (L : LevelLayout m)
    (j : Fin m) (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).good) :
    ((sumIndex L.size).symm (L.carrier j a)).1 = j := by
  rw [L.carrier_good j a ha]
  exact congrArg Sigma.fst ((sumIndex L.size).symm_apply_apply _)

theorem LevelLayout.good_fiber {m : ℕ} (L : LevelLayout m)
    (j : Fin m) (e : Fin L.groundSize) :
    ((L.gadget j).good.filter (fun a => L.carrier j a = e)).card =
      if ((sumIndex L.size).symm e).1 = j then L.copies else 0 := by
  classical
  by_cases he : ((sumIndex L.size).symm e).1 = j
  · rw [if_pos he]
    let i : Fin (L.size j) := levelFiberEquiv L.size j ⟨e,he⟩
    have hei : componentCarrier L.size j i = e :=
      congrArg Subtype.val ((levelFiberEquiv L.size j).symm_apply_apply ⟨e,he⟩)
    let fallback : Fin (L.atomCount j) → Fin (L.size j) := fun _ => ⟨0,L.size_pos j⟩
    have hf : (L.gadget j).good.filter (fun a => L.carrier j a = e) =
        (L.gadget j).good.filter (fun a =>
          coordinateCarrier (L.gadget j).good (L.goodCoordinates j) fallback a = i) := by
      apply filter_congr
      intro a ha
      rw [L.carrier_good j a ha, coordinateCarrier_good _ _ _ _ ha, ← hei]
      constructor
      · intro h
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumIndex L.size).injective h)).2
      · intro h
        rw [h]
    rw [hf]
    exact coordinateCarrier_fiber _ _ _ _
  · rw [if_neg he, card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    exact he (hc ▸ L.good_level j a ha)

/-- The rank requirement follows from the actual basis coordinates. -/
theorem LevelLayout.rank_eq {m : ℕ} (L : LevelLayout m) (j : Fin m) :
    (L.gadget j).rank univ = L.size j * L.copies := by
  have hc := Fintype.card_congr (L.goodCoordinates j)
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  rw [← (L.gadget j).good_spans, (L.gadget j).good_indep, hc]

noncomputable def LevelLayout.construction {m : ℕ} (L : LevelLayout m) :
    LevelConstruction m L.groundSize where
  size := L.size
  size_pos := L.size_pos
  copies := L.copies
  copies_pos := L.copies_pos
  level e := ((sumIndex L.size).symm e).1
  level_card := flat_level_card L.size
  atomCount := L.atomCount
  gadget := L.gadget
  carrier := L.carrier
  good_fiber := L.good_fiber
  bad_other j a ha := by
    rw [L.carrier_bad j a ha]
    change ((sumIndex L.size).symm (flatPlacement L.size L.destination L.capacity ⟨j,⟨a,ha⟩⟩)).1 ≠ j
    rw [flatPlacement_level]
    exact L.destination_other _
  rank_eq := L.rank_eq

end SubmodularSecretary.Transfer
end

/-! ## Transfer.InjectionFamily -/
section
/-! A finite family obtained by permuting the bad carriers within levels.
This constructs the family from one valid level assignment, preserves all
validity bounds, and preserves injectivity of the bad-atom assignment. The
specific paper gadget/count assignment and the online bound remain separate. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- All permutations that preserve the level of each item. -/
def LevelShuffle {m n : ℕ} (D : LevelConstruction m n) :=
  {σ : Equiv.Perm (Fin n) // ∀ e, D.level (σ e) = D.level e}

instance {m n : ℕ} (D : LevelConstruction m n) : Fintype (LevelShuffle D) :=
  inferInstanceAs (Fintype {σ : Equiv.Perm (Fin n) // ∀ e, D.level (σ e) = D.level e})

instance {m n : ℕ} (D : LevelConstruction m n) : Nonempty (LevelShuffle D) :=
  ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩

noncomputable def shuffledCarrier {m n : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) (j : Fin m) (a : Fin (D.atomCount j)) : Fin n :=
  if a ∈ (D.gadget j).bad then σ.val (D.carrier j a) else D.carrier j a

theorem shuffledCarrier_good {m n : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) (j : Fin m) (a : Fin (D.atomCount j))
    (ha : a ∈ (D.gadget j).good) : shuffledCarrier D σ j a = D.carrier j a := by
  have hn : a ∉ (D.gadget j).bad := fun hb => disjoint_left.mp (D.gadget j).disjoint ha hb
  simp [shuffledCarrier, hn]

theorem shuffledCarrier_bad {m n : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) (j : Fin m) (a : Fin (D.atomCount j))
    (ha : a ∈ (D.gadget j).bad) : shuffledCarrier D σ j a = σ.val (D.carrier j a) := by
  simp [shuffledCarrier, ha]

/-- Reassign only bad atoms; good owners remain fixed. -/
noncomputable def shuffledConstruction {m n : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) : LevelConstruction m n where
  size := D.size
  size_pos := D.size_pos
  copies := D.copies
  copies_pos := D.copies_pos
  level := D.level
  level_card := D.level_card
  atomCount := D.atomCount
  gadget := D.gadget
  carrier := shuffledCarrier D σ
  good_fiber j e := by
    have he : (D.gadget j).good.filter (fun a => shuffledCarrier D σ j a = e) =
        (D.gadget j).good.filter (fun a => D.carrier j a = e) := by
      apply filter_congr
      intro a ha
      rw [shuffledCarrier_good D σ j a ha]
    rw [he]
    exact D.good_fiber j e
  bad_other j a ha := by
    rw [shuffledCarrier_bad D σ j a ha, σ.property]
    exact D.bad_other j a ha
  rank_eq := D.rank_eq

theorem shuffled_badCarriers {m n : ℕ} (D : LevelConstruction m n) (σ : LevelShuffle D) :
    (shuffledConstruction D σ).badCarriers = D.badCarriers.image σ.val := by
  ext e
  simp only [LevelConstruction.badCarriers, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j,a,ha,rfl⟩
    exact ⟨D.carrier j a, ⟨j,a,ha,rfl⟩, (shuffledCarrier_bad D σ j a ha).symm⟩
  · rintro ⟨x,⟨j,a,ha,rfl⟩,rfl⟩
    exact ⟨j,a,ha,shuffledCarrier_bad D σ j a ha⟩

theorem shuffled_badCount {m n : ℕ} (D : LevelConstruction m n) (σ : LevelShuffle D)
    (j : Fin m) : (shuffledConstruction D σ).badCount j = D.badCount j := by
  unfold LevelConstruction.badCount
  rw [shuffled_badCarriers]
  have he : (D.badCarriers.image σ.val).filter (fun e => D.level e = j) =
      (D.badCarriers.filter (fun e => D.level e = j)).image σ.val := by
    ext e
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,he⟩
      exact ⟨x,⟨hx,by simpa only [σ.property] using he⟩,rfl⟩
    · rintro ⟨x,⟨hx,he⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,by simpa only [σ.property] using he⟩
  change ((D.badCarriers.image σ.val).filter (fun e => D.level e = j)).card = _
  rw [he, card_image_of_injective _ σ.val.injective]

abbrev BadAtoms {m n : ℕ} (D : LevelConstruction m n) :=
  (j : Fin m) × {a : Fin (D.atomCount j) // a ∈ (D.gadget j).bad}

noncomputable def badAtomCarrier {m n : ℕ} (D : LevelConstruction m n) (a : BadAtoms D) : Fin n :=
  D.carrier a.1 a.2.val

/-- Every bad atom has a distinct carrier after shuffling if it did before. -/
theorem shuffled_bad_injective {m n : ℕ} (D : LevelConstruction m n) (σ : LevelShuffle D)
    (hD : Function.Injective (badAtomCarrier D)) :
    Function.Injective (badAtomCarrier (shuffledConstruction D σ)) := by
  intro a b hab
  apply hD
  apply σ.val.injective
  simpa only [badAtomCarrier, shuffledConstruction,
    shuffledCarrier_bad D σ _ _ a.2.property,
    shuffledCarrier_bad D σ _ _ b.2.property] using hab

/-- A genuinely finite, nonempty set of objective functions. No online bound
is included in this definition or assumed in its nonemptiness proof. -/
noncomputable def injectionFamily {m n : ℕ} (D : LevelConstruction m n) : Finset (Objective n) :=
  univ.image (fun σ : LevelShuffle D => (shuffledConstruction D σ).objective)

theorem injectionFamily_nonempty {m n : ℕ} (D : LevelConstruction m n) :
    (injectionFamily D).Nonempty := image_nonempty.mpr univ_nonempty

/-- `lem:transfer-valid` holds uniformly over the whole finite shuffle family,
conditional on the one initial assignment and its explicit sparse counts. -/
theorem injectionFamily_valid {m n k : ℕ} (D : LevelConstruction m n) (hk : n ≤ k)
    (Y : ℝ) (hY : 0 < Y) (hsize : ∀ j, Y ≤ D.size j)
    (hsparse : ∀ j, (D.badCount j : ℝ)/(D.size j : ℝ) ≤ 1/(4*Y^2)) :
    ∀ f ∈ injectionFamily D, Normalized f ∧ Nonnegative f ∧ Submodular f ∧
      (∀ e, f {e} = 1/(D.size (D.level e) : ℝ) ∧ f {e} ≤ 1/Y) ∧
      (m : ℝ)*(1-1/(4*Y^2)) ≤ optimum k f ∧ optimum k f ≤ m := by
  intro f hf
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hf
  apply transfer_valid (shuffledConstruction D σ) hk Y hY hsize
  intro j
  rw [shuffled_badCount]
  exact hsparse j

end SubmodularSecretary.Transfer
end

/-! ## Transfer.BlockShuffles -/
section
/-! Independent finite permutations of the level pools provide an explicit
product prior for the random injections. The role permutation maps an item
slot to its original role; the carrier therefore uses its inverse. -/
namespace SubmodularSecretary.Transfer
open Finset

abbrev BlockRoles {m : ℕ} (L : LevelLayout m) := ∀ j, Equiv.Perm (Fin (L.size j))

noncomputable def blockPermutation {m : ℕ} (L : LevelLayout m) (π : BlockRoles L) :
    Equiv.Perm (Fin L.groundSize) :=
  (sumIndex L.size).symm.trans ((Equiv.sigmaCongrRight (fun j => (π j).symm)).trans (sumIndex L.size))

 theorem blockPermutation_level {m : ℕ} (L : LevelLayout m) (π : BlockRoles L)
    (e : Fin L.groundSize) :
    L.construction.level (blockPermutation L π e) = L.construction.level e := by
  change ((sumIndex L.size).symm ((sumIndex L.size)
    ((Equiv.sigmaCongrRight (fun j => (π j).symm)) ((sumIndex L.size).symm e)))).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def blockShuffle {m : ℕ} (L : LevelLayout m) (π : BlockRoles L) :
    LevelShuffle L.construction := ⟨blockPermutation L π,blockPermutation_level L π⟩

 theorem blockPermutation_item {m : ℕ} (L : LevelLayout m) (π : BlockRoles L)
    (j : Fin m) (i : Fin (L.size j)) :
    blockPermutation L π (componentCarrier L.size j i) =
      componentCarrier L.size j ((π j).symm i) := by
  change (sumIndex L.size) ((Equiv.sigmaCongrRight (fun j => (π j).symm))
    ((sumIndex L.size).symm ((sumIndex L.size) ⟨j,i⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A good atom keeps its original owner under every product-prior outcome. -/
theorem block_carrier_good {m : ℕ} (L : LevelLayout m) (π : BlockRoles L)
    (j : Fin m) (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).good) :
    (shuffledConstruction L.construction (blockShuffle L π)).carrier j a = L.carrier j a :=
  shuffledCarrier_good L.construction _ j a ha

/-- A bad atom is carried by the item whose role equals its initial slot. -/
theorem block_carrier_bad {m : ℕ} (L : LevelLayout m) (π : BlockRoles L)
    (j : Fin m) (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).bad) :
    (shuffledConstruction L.construction (blockShuffle L π)).carrier j a =
      (sumIndex L.size) ((Equiv.sigmaCongrRight (fun j => (π j).symm))
        ((sumIndex L.size).symm (L.badPlacement ⟨j,⟨a,ha⟩⟩))) := by
  change shuffledCarrier L.construction (blockShuffle L π) j a = _
  rw [shuffledCarrier_bad L.construction (blockShuffle L π) j a ha]
  change blockPermutation L π (L.carrier j a) = _
  rw [L.carrier_bad j a ha]
  rfl

noncomputable def blockFamily {m : ℕ} (L : LevelLayout m) : Finset (Objective L.groundSize) :=
  univ.image (fun π : BlockRoles L => (shuffledConstruction L.construction (blockShuffle L π)).objective)

 theorem blockFamily_nonempty {m : ℕ} (L : LevelLayout m) : (blockFamily L).Nonempty := by
  refine ⟨(shuffledConstruction L.construction (blockShuffle L (fun _ => Equiv.refl _))).objective,?_⟩
  exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

 theorem blockFamily_subset {m : ℕ} (L : LevelLayout m) :
    blockFamily L ⊆ injectionFamily L.construction := by
  intro f hf
  obtain ⟨π,_,rfl⟩ := mem_image.mp hf
  exact mem_image.mpr ⟨blockShuffle L π,mem_univ _,rfl⟩

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LocalBlockOracle -/
section
/-! Identify a coordinate of the actual product-prior family with the local
hidden-role objective. This is an equality of complete value oracles. -/
namespace SubmodularSecretary.Transfer
open Finset
set_option backward.isDefEq.respectTransparency false

 theorem blockPermutation_update_here {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ : Fin m) (π : Equiv.Perm (Fin (L.size ℓ))) (i : Fin (L.size ℓ)) :
    blockPermutation L (Function.update ρ ℓ π) (componentCarrier L.size ℓ i) =
      componentCarrier L.size ℓ (π.symm i) := by
  rw [blockPermutation_item, Function.update_self]

 theorem blockPermutation_update_outside {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ : Fin m) (π : Equiv.Perm (Fin (L.size ℓ))) (e : Fin L.groundSize)
    (he : L.construction.level e ≠ ℓ) :
    blockPermutation L (Function.update ρ ℓ π) e = blockPermutation L ρ e := by
  change (sumIndex L.size) ⟨((sumIndex L.size).symm e).1,
    ((Function.update ρ ℓ π) ((sumIndex L.size).symm e).1).symm ((sumIndex L.size).symm e).2⟩ =
      (sumIndex L.size) ⟨((sumIndex L.size).symm e).1,
        (ρ ((sumIndex L.size).symm e).1).symm ((sumIndex L.size).symm e).2⟩
  change ((sumIndex L.size).symm e).1 ≠ ℓ at he
  rw [Function.update_of_ne he]

noncomputable def layoutLocalRole {m : ℕ} (L : LevelLayout m) (ℓ : Fin m)
    (j : Fin m) (a : Fin (L.atomCount j)) : Option (Fin (L.size ℓ)) :=
  if h : L.construction.level (L.carrier j a) = ℓ then
    some (levelFiberEquiv L.size ℓ ⟨L.carrier j a,h⟩)
  else none

noncomputable abbrev localBaseConstruction {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ : Fin m) : LevelConstruction m L.groundSize :=
  shuffledConstruction L.construction (blockShuffle L (Function.update ρ ℓ (Equiv.refl _)))

 theorem localBlock_carrier_eq {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ : Fin m) (π : Equiv.Perm (Fin (L.size ℓ))) (j : Fin m) (a : Fin (L.atomCount j)) :
    localRoleCarrier (localBaseConstruction L ρ ℓ) (componentCarrier L.size ℓ)
      (layoutLocalRole L ℓ) π j a =
      (shuffledConstruction L.construction (blockShuffle L (Function.update ρ ℓ π))).carrier j a := by
  classical
  by_cases hb : a ∈ (L.gadget j).bad
  · unfold localRoleCarrier
    rw [if_pos (show a ∈ ((localBaseConstruction L ρ ℓ).gadget j).bad from hb)]
    change _ = shuffledCarrier L.construction (blockShuffle L (Function.update ρ ℓ π)) j a
    rw [shuffledCarrier_bad L.construction _ j a hb]
    change _ = blockPermutation L (Function.update ρ ℓ π) (L.carrier j a)
    by_cases hl : L.construction.level (L.carrier j a) = ℓ
    · simp only [layoutLocalRole, dif_pos hl]
      have hi : componentCarrier L.size ℓ
          (levelFiberEquiv L.size ℓ ⟨L.carrier j a,hl⟩) = L.carrier j a :=
        congrArg Subtype.val ((levelFiberEquiv L.size ℓ).symm_apply_apply ⟨L.carrier j a,hl⟩)
      conv_rhs => rw [← hi, blockPermutation_update_here]
    · simp only [layoutLocalRole, dif_neg hl]
      change shuffledCarrier L.construction
        (blockShuffle L (Function.update ρ ℓ (Equiv.refl _))) j a = _
      rw [shuffledCarrier_bad L.construction _ j a hb]
      change blockPermutation L (Function.update ρ ℓ (Equiv.refl _)) (L.carrier j a) = _
      rw [blockPermutation_update_outside L ρ ℓ _ _ hl,
        blockPermutation_update_outside L ρ ℓ _ _ hl]
  · unfold localRoleCarrier
    rw [if_neg (show a ∉ ((localBaseConstruction L ρ ℓ).gadget j).bad from hb)]
    change shuffledCarrier L.construction (blockShuffle L (Function.update ρ ℓ (Equiv.refl _))) j a =
      shuffledCarrier L.construction (blockShuffle L (Function.update ρ ℓ π)) j a
    simp only [shuffledCarrier, show a ∉ (L.construction.gadget j).bad from hb, if_false]

/-- A coordinate of the actual finite family has the exact role-oracle form.
The equality is uniform over every subset query, not only algorithm outputs. -/
theorem localBlock_objective_eq {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ : Fin m) (π : Equiv.Perm (Fin (L.size ℓ))) :
    (shuffledConstruction L.construction (blockShuffle L (Function.update ρ ℓ π))).objective =
      roleObjective (componentCarrier L.size ℓ)
        (fun S T => localRoleOracle (localBaseConstruction L ρ ℓ) (layoutLocalRole L ℓ) S
          (T ∩ localRoleSupport (localBaseConstruction L ρ ℓ) (layoutLocalRole L ℓ))) π := by
  rw [← localRoleObjective_eq (localBaseConstruction L ρ ℓ) (componentCarrier L.size ℓ)
    (layoutLocalRole L ℓ) π]
  funext S
  unfold LevelConstruction.objective localRoleObjective
  apply sum_congr rfl
  intro j _
  congr 2
  ext a
  simp only [mem_carriedAtoms, localBlock_carrier_eq]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LevelDecisions -/
section
/-! Exact normalization of actual policy decisions into per-level accepted
fractions. These identities do not assume any measurability of intermediate
policy state or independence of acceptances and arrival clocks. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def levelAcceptedFraction {m : ℕ} (L : LevelLayout m)
    (S : Finset (Fin L.groundSize)) (ℓ : Fin m) : ℝ :=
  ((S.filter (fun e => L.construction.level e = ℓ)).card : ℝ)/(L.size ℓ)

 theorem level_selected_card {m : ℕ} (L : LevelLayout m)
    (S : Finset (Fin L.groundSize)) (ℓ : Fin m) :
    (univ.filter (fun i => componentCarrier L.size ℓ i ∈ S)).card =
      (S.filter (fun e => L.construction.level e = ℓ)).card := by
  classical
  have hi : Function.Injective (componentCarrier L.size ℓ) := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumIndex L.size).injective h)).2
  have he : (univ.filter (fun i => componentCarrier L.size ℓ i ∈ S)).image
      (componentCarrier L.size ℓ) = S.filter (fun e => L.construction.level e = ℓ) := by
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨hi,?_⟩
      exact congrArg Sigma.fst ((sumIndex L.size).symm_apply_apply ⟨ℓ,i⟩)
    · rintro ⟨he,hℓ⟩
      let i := levelFiberEquiv L.size ℓ ⟨e,hℓ⟩
      have heq : componentCarrier L.size ℓ i = e :=
        congrArg Subtype.val ((levelFiberEquiv L.size ℓ).symm_apply_apply ⟨e,hℓ⟩)
      exact ⟨i,heq ▸ he,heq⟩
  rw [← he, card_image_of_injective _ hi]

 theorem level_rejection_sum {m : ℕ} (L : LevelLayout m)
    (S : Finset (Fin L.groundSize)) (ℓ : Fin m) (κ : Equiv.Perm (Fin (L.size ℓ))) :
    (∑ i : Fin (L.size ℓ), if componentCarrier L.size ℓ (κ i) ∈ S then (0 : ℝ) else 1) =
      (L.size ℓ : ℝ)*(1-levelAcceptedFraction L S ℓ) := by
  classical
  rw [Fintype.sum_equiv κ _ (fun i => if componentCarrier L.size ℓ i ∈ S then (0 : ℝ) else 1)
    (fun _ => rfl)]
  have hterm (i : Fin (L.size ℓ)) :
      (if componentCarrier L.size ℓ i ∈ S then (0 : ℝ) else 1) =
        1-(if componentCarrier L.size ℓ i ∈ S then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  simp_rw [hterm]
  rw [sum_sub_distrib, sum_boole]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [level_selected_card]
  unfold levelAcceptedFraction
  have hν : (L.size ℓ : ℝ) ≠ 0 := by exact_mod_cast (L.size_pos ℓ).ne'
  field_simp

/-- Decisions at the actual arrival prefixes give exactly the final rejection
fraction, for every seed, policy and clock vector. -/
theorem timed_level_rejection_sum {Ω : Type} {m : ℕ} (L : LevelLayout m)
    (P : TimedPolicy Ω L.groundSize) (k : ℕ) (f : Objective L.groundSize) (seed : Ω)
    (times : Fin L.groundSize → ℝ) (ℓ : Fin m) (κ : Equiv.Perm (Fin (L.size ℓ))) :
    (∑ i : Fin (L.size ℓ), timedRejection P k f seed times
      (historyThrough (timedArrivals univ times) (componentCarrier L.size ℓ (κ i)))
      (componentCarrier L.size ℓ (κ i))) =
      (L.size ℓ : ℝ)*(1-levelAcceptedFraction L (timedOutput P k f seed times) ℓ) := by
  simp only [rejection_timestamp_prefix]
  exact level_rejection_sum L _ ℓ κ

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LayoutRoleCounts -/
section
/-! The dummy-role support in the actual local oracle has exactly the
number of occupied bad slots used by the sparse validity bounds. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem layoutLocalRole_some_iff {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (a : Fin (L.atomCount j)) (i : Fin (L.size ℓ)) :
    layoutLocalRole L ℓ j a = some i ↔ L.carrier j a = componentCarrier L.size ℓ i := by
  classical
  by_cases hl : L.construction.level (L.carrier j a) = ℓ
  · simp only [layoutLocalRole, dif_pos hl, Option.some.injEq]
    have he : componentCarrier L.size ℓ
        (levelFiberEquiv L.size ℓ ⟨L.carrier j a,hl⟩) = L.carrier j a :=
      congrArg Subtype.val ((levelFiberEquiv L.size ℓ).symm_apply_apply ⟨L.carrier j a,hl⟩)
    constructor
    · intro h
      rw [← he,h]
    · intro h
      have hh := (sumIndex L.size).injective (he.trans h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  · simp only [layoutLocalRole, dif_neg hl, reduceCtorEq, false_iff]
    intro h
    apply hl
    rw [h]
    exact congrArg Sigma.fst ((sumIndex L.size).symm_apply_apply ⟨ℓ,i⟩)

 theorem layoutLocalRole_support {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L) (ℓ : Fin m) :
    localRoleSupport (localBaseConstruction L ρ ℓ) (layoutLocalRole L ℓ) =
      univ.filter (fun i => componentCarrier L.size ℓ i ∈ L.construction.badCarriers) := by
  ext i
  simp only [localRoleSupport, mem_filter, mem_univ, true_and, LevelConstruction.badCarriers,
    mem_biUnion, mem_image]
  constructor
  · rintro ⟨j,a,ha,hr⟩
    exact ⟨j,⟨a,ha,(layoutLocalRole_some_iff L ℓ j a i).mp hr⟩⟩
  · rintro ⟨j,a,ha,he⟩
    exact ⟨j,a,ha,(layoutLocalRole_some_iff L ℓ j a i).mpr he⟩

/-- Exact sparse support size for the actual hidden-role rejection estimate. -/
theorem layoutLocalRole_support_card {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L) (ℓ : Fin m) :
    (localRoleSupport (localBaseConstruction L ρ ℓ) (layoutLocalRole L ℓ)).card =
      L.construction.badCount ℓ := by
  rw [layoutLocalRole_support, level_selected_card]
  rfl

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LayoutCounts -/
section
/-! Exact bad-carrier counts for the injectively constructed layout. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem LevelLayout.badCarriers_eq {m : ℕ} (L : LevelLayout m) :
    L.construction.badCarriers = univ.image L.badPlacement := by
  ext e
  simp only [LevelConstruction.badCarriers, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j,a,ha,he⟩
    refine ⟨⟨j,⟨a,ha⟩⟩,?_⟩
    change L.carrier j a = e at he
    rw [L.carrier_bad j a ha] at he
    exact he
  · rintro ⟨⟨j,⟨a,ha⟩⟩,he⟩
    refine ⟨j,a,ha,?_⟩
    change L.carrier j a = e
    rw [L.carrier_bad j a ha]
    exact he

/-- Injectivity means no assigned bad atom is lost when counting occupied slots. -/
theorem LevelLayout.badCount_eq {m : ℕ} (L : LevelLayout m) (j : Fin m) :
    L.construction.badCount j = Fintype.card {x : LayoutBadAtoms L // L.destination x = j} := by
  classical
  unfold LevelConstruction.badCount
  rw [L.badCarriers_eq, filter_image, card_image_of_injective _ L.badPlacement.injective]
  have hf : (fun x : LayoutBadAtoms L => L.construction.level (L.badPlacement x) = j) =
      (fun x => L.destination x = j) := by
    funext x
    change (((sumIndex L.size).symm (flatPlacement L.size L.destination L.capacity x)).1 = j) = _
    rw [flatPlacement_level]
  simp only [hf]
  exact (Fintype.card_subtype _).symm

/-- Validity now follows from numerical destination counts on the actual layout. -/
theorem layout_transfer_valid {m k : ℕ} (L : LevelLayout m) (hk : L.groundSize ≤ k)
    (Y : ℝ) (hY : 0 < Y) (hsize : ∀ j, Y ≤ L.size j)
    (hsparse : ∀ j, (Fintype.card {x : LayoutBadAtoms L // L.destination x = j} : ℝ) /
      L.size j ≤ 1/(4*Y^2)) :
    Normalized L.construction.objective ∧ Nonnegative L.construction.objective ∧
    Submodular L.construction.objective ∧
    (∀ e, L.construction.objective {e} = 1/(L.size (L.construction.level e) : ℝ) ∧
      L.construction.objective {e} ≤ 1/Y) ∧
    (m : ℝ)*(1-1/(4*Y^2)) ≤ optimum k L.construction.objective ∧
    optimum k L.construction.objective ≤ m := by
  apply transfer_valid L.construction hk Y hY hsize
  intro j
  rw [L.badCount_eq]
  exact hsparse j

end SubmodularSecretary.Transfer
end

/-! ## Transfer.SparseSizes -/
section
/-! A constructive downward choice of integer level sizes, with levels
numbered in reverse order: incoming bad roles at j depend only on i<j.
Sizes are multiples of rank and at least Y^4. This deliberately oversizes the
source's ceiling choice; only its required inequalities are claimed. -/
namespace SubmodularSecretary.Transfer
open Finset

def sparseLevelSize (r Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  r*(Y^4+Y^2*(1+∑ i : Fin j, c j i.val*sparseLevelSize r Y c i.val)^2)
termination_by j

noncomputable def incomingRoles (r Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin j, c j i.val*sparseLevelSize r Y c i.val

theorem sparseLevelSize_eq (r Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :
    sparseLevelSize r Y c j = r*(Y^4+Y^2*(1+incomingRoles r Y c j)^2) := by
  rw [sparseLevelSize]
  rfl

theorem sparseLevelSize_divisible (r Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :
    r ∣ sparseLevelSize r Y c j := by
  rw [sparseLevelSize_eq]
  exact dvd_mul_right _ _

theorem sparseLevelSize_quartic {r : ℕ} (hr : 0 < r) (Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :
    Y^4 ≤ sparseLevelSize r Y c j := by
  rw [sparseLevelSize_eq]
  exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hr)

theorem sparseLevelSize_quadratic {r : ℕ} (hr : 0 < r) (Y : ℕ) (c : ℕ → ℕ → ℕ) (j : ℕ) :
    Y^2*(1+incomingRoles r Y c j)^2 ≤ sparseLevelSize r Y c j := by
  rw [sparseLevelSize_eq]
  exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hr)

theorem sparseLevelSize_pos {r Y : ℕ} (hr : 0 < r) (hY : 0 < Y)
    (c : ℕ → ℕ → ℕ) (j : ℕ) : 0 < sparseLevelSize r Y c j :=
  (pow_pos hY _).trans_le (sparseLevelSize_quartic hr Y c j)

/-- The construction leaves unused carriers, so every finite bad-role
population can actually be injected into its level. -/
theorem incomingRoles_lt_size {r Y : ℕ} (hr : 0 < r) (hY : 0 < Y)
    (c : ℕ → ℕ → ℕ) (j : ℕ) : incomingRoles r Y c j < sparseLevelSize r Y c j := by
  have hs : 1+incomingRoles r Y c j ≤ (1+incomingRoles r Y c j)^2 := by nlinarith
  have hmul : (1+incomingRoles r Y c j)^2 ≤ Y^2*(1+incomingRoles r Y c j)^2 :=
    Nat.le_mul_of_pos_left _ (pow_pos hY _)
  exact (Nat.lt_succ_self _).trans_le (by
    simpa only [Nat.add_comm 1] using hs.trans (hmul.trans (sparseLevelSize_quadratic hr Y c j)))

/-- The exact sparse fraction used in `lem:transfer-valid`, now supplied by
an explicit recursive size choice rather than a numerical premise. -/
theorem incomingRoles_fraction {r Y : ℕ} (hr : 0 < r) (hY : 0 < Y)
    (c : ℕ → ℕ → ℕ) (j : ℕ) :
    (incomingRoles r Y c j : ℝ)/(sparseLevelSize r Y c j : ℝ) ≤ 1/(4*(Y : ℝ)^2) := by
  apply sparse_fraction_bound (by exact_mod_cast hY) (Nat.cast_nonneg _)
  exact_mod_cast sparseLevelSize_quadratic hr Y c j

end SubmodularSecretary.Transfer
end

/-! ## Transfer.OrderedCapacity -/
section
/-! Sparse capacities need only the ordering of bad destinations. We may
oversize a level for all earlier bad atoms, avoiding a fragile exact routing
count in the deterministic construction. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def earlierLevelEquiv {m : ℕ} (j : Fin m) : {i : Fin m // i < j} ≃ Fin j.val where
  toFun i := ⟨i.val.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans j.isLt⟩,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- All bad atoms aimed at j come from strictly earlier owners. -/
theorem ordered_destination_count_le {m : ℕ} {a : Fin m → ℕ}
    (b : ∀ j, Finset (Fin (a j))) (ν : Fin m → ℕ) (Q : ℕ)
    (dest : ((j : Fin m) × {e // e ∈ b j}) → Fin m)
    (horder : ∀ x, x.1 < dest x) (hbad : ∀ j, (b j).card ≤ ν j*Q) (j : Fin m) :
    Fintype.card {x // dest x = j} ≤
      ∑ i : Fin j.val, ν ⟨i.val,i.isLt.trans j.isLt⟩*Q := by
  classical
  let B := (i : Fin m) × {e // e ∈ b i}
  let f : {x : B // dest x = j} ↪ {x : B // x.1 < j} :=
    Subtype.impEmbedding _ _ (fun x hx => hx ▸ horder x)
  have hc := Fintype.card_le_of_embedding f
  have he := Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun i => {e // e ∈ b i}) (fun i => i < j))
  rw [he, Fintype.card_sigma] at hc
  calc
    _ ≤ ∑ i : {i : Fin m // i < j}, Fintype.card {e // e ∈ b i.val} := hc
    _ ≤ ∑ i : {i : Fin m // i < j}, ν i.val*Q := by
      apply sum_le_sum
      intro i _
      simpa only [Fintype.card_coe] using hbad i.val
    _ = _ := Fintype.sum_equiv (earlierLevelEquiv j) _ _ (fun _ => rfl)

/-- The explicit recurrence supplies spare capacity for any ordered routing. -/
theorem sparse_ordered_capacity {m r Y Q : ℕ} (hr : 0 < r) (hY : 0 < Y)
    {a : Fin m → ℕ} (b : ∀ j, Finset (Fin (a j)))
    (dest : ((j : Fin m) × {e // e ∈ b j}) → Fin m)
    (horder : ∀ x, x.1 < dest x)
    (hbad : ∀ j, (b j).card ≤ sparseLevelSize r Y (fun _ _ => Q) j.val*Q)
    (j : Fin m) :
    Fintype.card {x // dest x = j} < sparseLevelSize r Y (fun _ _ => Q) j.val := by
  have h := ordered_destination_count_le b
    (fun i => sparseLevelSize r Y (fun _ _ => Q) i.val) Q dest horder hbad j
  have hi : (∑ i : Fin j.val, sparseLevelSize r Y (fun _ _ => Q) i.val*Q) =
      incomingRoles r Y (fun _ _ => Q) j.val := by
    unfold incomingRoles
    apply sum_congr rfl
    intro i _
    exact Nat.mul_comm _ _
  exact (h.trans_eq hi).trans_lt (incomingRoles_lt_size hr hY _ _)

/-- The same count has the exact sparse fraction required by validity. -/
theorem sparse_ordered_fraction {m r Y Q : ℕ} (hr : 0 < r) (hY : 0 < Y)
    {a : Fin m → ℕ} (b : ∀ j, Finset (Fin (a j)))
    (dest : ((j : Fin m) × {e // e ∈ b j}) → Fin m)
    (horder : ∀ x, x.1 < dest x)
    (hbad : ∀ j, (b j).card ≤ sparseLevelSize r Y (fun _ _ => Q) j.val*Q)
    (j : Fin m) :
    (Fintype.card {x // dest x = j} : ℝ)/(sparseLevelSize r Y (fun _ _ => Q) j.val : ℝ) ≤
      1/(4*(Y : ℝ)^2) := by
  have h := ordered_destination_count_le b
    (fun i => sparseLevelSize r Y (fun _ _ => Q) i.val) Q dest horder hbad j
  have hi : Fintype.card {x // dest x = j} ≤ incomingRoles r Y (fun _ _ => Q) j.val := by
    simpa only [incomingRoles, Nat.mul_comm] using h
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)).trans
    (incomingRoles_fraction hr hY _ _)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ConcreteLayout -/
section
/-! A concrete deterministic base layout with all pair/matroid components,
modular boundary rows, and injective sparse bad carriers. Randomization is
provided separately by the existing level-shuffle family. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def constructionGroups (r Y Q j : ℕ) : ℕ :=
  Y^4 + Y^2*(1+incomingRoles r Y (fun _ _ => Q) j)^2

theorem constructionGroups_mul (r Y Q j : ℕ) :
    constructionGroups r Y Q j*r = sparseLevelSize r Y (fun _ _ => Q) j := by
  rw [sparseLevelSize_eq]
  exact Nat.mul_comm _ _

noncomputable abbrev concreteRow {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (j : Fin m) :=
  mixtureRow D hπ M (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)

noncomputable abbrev ConcreteBadAtoms {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) :=
  (j : Fin m) × {a // a ∈ (concreteRow D hπ M Y j).bad}

noncomputable def concreteDestination {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (x : ConcreteBadAtoms (m := m) D hπ M Y) : Fin m :=
  if h : x.1.val+N < m then
    let d := mixtureRowBadDistance D hπ M
      (constructionGroups (M.rank univ) Y D.copies x.1.val) (x.1.val+N < m) x.2
    ⟨x.1.val+d.val+1, by have hd := d.isLt; omega⟩
  else False.elim (by
    exact (eq_empty_iff_forall_notMem.mp (mixtureRow_bad_empty D hπ M _ _ h)) _ x.2.property)

 theorem concreteDestination_order {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (x : ConcreteBadAtoms (m := m) D hπ M Y) :
    x.1 < concreteDestination D hπ M Y x := by
  unfold concreteDestination
  split_ifs with h
  · change x.1.val < x.1.val+_+1
    omega
  · exact False.elim ((eq_empty_iff_forall_notMem.mp
      (mixtureRow_bad_empty D hπ M _ _ h)) _ x.2.property)

 theorem concreteRow_bad_card {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (j : Fin m) :
    (concreteRow D hπ M Y j).bad.card ≤
      sparseLevelSize (M.rank univ) Y (fun _ _ => D.copies) j.val*D.copies := by
  have h := (concreteRow D hπ M Y j).rank_mono (concreteRow D hπ M Y j).bad univ (subset_univ _)
  rw [(concreteRow D hπ M Y j).bad_indep, mixtureRow_rank, constructionGroups_mul] at h
  exact h

noncomputable def concreteLayout {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (hY : 0 < Y) : LevelLayout m where
  size j := sparseLevelSize (M.rank univ) Y (fun _ _ => D.copies) j.val
  size_pos j := sparseLevelSize_pos M.rank_pos hY _ _
  copies := D.copies
  copies_pos := D.copies_pos
  atomCount j := Fintype.card (SumAtoms (rowAtomSize D hπ M
    (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)))
  gadget := concreteRow D hπ M Y
  goodCoordinates j := (mixtureRowGoodEquiv D hπ M
    (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)).trans
      (Equiv.prodCongr (finCongr (constructionGroups_mul _ _ _ _)) (Equiv.refl _))
  destination := concreteDestination D hπ M Y
  destination_other x := (concreteDestination_order D hπ M Y x).ne'
  capacity j := (sparse_ordered_capacity M.rank_pos hY
    (fun i => (concreteRow D hπ M Y i).bad) (concreteDestination D hπ M Y)
    (concreteDestination_order D hπ M Y) (concreteRow_bad_card D hπ M Y) j).le

/-- An actual finite layout meeting every deterministic validity inequality.
This is not yet the online hardness theorem: the distributional value bound
for the shuffled family remains a separate obligation. -/
theorem concrete_transfer_valid {m N n k : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (hY : 0 < Y)
    (hk : (concreteLayout (m := m) D hπ M Y hY).groundSize ≤ k) :
    let L := concreteLayout (m := m) D hπ M Y hY
    Normalized L.construction.objective ∧ Nonnegative L.construction.objective ∧
    Submodular L.construction.objective ∧
    (∀ e, L.construction.objective {e} = 1/(L.size (L.construction.level e) : ℝ) ∧
      L.construction.objective {e} ≤ 1/(Y : ℝ)) ∧
    (m : ℝ)*(1-1/(4*(Y : ℝ)^2)) ≤ optimum k L.construction.objective ∧
    optimum k L.construction.objective ≤ m := by
  apply layout_transfer_valid _ hk (Y : ℝ) (by exact_mod_cast hY)
  · intro j
    exact_mod_cast (Nat.le_self_pow (by decide : 4 ≠ 0) Y).trans
      (sparseLevelSize_quartic M.rank_pos Y (fun _ _ => D.copies) j.val)
  · intro j
    exact sparse_ordered_fraction M.rank_pos hY
      (fun i => (concreteRow D hπ M Y i).bad) (concreteDestination D hπ M Y)
      (concreteDestination_order D hπ M Y) (concreteRow_bad_card D hπ M Y) j

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LayoutInjection -/
section
/-! Injectivity of each component's clock carrier, derived from distinct
owners for its goods and the global injection of bad atoms. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem LevelLayout.component_injective {m a : ℕ} (L : LevelLayout m) (j : Fin m)
    (v : Fin a ↪ Fin (L.atomCount j))
    (hgood : ∀ e f (he : v e ∈ (L.gadget j).good) (hf : v f ∈ (L.gadget j).good),
      (L.goodCoordinates j ⟨v e,he⟩).1 = (L.goodCoordinates j ⟨v f,hf⟩).1 → e = f) :
    Function.Injective (fun e => L.carrier j (v e)) := by
  intro e f h
  change L.carrier j (v e) = L.carrier j (v f) at h
  have classify (x : Fin a) (hx : v x ∉ (L.gadget j).good) : v x ∈ (L.gadget j).bad := by
    have hu : v x ∈ (L.gadget j).good ∪ (L.gadget j).bad := by rw [(L.gadget j).cover]; simp
    exact (mem_union.mp hu).resolve_left hx
  by_cases he : v e ∈ (L.gadget j).good
  · by_cases hf : v f ∈ (L.gadget j).good
    · apply hgood e f he hf
      rw [L.carrier_good j (v e) he, L.carrier_good j (v f) hf] at h
      exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumIndex L.size).injective h)).2
    · have hbad := L.construction.bad_other j (v f) (classify f hf)
      apply False.elim
      apply hbad
      change ((sumIndex L.size).symm (L.carrier j (v f))).1 = j
      rw [← h]
      exact L.good_level j (v e) he
  · by_cases hf : v f ∈ (L.gadget j).good
    · have hbad := L.construction.bad_other j (v e) (classify e he)
      apply False.elim
      apply hbad
      change ((sumIndex L.size).symm (L.carrier j (v e))).1 = j
      rw [h]
      exact L.good_level j (v f) hf
    · rw [L.carrier_bad j (v e) (classify e he), L.carrier_bad j (v f) (classify f hf)] at h
      have hh := L.badPlacement.injective h
      have hs := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
      exact v.injective (congrArg Subtype.val hs)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.BundleInjection -/
section
/-! Goods of each individual component map injectively to their owners,
even though goods in different copies share owner items. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem bundleGoodEquiv_copy {G Q r : ℕ} {a : Fin (G*Q) → ℕ}
    (M : ∀ j, Gadget (a j)) (hr : ∀ j, (M j).rank univ = r)
    (j : Fin (G*Q)) (e : Fin (a j))
    (he : componentCarrier a j e ∈ (directSumGadget M).good) :
    (bundleGoodEquiv M hr ⟨componentCarrier a j e,he⟩).2 =
      (finProdFinEquiv.symm j).2 := by
  change (finProdFinEquiv.symm ((sumIndex a).symm ((sumIndex a) ⟨j,e⟩)).1).2 = _
  rw [Equiv.symm_apply_apply]

/-- Within a fixed component, two good atoms with the same owner coincide. -/
theorem bundle_owner_injective {G Q r : ℕ} {a : Fin (G*Q) → ℕ}
    (M : ∀ j, Gadget (a j)) (hr : ∀ j, (M j).rank univ = r)
    (j : Fin (G*Q)) (e f : Fin (a j))
    (he : componentCarrier a j e ∈ (directSumGadget M).good)
    (hf : componentCarrier a j f ∈ (directSumGadget M).good)
    (h : (bundleGoodEquiv M hr ⟨componentCarrier a j e,he⟩).1 =
      (bundleGoodEquiv M hr ⟨componentCarrier a j f,hf⟩).1) : e = f := by
  have hc : bundleGoodEquiv M hr ⟨componentCarrier a j e,he⟩ =
      bundleGoodEquiv M hr ⟨componentCarrier a j f,hf⟩ := by
    apply Prod.ext h
    rw [bundleGoodEquiv_copy, bundleGoodEquiv_copy]
  have hs := congrArg Subtype.val ((bundleGoodEquiv M hr).injective hc)
  have hp := (sumIndex a).injective hs
  exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ClockRetention -/
section
/-! Uniform-permutation retention equals retention under independent uniform
clocks. This removes the order-law premise for an individual finite gadget. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

/-- Every statistic of the sorted order is measurable, even an arbitrary one. -/
theorem arrivalStatistic_measurable {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    Measurable (fun times : Fin n → ℝ => F (arrivalEquiv times)) := by
  classical
  have hm : Measurable (fun times : Fin n → ℝ =>
      ∑ π : Equiv.Perm (Fin n), if (∀ i, arrivalEquiv times i = π i) then F π else 0) := by
    apply Finset.measurable_sum
    intro π _
    apply Measurable.ite
    · simpa only [Set.setOf_forall] using MeasurableSet.iInter (fun i =>
        measurableSet_eq_fun (measurable_arrivalEquiv_apply i)
          (measurable_const : Measurable (fun _ : Fin n → ℝ => π i)))
    · exact measurable_const
    · exact measurable_const
  convert hm using 1
  ext times
  have he (π : Equiv.Perm (Fin n)) : (∀ i, arrivalEquiv times i = π i) ↔
      arrivalEquiv times = π := ⟨Equiv.ext, fun h i => congrArg (fun e => e i) h⟩
  simp only [he]
  simp

theorem arrivalStatistic_integrable {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    Integrable (fun times : Fin n → ℝ => F (arrivalEquiv times)) (uniformClocks n) := by
  apply Integrable.of_bound (arrivalStatistic_measurable F).aestronglyMeasurable
    (∑ π : Equiv.Perm (Fin n), |F π|)
  exact Filter.Eventually.of_forall (fun times => by
    rw [Real.norm_eq_abs]
    exact single_le_sum (fun π _ => abs_nonneg (F π)) (mem_univ (arrivalEquiv times)))

theorem arrivalEquiv_assigned {n : ℕ} (times : Fin n → ℝ)
    (ht : Function.Injective times) (π : Equiv.Perm (Fin n)) :
    arrivalEquiv (assignedTimes times π) = π := by
  apply Equiv.ext
  have h := assignedTimes_arrivals times ht π
  rw [← arrivalEquiv_ofFn, ← List.ofFn_eq_map] at h
  exact congrFun (List.ofFn_injective h)

/-- Sorting i.i.d. continuous clocks induces exactly the uniform permutation
average, with ties discarded only on their proved null event. -/
theorem integral_arrivalStatistic {n : ℕ} (F : Equiv.Perm (Fin n) → ℝ) :
    (∫ times, F (arrivalEquiv times) ∂uniformClocks n) = permutationAverage F := by
  classical
  have hs : (∫ times, ∑ π : Equiv.Perm (Fin n), F π ∂uniformClocks n) =
      ∫ times, ∑ ρ : Equiv.Perm (Fin n), F (arrivalEquiv (times ∘ ρ)) ∂uniformClocks n := by
    apply integral_congr_ae
    filter_upwards [uniform_timestamps_distinct n] with times ht
    have h := assignedTimes_sum times (fun t => F (arrivalEquiv t))
    simpa only [arrivalEquiv_assigned times ht] using h
  have hi (ρ : Equiv.Perm (Fin n)) :
      Integrable (fun times => F (arrivalEquiv (times ∘ ρ))) (uniformClocks n) :=
    (uniform_reindex_preserving ρ).integrable_comp_of_integrable (arrivalStatistic_integrable F)
  rw [integral_finset_sum _ (fun ρ _ => hi ρ)] at hs
  have hre (ρ : Equiv.Perm (Fin n)) := uniform_integral_reindex ρ
    (fun times => F (arrivalEquiv times))
  simp_rw [hre] at hs
  simp only [integral_const, probReal_univ, one_smul, sum_const,
    card_univ, nsmul_eq_mul] at hs
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold permutationAverage
  rw [hs]
  field_simp

/-- The single-copy baseline in the timestamp model, before aggregating copies. -/
theorem clock_expected_bad_retention {n : ℕ} (M : TwoBases n) :
    (∫ times, ((greedyBasis M.toRankMatroid (arrivalEquiv times) ∩ M.bad).card : ℝ)
      ∂uniformClocks n) = (M.rank univ : ℝ) * (1-retention M) := by
  exact (integral_arrivalStatistic (fun π =>
    ((greedyBasis M.toRankMatroid π ∩ M.bad).card : ℝ))).trans (expected_bad_retention M)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.CarrierClocks -/
section
/-! Atom clocks obtained by an injective carrier map are independent uniform
clocks. The map may be fixed separately for each instance; the conclusion
requires no independence between different matroid copies. -/
namespace SubmodularSecretary.Transfer
open MeasureTheory ProbabilityTheory Finset

/-- Any distinct subset of item coordinates has the uniform product law. -/
theorem carrier_clocks_preserving {a n : ℕ} (carrier : Fin a → Fin n)
    (hc : Function.Injective carrier) :
    MeasurePreserving (fun times : Fin n → ℝ => times ∘ carrier)
      (uniformClocks n) (uniformClocks a) := by
  have hi : iIndepFun (fun i : Fin n => fun times : Fin n → ℝ => times i)
      (uniformClocks n) :=
    iIndepFun_pi (μ := fun _ : Fin n => unitLaw)
      (X := fun _ => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
  have hsub := iIndepFun.precomp hc hi
  refine ⟨Measurable.of_eval (fun i => measurable_pi_apply (carrier i)), ?_⟩
  have h := hsub.map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (carrier i)).aemeasurable)
  have he (i : Fin a) : (uniformClocks n).map (fun times => times (carrier i)) = unitLaw :=
    (measurePreserving_eval (fun _ : Fin n => unitLaw) (carrier i)).map_eq
  simp only [he] at h
  exact h

/-- Uniform retention for a copy embedded in an arbitrary larger item set. -/
theorem carrier_expected_bad_retention {a n : ℕ} (M : TwoBases a)
    (carrier : Fin a → Fin n) (hc : Function.Injective carrier) :
    (∫ times, ((greedyBasis M.toRankMatroid (arrivalEquiv (times ∘ carrier)) ∩ M.bad).card : ℝ)
      ∂uniformClocks n) = (M.rank univ : ℝ) * (1-retention M) := by
  have he := preserving_integral (carrier_clocks_preserving carrier hc)
    (fun times => ((greedyBasis M.toRankMatroid (arrivalEquiv times) ∩ M.bad).card : ℝ))
    (arrivalStatistic_measurable (fun π =>
      ((greedyBasis M.toRankMatroid π ∩ M.bad).card : ℝ))).aestronglyMeasurable
  exact he.trans (clock_expected_bad_retention M)

/-- Summed baseline for any finite collection of copies with distinct carriers
within each copy. Carriers of different copies may coincide. -/
theorem copies_expected_bad_retention {a n c : ℕ} (M : TwoBases a)
    (carrier : Fin c → Fin a → Fin n) (hc : ∀ i, Function.Injective (carrier i)) :
    (∫ times, ∑ i : Fin c,
      ((greedyBasis M.toRankMatroid (arrivalEquiv (times ∘ carrier i)) ∩ M.bad).card : ℝ)
      ∂uniformClocks n) = (c : ℝ) * M.rank univ * (1-retention M) := by
  have hi (i : Fin c) : Integrable (fun times : Fin n → ℝ =>
      ((greedyBasis M.toRankMatroid (arrivalEquiv (times ∘ carrier i)) ∩ M.bad).card : ℝ))
      (uniformClocks n) :=
    (carrier_clocks_preserving (carrier i) (hc i)).integrable_comp_of_integrable
      (arrivalStatistic_integrable (fun π =>
        ((greedyBasis M.toRankMatroid π ∩ M.bad).card : ℝ)))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [carrier_expected_bad_retention M _ (hc _)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ShuffleCopies -/
section
/-! Distinct carriers within a component remain distinct under the level
shuffle. Thus the timestamp baseline applies uniformly to every shuffle. -/
namespace SubmodularSecretary.Transfer
open Finset MeasureTheory

theorem good_carrier_level {m n : ℕ} (D : LevelConstruction m n)
    (j : Fin m) (a : Fin (D.atomCount j)) (ha : a ∈ (D.gadget j).good) :
    D.level (D.carrier j a) = j := by
  have hp : 0 < ((D.gadget j).good.filter (fun b => D.carrier j b = D.carrier j a)).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  rw [D.good_fiber] at hp
  split_ifs at hp with h
  · exact h
  · omega

theorem atom_good_of_not_bad {m n : ℕ} (D : LevelConstruction m n)
    (j : Fin m) (a : Fin (D.atomCount j)) (ha : a ∉ (D.gadget j).bad) :
    a ∈ (D.gadget j).good := by
  have hu : a ∈ (D.gadget j).good ∪ (D.gadget j).bad := by rw [(D.gadget j).cover]; simp
  exact (mem_union.mp hu).resolve_right ha

/-- A component with distinct carriers retains that property in every member
of the shuffle family. This uses the actual good/bad level separation. -/
theorem shuffled_component_injective {m n a : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) (j : Fin m) (embed : Fin a → Fin (D.atomCount j))
    (hc : Function.Injective (D.carrier j ∘ embed)) :
    Function.Injective ((shuffledConstruction D σ).carrier j ∘ embed) := by
  intro x y hxy
  change shuffledCarrier D σ j (embed x) = shuffledCarrier D σ j (embed y) at hxy
  apply hc
  change D.carrier j (embed x) = D.carrier j (embed y)
  by_cases hx : embed x ∈ (D.gadget j).bad <;>
    by_cases hy : embed y ∈ (D.gadget j).bad
  · simp only [shuffledCarrier, hx, hy, if_true] at hxy
    exact σ.val.injective hxy
  · have hygood := atom_good_of_not_bad D j (embed y) hy
    have hl := congrArg D.level hxy
    rw [shuffledCarrier_bad D σ j _ hx, shuffledCarrier_good D σ j _ hygood,
      σ.property, good_carrier_level D j _ hygood] at hl
    exact False.elim (D.bad_other j _ hx hl)
  · have hxgood := atom_good_of_not_bad D j (embed x) hx
    have hl := congrArg D.level hxy
    rw [shuffledCarrier_good D σ j _ hxgood, shuffledCarrier_bad D σ j _ hy,
      σ.property, good_carrier_level D j _ hxgood] at hl
    exact False.elim (D.bad_other j _ hy hl.symm)
  · simpa only [shuffledCarrier, hx, hy, if_false] using hxy

/-- The baseline retention identity holds for a component in every finite
shuffle instance once its initial carrier map is injective. -/
theorem shuffled_copy_retention {m n a : ℕ} (D : LevelConstruction m n)
    (σ : LevelShuffle D) (j : Fin m) (M : TwoBases a)
    (embed : Fin a → Fin (D.atomCount j))
    (hc : Function.Injective (D.carrier j ∘ embed)) :
    (∫ times, ((greedyBasis M.toRankMatroid
      (arrivalEquiv (times ∘ ((shuffledConstruction D σ).carrier j ∘ embed))) ∩ M.bad).card : ℝ)
      ∂uniformClocks n) = (M.rank univ : ℝ)*(1-retention M) :=
  carrier_expected_bad_retention M _ (shuffled_component_injective D σ j embed hc)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ConcreteCopies -/
section
/-! The concrete construction has distinct bad carriers globally and
injective clock carriers for every individual pair/matroid component. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem LevelLayout.bad_injective {m : ℕ} (L : LevelLayout m) :
    Function.Injective (badAtomCarrier L.construction) := by
  rintro ⟨j,⟨a,ha⟩⟩ ⟨k,⟨b,hb⟩⟩ h
  apply L.badPlacement.injective
  change L.carrier j a = L.carrier k b at h
  rw [L.carrier_bad j a ha, L.carrier_bad k b hb] at h
  exact h

noncomputable def componentEmbedding {c : ℕ} (a : Fin c → ℕ) (j : Fin c) :
    Fin (a j) ↪ Fin (Fintype.card (SumAtoms a)) where
  toFun := componentCarrier a j
  inj' := by
    intro e f h
    exact eq_of_heq (Sigma.mk.inj_iff.mp ((sumIndex a).injective h)).2

/-- Each actual component has an iid uniform clock vector. This proves the
injectivity premise needed by the previously checked retention theorem. -/
theorem concrete_component_injective {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (hY : 0 < Y) (j : Fin m)
    (c : Fin (constructionGroups (M.rank univ) Y D.copies j.val*D.copies)) :
    Function.Injective ((concreteLayout (m := m) D hπ M Y hY).carrier j ∘
      componentCarrier (rowAtomSize D hπ M
        (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)) c) := by
  let L := concreteLayout (m := m) D hπ M Y hY
  let G := constructionGroups (M.rank univ) Y D.copies j.val
  let a := rowAtomSize D hπ M G (j.val+N < m)
  apply L.component_injective j (componentEmbedding a c)
  intro e f he hf h
  apply bundle_owner_injective (rowGadgets D hπ M G (j.val+N < m))
    (rowComponent_rank D hπ M G (j.val+N < m)) c e f he hf
  exact (finCongr (constructionGroups_mul (M.rank univ) Y D.copies j.val)).injective h

/-- All level-shuffle instances retain component injectivity. -/
theorem concrete_shuffled_component_injective {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n)
    (Y : ℕ) (hY : 0 < Y) (j : Fin m)
    (c : Fin (constructionGroups (M.rank univ) Y D.copies j.val*D.copies))
    (σ : LevelShuffle (concreteLayout (m := m) D hπ M Y hY).construction) :
    Function.Injective ((shuffledConstruction (concreteLayout D hπ M Y hY).construction σ).carrier j ∘
      componentCarrier (rowAtomSize D hπ M
        (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)) c) :=
  shuffled_component_injective _ σ j _ (concrete_component_injective D hπ M Y hY j c)

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LayoutRoleUnique -/
section
/-! A role in a level pool refers to at most one bad atom in the entire
construction. This follows from the actual injective base placement. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem layoutLocalRole_unique {m : ℕ} (L : LevelLayout m) (ℓ : Fin m)
    (r : Fin (L.size ℓ)) (x y : LayoutBadAtoms L)
    (hx : layoutLocalRole L ℓ x.1 x.2.val = some r)
    (hy : layoutLocalRole L ℓ y.1 y.2.val = some r) : x = y := by
  rcases x with ⟨i,⟨a,ha⟩⟩
  rcases y with ⟨j,⟨b,hb⟩⟩
  apply L.badPlacement.injective
  have h := ((layoutLocalRole_some_iff L ℓ i a r).mp hx).trans
    ((layoutLocalRole_some_iff L ℓ j b r).mp hy).symm
  rw [L.carrier_bad i a ha, L.carrier_bad j b hb] at h
  exact h

/-- The uniqueness premise remains true when all other level permutations
are fixed in the local reference construction. -/
theorem localBase_role_unique {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L) (ℓ : Fin m)
    (j : Fin m) (b : Fin (L.atomCount j)) (hb : b ∈ (L.gadget j).bad)
    (r : Fin (L.size ℓ)) (hr : layoutLocalRole L ℓ j b = some r) :
    ∀ i a (ha : a ∈ ((localBaseConstruction L ρ ℓ).gadget i).bad),
      layoutLocalRole L ℓ i a = some r →
        (⟨i,⟨a,ha⟩⟩ : (i : Fin m) × {a // a ∈ ((localBaseConstruction L ρ ℓ).gadget i).bad}) =
          ⟨j,⟨b,hb⟩⟩ := by
  intro i a ha hra
  exact layoutLocalRole_unique L ℓ r ⟨i,⟨a,ha⟩⟩ ⟨j,⟨b,hb⟩⟩ hra hr

end SubmodularSecretary.Transfer
end

/-! ## Transfer.RoleGroupCounts -/
section
/-! Any bad-atom group aimed at one level is in bijection with its local
roles. These exact counts are independent of all other level permutations. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable def layoutRoleSlot {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (a : Fin (L.atomCount j)) : Fin (L.size ℓ) :=
  (layoutLocalRole L ℓ j a).getD ⟨0,L.size_pos ℓ⟩

 theorem layoutRoleSlot_some {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (a : Fin (L.atomCount j)) (hl : L.construction.level (L.carrier j a) = ℓ) :
    layoutLocalRole L ℓ j a = some (layoutRoleSlot L ℓ j a) := by
  simp [layoutRoleSlot, layoutLocalRole, hl]

noncomputable def layoutRoleGroup {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (A : Finset (Fin (L.atomCount j))) : Finset (Fin (L.size ℓ)) := A.image (layoutRoleSlot L ℓ j)

 theorem layoutRoleSlot_injOn {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (A : Finset (Fin (L.atomCount j))) (hA : A ⊆ (L.gadget j).bad)
    (hl : ∀ a ∈ A, L.construction.level (L.carrier j a) = ℓ) :
    Set.InjOn (layoutRoleSlot L ℓ j) (A : Set (Fin (L.atomCount j))) := by
  intro a ha b hb hab
  have hra := layoutRoleSlot_some L ℓ j a (hl a ha)
  have hrb := layoutRoleSlot_some L ℓ j b (hl b hb)
  rw [hab] at hra
  have h := layoutLocalRole_unique L ℓ _ ⟨j,⟨a,hA ha⟩⟩ ⟨j,⟨b,hA hb⟩⟩ hra hrb
  exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

/-- The role group has exactly as many roles as designated atoms. -/
theorem layoutRoleGroup_card {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (A : Finset (Fin (L.atomCount j))) (hA : A ⊆ (L.gadget j).bad)
    (hl : ∀ a ∈ A, L.construction.level (L.carrier j a) = ℓ) :
    (layoutRoleGroup L ℓ j A).card = A.card :=
  card_image_of_injOn (layoutRoleSlot_injOn L ℓ j A hA hl)

 theorem layoutRoleGroup_subset_support {m : ℕ} (L : LevelLayout m) (ρ : BlockRoles L)
    (ℓ j : Fin m) (A : Finset (Fin (L.atomCount j))) (hA : A ⊆ (L.gadget j).bad)
    (hl : ∀ a ∈ A, L.construction.level (L.carrier j a) = ℓ) :
    layoutRoleGroup L ℓ j A ⊆ localRoleSupport (localBaseConstruction L ρ ℓ) (layoutLocalRole L ℓ) := by
  intro r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
  exact localRoleSupport_mem _ _ j a (hA ha) _ (layoutRoleSlot_some L ℓ j a (hl a ha))

 theorem layoutRoleGroup_sum {m : ℕ} (L : LevelLayout m) (ℓ j : Fin m)
    (A : Finset (Fin (L.atomCount j))) (hA : A ⊆ (L.gadget j).bad)
    (hl : ∀ a ∈ A, L.construction.level (L.carrier j a) = ℓ) (f : Fin (L.size ℓ) → ℝ) :
    (∑ r ∈ layoutRoleGroup L ℓ j A, f r) = ∑ a ∈ A, f (layoutRoleSlot L ℓ j a) := by
  apply sum_image
  intro a ha b hb hab
  exact layoutRoleSlot_injOn L ℓ j A hA hl ha hb hab

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ConcreteCopyData -/
section
/-! Explicit names for individual copies and their carriers in the concrete
finite shuffle construction. -/
namespace SubmodularSecretary.Transfer
open Finset

noncomputable abbrev concreteCopyAtoms {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (j : Fin m) :=
  rowAtomSize D hπ M (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m)

noncomputable abbrev concreteCopyMatroid {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (j : Fin m)
    (hj : j.val+N < m) :=
  activeRowMatroid D hπ M (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m) hj

noncomputable abbrev concreteCopyCarrier {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (σ : LevelShuffle (concreteLayout (m := m) D hπ M Y hY).construction) (j : Fin m)
    (c : Fin (constructionGroups (M.rank univ) Y D.copies j.val*D.copies)) :=
  (shuffledConstruction (concreteLayout D hπ M Y hY).construction σ).carrier j ∘
    componentCarrier (concreteCopyAtoms D hπ M Y j) c

 theorem concreteCopyCarrier_injective {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (σ : LevelShuffle (concreteLayout (m := m) D hπ M Y hY).construction) (j : Fin m)
    (c : Fin (constructionGroups (M.rank univ) Y D.copies j.val*D.copies)) :
    Function.Injective (concreteCopyCarrier D hπ M Y hY σ j c) :=
  concrete_shuffled_component_injective D hπ M Y hY j c σ

 theorem concrete_copy_expected_bad {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (σ : LevelShuffle (concreteLayout (m := m) D hπ M Y hY).construction) (j : Fin m)
    (hj : j.val+N < m) (c : Fin (constructionGroups (M.rank univ) Y D.copies j.val*D.copies))
    (hmat : ¬mixtureIsPair (mixtureEnumeration D hπ (finProdFinEquiv.symm c).2)) :
    (∫ times, ((greedyBasis (concreteCopyMatroid D hπ M Y j hj c).toRankMatroid
      (arrivalEquiv (times ∘ concreteCopyCarrier D hπ M Y hY σ j c)) ∩
        (concreteCopyMatroid D hπ M Y j hj c).bad).card : ℝ)
      ∂uniformClocks (concreteLayout (m := m) D hπ M Y hY).groundSize) =
      (M.rank univ : ℝ)*(1-retention M) := by
  rw [carrier_expected_bad_retention _ _ (concreteCopyCarrier_injective D hπ M Y hY σ j c)]
  rw [activeRowMatroid_rank, activeRowMatroid_retention D hπ M _ _ hj c hmat]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.ConcreteDistanceRoles -/
section
/-! The actual bad atoms of matroid copies at distance d become a local role
group of exactly n_j*mat_d roles in the designated destination level. -/
namespace SubmodularSecretary.Transfer
open Finset
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

 def distanceLevel {m N : ℕ} (j : Fin m) (hj : j.val+N < m) (d : Fin N) : Fin m :=
  ⟨j.val+d.val+1,by have hd := d.isLt; omega⟩

 theorem LevelLayout.bad_level {m : ℕ} (L : LevelLayout m) (j : Fin m)
    (a : Fin (L.atomCount j)) (ha : a ∈ (L.gadget j).bad) :
    L.construction.level (L.carrier j a) = L.destination ⟨j,⟨a,ha⟩⟩ := by
  rw [L.carrier_bad j a ha]
  exact flatPlacement_level _ _ _ _

noncomputable def concreteMatroidBadGroup {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ)
    (j : Fin m) (d : Fin N) :=
  componentBadGroup
    (rowGadgets D hπ M (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m))
    (rowMatroidDistanceIndices D hπ (constructionGroups (M.rank univ) Y D.copies j.val) d)

 theorem concreteMatroidBadGroup_subset {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (j : Fin m) (d : Fin N) :
    concreteMatroidBadGroup D hπ M Y j d ⊆ ((concreteLayout D hπ M Y hY).gadget j).bad :=
  filter_subset _ _

 theorem concreteMatroidBadGroup_destination {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (j : Fin m) (hj : j.val+N < m) (d : Fin N)
    (a : Fin ((concreteLayout D hπ M Y hY).atomCount j))
    (ha : a ∈ concreteMatroidBadGroup D hπ M Y j d) :
    (concreteLayout D hπ M Y hY).construction.level ((concreteLayout D hπ M Y hY).carrier j a) =
      distanceLevel j hj d := by
  let L := concreteLayout (m := m) D hπ M Y hY
  have hb : a ∈ (L.gadget j).bad := concreteMatroidBadGroup_subset D hπ M Y hY j d ha
  rw [LevelLayout.bad_level _ j a hb]
  have hc := (mem_filter.mp ha).2
  have hd := (mem_filter.mp hc).2.2
  change concreteDestination D hπ M Y ⟨j,⟨a,hb⟩⟩ = distanceLevel j hj d
  unfold concreteDestination
  rw [dif_pos hj]
  apply Fin.ext
  change j.val + (mixtureRowBadDistance D hπ M
    (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m) ⟨a,hb⟩).val + 1 = j.val+d.val+1
  have hdist : mixtureRowBadDistance D hπ M
      (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m) ⟨a,hb⟩ = d := hd
  rw [hdist]

noncomputable def concreteMatroidRoleGroup {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (j : Fin m) (hj : j.val+N < m) (d : Fin N) :
    Finset (Fin ((concreteLayout D hπ M Y hY).size (distanceLevel j hj d))) :=
  layoutRoleGroup (concreteLayout D hπ M Y hY) (distanceLevel j hj d) j
    (concreteMatroidBadGroup D hπ M Y j d)

/-- The exact integer population size w=n_j*mat_d used in the invisible bound. -/
theorem concreteMatroidRoleGroup_card {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (j : Fin m) (hj : j.val+N < m) (d : Fin N) :
    (concreteMatroidRoleGroup D hπ M Y hY j hj d).card =
      (concreteLayout D hπ M Y hY).size j*D.mat d := by
  unfold concreteMatroidRoleGroup
  rw [layoutRoleGroup_card _ _ _ _ (concreteMatroidBadGroup_subset D hπ M Y hY j d)
    (concreteMatroidBadGroup_destination D hπ M Y hY j hj d)]
  rw [concreteMatroidBadGroup, row_matroid_bad_distance_count D hπ M (constructionGroups (M.rank univ) Y D.copies j.val) (j.val+N < m) hj d, constructionGroups_mul]
  rfl

/-- Scaling this actual role count by the row's atom weight gives delta*pi_d. -/
theorem concreteMatroidRoleGroup_weight {m N n : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (D : MixtureCounts N δ π) (hπ : ∑ d, π d = 1) (M : TwoBases n) (Y : ℕ) (hY : 0 < Y)
    (j : Fin m) (hj : j.val+N < m) (d : Fin N) :
    ((concreteMatroidRoleGroup D hπ M Y hY j hj d).card : ℝ) /
      (((concreteLayout D hπ M Y hY).size j : ℝ)*D.copies) = (δ : ℝ)*(π d : ℝ) := by
  rw [concreteMatroidRoleGroup_card, Nat.cast_mul]
  have hm : (D.mat d : ℝ) = (D.copies : ℝ)*(δ : ℝ)*(π d : ℝ) := by exact_mod_cast D.mat_eq d
  rw [hm]
  have hs : ((concreteLayout D hπ M Y hY).size j : ℝ) ≠ 0 := by
    exact_mod_cast ((concreteLayout D hπ M Y hY).size_pos j).ne'
  have hQ : (D.copies : ℝ) ≠ 0 := by exact_mod_cast D.copies_pos.ne'
  field_simp

end SubmodularSecretary.Transfer
end

/-! ## Transfer.LevelReversal -/
section
/-! Reverse the ordered construction's level labels to match the negative
cyclic shifts in the analytic harmonic kernel. -/
namespace SubmodularSecretary.Transfer
open Finset Fin.NatCast

noncomputable def reverseLevelEquiv (m : ℕ) [NeZero m] : Fin m ≃ ZMod m :=
  (ZMod.finEquiv m).toEquiv.trans (Equiv.neg (ZMod m))

 theorem finEquiv_eq_natCast {m : ℕ} [NeZero m] (j : Fin m) :
    ZMod.finEquiv m j = (j.val : ZMod m) := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    change j = (j.val : Fin (m+1))
    exact (Fin.cast_val_eq_self j).symm

 theorem reverseLevelEquiv_apply {m : ℕ} [NeZero m] (j : Fin m) :
    reverseLevelEquiv m j = -(j.val : ZMod m) := by
  change -(ZMod.finEquiv m j) = _
  rw [finEquiv_eq_natCast]

 theorem reverse_distanceLevel {m N : ℕ} [NeZero m] (j : Fin m)
    (hj : j.val+N < m) (d : Fin N) :
    reverseLevelEquiv m (distanceLevel j hj d) =
      reverseLevelEquiv m j - ((d.val+1 : ℕ) : ZMod m) := by
  simp only [reverseLevelEquiv_apply,distanceLevel,Nat.cast_add,Nat.cast_one]
  ring

 theorem reverse_distanceLevel_symm {m N : ℕ} [NeZero m] (j : Fin m)
    (hj : j.val+N < m) (d : Fin N) :
    (reverseLevelEquiv m).symm (reverseLevelEquiv m j - ((d.val+1 : ℕ) : ZMod m)) =
      distanceLevel j hj d := by
  rw [← reverse_distanceLevel j hj d, Equiv.symm_apply_apply]

 theorem harmonic_ordered_row {m N : ℕ} [NeZero m] (p : Fin m → ℝ)
    (j : Fin m) (hj : j.val+N < m) :
    realHarmonicOperator N (fun z => p ((reverseLevelEquiv m).symm z)) (reverseLevelEquiv m j) =
      ∑ d : Fin N, harmonicWeight N d.val*p (distanceLevel j hj d) := by
  rw [realHarmonicOperator_formula, ← Fin.sum_univ_eq_sum_range]
  simp only [reverse_distanceLevel_symm j hj]

end SubmodularSecretary.Transfer
end

/-! ## FanGlue.Control -/
section
namespace SubmodularSecretary.FanGlue
open Finset

lemma harmonicMass_eq (N : ℕ) :
    FanBound.harmonicMass N = Transfer.harmonicMass N := by
  rw [FanBound.harmonicMass_eq_harmonic, Transfer.harmonicMass_eq_harmonic]

lemma harmonicWeight_eq {N : ℕ} (d : Fin N) :
    FanBound.harmonicWeight N d = Transfer.harmonicWeight N d.val := by
  simp only [FanBound.harmonicWeight, Transfer.harmonicWeight, harmonicMass_eq,
    Nat.cast_add, Nat.cast_one]
  simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

lemma cyclicPrevious_cast {m : ℕ} [NeZero m] (j : Fin m) (d : ℕ) :
    ZMod.finEquiv m (FanBound.cyclicPrevious j d) =
      ZMod.finEquiv m j - (d : ZMod m) := by
  rw [Transfer.finEquiv_eq_natCast, Transfer.finEquiv_eq_natCast]
  change (((j.val+m-d%m)%m : ℕ) : ZMod m) = _
  have hd : d % m ≤ j.val+m := (Nat.mod_lt d (NeZero.pos m)).le.trans (by omega)
  rw [ZMod.natCast_mod, Nat.cast_sub hd, Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_mod, add_zero]

lemma levelKernel_eq {m : ℕ} [NeZero m] (N : ℕ) (A : Fin m → ℝ → ℝ)
    (j : Fin m) (t : ℝ) :
    FanBound.levelKernel N A j t = Transfer.realHarmonicOperator N
      (fun z => A ((ZMod.finEquiv m).symm z) t) (ZMod.finEquiv m j) := by
  rw [Transfer.realHarmonicOperator_formula, ← Fin.sum_univ_eq_sum_range]
  unfold FanBound.levelKernel
  apply sum_congr rfl
  intro d _
  rw [harmonicWeight_eq, ← cyclicPrevious_cast, (ZMod.finEquiv m).symm_apply_apply]

lemma arrivalStepPath_eq {L : ℕ} (w τ : Fin L → ℝ) (t : ℝ) :
    FanBound.arrivalStepPath w τ t = Transfer.stepPath w τ t := by
  unfold FanBound.arrivalStepPath Transfer.stepPath
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- Discharges the exact finite-step control input, including the Fin/ZMod
index identification and the original error E (no enlarged error term). -/
theorem stepControl : StepControl := by
  intro m N hN hm L w τ hw hτ hterm E hinc
  letI : NeZero m := ⟨by omega⟩
  let e := (ZMod.finEquiv m).toEquiv
  let L' := fun z : ZMod m => L (e.symm z)
  let w' := fun z : ZMod m => w (e.symm z)
  let τ' := fun z : ZMod m => τ (e.symm z)
  have hend (j : ZMod m) : Transfer.stepPath (w' j) (τ' j) 1 = ∑ i, w' j i := by
    unfold Transfer.stepPath
    apply sum_congr rfl
    intro i _
    simp only [w', τ', if_pos (hτ (e.symm j) i).2, mul_one]
  have ht : ∀ j, Transfer.stepPath (w' j) (τ' j) 1 ≤ 1 := by
    intro j
    rw [hend]
    exact hterm _
  have hi : ∀ j t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ s ∈ Set.Icc (0 : ℝ) t,
      Transfer.stepPath (w' j) (τ' j) t-Transfer.stepPath (w' j) (τ' j) s ≤ t-s+E := by
    intro j t ht s hs
    simpa only [arrivalStepPath_eq] using hinc (e.symm j) t ht s hs
  have h := Transfer.level_staircase_harmonic_control (by omega : 0 < N)
    L' w' τ' (fun j => hw (e.symm j)) (fun j => hτ (e.symm j)) ht E hi
  have hmean : Transfer.terminalMean (fun j t => Transfer.stepPath (w' j) (τ' j) t) =
      FanBound.arrivalTerminalMean L w := by
    unfold Transfer.terminalMean FanBound.arrivalTerminalMean
    simp_rw [hend]
    congr 1
    exact e.symm.sum_comp (fun j => ∑ i, w j i)
  dsimp only at h
  rw [hmean, ← FanBound.harmonicMass_eq_harmonic] at h
  have hsum : (∑ j : ZMod m, Transfer.stepScore (w' j) (τ' j)
      (fun t => Transfer.realHarmonicOperator N
        (fun z => Transfer.stepPath (w' z) (τ' z) t) j)) =
      ∑ j : Fin m, ∑ i, w j i * (1-FanBound.levelKernel N
        (fun z => FanBound.arrivalStepPath (w z) (τ z)) j (τ j i)) := by
    have hrow (z : ZMod m) : Transfer.stepScore (w' z) (τ' z)
        (fun t => Transfer.realHarmonicOperator N
          (fun z' => Transfer.stepPath (w' z') (τ' z') t) z) =
        ∑ i, w (e.symm z) i * (1-FanBound.levelKernel N
          (fun j => FanBound.arrivalStepPath (w j) (τ j)) (e.symm z) (τ (e.symm z) i)) := by
      unfold Transfer.stepScore
      apply sum_congr rfl
      intro i _
      congr 2
      rw [levelKernel_eq]
      simp only [arrivalStepPath_eq]
      change Transfer.realHarmonicOperator N _ z =
        Transfer.realHarmonicOperator N _ (e (e.symm z))
      rw [e.apply_symm_apply]
      rfl
    simp_rw [hrow]
    exact e.symm.sum_comp (fun j => ∑ i, w j i * (1-FanBound.levelKernel N
      (fun z => FanBound.arrivalStepPath (w z) (τ z)) j (τ j i)))
  rw [hsum] at h
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using h

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.GroupedCounts -/
section
namespace SubmodularSecretary.FanGlue
open Finset

/-- The grouped-spokes harmonic proportions admit arbitrarily large exact
integer token multiplicities. This is only the arithmetic part of `bu3:sec`,
not the construction or its policy bound. -/
theorem grouped_token_counts (N Q : ℕ) (hN : 0 < N) :
    ∃ q : ℕ, ∃ a : Fin N → ℕ, Q ≤ q ∧ 0 < q ∧
      (∀ d, 0 < a d) ∧ (∑ d, a d) = q ∧
      ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d := by
  obtain ⟨q₀,a₀,hq₀,ha₀,heq⟩ := Transfer.common_integer_counts
    (Transfer.rationalHarmonicWeight N) (Transfer.rationalHarmonicWeight_pos hN)
  let T := Q+1
  let q := q₀*T
  let a := fun d => a₀ d*T
  have hT : 0 < T := by dsimp [T]; omega
  have hq : 0 < q := Nat.mul_pos hq₀ hT
  have he (d : Fin N) : (a d : ℚ) = Transfer.rationalHarmonicWeight N d*q := by
    dsimp [a,q]
    rw [Nat.cast_mul, heq, Nat.cast_mul]
    ring
  have hsum : (∑ d, a d) = q := by
    have hh : ((∑ d, a d : ℕ) : ℚ) = q := by
      rw [Nat.cast_sum]
      simp_rw [he]
      rw [← sum_mul, Transfer.rationalHarmonicWeight_sum hN, one_mul]
    exact_mod_cast hh
  refine ⟨q,a,?_,hq,(fun d => Nat.mul_pos (ha₀ d) hT),hsum,?_⟩
  · exact (Nat.le_succ Q).trans (Nat.le_mul_of_pos_left T hq₀)
  · intro d
    have her : (a d : ℝ) = (Transfer.rationalHarmonicWeight N d : ℝ)*q := by
      exact_mod_cast he d
    rw [her, mul_div_cancel_right₀ _ (by exact_mod_cast hq.ne'),
      Transfer.rationalHarmonicWeight_cast, harmonicWeight_eq]

/-- A concrete finite partition with exactly n*a[d] blocks in each harmonic
class; all n*q blocks are covered once. The arbitrary equivalence is fixed
before any policy, clocks, or private law. -/
theorem grouped_block_partition {N q : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (n : ℕ) :
    ∃ C : Fin N → Finset (Fin (n*q)),
      Pairwise (fun d e => Disjoint (C d) (C e)) ∧
      (∀ p : Fin (n*q), ∃ d, p ∈ C d) ∧
      ∀ d, (C d).card = n*a d := by
  classical
  let e : ((d : Fin N) × Fin (n*a d)) ≃ Fin (n*q) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, ← mul_sum, hsum])
  let C := fun d => (univ : Finset (Fin (n*a d))).image (fun i => e ⟨d,i⟩)
  refine ⟨C,?_,?_,?_⟩
  · intro d d' hne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨i,_,hi⟩ := mem_image.mp hp
    obtain ⟨i',_,hi'⟩ := mem_image.mp hp'
    have h := congrArg Sigma.fst (e.injective (hi.trans hi'.symm))
    exact hne h
  · intro p
    refine ⟨(e.symm p).1, mem_image.mpr ⟨(e.symm p).2, mem_univ _,?_⟩⟩
    exact e.apply_symm_apply p
  · intro d
    dsimp [C]
    rw [card_image_of_injective]
    · exact card_fin (n*a d)
    · intro i i' h
      exact eq_of_heq (Sigma.mk.inj (e.injective h)).2

/-- The harmonic-class fields required by `GroupedLevelFamily` can be
chosen for every owner size using one common arbitrarily large q. This
establishes only those static fields, not slots, objective validity, or the
raw pair bound of the full construction. -/
theorem grouped_harmonic_classes (N Q : ℕ) (hN : 0 < N) :
    ∃ q : ℕ, Q ≤ q ∧ 0 < q ∧ ∀ n : ℕ, 0 < n →
    ∃ C : Fin N → Finset (Fin (n*q)),
      Pairwise (fun d e => Disjoint (C d) (C e)) ∧
      (∀ p : Fin (n*q), ∃ d, p ∈ C d) ∧
      ∀ d, ((C d).card : ℝ)/(n*q : ℕ) = FanBound.harmonicWeight N d := by
  obtain ⟨q,a,hq,hqpos,ha,hsum,hfrac⟩ := grouped_token_counts N Q hN
  refine ⟨q,hq,hqpos,?_⟩
  intro n hn
  obtain ⟨C,hdis,hcov,hcard⟩ := grouped_block_partition a hsum n
  refine ⟨C,hdis,hcov,?_⟩
  intro d
  rw [hcard, Nat.cast_mul, Nat.cast_mul, ← hfrac]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  field_simp

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.GroupedSlots -/
section
/-! Injective slot allocation and exact harmonic class identification.
Capacity is an explicit static premise, not a construction conclusion. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem slot_count_eq_fiber_card {m r : ℕ} (ν : Fin m → ℕ) (R : Fin r → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j)) (ℓ : Fin m) :
    (∑ c : Fin r, (FanBound.levelFanBadClass (slot c) ℓ).card) =
      Fintype.card {x : (c : Fin r) × Fin (R c) // (slot x.1 x.2).1 = ℓ} := by
  classical
  let e : {x : (c : Fin r) × Fin (R c) // (slot x.1 x.2).1 = ℓ} ≃
      ((c : Fin r) × {i : Fin (R c) // (slot c i).1 = ℓ}) := {
    toFun := fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
    invFun := fun y => ⟨⟨y.1,y.2.val⟩,y.2.property⟩
    left_inv := by rintro ⟨⟨c,i⟩,h⟩; rfl
    right_inv := by rintro ⟨c,⟨i,h⟩⟩; rfl }
  simpa [Fintype.card_sigma, Fintype.card_subtype, FanBound.levelFanBadClass] using
    (Fintype.card_congr e).symm

theorem grouped_slots_of_capacity {m r : ℕ} (ν : Fin m → ℕ) (R : Fin r → ℕ)
    (dest : ((c : Fin r) × Fin (R c)) → Fin m)
    (hcap : ∀ ℓ, Fintype.card {x // dest x = ℓ} ≤ ν ℓ) :
    ∃ slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j),
      Function.Injective (fun x : (c : Fin r) × Fin (R c) => slot x.1 x.2) ∧
      (∀ c i, (slot c i).1 = dest ⟨c,i⟩) ∧
      ∀ ℓ, (∑ c : Fin r, (FanBound.levelFanBadClass (slot c) ℓ).card) =
        Fintype.card {x // dest x = ℓ} := by
  classical
  let place := Transfer.fiberPlacement ν dest hcap
  let slot := fun c i => place ⟨c,i⟩
  refine ⟨slot, place.injective, (fun c i => rfl), ?_⟩
  intro ℓ
  rw [slot_count_eq_fiber_card]
  rfl

noncomputable def blockDistance {N M : ℕ} (C : Fin N → Finset (Fin M))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ C d) (p : Fin M) : Fin N :=
  Classical.choose (hcover p)

theorem blockDistance_eq_iff {N M : ℕ} (C : Fin N → Finset (Fin M))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ C d)
    (hdis : Pairwise (fun d e => Disjoint (C d) (C e))) (p : Fin M) (d : Fin N) :
    blockDistance C hcover p = d ↔ p ∈ C d := by
  have hp : p ∈ C (blockDistance C hcover p) := Classical.choose_spec (hcover p)
  constructor
  · intro h; rwa [h] at hp
  · intro hd
    by_contra hne
    exact disjoint_left.mp (hdis hne) hp hd

noncomputable def groupedDestination {m N M : ℕ} (j : Fin m)
    (C : Fin N → Finset (Fin M)) (hcover : ∀ p : Fin M, ∃ d, p ∈ C d)
    (i : Fin (12*M)) : Fin m :=
  FanBound.cyclicPrevious j ((blockDistance C hcover (FanBound.groupOf i)).val+1)

theorem groupedDestination_lower {m N M : ℕ} (hm : 2*N < m) (j : Fin m)
    (hj : N ≤ j.val) (C : Fin N → Finset (Fin M))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ C d) (i : Fin (12*M)) :
    (groupedDestination j C hcover i).val < j.val := by
  unfold groupedDestination
  rw [FanBound.cyclicPrevious_tail hm j hj]
  have hd := (blockDistance C hcover (FanBound.groupOf i)).isLt
  omega

theorem groupedDestination_eq_iff {m N M : ℕ} (hm : 2*N < m) (j : Fin m)
    (hj : N ≤ j.val) (C : Fin N → Finset (Fin M))
    (hcover : ∀ p : Fin M, ∃ d, p ∈ C d)
    (hdis : Pairwise (fun d e => Disjoint (C d) (C e)))
    (i : Fin (12*M)) (d : Fin N) :
    groupedDestination j C hcover i = FanBound.cyclicPrevious j (d.val+1) ↔
      FanBound.groupOf i ∈ C d := by
  rw [← blockDistance_eq_iff C hcover hdis]
  constructor
  · intro h
    have hv := congrArg Fin.val h
    unfold groupedDestination at hv
    rw [FanBound.cyclicPrevious_tail hm j hj,
      FanBound.cyclicPrevious_tail hm j hj] at hv
    apply Fin.ext
    have hd := d.isLt
    have he := (blockDistance C hcover (FanBound.groupOf i)).isLt
    omega
  · intro h
    simp only [groupedDestination, h]

theorem grouped_slot_class {m N M : ℕ} (ν : Fin m → ℕ)
    (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val)
    (C : Fin N → Finset (Fin M)) (hcover : ∀ p : Fin M, ∃ d, p ∈ C d)
    (hdis : Pairwise (fun d e => Disjoint (C d) (C e)))
    (slot : Fin (12*M) → (ℓ : Fin m) × Fin (ν ℓ))
    (hslot : ∀ i, (slot i).1 = groupedDestination j C hcover i) (d : Fin N) :
    FanBound.levelFanBadClass slot (FanBound.cyclicPrevious j (d.val+1)) =
      FanBound.groupVertices (C d) := by
  classical
  ext i
  simp only [FanBound.levelFanBadClass, FanBound.groupVertices, mem_filter,
    mem_univ, true_and, hslot, groupedDestination_eq_iff hm j hj C hcover hdis]

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PairGroups -/
section
/-! Concrete pair indices with exact owner-by-distance multiplicities.
Unlike the fan spokes, these good owners do not depend on the token prior. -/
namespace SubmodularSecretary.FanGlue
open Finset

noncomputable def pairIndexEquiv {N q : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (n : ℕ) :
    ((_i : Fin n) × (d : Fin N) × Fin (12*a d)) ≃ Fin (12*(n*q)) :=
  Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma, ← mul_sum, hsum]
    ring)

noncomputable def pairOwner {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (p : Fin (12*(n*q))) : Fin n :=
  ((pairIndexEquiv a hsum n).symm p).1

noncomputable def pairDistance {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (p : Fin (12*(n*q))) : Fin N :=
  ((pairIndexEquiv a hsum n).symm p).2.1

noncomputable def pairGroup {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (i : Fin n) (d : Fin N) : Finset (Fin (12*(n*q))) :=
  univ.image (fun k : Fin (12*a d) => pairIndexEquiv a hsum n ⟨i,d,k⟩)

theorem pairGroup_card {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (i : Fin n) (d : Fin N) :
    (pairGroup a hsum i d).card = 12*a d := by
  classical
  unfold pairGroup
  rw [card_image_of_injective]
  · exact card_fin _
  · intro x y h
    have hh := (pairIndexEquiv a hsum n).injective h
    have hinner := eq_of_heq (Sigma.mk.inj hh).2
    exact eq_of_heq (Sigma.mk.inj hinner).2

theorem mem_pairGroup {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (i : Fin n) (d : Fin N) (p : Fin (12*(n*q))) :
    p ∈ pairGroup a hsum i d ↔ pairOwner a hsum p = i ∧ pairDistance a hsum p = d := by
  classical
  constructor
  · intro hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    simp [pairOwner,pairDistance]
  · intro hp
    let e := pairIndexEquiv a hsum n
    have howner : (e.symm p).1 = i := hp.1
    have hdist : (e.symm p).2.1 = d := hp.2
    generalize he : e.symm p = x at howner hdist
    obtain ⟨i',d',k⟩ := x
    dsimp only at howner hdist
    subst i'
    subst d'
    apply mem_image.mpr
    refine ⟨k,mem_univ _,?_⟩
    exact (congrArg e he).symm.trans (e.apply_symm_apply p)

theorem pairGroup_nonempty {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (ha : ∀ d, 0 < a d) (i : Fin n) (d : Fin N) :
    (pairGroup a hsum i d).Nonempty := by
  rw [← card_pos, pairGroup_card]
  exact Nat.mul_pos (by decide) (ha d)

theorem pairGroups_cover {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (p : Fin (12*(n*q))) :
    ∃ i d, p ∈ pairGroup a hsum i d := by
  exact ⟨pairOwner a hsum p,pairDistance a hsum p,(mem_pairGroup _ _ _ _ _).mpr ⟨rfl,rfl⟩⟩

theorem pairGroups_disjoint {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) :
    Pairwise (fun x y : Fin n × Fin N =>
      Disjoint (pairGroup a hsum x.1 x.2) (pairGroup a hsum y.1 y.2)) := by
  intro x y hxy
  apply disjoint_left.mpr
  intro p hx hy
  have hx' := (mem_pairGroup a hsum x.1 x.2 p).mp hx
  have hy' := (mem_pairGroup a hsum y.1 y.2 p).mp hy
  exact hxy (Prod.ext (hx'.1.symm.trans hy'.1) (hx'.2.symm.trans hy'.2))

noncomputable def pairDestination {m N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (j : Fin m) (p : Fin (12*(n*q))) : Fin m :=
  FanBound.cyclicPrevious j ((pairDistance a hsum p).val+1)

theorem pairOwner_fiber_card {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (i : Fin n) :
    (univ.filter (fun p : Fin (12*(n*q)) => pairOwner a hsum p = i)).card = 12*q := by
  classical
  have he : univ.filter (fun p : Fin (12*(n*q)) => pairOwner a hsum p = i) =
      univ.biUnion (fun d : Fin N => pairGroup a hsum i d) := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,mem_pairGroup]
    constructor
    · intro hp
      exact ⟨pairDistance a hsum p,hp,rfl⟩
    · rintro ⟨d,hp,_⟩
      exact hp
  rw [he,card_biUnion]
  · simp_rw [pairGroup_card]
    rw [← mul_sum,hsum]
  · intro d _ e _ hde
    exact pairGroups_disjoint a hsum
      (show (i,d) ≠ (i,e) from fun h => hde (congrArg Prod.snd h))

theorem pairDestination_lower {m N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (hm : 2*N < m) (j : Fin m) (hj : N ≤ j.val)
    (p : Fin (12*(n*q))) : pairDestination a hsum j p < j := by
  unfold pairDestination
  change (FanBound.cyclicPrevious j ((pairDistance a hsum p).val+1)).val < j.val
  rw [FanBound.cyclicPrevious_tail hm j hj]
  have h := (pairDistance a hsum p).isLt
  omega

theorem pairGroup_destination {m N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (j : Fin m) (i : Fin n) (d : Fin N)
    (p : Fin (12*(n*q))) (hp : p ∈ pairGroup a hsum i d) :
    pairDestination a hsum j p = FanBound.cyclicPrevious j (d.val+1) := by
  unfold pairDestination
  rw [(mem_pairGroup a hsum i d p).mp hp |>.2]

theorem pairGroup_fraction {N q n : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (hq : 0 < q)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (i : Fin n) (d : Fin N) :
    ((pairGroup a hsum i d).card : ℝ)/(12*q : ℕ) = FanBound.harmonicWeight N d := by
  rw [pairGroup_card, Nat.cast_mul, Nat.cast_mul, ← hfrac]
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.RowRouting -/
section
/-! A simultaneous concrete routing for one fan and one parallel-pair component
per level. Inactive levels retain twelve placeholder slots per component.
Both active components share the same globally injective placement. -/
namespace SubmodularSecretary.FanGlue
open Finset

def rowBlocks {m : ℕ} (N q : ℕ) (ν : Fin m → ℕ) (j : Fin m) : ℕ :=
  if N ≤ j.val then ν j*q else 1

def rowSplit (M : ℕ) : Fin (24*M) ≃ Fin (12*M) ⊕ Fin (12*M) :=
  (finCongr (by omega : 24*M = 12*M+12*M)).trans finSumFinEquiv.symm

def activeRowCast {m : ℕ} (N q : ℕ) (ν : Fin m → ℕ) (j : Fin m) (hj : N ≤ j.val) :
    Fin (24*rowBlocks N q ν j) ≃ Fin (24*(ν j*q)) :=
  finCongr (by simp [rowBlocks,hj])

def activeRowIndex {m : ℕ} (N q : ℕ) (ν : Fin m → ℕ) (j : Fin m) (hj : N ≤ j.val)
    (x : Fin (12*(ν j*q)) ⊕ Fin (12*(ν j*q))) : Fin (24*rowBlocks N q ν j) :=
  (activeRowCast N q ν j hj).symm ((rowSplit (ν j*q)).symm x)

noncomputable def rowDestination {m N q : ℕ} (ν : Fin m → ℕ)
    (a : Fin N → ℕ) (hsum : (∑ d, a d) = q)
    (C : ∀ j, Fin N → Finset (Fin (ν j*q)))
    (hcover : ∀ j p, ∃ d, p ∈ C j d) (dummy : Fin m)
    (j : Fin m) (p : Fin (24*rowBlocks N q ν j)) : Fin m :=
  if hj : N ≤ j.val then
    Sum.elim (groupedDestination j (C j) (hcover j)) (pairDestination a hsum j)
      (rowSplit (ν j*q) (activeRowCast N q ν j hj p))
  else dummy

theorem rowDestination_active {m N q : ℕ} (ν : Fin m → ℕ)
    (a : Fin N → ℕ) (hsum : (∑ d, a d) = q)
    (C : ∀ j, Fin N → Finset (Fin (ν j*q)))
    (hcover : ∀ j p, ∃ d, p ∈ C j d) (dummy : Fin m)
    (j : Fin m) (hj : N ≤ j.val) (x : Fin (12*(ν j*q)) ⊕ Fin (12*(ν j*q))) :
    rowDestination ν a hsum C hcover dummy j (activeRowIndex N q ν j hj x) =
      Sum.elim (groupedDestination j (C j) (hcover j)) (pairDestination a hsum j) x := by
  simp [rowDestination,hj,activeRowIndex]

theorem rowDestination_lower {m N q : ℕ} (ν : Fin m → ℕ)
    (a : Fin N → ℕ) (hsum : (∑ d, a d) = q) (hm : 2*N < m)
    (C : ∀ j, Fin N → Finset (Fin (ν j*q)))
    (hcover : ∀ j p, ∃ d, p ∈ C j d) (dummy : Fin m)
    (j : Fin m) (hj : N ≤ j.val) (p : Fin (24*rowBlocks N q ν j)) :
    rowDestination ν a hsum C hcover dummy j p < j := by
  simp only [rowDestination,dif_pos hj]
  cases h : rowSplit (ν j*q) (activeRowCast N q ν j hj p) with
  | inl i => exact groupedDestination_lower hm j hj (C j) (hcover j) i
  | inr i => exact pairDestination_lower a hsum hm j hj i

structure PairedRouting (m N q : ℕ) (a : Fin N → ℕ) (hsum : (∑ d, a d) = q) where
  size : Fin m → ℕ
  size_pos : ∀ j, 0 < size j
  classes : ∀ j, Fin N → Finset (Fin (size j*q))
  classes_disjoint : ∀ j, Pairwise (fun d e => Disjoint (classes j d) (classes j e))
  classes_cover : ∀ j p, ∃ d, p ∈ classes j d
  classes_card : ∀ j d, (classes j d).card = size j*a d
  place : ((j : Fin m) × Fin (24*rowBlocks N q size j)) ↪ ((j : Fin m) × Fin (size j))
  fan_destination : ∀ j (hj : N ≤ j.val) (i : Fin (12*(size j*q))),
    (place ⟨j,activeRowIndex N q size j hj (.inl i)⟩).1 =
      groupedDestination j (classes j) (classes_cover j) i
  pair_destination : ∀ j (hj : N ≤ j.val) (i : Fin (12*(size j*q))),
    (place ⟨j,activeRowIndex N q size j hj (.inr i)⟩).1 = pairDestination a hsum j i

/-- Complete fan-and-pair slot routing with exact harmonic class cardinalities
and arbitrary sparse occupancy. This is static data, not objective validity or
an online pair bound. -/
theorem exists_paired_routing (m N q n₀ : ℕ) (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (hm : 2*N < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : PairedRouting m N q a hsum, (∀ j, n₀ ≤ D.size j) ∧
      ∀ j, Fintype.card {x // (D.place x).1 = j} < D.size j ∧
        (Fintype.card {x // (D.place x).1 = j} : ℝ)/(D.size j : ℝ) ≤ ε := by
  classical
  obtain ⟨ν,hν,hroute⟩ := exists_sparse_component_routing m n₀ 24 (24*q) hε
  choose C hdis hcover hcard using fun j : Fin m => grouped_block_partition a hsum (ν j)
  let dummy : Fin m := ⟨0,by omega⟩
  let dest := fun x : (j : Fin m) × Fin (24*rowBlocks N q ν j) =>
    rowDestination ν a hsum C hcover dummy x.1 x.2
  obtain ⟨place,hplace,hocc⟩ := hroute (fun j => 24*rowBlocks N q ν j)
    (fun j => N ≤ j.val) dest
    (fun x hx => rowDestination_lower ν a hsum hm C hcover dummy x.1 hx x.2)
    (by intro j hj; simp [rowBlocks,hj,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    (by intro j hj; simp [rowBlocks,hj])
  let D : PairedRouting m N q a hsum := {
    size := ν
    size_pos := fun j => (hν j).2
    classes := C
    classes_disjoint := hdis
    classes_cover := hcover
    classes_card := hcard
    place := place
    fan_destination := by
      intro j hj i
      rw [hplace]
      exact rowDestination_active ν a hsum C hcover dummy j hj (.inl i)
    pair_destination := by
      intro j hj i
      rw [hplace]
      exact rowDestination_active ν a hsum C hcover dummy j hj (.inr i) }
  exact ⟨D,(fun j => (hν j).1),hocc⟩

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.StaticLoads -/
section
/-! Sufficient static occupancy bounds for the exact grouped-family loads.
These lemmas do not construct a family or assume an online estimate. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem static_loads_of_small_counts {n b c : ℕ} {η δ : ℝ}
    (hn : 0 < n) (hη : 0 ≤ η) (hhalf : η ≤ 1/2) (hδ : 2*η ≤ δ)
    (hb : (b : ℝ) ≤ η*n) (hc : (c : ℝ) ≤ η*n) :
    (c : ℝ)/(n-b : ℕ) ≤ δ ∧ (b : ℝ)/n ≤ δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbn : (b : ℝ) < n := by nlinarith
  have hbnN : b ≤ n := (by exact_mod_cast hbn : b < n).le
  have hden : (0 : ℝ) < (n-b : ℕ) := by
    rw [Nat.cast_sub hbnN]
    linarith
  have hδ0 : 0 ≤ δ := by linarith
  constructor
  · apply (div_le_iff₀ hden).mpr
    rw [Nat.cast_sub hbnN]
    calc
      (c : ℝ) ≤ η*n := hc
      _ ≤ (δ/2)*n := mul_le_mul_of_nonneg_right (by linarith) hnR.le
      _ = δ*((n : ℝ)/2) := by ring
      _ ≤ δ*((n : ℝ)-b) := mul_le_mul_of_nonneg_left (by nlinarith) hδ0
  · exact ((div_le_iff₀ hnR).mpr hb).trans (by linarith)

theorem hasLoads_of_total_occupied_bound {m N q r g : ℕ}
    (D : FanBound.GroupedLevelFamily m N q r g) {δ : ℝ} (hδ : 0 < δ)
    (hload : ∀ j : Fin m, N ≤ j.val → ∀ d : Fin N,
      (12*(D.classes j d).card + (D.outside j d).card : ℝ) ≤
        min (δ/2) (1/2) * D.size (FanBound.cyclicPrevious j (d.val+1))) :
    D.HasLoads δ δ := by
  intro j hj d
  have h := hload j hj d
  have hn := D.size_pos (FanBound.cyclicPrevious j (d.val+1))
  have hb : (0 : ℝ) ≤ (D.outside j d).card := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ 12*(D.classes j d).card := by positivity
  have hh := static_loads_of_small_counts
    (c := 12*(D.classes j d).card) hn
    (show 0 ≤ min (δ/2) (1/2) by positivity)
    (min_le_right _ _) (show 2*min (δ/2) (1/2) ≤ δ by
      have := min_le_left (δ/2) (1/2 : ℝ); linarith)
    (show ((D.outside j d).card : ℝ) ≤ _ by linarith)
    (show ((12*(D.classes j d).card : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh

theorem hasLoads_of_level_occupancy {m N q r g : ℕ}
    (D : FanBound.GroupedLevelFamily m N q r g) {δ : ℝ} (hδ : 0 < δ)
    (hload : ∀ ℓ : Fin m,
      (∑ c : Fin r, ((FanBound.levelFanBadClass (D.slot c) ℓ).card : ℝ)) ≤
        min (δ/2) (1/2) * D.size ℓ) :
    D.HasLoads δ δ := by
  classical
  apply hasLoads_of_total_occupied_bound D hδ
  intro j hj d
  let ℓ := FanBound.cyclicPrevious j (d.val+1)
  let a := fun c : Fin r => (FanBound.levelFanBadClass (D.slot c) ℓ).card
  have hout : (D.outside j d).card ≤ ∑ c ∈ univ.erase (D.component j), a c :=
    FanBound.multi_level_outside_roles_card _ D.slot (D.component j) ℓ (D.size_pos ℓ)
  have hsum : (∑ c ∈ univ.erase (D.component j), a c) + a (D.component j) = ∑ c, a c :=
    sum_erase_add _ _ (mem_univ _)
  have hnat : a (D.component j) + (D.outside j d).card ≤ ∑ c, a c := by omega
  have hreal : (a (D.component j) : ℝ) + (D.outside j d).card ≤
      ∑ c, (a c : ℝ) := by exact_mod_cast hnat
  have hcard : (a (D.component j) : ℝ) = 12*(D.classes j d).card :=
    D.bad_class_card j hj d
  rw [hcard] at hreal
  exact hreal.trans (hload ℓ)

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.ComponentSlots -/
section
/-! Finite component indexing for the simultaneous fan/pair row placement. -/
namespace SubmodularSecretary.FanGlue
open Finset

def componentOwner {m : ℕ} (c : Fin (m+m)) : Fin m :=
  Sum.elim id id (finSumFinEquiv.symm c)

def fanComponent {m : ℕ} (j : Fin m) : Fin (m+m) := finSumFinEquiv (.inl j)
def pairComponent {m : ℕ} (j : Fin m) : Fin (m+m) := finSumFinEquiv (.inr j)

@[simp] theorem componentOwner_fan {m : ℕ} (j : Fin m) :
    componentOwner (fanComponent j) = j := by
  simp only [componentOwner,fanComponent,Equiv.symm_apply_apply,Sum.elim_inl,id_eq]

@[simp] theorem componentOwner_pair {m : ℕ} (j : Fin m) :
    componentOwner (pairComponent j) = j := by
  simp only [componentOwner,pairComponent,Equiv.symm_apply_apply,Sum.elim_inr,id_eq]

theorem fanComponent_injective {m : ℕ} : Function.Injective (@fanComponent m) :=
  finSumFinEquiv.injective.comp Sum.inl_injective

def rowComponentEncode {m : ℕ} (M : Fin m → ℕ) :
    ((c : Fin m ⊕ Fin m) × Fin (12*M (Sum.elim id id c))) →
      ((j : Fin m) × Fin (24*M j))
  | ⟨.inl j,i⟩ => ⟨j,(rowSplit (M j)).symm (.inl i)⟩
  | ⟨.inr j,i⟩ => ⟨j,(rowSplit (M j)).symm (.inr i)⟩

theorem rowComponentEncode_injective {m : ℕ} (M : Fin m → ℕ) :
    Function.Injective (rowComponentEncode M) := by
  rintro ⟨c,i⟩ ⟨c',i'⟩ h
  rcases c with j | j <;> rcases c' with k | k
  all_goals
    have hk : j = k := congrArg Sigma.fst h
    subst k
    have he := (rowSplit (M j)).symm.injective (eq_of_heq (Sigma.mk.inj h).2)
    cases he <;> rfl

def finiteComponentEncode {m : ℕ} (M : Fin m → ℕ)
    (x : (c : Fin (m+m)) × Fin (12*M (componentOwner c))) :
    (j : Fin m) × Fin (24*M j) :=
  rowComponentEncode M ⟨finSumFinEquiv.symm x.1,x.2⟩

theorem finiteComponentEncode_injective {m : ℕ} (M : Fin m → ℕ) :
    Function.Injective (finiteComponentEncode M) := by
  rintro ⟨c,i⟩ ⟨c',i'⟩ h
  have he := rowComponentEncode_injective M h
  have hc : c = c' := finSumFinEquiv.symm.injective (congrArg Sigma.fst he)
  subst c'
  have hi : i = i' := eq_of_heq (Sigma.mk.inj he).2
  subst i'
  rfl

theorem finiteComponentEncode_fan {m : ℕ} (M : Fin m → ℕ) (j : Fin m) :
    ∀ i : Fin (12*M (componentOwner (fanComponent j))),
      finiteComponentEncode M ⟨fanComponent j,i⟩ =
        ⟨j,(rowSplit (M j)).symm (.inl
          (Fin.cast (congrArg (fun k => 12*M k) (componentOwner_fan j)) i))⟩ := by
  intro i
  change rowComponentEncode M ⟨finSumFinEquiv.symm (fanComponent j),i⟩ =
    rowComponentEncode M ⟨Sum.inl j,
      Fin.cast (congrArg (fun k => 12*M k) (componentOwner_fan j)) i⟩
  apply congrArg (rowComponentEncode M)
  apply Sigma.ext (finSumFinEquiv.symm_apply_apply (Sum.inl j))
  exact (Fin.heq_ext_iff (congrArg (fun k => 12*M k) (componentOwner_fan j))).mpr rfl


namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

def componentBlocks (c : Fin (m+m)) : ℕ := rowBlocks N q D.size (componentOwner c)-1

theorem rowBlocks_pos (hq : 0 < q) (j : Fin m) : 0 < rowBlocks N q D.size j := by
  unfold rowBlocks
  split
  · exact Nat.mul_pos (D.size_pos j) hq
  · exact Nat.zero_lt_one

theorem componentBlocks_succ (hq : 0 < q) (c : Fin (m+m)) :
    D.componentBlocks c+1 = rowBlocks N q D.size (componentOwner c) :=
  Nat.sub_add_cancel (D.rowBlocks_pos hq _)

def componentIndex (hq : 0 < q)
    (x : (c : Fin (m+m)) × Fin (12*(D.componentBlocks c+1))) :
    (j : Fin m) × Fin (24*rowBlocks N q D.size j) :=
  finiteComponentEncode (rowBlocks N q D.size)
    ⟨x.1,Fin.cast (congrArg (fun n => 12*n) (D.componentBlocks_succ hq x.1)) x.2⟩

theorem componentIndex_injective (hq : 0 < q) :
    Function.Injective (D.componentIndex hq) := by
  apply (finiteComponentEncode_injective (rowBlocks N q D.size)).comp
  exact (Equiv.sigmaCongrRight (fun c =>
    finCongr (congrArg (fun n => 12*n) (D.componentBlocks_succ hq c)))).injective

def componentSlot (hq : 0 < q) (c : Fin (m+m)) (i : Fin (12*(D.componentBlocks c+1))) :
    (j : Fin m) × Fin (D.size j) := D.place (D.componentIndex hq ⟨c,i⟩)

theorem componentSlot_injective (hq : 0 < q) :
    Function.Injective (fun x : (c : Fin (m+m)) × Fin (12*(D.componentBlocks c+1)) =>
      D.componentSlot hq x.1 x.2) :=
  D.place.injective.comp (D.componentIndex_injective hq)

theorem componentSlot_count_le (hq : 0 < q) (ℓ : Fin m) :
    (∑ c : Fin (m+m), (FanBound.levelFanBadClass (D.componentSlot hq c) ℓ).card) ≤
      Fintype.card {x // (D.place x).1 = ℓ} := by
  classical
  rw [slot_count_eq_fiber_card]
  let e : {x : (c : Fin (m+m)) × Fin (12*(D.componentBlocks c+1)) //
      (D.componentSlot hq x.1 x.2).1 = ℓ} ↪ {x // (D.place x).1 = ℓ} := {
    toFun := fun x => ⟨D.componentIndex hq x.val,x.property⟩
    inj' := by
      intro x y h
      apply Subtype.ext
      exact D.componentIndex_injective hq (congrArg Subtype.val h) }
  exact Fintype.card_le_of_embedding e

theorem fan_blocks (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val) :
    D.componentBlocks (fanComponent j)+1 = D.size j*q := by
  rw [D.componentBlocks_succ hq,componentOwner_fan]
  simp [rowBlocks,hj]

theorem pair_blocks (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val) :
    D.componentBlocks (pairComponent j)+1 = D.size j*q := by
  rw [D.componentBlocks_succ hq,componentOwner_pair]
  simp [rowBlocks,hj]

theorem componentSlot_fan_destination (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (12*(D.componentBlocks (fanComponent j)+1))) :
    (D.componentSlot hq (fanComponent j) i).1 =
      groupedDestination j (D.classes j) (D.classes_cover j)
        (Fin.cast (congrArg (fun n => 12*n) (D.fan_blocks hq j hj)) i) := by
  have h := D.fan_destination j hj
    (Fin.cast (congrArg (fun n => 12*n) (D.fan_blocks hq j hj)) i)
  convert h using 1
  congr 2
  simp only [componentSlot,componentIndex,finiteComponentEncode_fan]
  congr 1

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## Transfer.InternalRoleSymmetry -/
section
/-! Internal permutations of a hidden pair group and dummy slots leave the
entire policy history unchanged until the group's good owner arrives. The
oracle premise isolates precisely the pair invisibility fact still needed
when instantiating this lemma in the concrete component layout. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem selectedRoles_mul {n ν : ℕ} (item : Fin ν → Fin n)
    (ρ π : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) :
    selectedRoles item (ρ*π) S = (selectedRoles item π S).image ρ := by
  unfold selectedRoles
  rw [image_image]
  rfl

 theorem image_inter_fixed {ν : ℕ} (ρ : Equiv.Perm (Fin ν)) (T F : Finset (Fin ν))
    (hfix : ∀ r ∈ F, ρ r = r) : T.image ρ ∩ F = T ∩ F := by
  ext r
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨s,hs,he⟩,hr⟩
    have hsr : s = r := ρ.injective (he.trans (hfix r hr).symm)
    subst s
    exact ⟨hs,hr⟩
  · rintro ⟨hr,hF⟩
    exact ⟨⟨r,hr,hfix r hF⟩,hF⟩

/-- This is equality on every query subset of the prefix, hence applies to
policies with arbitrary memory and unlimited arrived-subset queries. -/
theorem roleOracle_internal_congr {n ν : ℕ} (item : Fin ν → Fin n)
    (H : Finset (Fin n) → Finset (Fin ν) → ℝ) (B Q : Finset (Fin ν))
    (U : Finset (Fin n))
    (hH : ∀ S ⊆ U, ∀ T, H S (T ∩ B) = H S (T ∩ (B \ Q)))
    (ρ π : Equiv.Perm (Fin ν)) (hfix : ∀ r ∈ B \ Q, ρ r = r) :
    ∀ S ⊆ U, roleObjective item (fun S T => H S (T ∩ B)) (ρ*π) S =
      roleObjective item (fun S T => H S (T ∩ B)) π S := by
  intro S hS
  unfold roleObjective
  dsimp only
  rw [hH S hS, hH S hS, selectedRoles_mul, image_inter_fixed ρ _ _ hfix]

/-- The accepted prefix is fixed under permutations of the hidden group and
dummies. The later owner's decision is deliberately not constrained here. -/
theorem timed_internal_role_history {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (k : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (item : Fin ν → Fin n) (H : Finset (Fin n) → Finset (Fin ν) → ℝ)
    (B Q : Finset (Fin ν))
    (hH : ∀ S ⊆ history.toFinset, ∀ T, H S (T ∩ B) = H S (T ∩ (B \ Q)))
    (ρ π : Equiv.Perm (Fin ν)) (hfix : ∀ r ∈ B \ Q, ρ r = r) :
    timedRunList P k (roleObjective item (fun S T => H S (T ∩ B)) (ρ*π)) seed times history =
      timedRunList P k (roleObjective item (fun S T => H S (T ∩ B)) π) seed times history := by
  apply timedRunList_congr_on
  exact roleOracle_internal_congr item H B Q history.toFinset hH ρ π hfix

 theorem uniformAverage_perm_left {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    uniformAverage (fun π => f (ρ*π)) = uniformAverage f :=
  uniformAverage_equiv (Equiv.mulLeft ρ) f

 theorem uniformAverage_symmetrize_left {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [Nonempty γ] (internal : γ → Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    uniformAverage (fun π => uniformAverage (fun ρ => f (internal ρ*π))) = uniformAverage f := by
  rw [uniformAverage_comm]
  simp only [uniformAverage_perm_left, uniformAverage_const]

end SubmodularSecretary.Transfer
end

/-! ## Transfer.AdaptivePairSampling -/
section
/-! Symmetrization turns the fixed-set internal pair law into a bound for
policy-dependent prefix sets. Owner acceptance may depend on the full sample. -/
namespace SubmodularSecretary.Transfer
open Finset

/-- A selected set may depend on the outer role permutation, provided it is
unchanged by permutations that fix every other bad role. -/
theorem adaptive_pair_sampling {ν : ℕ} (B Q : Finset (Fin ν)) (hQ : Q.Nonempty)
    (S : Equiv.Perm (Fin ν) → Finset (Fin ν)) (accept : Equiv.Perm (Fin ν) → ℝ)
    (ha : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1)
    (hinvariant : ∀ ρ π, (∀ r ∈ B \ Q, ρ r = r) → S (ρ*π) = S π) :
    permutationAverage (fun π => accept π*((S π).card/(ν : ℝ) -
      ((Q.image π.symm ∩ S π).card : ℝ)/Q.card)) ≤
      (B.card : ℝ)/ν+1/Real.sqrt (Q.card : ℝ) := by
  obtain ⟨p,twist,hfix,hlaw⟩ := exists_pair_pool_sampling B Q hQ
  have h (π : Equiv.Perm (Fin ν)) := hlaw π (S π) (fun ρ => accept (twist ρ*π))
    (fun ρ => ha (twist ρ*π))
  have hh := uniformAverage_mono h
  change uniformAverage (fun π => uniformAverage (fun ρ : Equiv.Perm (Fin p) =>
    accept (twist ρ*π)*((S π).card/(ν : ℝ)-
      ((Q.image (twist ρ*π).symm ∩ S π).card : ℝ)/Q.card))) ≤
    uniformAverage (fun _ : Equiv.Perm (Fin ν) => (B.card : ℝ)/ν+1/Real.sqrt (Q.card : ℝ)) at hh
  have he : (fun π => uniformAverage (fun ρ : Equiv.Perm (Fin p) =>
    accept (twist ρ*π)*((S π).card/(ν : ℝ)-
      ((Q.image (twist ρ*π).symm ∩ S π).card : ℝ)/Q.card))) =
    (fun π => uniformAverage (fun ρ : Equiv.Perm (Fin p) =>
      accept (twist ρ*π)*((S (twist ρ*π)).card/(ν : ℝ)-
        ((Q.image (twist ρ*π).symm ∩ S (twist ρ*π)).card : ℝ)/Q.card))) := by
    funext π
    congr 1
    funext ρ
    rw [hinvariant (twist ρ) π (hfix ρ)]
  rw [he, uniformAverage_symmetrize_left twist (fun π => accept π*((S π).card/(ν : ℝ) -
    ((Q.image π.symm ∩ S π).card : ℝ)/Q.card)), uniformAverage_const] at hh
  exact hh

noncomputable def prefixAcceptedSlots {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (k : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (item : Fin ν → Fin n) (f : Objective n) : Finset (Fin ν) :=
  univ.filter (fun i => item i ∈ (timedRunList P k f seed times history).accepted)

/-- A fully adaptive pair estimate for the actual policy's accepted prefix.
The only construction premise is deletion of Q in all arrived-subset queries
before the owner. No independence of the owner's decision is required. -/
theorem timed_pair_sampling {Ω : Type} {n ν : ℕ} (P : TimedPolicy Ω n)
    (k : ℕ) (seed : Ω) (times : Fin n → ℝ) (history : List (Fin n))
    (item : Fin ν → Fin n) (H : Finset (Fin n) → Finset (Fin ν) → ℝ)
    (B Q : Finset (Fin ν)) (hQ : Q.Nonempty)
    (hH : ∀ S ⊆ history.toFinset, ∀ T, H S (T ∩ B) = H S (T ∩ (B \ Q)))
    (accept : Equiv.Perm (Fin ν) → ℝ) (ha : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1) :
    let F := roleObjective item (fun S T => H S (T ∩ B))
    let S := fun π => prefixAcceptedSlots P k seed times history item (F π)
    permutationAverage (fun π => accept π*((S π).card/(ν : ℝ) -
      ((Q.image π.symm ∩ S π).card : ℝ)/Q.card)) ≤
      (B.card : ℝ)/ν+1/Real.sqrt (Q.card : ℝ) := by
  apply adaptive_pair_sampling B Q hQ _ accept ha
  intro ρ π hfix
  unfold prefixAcceptedSlots
  rw [timed_internal_role_history P k seed times history item H B Q hH ρ π hfix]

end SubmodularSecretary.Transfer
end


/-! ## FanGlue.PairOracle -/
section
/-! An exact role-oracle presentation for arbitrary sums of carried components,
and deletion of a parallel-pair group whose good owners have not arrived.
This is a local supporting result, not the summed RawPairBound. -/
namespace SubmodularSecretary.FanGlue
open Finset

noncomputable def localFanAtoms {R n ν : ℕ}
    (base : FanBound.FanEdge R → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (S : Finset (Fin n)) (T : Finset (Fin ν)) : Finset (FanBound.FanEdge R) := by
  classical
  exact univ.filter (Sum.elim (fun i => base (.inl i) ∈ S)
    (fun i => if i ∈ B then role i ∈ T else base (.inr i) ∈ S))

theorem selectedRoles_mem {n ν : ℕ} (item : Fin ν → Fin n)
    (ρ : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) (r : Fin ν) :
    r ∈ Transfer.selectedRoles item ρ S ↔ item (ρ.symm r) ∈ S := by
  classical
  simp only [Transfer.selectedRoles, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [← he, ρ.symm_apply_apply]
    exact hi
  · intro h
    exact ⟨ρ.symm r,h,ρ.apply_symm_apply r⟩

theorem partial_atoms_eq_local {R n ν : ℕ}
    (base : FanBound.FanEdge R → Fin n) (item : Fin ν → Fin n)
    (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (ρ : Equiv.Perm (Fin ν)) (S : Finset (Fin n)) :
    FanBound.fanCarriedAtoms (FanBound.fanPartialRoleCarrier base item B role ρ) S =
      localFanAtoms base B role S (Transfer.selectedRoles item ρ S) := by
  classical
  ext e
  simp only [FanBound.fanCarriedAtoms,localFanAtoms,mem_filter,mem_univ,true_and]
  cases e with
  | inl i => rfl
  | inr i =>
    by_cases hi : i ∈ B <;>
      simp [FanBound.fanPartialRoleCarrier,hi,selectedRoles_mem]

theorem localFanAtoms_support {R n ν : ℕ}
    (base : FanBound.FanEdge R → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (S : Finset (Fin n)) (T O : Finset (Fin ν))
    (hsupport : ∀ i ∈ B, role i ∈ O) :
    localFanAtoms base B role S T = localFanAtoms base B role S (T ∩ O) := by
  classical
  ext e
  cases e with
  | inl i => simp [localFanAtoms]
  | inr i =>
    by_cases hi : i ∈ B
    · simp [localFanAtoms,hi,hsupport i hi]
    · simp [localFanAtoms,hi]

noncomputable def parallelPairValue {R : ℕ} (A : Finset (FanBound.FanEdge R)) : ℝ := by
  classical
  exact ∑ i : Fin R, if Sum.inl i ∈ A ∧ Sum.inr i ∉ A then 1 else 0

theorem parallelPairValue_local_delete {R n ν : ℕ}
    (base : FanBound.FanEdge R → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (S : Finset (Fin n)) (T Q : Finset (Fin ν))
    (hhidden : ∀ i ∈ B, role i ∈ Q → base (.inl i) ∉ S) :
    parallelPairValue (localFanAtoms base B role S T) =
      parallelPairValue (localFanAtoms base B role S (T \ Q)) := by
  classical
  unfold parallelPairValue
  apply sum_congr rfl
  intro i _
  by_cases hg : base (.inl i) ∈ S
  · by_cases hi : i ∈ B
    · have hq : role i ∉ Q := fun hq => hhidden i hi hq hg
      simp [localFanAtoms,hg,hi,hq]
    · simp [localFanAtoms,hg,hi]
  · simp [localFanAtoms,hg]

theorem localFanAtoms_delete_disjoint {R n ν : ℕ}
    (base : FanBound.FanEdge R → Fin n) (B : Finset (Fin R)) (role : Fin R → Fin ν)
    (S : Finset (Fin n)) (T Q : Finset (Fin ν))
    (hdis : ∀ i ∈ B, role i ∉ Q) :
    localFanAtoms base B role S T = localFanAtoms base B role S (T \ Q) := by
  classical
  ext e
  cases e with
  | inl i => simp [localFanAtoms]
  | inr i =>
    by_cases hi : i ∈ B
    · simp [localFanAtoms,hi,hdis i hi]
    · simp [localFanAtoms,hi]

noncomputable def localFanSupport {ι : Type*} [Fintype ι] {ν : ℕ}
    (R : ι → ℕ) (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν) :
    Finset (Fin ν) := by
  classical
  exact univ.biUnion (fun c => (B c).image (role c))

noncomputable def localFanOracle {ι : Type*} [Fintype ι] {n ν : ℕ}
    (R : ι → ℕ) (base : ∀ c, FanBound.FanEdge (R c) → Fin n)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν)
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective n) (S : Finset (Fin n)) (T : Finset (Fin ν)) : ℝ :=
  fixed S + ∑ c, w c * value c (localFanAtoms (base c) (B c) (role c) S T)

theorem localFanOracle_support {ι : Type*} [Fintype ι] {n ν : ℕ}
    (R : ι → ℕ) (base : ∀ c, FanBound.FanEdge (R c) → Fin n)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν)
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective n) (S : Finset (Fin n)) (T : Finset (Fin ν)) :
    localFanOracle R base B role value w fixed S T =
      localFanOracle R base B role value w fixed S (T ∩ localFanSupport R B role) := by
  classical
  unfold localFanOracle
  congr 1
  apply sum_congr rfl
  intro c _
  rw [localFanAtoms_support (base c) (B c) (role c) S T (localFanSupport R B role)]
  intro i hi
  exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨i,hi,rfl⟩⟩

theorem partial_objective_eq_role {ι : Type*} [Fintype ι] {n ν : ℕ}
    (R : ι → ℕ) (base : ∀ c, FanBound.FanEdge (R c) → Fin n)
    (item : Fin ν → Fin n)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν)
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective n) (ρ : Equiv.Perm (Fin ν)) :
    (fun S => fixed S + ∑ c, w c * value c (FanBound.fanCarriedAtoms
      (FanBound.fanPartialRoleCarrier (base c) item (B c) (role c) ρ) S)) =
    Transfer.roleObjective item (fun S T =>
      localFanOracle R base B role value w fixed S (T ∩ localFanSupport R B role)) ρ := by
  funext S
  simp_rw [partial_atoms_eq_local]
  exact localFanOracle_support R base B role value w fixed S _

theorem localFanOracle_pair_delete {ι : Type*} [Fintype ι] {n ν : ℕ}
    (R : ι → ℕ) (base : ∀ c, FanBound.FanEdge (R c) → Fin n)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν)
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective n) (target : ι)
    (hpair : value target = parallelPairValue)
    (S : Finset (Fin n)) (T Q : Finset (Fin ν))
    (hhidden : ∀ i ∈ B target, role target i ∈ Q → base target (.inl i) ∉ S)
    (hother : ∀ c, c ≠ target → ∀ i ∈ B c, role c i ∉ Q) :
    localFanOracle R base B role value w fixed S T =
      localFanOracle R base B role value w fixed S (T \ Q) := by
  classical
  unfold localFanOracle
  congr 1
  apply sum_congr rfl
  intro c _
  by_cases hc : c = target
  · subst c
    rw [hpair,parallelPairValue_local_delete _ _ _ _ _ _ hhidden]
  · rw [localFanAtoms_delete_disjoint _ _ _ _ _ _ (hother c hc)]

/-- The accepted prefix may adapt to the full oracle; the owner's later
decision may depend on the entire permutation. -/
theorem timed_partial_pair_sampling {ι : Type*} {Ω : Type} [Fintype ι] {n ν : ℕ}
    (R : ι → ℕ) (base : ∀ c, FanBound.FanEdge (R c) → Fin n)
    (item : Fin ν → Fin n)
    (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν)
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective n) (target : ι)
    (hpair : value target = parallelPairValue)
    (P : TimedPolicy Ω n) (k : ℕ) (seed : Ω) (times : Fin n → ℝ)
    (history : List (Fin n)) (Q : Finset (Fin ν)) (hQ : Q.Nonempty)
    (hhidden : ∀ i ∈ B target, role target i ∈ Q →
      base target (.inl i) ∉ history.toFinset)
    (hother : ∀ c, c ≠ target → ∀ i ∈ B c, role c i ∉ Q)
    (accept : Equiv.Perm (Fin ν) → ℝ) (ha : ∀ ρ, 0 ≤ accept ρ ∧ accept ρ ≤ 1) :
    let F := fun ρ S => fixed S + ∑ c, w c * value c (FanBound.fanCarriedAtoms
      (FanBound.fanPartialRoleCarrier (base c) item (B c) (role c) ρ) S)
    let A := fun ρ => Transfer.prefixAcceptedSlots P k seed times history item (F ρ)
    permutationAverage (fun ρ => accept ρ *
      ((A ρ).card/(ν : ℝ) - ((Q.image ρ.symm ∩ A ρ).card : ℝ)/Q.card)) ≤
      ((localFanSupport R B role).card : ℝ)/ν + 1/Real.sqrt (Q.card : ℝ) := by
  classical
  dsimp only
  simp_rw [partial_objective_eq_role R base item B role value w fixed]
  apply Transfer.timed_pair_sampling P k seed times history item
    (localFanOracle R base B role value w fixed) (localFanSupport R B role) Q hQ
  · intro S hS T
    have he : (T ∩ localFanSupport R B role) \ Q =
        T ∩ (localFanSupport R B role \ Q) := by
      ext r
      simp only [mem_sdiff,mem_inter,and_assoc]
    rw [← he]
    apply localFanOracle_pair_delete R base B role value w fixed target hpair
    · intro i hi hq hs
      exact hhidden i hi hq (hS hs)
    · exact hother
  · exact ha

theorem localFanSupport_card_le {ι : Type*} [Fintype ι] {ν : ℕ}
    (R : ι → ℕ) (B : ∀ c, Finset (Fin (R c))) (role : ∀ c, Fin (R c) → Fin ν) :
    (localFanSupport R B role).card ≤ ∑ c, (B c).card := by
  classical
  exact (card_biUnion_le).trans (sum_le_sum (fun _ _ => card_image_le))

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PairSampling -/
section
/-! Pair sampling for the actual common multilevel objective. Global slot
injectivity supplies separation from all other components, whose value functions
remain arbitrary. The local bound still needs summation in a concrete family. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem level_role_group_no_other {ι : Type*} {m : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hs : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) (A : Finset (Fin (R target)))
    (c : ι) (hc : c ≠ target) (i : Fin (R c))
    (hi : i ∈ FanBound.levelFanBadClass (slot c) ℓ) :
    FanBound.levelFanRole (slot c) ℓ hν i ∉
      (A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
        (FanBound.levelFanRole (slot target) ℓ hν) := by
  classical
  intro hq
  obtain ⟨a,ha,he⟩ := mem_image.mp hq
  have hslot : slot c i = slot target a := by
    rw [FanBound.level_fan_role_match (slot c) ℓ hν i hi,
      FanBound.level_fan_role_match (slot target) ℓ hν a (mem_inter.mp ha).2,he]
  have heq : (⟨c,i⟩ : (c : ι) × Fin (R c)) = ⟨target,a⟩ := hs hslot
  exact hc (congrArg Sigma.fst heq)

theorem level_role_group_preimage {ι : Type*} {m : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hs : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) (A : Finset (Fin (R target)))
    (i : Fin (R target)) (hi : i ∈ FanBound.levelFanBadClass (slot target) ℓ)
    (hq : FanBound.levelFanRole (slot target) ℓ hν i ∈
      (A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
        (FanBound.levelFanRole (slot target) ℓ hν)) : i ∈ A := by
  classical
  obtain ⟨a,ha,he⟩ := mem_image.mp hq
  have hslot : slot target a = slot target i := by
    rw [FanBound.level_fan_role_match (slot target) ℓ hν a (mem_inter.mp ha).2,
      FanBound.level_fan_role_match (slot target) ℓ hν i hi,he]
  have hai : a = i := eq_of_heq (Sigma.mk.inj (hs hslot)).2
  exact hai ▸ (mem_inter.mp ha).1

theorem multi_level_objective_eq_role {ι : Type*} [Fintype ι] {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective g)
    (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (ρ : Equiv.Perm (Fin (ν ℓ))) :
    FanBound.multiLevelFanObjective R ν good item slot value w fixed (Function.update π ℓ ρ) =
      Transfer.roleObjective (fun i => item ⟨ℓ,i⟩) (fun S T =>
        localFanOracle R (fun c => FanBound.multiLevelFanCarrier ν (good c) item (slot c) π)
          (fun c => FanBound.levelFanBadClass (slot c) ℓ)
          (fun c => FanBound.levelFanRole (slot c) ℓ hν) value w fixed S
          (T ∩ localFanSupport R (fun c => FanBound.levelFanBadClass (slot c) ℓ)
            (fun c => FanBound.levelFanRole (slot c) ℓ hν))) ρ := by
  unfold FanBound.multiLevelFanObjective
  simp_rw [FanBound.multi_level_carrier_coordinate ν _ item _ π ℓ hν ρ]
  exact partial_objective_eq_role _ _ _ _ _ _ _ _ _

/-- A genuine pair component in the full multilevel objective satisfies the
adaptive prefix bound. The entire oracle is used, including all fan components;
the future acceptance coefficient is unrestricted within [0,1]. -/
theorem timed_multilevel_pair_sampling {ι : Type*} [Fintype ι] {Ω : Type} {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hs : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective g) (target : ι)
    (hpair : value target = parallelPairValue)
    (π : ∀ j, Equiv.Perm (Fin (ν j))) (ℓ : Fin m) (hν : 0 < ν ℓ)
    (A : Finset (Fin (R target)))
    (hA : (A ∩ FanBound.levelFanBadClass (slot target) ℓ).Nonempty)
    (owner : Fin g) (hgood : ∀ i ∈ A, good target i = owner)
    (P : TimedPolicy Ω g) (k : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (history : List (Fin g)) (howner : owner ∉ history.toFinset)
    (accept : Equiv.Perm (Fin (ν ℓ)) → ℝ) (ha : ∀ ρ, 0 ≤ accept ρ ∧ accept ρ ≤ 1) :
    let Q := (A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
      (FanBound.levelFanRole (slot target) ℓ hν)
    let F := fun ρ => FanBound.multiLevelFanObjective R ν good item slot value w fixed
      (Function.update π ℓ ρ)
    let selected := fun ρ => Transfer.prefixAcceptedSlots P k seed times history
      (fun i => item ⟨ℓ,i⟩) (F ρ)
    permutationAverage (fun ρ => accept ρ *
      ((selected ρ).card/(ν ℓ : ℝ) - ((Q.image ρ.symm ∩ selected ρ).card : ℝ)/Q.card)) ≤
      ((localFanSupport R (fun c => FanBound.levelFanBadClass (slot c) ℓ)
        (fun c => FanBound.levelFanRole (slot c) ℓ hν)).card : ℝ)/(ν ℓ : ℝ) +
        1/Real.sqrt (Q.card : ℝ) := by
  classical
  dsimp only
  simp_rw [multi_level_objective_eq_role R ν good item slot value w fixed π ℓ hν]
  apply Transfer.timed_pair_sampling P k seed times history (fun i => item ⟨ℓ,i⟩)
    (localFanOracle R (fun c => FanBound.multiLevelFanCarrier ν (good c) item (slot c) π)
      (fun c => FanBound.levelFanBadClass (slot c) ℓ)
      (fun c => FanBound.levelFanRole (slot c) ℓ hν) value w fixed)
    (localFanSupport R (fun c => FanBound.levelFanBadClass (slot c) ℓ)
      (fun c => FanBound.levelFanRole (slot c) ℓ hν))
    ((A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
      (FanBound.levelFanRole (slot target) ℓ hν)) (hA.image _)
  · intro S hS T
    rw [← inter_sdiff_assoc]
    apply localFanOracle_pair_delete _ _ _ _ _ _ _ target hpair
    · intro i hi hq hmem
      change good target i ∈ S at hmem
      rw [hgood i (level_role_group_preimage R ν slot hs target ℓ hν A i hi hq)] at hmem
      exact howner (hS hmem)
    · exact level_role_group_no_other R ν slot hs target ℓ hν A
  · exact ha

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PairPrecision -/
section
/-! Common integer multiplicities can satisfy the exact harmonic proportions
and a requested pair-sampling precision simultaneously. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem grouped_token_counts_precise (N Q Y : ℕ) (hN : 0 < N) :
    ∃ q : ℕ, ∃ a : Fin N → ℕ, Q ≤ q ∧ 0 < q ∧
      (∀ d, 0 < a d) ∧ (∑ d, a d) = q ∧
      (∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d) ∧
      ∀ d, Y^2 ≤ 12*a d := by
  obtain ⟨q₀,a₀,hQ,hq₀,ha₀,hsum,hfrac⟩ := grouped_token_counts N Q hN
  let T := Y^2+1
  let q := q₀*T
  let a := fun d => a₀ d*T
  have hT : 0 < T := by dsimp [T]; omega
  have hq : 0 < q := Nat.mul_pos hq₀ hT
  refine ⟨q,a,hQ.trans (Nat.le_mul_of_pos_right q₀ hT),hq,
    (fun d => Nat.mul_pos (ha₀ d) hT),?_,?_,?_⟩
  · simp only [a,← sum_mul,hsum,q]
  · intro d
    dsimp [a,q]
    rw [Nat.cast_mul,Nat.cast_mul,← hfrac]
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    have hq₀' : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
    field_simp
  · intro d
    have hmul : T ≤ a d := Nat.le_mul_of_pos_left T (ha₀ d)
    have hY : Y^2 ≤ T := by dsimp [T]; omega
    exact (hY.trans hmul).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem pairGroup_sampling_error {N q n Y : ℕ} (a : Fin N → ℕ)
    (hsum : (∑ d, a d) = q) (hY : 0 < Y)
    (hlarge : ∀ d, Y^2 ≤ 12*a d) (i : Fin n) (d : Fin N) :
    1/Real.sqrt ((pairGroup a hsum i d).card : ℝ) ≤ 1/(Y : ℝ) := by
  rw [pairGroup_card]
  have hs : (Y : ℝ) ≤ Real.sqrt ((12*a d : ℕ) : ℝ) := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    exact_mod_cast hlarge d
  exact one_div_le_one_div_of_le (by exact_mod_cast hY) hs

theorem level_role_group_card {ι : Type*} {m : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hs : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (target : ι) (ℓ : Fin m) (hν : 0 < ν ℓ) (A : Finset (Fin (R target)))
    (hA : A ⊆ FanBound.levelFanBadClass (slot target) ℓ) :
    ((A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
      (FanBound.levelFanRole (slot target) ℓ hν)).card = A.card := by
  classical
  rw [inter_eq_left.mpr hA]
  apply card_image_iff.mpr
  have hslot : Function.Injective (slot target) := by
    intro i j h
    exact eq_of_heq (Sigma.mk.inj (hs h)).2
  exact (FanBound.level_fan_role_injOn (slot target) hslot ℓ hν).mono hA

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyData -/
section
/-! An actual grouped-family record from the simultaneous placement. Values
are fans and parallel-pair sums, with half weights at active levels and modular
early levels. Validity and RawPairBound are separate obligations. -/
namespace SubmodularSecretary.FanGlue
open Finset

def isFanComponent {m : ℕ} (c : Fin (m+m)) : Bool :=
  match finSumFinEquiv.symm c with
  | .inl _ => true
  | .inr _ => false

@[simp] theorem isFanComponent_fan {m : ℕ} (j : Fin m) :
    isFanComponent (fanComponent j) = true := by
  simp only [isFanComponent,fanComponent,Equiv.symm_apply_apply]

@[simp] theorem isFanComponent_pair {m : ℕ} (j : Fin m) :
    isFanComponent (pairComponent j) = false := by
  simp only [isFanComponent,pairComponent,Equiv.symm_apply_apply]

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

def groundSize : ℕ := ∑ j, D.size j

noncomputable def familyItem : ((j : Fin m) × Fin (D.size j)) ≃ Fin D.groundSize :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sigma]
    calc
      (∑ j, Fintype.card (Fin (D.size j))) = ∑ j, D.size j := by
        apply sum_congr rfl
        intro j _
        exact Fintype.card_fin _
      _ = Fintype.card (Fin D.groundSize) := (Fintype.card_fin _).symm)

theorem groundSize_pos (hm : 0 < m) : 0 < D.groundSize :=
  (D.size_pos ⟨0,hm⟩).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))

theorem componentBlocks_active (hq : 0 < q) (c : Fin (m+m))
    (hc : N ≤ (componentOwner c).val) :
    D.componentBlocks c+1 = D.size (componentOwner c)*q := by
  rw [D.componentBlocks_succ hq]
  simp [rowBlocks,hc]

noncomputable def familyGood (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (c : Fin (m+m)) (i : Fin (12*(D.componentBlocks c+1))) : Fin D.groundSize :=
  if hc : N ≤ (componentOwner c).val then
    if isFanComponent c then
      D.familyItem ⟨componentOwner c,FanBound.spokeOwner (τ (componentOwner c))
        (Fin.cast (D.componentBlocks_active hq c hc) (FanBound.groupOf i))⟩
    else D.familyItem ⟨componentOwner c,pairOwner a hsum
      (Fin.cast (congrArg (fun n => 12*n) (D.componentBlocks_active hq c hc)) i)⟩
  else D.familyItem ⟨componentOwner c,⟨0,D.size_pos _⟩⟩

noncomputable def familyValue (c : Fin (m+m)) :
    Finset (FanBound.FanEdge (12*(D.componentBlocks c+1))) → ℝ :=
  if isFanComponent c then FanBound.fanValue else parallelPairValue

noncomputable def familyWeight (c : Fin (m+m)) : ℝ :=
  if N ≤ (componentOwner c).val then 1/(24*(D.size (componentOwner c)*q : ℝ)) else 0

noncomputable def familyFixed : Objective D.groundSize := by
  classical
  exact fun X => ∑ j : Fin m, if j.val < N then
    ((univ.filter (fun i : Fin (D.size j) => D.familyItem ⟨j,i⟩ ∈ X)).card : ℝ)/D.size j else 0

theorem classes_fraction (hq : 0 < q)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d) (j : Fin m) (d : Fin N) :
    ((D.classes j d).card : ℝ)/(D.size j*q : ℕ) = FanBound.harmonicWeight N d := by
  rw [D.classes_card,Nat.cast_mul,Nat.cast_mul,← hfrac]
  have hn : (D.size j : ℝ) ≠ 0 := by exact_mod_cast (D.size_pos j).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

theorem componentSlot_classes (hq : 0 < q) (hm : 2*N < m)
    (j : Fin m) (hj : N ≤ j.val) (d : Fin N) :
    FanBound.levelFanBadClass (D.componentSlot hq (fanComponent j))
      (FanBound.cyclicPrevious j (d.val+1)) =
    FanBound.groupVertices (univ.filter (fun p =>
      Fin.cast (D.fan_blocks hq j hj) p ∈ D.classes j d)) := by
  classical
  ext i
  simp only [FanBound.levelFanBadClass,FanBound.groupVertices,mem_filter,mem_univ,true_and]
  rw [D.componentSlot_fan_destination hq j hj,
    groupedDestination_eq_iff hm j hj (D.classes j) (D.classes_cover j) (D.classes_disjoint j)]
  have he : FanBound.groupOf
      (Fin.cast (congrArg (fun n => 12*n) (D.fan_blocks hq j hj)) i) =
      Fin.cast (D.fan_blocks hq j hj) (FanBound.groupOf i) := by
    apply Fin.ext
    rfl
  rw [he]

theorem outside_lt (hq : 0 < q)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (c : Fin (m+m)) (ℓ : Fin m) :
    (FanBound.multiLevelOutsideRoles (fun c => 12*(D.componentBlocks c+1))
      (D.componentSlot hq) c ℓ (D.size_pos ℓ)).card < D.size ℓ := by
  classical
  have hout := FanBound.multi_level_outside_roles_card
    (fun c => 12*(D.componentBlocks c+1)) (D.componentSlot hq) c ℓ (D.size_pos ℓ)
  have hsum : (∑ c' ∈ univ.erase c,
      (FanBound.levelFanBadClass (D.componentSlot hq c') ℓ).card) ≤
      ∑ c', (FanBound.levelFanBadClass (D.componentSlot hq c') ℓ).card :=
    sum_le_sum_of_subset (erase_subset _ _)
  exact (hout.trans (hsum.trans (D.componentSlot_count_le hq ℓ))).trans_lt (hocc ℓ)

noncomputable def toFamily (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ) :
    FanBound.GroupedLevelFamily m N q (m+m) D.groundSize where
  size := D.size
  size_pos := D.size_pos
  blocks := D.componentBlocks
  component := fanComponent
  component_injective := fanComponent_injective
  item := D.familyItem
  item_injective := D.familyItem.injective
  slot := D.componentSlot hq
  slot_injective := D.componentSlot_injective hq
  good := D.familyGood hq
  value := D.familyValue
  weight := D.familyWeight
  fixed := D.familyFixed
  fan_blocks := D.fan_blocks hq
  fan_value := by intro j _; simp [familyValue]
  fan_weight := by intro j hj; simp [familyWeight,hj]
  fan_good := by
    intro τ j hj i
    simp only [familyGood,componentOwner_fan,dif_pos hj,isFanComponent_fan,ite_true]
    have he : (⟨componentOwner (fanComponent j),
        Fin.cast (D.componentBlocks_active hq (fanComponent j) (by simpa using hj))
          (FanBound.groupOf i)⟩ : (j : Fin m) × Fin (D.size j*q)) =
        ⟨j,Fin.cast (D.fan_blocks hq j hj) (FanBound.groupOf i)⟩ := by
      apply Sigma.ext (componentOwner_fan j)
      exact (Fin.heq_ext_iff (congrArg (fun j => D.size j*q) (componentOwner_fan j))).mpr rfl
    exact congrArg (fun x : (j : Fin m) × Fin (D.size j*q) =>
      D.familyItem ⟨x.1,FanBound.spokeOwner (τ x.1) x.2⟩) he
  classes := D.classes
  classes_disjoint := fun j _ => D.classes_disjoint j
  classes_cover := fun j _ => D.classes_cover j
  classes_fraction := fun j _ => D.classes_fraction hq hfrac j
  classes_slots := D.componentSlot_classes hq hm
  outside_lt := fun j _ d => D.outside_lt hq hocc _ _

theorem toFamily_hasLoads (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ ℓ, (Fintype.card {x // (D.place x).1 = ℓ} : ℝ)/(D.size ℓ : ℝ) ≤
      min (δ/2) (1/2)) : (D.toFamily hq hm hfrac hocc).HasLoads δ δ := by
  apply hasLoads_of_level_occupancy _ hδ
  intro ℓ
  have hc : (∑ c : Fin (m+m), ((FanBound.levelFanBadClass
      (D.componentSlot hq c) ℓ).card : ℝ)) ≤
      (Fintype.card {x // (D.place x).1 = ℓ} : ℝ) := by
    exact_mod_cast D.componentSlot_count_le hq ℓ
  exact hc.trans ((div_le_iff₀ (by exact_mod_cast D.size_pos ℓ : (0 : ℝ) < D.size ℓ)).mp (hsmall ℓ))

end PairedRouting

/-- Existence of the complete static grouped-family record with fans, pairs,
and modular early levels and with the exact requested loads. This is only the
static part of TransferGroupedConstruction: objective validity, optimum bounds,
and RawPairBound are not claimed here. -/
theorem exists_grouped_family_static (m N n₀ Q : ℕ) (hN : 0 < N) (hm : 2*N < m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q g : ℕ, ∃ D : FanBound.GroupedLevelFamily m N q (m+m) g,
      Q ≤ q ∧ 0 < q ∧ 0 < g ∧ (∀ j, n₀ ≤ D.size j) ∧ D.HasLoads δ δ := by
  obtain ⟨q,a,hQ,hq,ha,hsum,hfrac⟩ := grouped_token_counts N Q hN
  obtain ⟨R,hsize,hocc⟩ := exists_paired_routing m N q n₀ a hsum hm
    (show 0 < min (δ/2) (1/2 : ℝ) by positivity)
  let D := R.toFamily hq hm hfrac (fun ℓ => (hocc ℓ).1)
  exact ⟨q,R.groundSize,D,hQ,hq,R.groundSize_pos (by omega),hsize,
    R.toFamily_hasLoads hq hm hfrac (fun ℓ => (hocc ℓ).1) hδ (fun ℓ => (hocc ℓ).2)⟩

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPair -/
section
/-! The constructed pair components have exactly the routed owner/distance
groups required by the common-prior sampling argument. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem finiteComponentEncode_pair {m : ℕ} (M : Fin m → ℕ) (j : Fin m) :
    ∀ i : Fin (12*M (componentOwner (pairComponent j))),
      finiteComponentEncode M ⟨pairComponent j,i⟩ =
        ⟨j,(rowSplit (M j)).symm (.inr
          (Fin.cast (congrArg (fun k => 12*M k) (componentOwner_pair j)) i))⟩ := by
  intro i
  change rowComponentEncode M ⟨finSumFinEquiv.symm (pairComponent j),i⟩ =
    rowComponentEncode M ⟨Sum.inr j,
      Fin.cast (congrArg (fun k => 12*M k) (componentOwner_pair j)) i⟩
  apply congrArg (rowComponentEncode M)
  apply Sigma.ext (finSumFinEquiv.symm_apply_apply (Sum.inr j))
  exact (Fin.heq_ext_iff (congrArg (fun k => 12*M k) (componentOwner_pair j))).mpr rfl

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem componentSlot_pair_destination (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (12*(D.componentBlocks (pairComponent j)+1))) :
    (D.componentSlot hq (pairComponent j) i).1 =
      pairDestination a hsum j
        (Fin.cast (congrArg (fun n => 12*n) (D.pair_blocks hq j hj)) i) := by
  have h := D.pair_destination j hj
    (Fin.cast (congrArg (fun n => 12*n) (D.pair_blocks hq j hj)) i)
  convert h using 1
  congr 2
  simp only [componentSlot,componentIndex,finiteComponentEncode_pair]
  congr 1
  apply congrArg (fun x : Fin (24*rowBlocks N q D.size j) =>
    (⟨j,x⟩ : (k : Fin m) × Fin (24*rowBlocks N q D.size k)))
  apply Fin.ext
  change 12*rowBlocks N q D.size j+i.val = 12*(D.size j*q)+i.val
  simp [rowBlocks,hj]

theorem familyGood_pair (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (12*(D.componentBlocks (pairComponent j)+1))) :
    D.familyGood hq τ (pairComponent j) i =
      D.familyItem ⟨j,pairOwner a hsum
        (Fin.cast (congrArg (fun n => 12*n) (D.pair_blocks hq j hj)) i)⟩ := by
  simp only [familyGood,componentOwner_pair,dif_pos hj,isFanComponent_pair,
    Bool.false_eq_true,ite_false]
  have he : (⟨componentOwner (pairComponent j),
      Fin.cast (congrArg (fun n => 12*n)
        (D.componentBlocks_active hq (pairComponent j) (by simpa using hj))) i⟩ :
      (j : Fin m) × Fin (12*(D.size j*q))) =
      ⟨j,Fin.cast (congrArg (fun n => 12*n) (D.pair_blocks hq j hj)) i⟩ := by
    apply Sigma.ext (componentOwner_pair j)
    exact (Fin.heq_ext_iff (congrArg (fun j => 12*(D.size j*q)) (componentOwner_pair j))).mpr rfl
  exact congrArg (fun x : (j : Fin m) × Fin (12*(D.size j*q)) =>
    D.familyItem ⟨x.1,pairOwner a hsum x.2⟩) he

theorem familyValue_pair (j : Fin m) :
    D.familyValue (pairComponent j) = parallelPairValue := by
  simp [familyValue]

noncomputable def familyPairGroup (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N) :
    Finset (Fin (12*(D.componentBlocks (pairComponent j)+1))) :=
  (pairGroup a hsum i d).map
    (finCongr (congrArg (fun n => 12*n) (D.pair_blocks hq j hj))).symm.toEmbedding

theorem familyPairGroup_card (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N) :
    (D.familyPairGroup hq j hj i d).card = 12*a d := by
  rw [familyPairGroup,card_map,pairGroup_card]

theorem familyPairGroup_mem (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N)
    (p : Fin (12*(D.componentBlocks (pairComponent j)+1))) :
    p ∈ D.familyPairGroup hq j hj i d ↔
      Fin.cast (congrArg (fun n => 12*n) (D.pair_blocks hq j hj)) p ∈ pairGroup a hsum i d := by
  classical
  simp [familyPairGroup,Finset.mem_map]

theorem familyPairGroup_good (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N)
    (p : Fin (12*(D.componentBlocks (pairComponent j)+1)))
    (hp : p ∈ D.familyPairGroup hq j hj i d) :
    D.familyGood hq τ (pairComponent j) p = D.familyItem ⟨j,i⟩ := by
  rw [D.familyGood_pair hq τ j hj]
  rw [((mem_pairGroup a hsum i d _).mp
    ((D.familyPairGroup_mem hq j hj i d p).mp hp)).1]

theorem familyPairGroup_destination (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N)
    (p : Fin (12*(D.componentBlocks (pairComponent j)+1)))
    (hp : p ∈ D.familyPairGroup hq j hj i d) :
    (D.componentSlot hq (pairComponent j) p).1 = FanBound.cyclicPrevious j (d.val+1) := by
  rw [D.componentSlot_pair_destination hq j hj]
  exact pairGroup_destination a hsum j i d _
    ((D.familyPairGroup_mem hq j hj i d p).mp hp)

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## Transfer.PriorResampling -/
section
/-! Lift bounds conditional on one finite coordinate to the full product
prior. This averaging is purely finite and applies pointwise in the clocks. -/
namespace SubmodularSecretary.Transfer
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

end SubmodularSecretary.Transfer
end

/-! ## FanGlue.PairPrior -/
section
/-! Lift the local pair deficit to the complete product prior. All statements
are pointwise in private seed and clocks, and use the complete actual objective. -/
namespace SubmodularSecretary.FanGlue
open Finset Transfer

theorem prefix_slots_eq_final_before {Ω : Type} {n ν : ℕ}
    (P : TimedPolicy Ω n) (k : ℕ) (f : Objective n) (seed : Ω)
    (times : Fin n → ℝ) (ht : Function.Injective times) (owner : Fin n)
    (item : Fin ν → Fin n) :
    Transfer.prefixAcceptedSlots P k seed times
      (Transfer.historyBefore (timedArrivals univ times) owner) item f =
      univ.filter (fun i => item i ∈ timedOutput P k f seed times ∧
        times (item i) < times owner) := by
  classical
  unfold Transfer.prefixAcceptedSlots
  rw [Transfer.timed_before_accepted P k f seed times ht owner]
  ext i
  simp

theorem multilevel_pair_prior_deficit {ι : Type*} [Fintype ι] {Ω : Type} {m g : ℕ}
    (R : ι → ℕ) (ν : Fin m → ℕ) (good : ∀ c, Fin (R c) → Fin g)
    (item : ((j : Fin m) × Fin (ν j)) → Fin g)
    (slot : ∀ c, Fin (R c) → (j : Fin m) × Fin (ν j))
    (hs : Function.Injective (fun x : (c : ι) × Fin (R c) => slot x.1 x.2))
    (value : ∀ c, Finset (FanBound.FanEdge (R c)) → ℝ)
    (w : ι → ℝ) (fixed : Objective g) (target : ι)
    (hpair : value target = parallelPairValue)
    (ℓ : Fin m) (hν : 0 < ν ℓ)
    (A : Finset (Fin (R target)))
    (hA : (A ∩ FanBound.levelFanBadClass (slot target) ℓ).Nonempty)
    (owner : Fin g) (hgood : ∀ i ∈ A, good target i = owner)
    (P : TimedPolicy Ω g) (k : ℕ) (seed : Ω) (times : Fin g → ℝ)
    (history : List (Fin g)) (howner : owner ∉ history.toFinset)
    (accept : (∀ j, Equiv.Perm (Fin (ν j))) → ℝ)
    (ha : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1) :
    let Q := (A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
      (FanBound.levelFanRole (slot target) ℓ hν)
    let F := FanBound.multiLevelFanObjective R ν good item slot value w fixed
    let selected := fun π => Transfer.prefixAcceptedSlots P k seed times history
      (fun i => item ⟨ℓ,i⟩) (F π)
    uniformAverage (fun π => accept π *
      ((selected π).card/(ν ℓ : ℝ) - ((Q.image (π ℓ).symm ∩ selected π).card : ℝ)/Q.card)) ≤
      ((localFanSupport R (fun c => FanBound.levelFanBadClass (slot c) ℓ)
        (fun c => FanBound.levelFanRole (slot c) ℓ hν)).card : ℝ)/(ν ℓ : ℝ) +
        1/Real.sqrt (Q.card : ℝ) := by
  classical
  let Q := (A ∩ FanBound.levelFanBadClass (slot target) ℓ).image
    (FanBound.levelFanRole (slot target) ℓ hν)
  let F := FanBound.multiLevelFanObjective R ν good item slot value w fixed
  let selected := fun π => Transfer.prefixAcceptedSlots P k seed times history
    (fun i => item ⟨ℓ,i⟩) (F π)
  let f := fun π => accept π *
    ((selected π).card/(ν ℓ : ℝ) - ((Q.image (π ℓ).symm ∩ selected π).card : ℝ)/Q.card)
  let error := ((localFanSupport R (fun c => FanBound.levelFanBadClass (slot c) ℓ)
    (fun c => FanBound.levelFanRole (slot c) ℓ hν)).card : ℝ)/(ν ℓ : ℝ) +
      1/Real.sqrt (Q.card : ℝ)
  have hc (π : ∀ j, Equiv.Perm (Fin (ν j))) :
      uniformAverage (fun ρ => f (Function.update π ℓ ρ)) ≤ error := by
    simpa only [f,selected,F,Q,error,Function.update_self,permutationAverage,uniformAverage] using
      timed_multilevel_pair_sampling R ν good item slot hs value w fixed target hpair
        π ℓ hν A hA owner hgood P k seed times history howner
        (fun ρ => accept (Function.update π ℓ ρ))
        (fun ρ => ha (Function.update π ℓ ρ))
  have hh := uniformAverage_mono hc
  rw [Transfer.uniformAverage_resample,uniformAverage_const] at hh
  exact hh

/-- Pure finite-prior algebra converting a density deficit to a reward bound. -/
theorem pair_reward_of_prior_deficit {α : Type*} [Fintype α]
    (accept p q : α → ℝ) (ε : ℝ)
    (h : uniformAverage (fun π => accept π * (p π-q π)) ≤ ε) :
    uniformAverage (fun π => accept π * (1-q π)) ≤
      uniformAverage (fun π => accept π * (1-p π)) + ε := by
  have he : (fun π => accept π * (1-q π)) =
      (fun π => accept π * (1-p π) + accept π * (p π-q π)) := by
    funext π
    ring
  rw [he]
  simpa only [uniformAverage,sum_add_distrib,mul_add,add_comm] using
    add_le_add_left h (uniformAverage (fun π => accept π * (1-p π)))

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPairSampling -/
section
/-! The actual constructed pair groups satisfy the full-policy, full-role-prior
sampling deficit with the requested finite error. -/
namespace SubmodularSecretary.FanGlue
open Finset
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyPairGroup_subset (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N) :
    D.familyPairGroup hq j hj i d ⊆
      FanBound.levelFanBadClass (D.componentSlot hq (pairComponent j))
        (FanBound.cyclicPrevious j (d.val+1)) := by
  classical
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,D.familyPairGroup_destination hq j hj i d p hp⟩

theorem familyPairGroup_nonempty (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N) :
    (D.familyPairGroup hq j hj i d).Nonempty := by
  rw [← card_pos,D.familyPairGroup_card]
  exact Nat.mul_pos (by decide) (ha d)

noncomputable def familyPairRoles (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N) :
    Finset (Fin (D.size (FanBound.cyclicPrevious j (d.val+1)))) :=
  (D.familyPairGroup hq j hj i d).image
    (FanBound.levelFanRole (D.componentSlot hq (pairComponent j))
      (FanBound.cyclicPrevious j (d.val+1)) (D.size_pos _))

theorem familyPairRoles_card (hq : 0 < q)
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N) :
    (D.familyPairRoles hq j hj i d).card = 12*a d := by
  have h := level_role_group_card (fun c => 12*(D.componentBlocks c+1)) D.size
    (D.componentSlot hq) (D.componentSlot_injective hq) (pairComponent j)
    (FanBound.cyclicPrevious j (d.val+1)) (D.size_pos _) (D.familyPairGroup hq j hj i d)
    (D.familyPairGroup_subset hq j hj i d)
  rw [inter_eq_left.mpr (D.familyPairGroup_subset hq j hj i d),
    D.familyPairGroup_card] at h
  exact h

theorem family_pair_prior_deficit {Ω : Type} (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {Y : ℕ} (hY : 0 < Y) (hprecise : ∀ d, Y^2 ≤ 12*a d)
    {ε : ℝ}
    (hsmall : ∀ ℓ, (Fintype.card {x // (D.place x).1 = ℓ} : ℝ)/(D.size ℓ : ℝ) ≤ ε)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N)
    (P : TimedPolicy Ω D.groundSize) (k : ℕ) (seed : Ω) (times : Fin D.groundSize → ℝ)
    (history : List (Fin D.groundSize)) (howner : D.familyItem ⟨j,i⟩ ∉ history.toFinset)
    (accept : (∀ j, Equiv.Perm (Fin (D.size j))) → ℝ)
    (ha' : ∀ π, 0 ≤ accept π ∧ accept π ≤ 1) :
    let ℓ := FanBound.cyclicPrevious j (d.val+1)
    let Q := D.familyPairRoles hq j hj i d
    let selected := fun π => Transfer.prefixAcceptedSlots P k seed times history
      (fun x => D.familyItem ⟨ℓ,x⟩) ((D.toFamily hq hm hfrac hocc).objective τ π)
    Transfer.uniformAverage (fun π => accept π *
      ((selected π).card/(D.size ℓ : ℝ) -
        ((Q.image (π ℓ).symm ∩ selected π).card : ℝ)/Q.card)) ≤ ε + 1/(Y : ℝ) := by
  classical
  let ℓ := FanBound.cyclicPrevious j (d.val+1)
  have hsub := D.familyPairGroup_subset hq j hj i d
  have hA : (D.familyPairGroup hq j hj i d ∩
      FanBound.levelFanBadClass (D.componentSlot hq (pairComponent j)) ℓ).Nonempty := by
    rw [inter_eq_left.mpr hsub]
    exact D.familyPairGroup_nonempty hq ha j hj i d
  have hb := multilevel_pair_prior_deficit (fun c => 12*(D.componentBlocks c+1)) D.size
    (D.familyGood hq τ) D.familyItem (D.componentSlot hq) (D.componentSlot_injective hq)
    D.familyValue D.familyWeight D.familyFixed (pairComponent j) (D.familyValue_pair j)
    ℓ (D.size_pos _) (D.familyPairGroup hq j hj i d) hA (D.familyItem ⟨j,i⟩)
    (D.familyPairGroup_good hq τ j hj i d) P k seed times history howner accept ha'
  dsimp only at hb
  rw [inter_eq_left.mpr hsub] at hb
  refine hb.trans (add_le_add ?_ ?_)
  · have hc : ((localFanSupport (fun c => 12*(D.componentBlocks c+1))
        (fun c => FanBound.levelFanBadClass (D.componentSlot hq c) ℓ)
        (fun c => FanBound.levelFanRole (D.componentSlot hq c) ℓ (D.size_pos ℓ))).card : ℝ) ≤
        Fintype.card {x // (D.place x).1 = ℓ} := by
      exact_mod_cast (localFanSupport_card_le _ _ _).trans (D.componentSlot_count_le hq ℓ)
    exact (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)).trans (hsmall ℓ)
  · change 1/Real.sqrt ((D.familyPairRoles hq j hj i d).card : ℝ) ≤ 1/(Y : ℝ)
    rw [D.familyPairRoles_card]
    have hs : (Y : ℝ) ≤ Real.sqrt ((12*a d : ℕ) : ℝ) := by
      apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
      exact_mod_cast hprecise d
    exact one_div_le_one_div_of_le (by exact_mod_cast hY) hs

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPairSum -/
section
/-! Exact finite summation over the constructed owner/distance pair groups. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem pairGroup_sum {N q n : ℕ} (a : Fin N → ℕ) (hsum : (∑ d, a d) = q)
    (f : Fin (12*(n*q)) → ℝ) :
    (∑ p, f p) = ∑ i : Fin n, ∑ d : Fin N, ∑ p ∈ pairGroup a hsum i d, f p := by
  classical
  have he := (pairIndexEquiv a hsum n).sum_comp f
  rw [← he]
  simp only [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro d _
  rw [pairGroup,sum_image]
  intro x _ y _ h
  have h' := (pairIndexEquiv a hsum n).injective h
  exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2

theorem filter_card_eq_image_inter {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (f : α → β) (hf : Set.InjOn f A) (T : Finset β) :
    (A.filter (fun x => f x ∈ T)).card = (A.image f ∩ T).card := by
  classical
  have he : (A.filter (fun x => f x ∈ T)).image f = A.image f ∩ T := by
    ext y
    simp only [mem_image,mem_filter,mem_inter]
    constructor
    · rintro ⟨x,⟨hx,hT⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hT⟩
    · rintro ⟨⟨x,hx,rfl⟩,hT⟩
      exact ⟨x,⟨hx,hT⟩,rfl⟩
  rw [← he]
  exact (card_image_iff.mpr (hf.mono (filter_subset _ _))).symm

theorem pair_group_relaxed {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (A : Finset (Fin R))
    (owner : Fin n) (hgood : ∀ p ∈ A, carrier (.inl p) = owner)
    (S T : Finset (Fin n)) (hTS : T ⊆ S) :
    (∑ p ∈ A, if carrier (.inl p) ∈ S ∧ carrier (.inr p) ∉ S then (1 : ℝ) else 0) ≤
      (if owner ∈ S then (1 : ℝ) else 0) *
        (A.card - ((A.filter (fun p => carrier (.inr p) ∈ T)).card : ℝ)) := by
  classical
  have hrel :
      (∑ p ∈ A, if carrier (.inl p) ∈ S ∧ carrier (.inr p) ∉ S then (1 : ℝ) else 0) ≤
      ∑ p ∈ A, if owner ∈ S ∧ carrier (.inr p) ∉ T then (1 : ℝ) else 0 := by
    apply sum_le_sum
    intro p hp
    rw [hgood p hp]
    by_cases ho : owner ∈ S <;> by_cases hb : carrier (.inr p) ∈ S
    · simp [ho,hb]
      split_ifs <;> norm_num
    · have ht : carrier (.inr p) ∉ T := fun h => hb (hTS h)
      simp [ho,hb,ht]
    · simp [ho]
    · simp [ho]
  refine hrel.trans_eq ?_
  by_cases ho : owner ∈ S
  · simp only [ho,ite_true,true_and,one_mul]
    have hc := card_filter_add_card_filter_not (s := A) (fun p => carrier (.inr p) ∈ T)
    have hr : ((A.filter (fun p => carrier (.inr p) ∈ T)).card : ℝ) +
        ((A.filter (fun p => carrier (.inr p) ∉ T)).card : ℝ) = A.card := by exact_mod_cast hc
    simp only [Finset.sum_boole]
    linarith
  · simp [ho]

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyPairGroup_sum (hq : 0 < q) (j : Fin m) (hj : N ≤ j.val)
    (f : Fin (12*(D.componentBlocks (pairComponent j)+1)) → ℝ) :
    (∑ p, f p) = ∑ i : Fin (D.size j), ∑ d : Fin N,
      ∑ p ∈ D.familyPairGroup hq j hj i d, f p := by
  classical
  let e := finCongr (congrArg (fun n => 12*n) (D.pair_blocks hq j hj))
  rw [← e.symm.sum_comp f,pairGroup_sum a hsum]
  simp only [familyPairGroup,sum_map]
  rfl

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPairValue -/
section
/-! The finite pair counts refer to actual bad carriers and selected items. -/
namespace SubmodularSecretary.FanGlue
open Finset
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyPairGroup_bad_carrier (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N)
    (p : Fin (12*(D.componentBlocks (pairComponent j)+1)))
    (hp : p ∈ D.familyPairGroup hq j hj i d) :
    FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
      D.familyItem (D.componentSlot hq (pairComponent j)) π (.inr p) =
    D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),
      (π (FanBound.cyclicPrevious j (d.val+1))).symm
        (FanBound.levelFanRole (D.componentSlot hq (pairComponent j))
          (FanBound.cyclicPrevious j (d.val+1)) (D.size_pos _) p)⟩ := by
  have hm := FanBound.level_fan_role_match (D.componentSlot hq (pairComponent j))
    (FanBound.cyclicPrevious j (d.val+1)) (D.size_pos _) p
    (D.familyPairGroup_subset hq j hj i d hp)
  simp only [FanBound.multiLevelFanCarrier,Sum.elim_inr,hm]
  rfl

theorem familyPairRoles_selected_card (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N)
    (T : Finset (Fin D.groundSize)) :
    ((D.familyPairGroup hq j hj i d).filter (fun p =>
      FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
        D.familyItem (D.componentSlot hq (pairComponent j)) π (.inr p) ∈ T)).card =
    ((D.familyPairRoles hq j hj i d).image (π (FanBound.cyclicPrevious j (d.val+1))).symm ∩
      univ.filter (fun r => D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),r⟩ ∈ T)).card := by
  classical
  let ℓ := FanBound.cyclicPrevious j (d.val+1)
  let A := D.familyPairGroup hq j hj i d
  let role := FanBound.levelFanRole (D.componentSlot hq (pairComponent j)) ℓ (D.size_pos ℓ)
  let f := fun p => (π ℓ).symm (role p)
  have hslot : Function.Injective (D.componentSlot hq (pairComponent j)) := by
    intro p p' h
    exact eq_of_heq (Sigma.mk.inj (D.componentSlot_injective hq h)).2
  have hr := (FanBound.level_fan_role_injOn (D.componentSlot hq (pairComponent j))
    hslot ℓ (D.size_pos ℓ)).mono (D.familyPairGroup_subset hq j hj i d)
  have hf : Set.InjOn f A := by
    intro p hp p' hp' h
    exact hr hp hp' ((π ℓ).symm.injective h)
  have he : A.filter (fun p =>
      FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
        D.familyItem (D.componentSlot hq (pairComponent j)) π (.inr p) ∈ T) =
      A.filter (fun p => f p ∈ univ.filter (fun r => D.familyItem ⟨ℓ,r⟩ ∈ T)) := by
    apply filter_congr
    intro p hp
    rw [D.familyPairGroup_bad_carrier hq τ π j hj i d p hp]
    simp only [mem_filter,mem_univ,true_and]
    rfl
  change (A.filter _).card = _
  rw [he,filter_card_eq_image_inter A f hf]
  congr 2
  simp only [familyPairRoles,image_image]
  rfl

theorem familyPairGroup_value_bound (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N)
    (S T : Finset (Fin D.groundSize)) (hTS : T ⊆ S) :
    let carrier := FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
      D.familyItem (D.componentSlot hq (pairComponent j)) π
    let Q := D.familyPairRoles hq j hj i d
    let ℓ := FanBound.cyclicPrevious j (d.val+1)
    let selected := univ.filter (fun r => D.familyItem ⟨ℓ,r⟩ ∈ T)
    (∑ p ∈ D.familyPairGroup hq j hj i d,
      if carrier (.inl p) ∈ S ∧ carrier (.inr p) ∉ S then (1 : ℝ) else 0) ≤
      (12*a d : ℕ) * (if D.familyItem ⟨j,i⟩ ∈ S then (1 : ℝ) else 0) *
        (1 - ((Q.image (π ℓ).symm ∩ selected).card : ℝ)/Q.card) := by
  classical
  dsimp only
  have h := pair_group_relaxed
    (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
      D.familyItem (D.componentSlot hq (pairComponent j)) π)
    (D.familyPairGroup hq j hj i d) (D.familyItem ⟨j,i⟩)
    (D.familyPairGroup_good hq τ j hj i d) S T hTS
  rw [D.familyPairGroup_card,D.familyPairRoles_selected_card hq τ π j hj i d T] at h
  refine h.trans_eq ?_
  rw [D.familyPairRoles_card]
  have hn : ((12*a d : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 12) (ha d)).ne'
  field_simp
  <;> ring

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PairValue -/
section
/-! Validity and rank bounds for the parallel-pair component used in the
grouped construction. Carriers may share good owners. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem parallelPairValue_carried {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n)) :
    parallelPairValue (FanBound.fanCarriedAtoms carrier S) =
      ∑ i : Fin R, if carrier (.inl i) ∈ S ∧ carrier (.inr i) ∉ S then 1 else 0 := by
  classical
  simp only [parallelPairValue,FanBound.fanCarriedAtoms,mem_filter,mem_univ,true_and]

theorem parallelPairValue_carried_normalized {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) :
    Normalized (fun S => parallelPairValue (FanBound.fanCarriedAtoms carrier S)) := by
  classical
  unfold Normalized
  dsimp only
  rw [parallelPairValue_carried]
  simp

theorem parallelPairValue_carried_nonnegative {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) :
    Nonnegative (fun S => parallelPairValue (FanBound.fanCarriedAtoms carrier S)) := by
  classical
  intro S
  dsimp only
  rw [parallelPairValue_carried]
  exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem parallelPairValue_carried_submodular {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) :
    Submodular (fun S => parallelPairValue (FanBound.fanCarriedAtoms carrier S)) := by
  classical
  intro S T
  simp_rw [parallelPairValue_carried]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hgS : carrier (.inl i) ∈ S <;>
    by_cases hgT : carrier (.inl i) ∈ T <;>
    by_cases hbS : carrier (.inr i) ∈ S <;>
    by_cases hbT : carrier (.inr i) ∈ T <;> simp [hgS,hgT,hbS,hbT]

theorem parallelPairValue_carried_le_rank {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n)) :
    parallelPairValue (FanBound.fanCarriedAtoms carrier S) ≤ R := by
  classical
  rw [parallelPairValue_carried]
  calc
    _ ≤ ∑ _i : Fin R, (1 : ℝ) := sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
    _ = _ := by simp

theorem parallelPairValue_carried_clean {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n))
    (hclean : ∀ i, carrier (.inr i) ∉ S) :
    parallelPairValue (FanBound.fanCarriedAtoms carrier S) =
      ((univ.filter (fun i : Fin R => carrier (.inl i) ∈ S)).card : ℝ) := by
  classical
  rw [parallelPairValue_carried]
  simp only [hclean,not_false_eq_true,and_true]
  simp

/-- Ignoring bad carriers outside an owner's earlier accepted set only
increases the actual pair value. This is a pointwise relaxation. -/
theorem parallelPairValue_carried_relaxed {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n))
    (before : Fin R → Finset (Fin n)) (hbefore : ∀ i, before i ⊆ S) :
    parallelPairValue (FanBound.fanCarriedAtoms carrier S) ≤
      ∑ i : Fin R, if carrier (.inl i) ∈ S ∧ carrier (.inr i) ∉ before i then 1 else 0 := by
  classical
  rw [parallelPairValue_carried]
  apply sum_le_sum
  intro i _
  by_cases hg : carrier (.inl i) ∈ S
  · by_cases hb : carrier (.inr i) ∈ S
    · simp only [hb,not_true_eq_false,and_false,ite_false]
      split_ifs <;> norm_num
    · have hbb : carrier (.inr i) ∉ before i := fun h => hb (hbefore i h)
      simp [hg,hb,hbb]
  · simp [hg]

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyValidity -/
section
/-! Normalization, nonnegativity and submodularity of the actual constructed
family. Singleton and optimum bounds remain separate counting obligations. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem fanCarriedAtoms_union {R n : ℕ} (carrier : FanBound.FanEdge R → Fin n)
    (S T : Finset (Fin n)) :
    FanBound.fanCarriedAtoms carrier (S ∪ T) =
      FanBound.fanCarriedAtoms carrier S ∪ FanBound.fanCarriedAtoms carrier T := by
  classical
  ext e
  simp only [FanBound.fanCarriedAtoms,mem_filter,mem_univ,true_and,mem_union]

theorem fanCarriedAtoms_inter {R n : ℕ} (carrier : FanBound.FanEdge R → Fin n)
    (S T : Finset (Fin n)) :
    FanBound.fanCarriedAtoms carrier (S ∩ T) =
      FanBound.fanCarriedAtoms carrier S ∩ FanBound.fanCarriedAtoms carrier T := by
  classical
  ext e
  simp only [FanBound.fanCarriedAtoms,mem_filter,mem_univ,true_and,mem_inter]

theorem count_fraction_modular {n ν : ℕ} (item : Fin ν → Fin n) (S T : Finset (Fin n)) :
    ((univ.filter (fun i => item i ∈ S ∪ T)).card : ℝ)/ν +
      ((univ.filter (fun i => item i ∈ S ∩ T)).card : ℝ)/ν =
    ((univ.filter (fun i => item i ∈ S)).card : ℝ)/ν +
      ((univ.filter (fun i => item i ∈ T)).card : ℝ)/ν := by
  classical
  have hu : univ.filter (fun i => item i ∈ S ∪ T) =
      univ.filter (fun i => item i ∈ S) ∪ univ.filter (fun i => item i ∈ T) := by
    ext i
    simp
  have hi : univ.filter (fun i => item i ∈ S ∩ T) =
      univ.filter (fun i => item i ∈ S) ∩ univ.filter (fun i => item i ∈ T) := by
    ext i
    simp
  rw [hu,hi,← add_div,← add_div]
  congr 1
  exact_mod_cast card_union_add_card_inter
    (univ.filter (fun i => item i ∈ S)) (univ.filter (fun i => item i ∈ T))

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyWeight_nonnegative (c : Fin (m+m)) : 0 ≤ D.familyWeight c := by
  unfold familyWeight
  split_ifs <;> positivity

theorem familyFixed_basic :
    Normalized D.familyFixed ∧ Nonnegative D.familyFixed ∧ Submodular D.familyFixed := by
  classical
  refine ⟨?_,?_,?_⟩
  · simp [Normalized,familyFixed]
  · intro S
    exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  · intro S T
    change (∑ j, _) + (∑ j, _) ≤ (∑ j, _) + (∑ j, _)
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases hj : j.val < N
    · simp only [hj,ite_true]
      exact (count_fraction_modular (fun i => D.familyItem ⟨j,i⟩) S T).le
    · simp [hj]

theorem familyValue_carried_basic (c : Fin (m+m))
    (carrier : FanBound.FanEdge (12*(D.componentBlocks c+1)) → Fin D.groundSize) :
    Normalized (fun S => D.familyValue c (FanBound.fanCarriedAtoms carrier S)) ∧
    Nonnegative (fun S => D.familyValue c (FanBound.fanCarriedAtoms carrier S)) ∧
    Submodular (fun S => D.familyValue c (FanBound.fanCarriedAtoms carrier S)) := by
  classical
  unfold familyValue
  split_ifs with hf
  · refine ⟨?_,?_,?_⟩
    · change FanBound.fanValue (FanBound.fanCarriedAtoms carrier ∅) = 0
      have he : FanBound.fanCarriedAtoms carrier ∅ = ∅ := by
        ext e
        simp [FanBound.fanCarriedAtoms]
      rw [he]
      exact FanBound.fanValue_normalized_nonnegative.1
    · intro S
      exact FanBound.fanValue_normalized_nonnegative.2 _
    · intro S T
      dsimp only
      rw [fanCarriedAtoms_union,fanCarriedAtoms_inter]
      exact FanBound.fanValue_submodular _ _
  · exact ⟨parallelPairValue_carried_normalized carrier,
      parallelPairValue_carried_nonnegative carrier,parallelPairValue_carried_submodular carrier⟩

theorem toFamily_basic (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j))) :
    Normalized ((D.toFamily hq hm hfrac hocc).objective τ π) ∧
    Nonnegative ((D.toFamily hq hm hfrac hocc).objective τ π) ∧
    Submodular ((D.toFamily hq hm hfrac hocc).objective τ π) := by
  classical
  let v := fun c S => D.familyValue c (FanBound.fanCarriedAtoms
    (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ c)
      D.familyItem (D.componentSlot hq c) π) S)
  have hv c : Normalized (v c) ∧ Nonnegative (v c) ∧ Submodular (v c) :=
    D.familyValue_carried_basic c _
  change Normalized (fun S => D.familyFixed S + ∑ c, D.familyWeight c*v c S) ∧
    Nonnegative (fun S => D.familyFixed S + ∑ c, D.familyWeight c*v c S) ∧
    Submodular (fun S => D.familyFixed S + ∑ c, D.familyWeight c*v c S)
  refine ⟨?_,?_,?_⟩
  · change D.familyFixed ∅ + ∑ c, D.familyWeight c*v c ∅ = 0
    have hf : D.familyFixed ∅ = 0 := D.familyFixed_basic.1
    have hc c : v c ∅ = 0 := (hv c).1
    simp only [hf,hc,mul_zero,sum_const_zero,add_zero]
  · intro S
    exact add_nonneg (D.familyFixed_basic.2.1 S)
      (sum_nonneg (fun c _ => mul_nonneg (D.familyWeight_nonnegative c) ((hv c).2.1 S)))
  · intro S T
    have hh := sum_le_sum (s := (univ : Finset (Fin (m+m)))) (fun c _ =>
      mul_le_mul_of_nonneg_left ((hv c).2.2 S T) (D.familyWeight_nonnegative c))
    simp only [mul_add,sum_add_distrib] at hh
    have hf := D.familyFixed_basic.2.2 S T
    dsimp only
    linarith

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyUpper -/
section
/-! The complete concrete family has total value at most the number of levels.
This includes both active components and the modular early levels. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem sum_fan_pair_components {m : ℕ} (f : Fin (m+m) → ℝ) :
    (∑ c, f c) = ∑ j, (f (fanComponent j)+f (pairComponent j)) := by
  have h := Fintype.sum_equiv (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m))
    (fun x => f (finSumFinEquiv x)) f (fun _ => rfl)
  rw [← h,Fintype.sum_sum_type,← sum_add_distrib]
  rfl

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyValue_carried_le_rank (c : Fin (m+m))
    (carrier : FanBound.FanEdge (12*(D.componentBlocks c+1)) → Fin D.groundSize)
    (S : Finset (Fin D.groundSize)) :
    D.familyValue c (FanBound.fanCarriedAtoms carrier S) ≤ (12*(D.componentBlocks c+1) : ℕ) := by
  unfold familyValue
  split_ifs
  · unfold FanBound.fanValue
    have hr : (FanBound.fanRank (FanBound.fanCarriedAtoms carrier S) : ℝ) ≤
        (12*(D.componentBlocks c+1) : ℕ) := by exact_mod_cast FanBound.fanRank_le _
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hr)
  · exact_mod_cast parallelPairValue_carried_le_rank carrier S

theorem weighted_component_le_half (hq : 0 < q) (c : Fin (m+m))
    (carrier : FanBound.FanEdge (12*(D.componentBlocks c+1)) → Fin D.groundSize)
    (S : Finset (Fin D.groundSize)) :
    D.familyWeight c * D.familyValue c (FanBound.fanCarriedAtoms carrier S) ≤
      if N ≤ (componentOwner c).val then (1/2 : ℝ) else 0 := by
  by_cases hc : N ≤ (componentOwner c).val
  · have hs := D.familyValue_carried_le_rank c carrier S
    have hh := mul_le_mul_of_nonneg_left hs (D.familyWeight_nonnegative c)
    rw [familyWeight,if_pos hc] at hh
    rw [if_pos hc,familyWeight,if_pos hc]
    refine hh.trans_eq ?_
    rw [D.componentBlocks_active hq c hc]
    have hn : (D.size (componentOwner c) : ℝ) ≠ 0 := by
      exact_mod_cast (D.size_pos _).ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    <;> ring
  · simp [familyWeight,hc]

theorem toFamily_value_le_m (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (S : Finset (Fin D.groundSize)) :
    (D.toFamily hq hm hfrac hocc).objective τ π S ≤ m := by
  classical
  let v := fun c => D.familyWeight c * D.familyValue c (FanBound.fanCarriedAtoms
    (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ c)
      D.familyItem (D.componentSlot hq c) π) S)
  have hv c : v c ≤ if N ≤ (componentOwner c).val then (1/2 : ℝ) else 0 :=
    D.weighted_component_le_half hq c _ S
  change D.familyFixed S + ∑ c, v c ≤ m
  rw [familyFixed,sum_fan_pair_components,← sum_add_distrib]
  calc
    _ ≤ ∑ _j : Fin m, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      have hfan := hv (fanComponent j)
      have hpair := hv (pairComponent j)
      rw [componentOwner_fan] at hfan
      rw [componentOwner_pair] at hpair
      by_cases hj : j.val < N
      · have hn : ¬N ≤ j.val := by omega
        simp only [hj,ite_true,hn,ite_false] at hfan hpair ⊢
        have hc : ((univ.filter (fun i : Fin (D.size j) => D.familyItem ⟨j,i⟩ ∈ S)).card : ℝ) ≤
            D.size j := by
          have h := (card_filter_le (univ : Finset (Fin (D.size j)))
            (fun i => D.familyItem ⟨j,i⟩ ∈ S)).trans_eq (card_fin _)
          exact_mod_cast h
        have hf : ((univ.filter (fun i : Fin (D.size j) => D.familyItem ⟨j,i⟩ ∈ S)).card : ℝ) /
            D.size j ≤ 1 := (div_le_one (by exact_mod_cast D.size_pos j)).mpr hc
        linarith
      · have hn : N ≤ j.val := by omega
        simp only [hj,ite_false,hn,ite_true] at hfan hpair ⊢
        linarith
    _ = _ := by simp

theorem toFamily_optimum_le_m (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j))) :
    optimum D.groundSize ((D.toFamily hq hm hfrac hocc).objective τ π) ≤ m := by
  unfold optimum
  apply sup'_le
  intro S _
  exact D.toFamily_value_le_m hq hm hfrac hocc τ π S

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.GoodAtoms -/
section
/-! Good-atom bounds and clean-set equalities, with arbitrary carriers. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem spoke_subset_rank {R : ℕ} (A : Finset (FanBound.FanEdge R))
    (hA : A ⊆ FanBound.allSpokes R) : FanBound.fanRank A = A.card := by
  classical
  have h := FanBound.fanRank_submodular A (FanBound.allSpokes R \ A)
  have he : A ∩ (FanBound.allSpokes R \ A) = ∅ := by ext e; simp
  rw [union_sdiff_of_subset hA,he,FanBound.fanRank_empty,
    (FanBound.distinguished_ranks R).1] at h
  have hc : (FanBound.allSpokes R).card = R := by
    simp [FanBound.allSpokes,card_image_of_injective _ Sum.inl_injective]
  have hr := FanBound.fanRank_le_card (FanBound.allSpokes R \ A)
  rw [card_sdiff_of_subset hA,hc] at hr
  have ha := card_le_card hA
  rw [hc] at ha
  have hu := FanBound.fanRank_le_card A
  omega

theorem fanValue_carried_le_good {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n)) :
    FanBound.fanValue (FanBound.fanCarriedAtoms carrier S) ≤
      ((univ.filter (fun i : Fin R => carrier (.inl i) ∈ S)).card : ℝ) := by
  classical
  have hc : ((FanBound.fanCarriedAtoms carrier S).card : ℝ) =
      ((univ.filter (fun i : Fin R => carrier (.inl i) ∈ S)).card : ℝ) +
      ((univ.filter (fun i : Fin R => carrier (.inr i) ∈ S)).card : ℝ) := by
    simp only [FanBound.fanCarriedAtoms,FanBound.filter_card_sum_univ,Fintype.sum_sum_type,mem_univ,true_and]
  have hb : ((FanBound.fanCarriedAtoms carrier S ∩ FanBound.allBad R).card : ℝ) =
      ((univ.filter (fun i : Fin R => carrier (.inr i) ∈ S)).card : ℝ) := by
    have he : FanBound.fanCarriedAtoms carrier S ∩ FanBound.allBad R =
        univ.filter (fun e => carrier e ∈ S ∧ e ∈ FanBound.allBad R) := by
      ext e
      simp [FanBound.fanCarriedAtoms]
    rw [he]
    simp only [FanBound.filter_card_sum_univ,Fintype.sum_sum_type,mem_univ,true_and]
    simp [FanBound.allBad]
  have hr : (FanBound.fanRank (FanBound.fanCarriedAtoms carrier S) : ℝ) ≤
      (FanBound.fanCarriedAtoms carrier S).card := by
    exact_mod_cast FanBound.fanRank_le_card _
  unfold FanBound.fanValue
  linarith

theorem fanValue_carried_clean {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n))
    (hclean : ∀ i, carrier (.inr i) ∉ S) :
    FanBound.fanValue (FanBound.fanCarriedAtoms carrier S) =
      ((univ.filter (fun i : Fin R => carrier (.inl i) ∈ S)).card : ℝ) := by
  classical
  have hs : FanBound.fanCarriedAtoms carrier S ⊆ FanBound.allSpokes R := by
    intro e he
    cases e with
    | inl i => simp [FanBound.allSpokes]
    | inr i => exact False.elim (hclean i (by simpa [FanBound.fanCarriedAtoms] using he))
  have hb : FanBound.fanCarriedAtoms carrier S ∩ FanBound.allBad R = ∅ := by
    ext e
    cases e <;> simp [FanBound.fanCarriedAtoms,FanBound.allBad,hclean]
  rw [FanBound.fanValue,spoke_subset_rank _ hs,hb,card_empty,Nat.cast_zero,sub_zero]
  simp only [FanBound.fanCarriedAtoms,FanBound.filter_card_sum_univ,Fintype.sum_sum_type,mem_univ,true_and]
  simp [hclean]

theorem parallelPairValue_carried_le_good {R n : ℕ}
    (carrier : FanBound.FanEdge R → Fin n) (S : Finset (Fin n)) :
    parallelPairValue (FanBound.fanCarriedAtoms carrier S) ≤
      ((univ.filter (fun i : Fin R => carrier (.inl i) ∈ S)).card : ℝ) := by
  classical
  rw [parallelPairValue_carried,FanBound.filter_card_sum_univ]
  apply sum_le_sum
  intro i _
  by_cases hg : carrier (.inl i) ∈ S <;>
    by_cases hb : carrier (.inr i) ∈ S <;> simp [hg,hb]

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyValue_carried_le_good (c : Fin (m+m))
    (carrier : FanBound.FanEdge (12*(D.componentBlocks c+1)) → Fin D.groundSize)
    (S : Finset (Fin D.groundSize)) :
    D.familyValue c (FanBound.fanCarriedAtoms carrier S) ≤
      ((univ.filter (fun i => carrier (.inl i) ∈ S)).card : ℝ) := by
  unfold familyValue
  split_ifs
  · exact fanValue_carried_le_good carrier S
  · exact parallelPairValue_carried_le_good carrier S

theorem familyValue_carried_clean (c : Fin (m+m))
    (carrier : FanBound.FanEdge (12*(D.componentBlocks c+1)) → Fin D.groundSize)
    (S : Finset (Fin D.groundSize)) (hclean : ∀ i, carrier (.inr i) ∉ S) :
    D.familyValue c (FanBound.fanCarriedAtoms carrier S) =
      ((univ.filter (fun i => carrier (.inl i) ∈ S)).card : ℝ) := by
  unfold familyValue
  split_ifs
  · exact fanValue_carried_clean carrier S hclean
  · exact parallelPairValue_carried_clean carrier S hclean

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyCounts -/
section
/-! Exact owner multiplicities in the constructed family's active components. -/
namespace SubmodularSecretary.FanGlue
open Finset

theorem pairOwner_sum {N q n : ℕ} (a : Fin N → ℕ) (hsum : (∑ d, a d) = q)
    (f : Fin n → ℝ) :
    (∑ p : Fin (12*(n*q)), f (pairOwner a hsum p)) = (12*q : ℕ)*∑ i, f i := by
  classical
  rw [← Equiv.sum_comp (pairIndexEquiv a hsum n)]
  simp only [pairOwner,Equiv.symm_apply_apply,Fintype.sum_sigma,sum_const,card_univ,
    Fintype.card_sigma,Fintype.card_fin,nsmul_eq_mul]
  simp only [← sum_mul,← Nat.cast_sum,← mul_sum,hsum,Nat.cast_mul,Nat.cast_ofNat]
  try rw [← mul_sum]

namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem familyGood_sum (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (c : Fin (m+m)) (hc : N ≤ (componentOwner c).val)
    (f : Fin D.groundSize → ℝ) :
    (∑ i, f (D.familyGood hq τ c i)) =
      (12*q : ℕ) * ∑ i : Fin (D.size (componentOwner c)),
        f (D.familyItem ⟨componentOwner c,i⟩) := by
  classical
  simp only [familyGood,dif_pos hc]
  by_cases hf : isFanComponent c = true
  · simp only [hf,ite_true]
    rw [FanBound.sum_bad_by_blocks]
    simp only [FanBound.blockEdge_group,sum_const,card_univ,Fintype.card_sigma,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_sum]
    have he := (finCongr (D.componentBlocks_active hq c hc)).sum_comp
      (fun p => f (D.familyItem ⟨componentOwner c,FanBound.spokeOwner (τ _) p⟩))
    change (∑ p, f (D.familyItem ⟨componentOwner c,FanBound.spokeOwner (τ _)
      (Fin.cast (D.componentBlocks_active hq c hc) p)⟩)) = _ at he
    rw [he,FanBound.owner_sum (τ _) (fun i => f (D.familyItem ⟨componentOwner c,i⟩))]
    push_cast
    ring
  · simp only [hf,Bool.false_eq_true,ite_false]
    have he := (finCongr (congrArg (fun n => 12*n)
      (D.componentBlocks_active hq c hc))).sum_comp
      (fun p => f (D.familyItem ⟨componentOwner c,pairOwner a hsum p⟩))
    change (∑ p, f (D.familyItem ⟨componentOwner c,pairOwner a hsum
      (Fin.cast (congrArg (fun n => 12*n) (D.componentBlocks_active hq c hc)) p)⟩)) = _ at he
    rw [he,pairOwner_sum a hsum (fun i => f (D.familyItem ⟨componentOwner c,i⟩))]

theorem familyGood_selected_card (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (c : Fin (m+m)) (hc : N ≤ (componentOwner c).val)
    (S : Finset (Fin D.groundSize)) :
    ((univ.filter (fun i => D.familyGood hq τ c i ∈ S)).card : ℝ) =
      (12*q : ℕ)*((univ.filter (fun i : Fin (D.size (componentOwner c)) =>
        D.familyItem ⟨componentOwner c,i⟩ ∈ S)).card : ℝ) := by
  classical
  simpa only [FanBound.filter_card_sum_univ,mem_univ,true_and] using
    D.familyGood_sum hq τ c hc (fun x => if x ∈ S then (1 : ℝ) else 0)

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyMass -/
section
/-! A uniform bound by the total selected owner fractions. -/
namespace SubmodularSecretary.FanGlue
open Finset
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

noncomputable def ownerMass (S : Finset (Fin D.groundSize)) : ℝ := by
  classical
  exact ∑ j, ((univ.filter (fun i : Fin (D.size j) =>
    D.familyItem ⟨j,i⟩ ∈ S)).card : ℝ)/D.size j

theorem weighted_good_card (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (c : Fin (m+m)) (S : Finset (Fin D.groundSize)) :
    D.familyWeight c * ((univ.filter (fun i => D.familyGood hq τ c i ∈ S)).card : ℝ) =
      if N ≤ (componentOwner c).val then
        (((univ.filter (fun i : Fin (D.size (componentOwner c)) =>
          D.familyItem ⟨componentOwner c,i⟩ ∈ S)).card : ℝ)/D.size (componentOwner c))/2
      else 0 := by
  classical
  by_cases hc : N ≤ (componentOwner c).val
  · simp only [D.familyGood_selected_card hq τ c hc,familyWeight,if_pos hc]
    have hn : (D.size (componentOwner c) : ℝ) ≠ 0 := by exact_mod_cast (D.size_pos _).ne'
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
    <;> ring
  · simp [familyWeight,hc]

theorem ownerMass_decomposition (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (S : Finset (Fin D.groundSize)) :
    D.familyFixed S + ∑ c, D.familyWeight c *
      ((univ.filter (fun i => D.familyGood hq τ c i ∈ S)).card : ℝ) = D.ownerMass S := by
  classical
  simp_rw [D.weighted_good_card hq τ]
  rw [familyFixed,sum_fan_pair_components,← sum_add_distrib,ownerMass]
  apply sum_congr rfl
  intro j _
  let b := fun k : Fin m => ((univ.filter (fun i : Fin (D.size k) =>
    D.familyItem ⟨k,i⟩ ∈ S)).card : ℝ)/D.size k
  change (if j.val < N then b j else 0) +
    ((if N ≤ (componentOwner (fanComponent j)).val then b (componentOwner (fanComponent j))/2 else 0) +
     (if N ≤ (componentOwner (pairComponent j)).val then b (componentOwner (pairComponent j))/2 else 0)) = b j
  rw [componentOwner_fan,componentOwner_pair]
  by_cases hj : j.val < N
  · simp [hj,show ¬ N ≤ j.val by omega]
  · simp only [hj,ite_false,show N ≤ j.val by omega,ite_true]
    ring

theorem toFamily_value_le_ownerMass (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (S : Finset (Fin D.groundSize)) :
    (D.toFamily hq hm hfrac hocc).objective τ π S ≤ D.ownerMass S := by
  classical
  rw [← D.ownerMass_decomposition hq τ S]
  change D.familyFixed S + (∑ c, D.familyWeight c * D.familyValue c
    (FanBound.fanCarriedAtoms (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ c)
      D.familyItem (D.componentSlot hq c) π) S)) ≤ _
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left
    (D.familyValue_carried_le_good c
      (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ c)
        D.familyItem (D.componentSlot hq c) π) S) (D.familyWeight_nonnegative c)

theorem owner_count_total (S : Finset (Fin D.groundSize)) :
    (∑ j, ((univ.filter (fun i : Fin (D.size j) =>
      D.familyItem ⟨j,i⟩ ∈ S)).card : ℝ)) = S.card := by
  classical
  simp only [FanBound.filter_card_sum_univ,mem_univ,true_and]
  have h := D.familyItem.sum_comp (fun x => if x ∈ S then (1 : ℝ) else 0)
  rw [Fintype.sum_sigma] at h
  simpa using h

theorem ownerMass_le_card_div {Y : ℕ} (hY : 0 < Y) (hsize : ∀ j, Y ≤ D.size j)
    (S : Finset (Fin D.groundSize)) : D.ownerMass S ≤ S.card/(Y : ℝ) := by
  classical
  rw [ownerMass,← D.owner_count_total S,sum_div]
  apply sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by exact_mod_cast hY) (by exact_mod_cast hsize j)

theorem toFamily_singleton (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {Y : ℕ} (hY : 0 < Y) (hsize : ∀ j, Y ≤ D.size j)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (x : Fin D.groundSize) :
    (D.toFamily hq hm hfrac hocc).objective τ π {x} ≤ 1/(Y : ℝ) := by
  have h := (D.toFamily_value_le_ownerMass hq hm hfrac hocc τ π {x}).trans
    (D.ownerMass_le_card_div hY hsize {x})
  simpa using h

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPairScore -/
section
/-! Exact accepted-owner step paths and the analytic pair score of the family. -/
namespace SubmodularSecretary.FanGlue
open Finset
set_option backward.isDefEq.respectTransparency false
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

noncomputable def selectedBeforeSlots (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) (ℓ : Fin m) (t : ℝ) : Finset (Fin (D.size ℓ)) := by
  classical
  exact univ.filter (fun i => D.familyItem ⟨ℓ,i⟩ ∈ S ∧ times (D.familyItem ⟨ℓ,i⟩) < t)

noncomputable def beforeFraction (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) (ℓ : Fin m) (t : ℝ) : ℝ :=
  (D.selectedBeforeSlots times S ℓ t).card/(D.size ℓ : ℝ)

noncomputable def ownerPairRow (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) (j : Fin m) : ℝ := by
  classical
  exact (∑ i : Fin (D.size j), ((if D.familyItem ⟨j,i⟩ ∈ S then (1 : ℝ) else 0)/D.size j) *
    (1- ∑ d : Fin N, FanBound.harmonicWeight N d *
      D.beforeFraction times S (FanBound.cyclicPrevious j (d.val+1))
        (times (D.familyItem ⟨j,i⟩))))/2

theorem beforeFraction_bounds (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) (ℓ : Fin m) (t : ℝ) :
    0 ≤ D.beforeFraction times S ℓ t ∧ D.beforeFraction times S ℓ t ≤ 1 := by
  constructor
  · unfold beforeFraction
    positivity
  · apply (div_le_one (by exact_mod_cast D.size_pos ℓ : (0 : ℝ) < D.size ℓ)).mpr
    exact_mod_cast (card_le_card (subset_univ (D.selectedBeforeSlots times S ℓ t))).trans_eq (card_fin _)

theorem ownerPairRow_nonnegative (hN : 1 ≤ N) (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) (j : Fin m) : 0 ≤ D.ownerPairRow times S j := by
  classical
  apply div_nonneg _ (by norm_num)
  apply sum_nonneg
  intro i _
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ d : Fin N, FanBound.harmonicWeight N d := sum_le_sum (fun d _ =>
      mul_le_of_le_one_right (FanBound.harmonicWeight_nonneg N d)
        (D.beforeFraction_bounds times S _ _).2)
    _ = 1 := FanBound.harmonicWeight_sum hN

theorem toFamily_accepted_weight (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (S : Finset (Fin D.groundSize)) (j : Fin m) (i : Fin (D.size j)) :
    FanBound.rejectionStepWeights (((D.toFamily hq hm hfrac hocc).rejected S j)ᶜ) i =
      (if D.familyItem ⟨j,i⟩ ∈ S then (1 : ℝ) else 0)/D.size j := by
  classical
  change (if i ∈ (univ.filter (fun i => D.familyItem ⟨j,i⟩ ∉ S))ᶜ then
    1/(D.size j : ℝ) else 0) = _
  by_cases hi : D.familyItem ⟨j,i⟩ ∈ S <;> simp [hi]

theorem toFamily_accepted_path (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (S : Finset (Fin D.groundSize)) (times : Fin D.groundSize → ℝ)
    (hcc : ∀ x, times x ∈ Set.Icc (0 : ℝ) 1) (j : Fin m) (t : ℝ) :
    FanBound.arrivalStepPath
      (FanBound.rejectionStepWeights (((D.toFamily hq hm hfrac hocc).rejected S j)ᶜ))
      (fun i => ((D.toFamily hq hm hfrac hocc).ownerTimes times j i : ℝ)) t =
      D.beforeFraction times S j t := by
  classical
  have ht i : ((D.toFamily hq hm hfrac hocc).ownerTimes times j i : ℝ) =
      times (D.familyItem ⟨j,i⟩) := FanBound.fanClock_coe_of_mem _ (hcc _)
  unfold FanBound.arrivalStepPath beforeFraction selectedBeforeSlots
  simp_rw [ht,D.toFamily_accepted_weight hq hm hfrac hocc S]
  rw [FanBound.filter_card_sum_univ,sum_div]
  apply sum_congr rfl
  intro i _
  by_cases hi : D.familyItem ⟨j,i⟩ ∈ S <;>
    by_cases htt : times (D.familyItem ⟨j,i⟩) < t <;> simp [hi,htt]

theorem toFamily_pairScore (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (S : Finset (Fin D.groundSize)) (times : Fin D.groundSize → ℝ)
    (hcc : ∀ x, times x ∈ Set.Icc (0 : ℝ) 1) :
    FanBound.groupedPairScore N D.size ((D.toFamily hq hm hfrac hocc).ownerTimes times)
      ((D.toFamily hq hm hfrac hocc).rejected S) = ∑ j, D.ownerPairRow times S j := by
  classical
  have hclock x : (FanBound.fanClock (times x) : ℝ) = times x :=
    FanBound.fanClock_coe_of_mem _ (hcc _)
  have hp (j : Fin m) (t : ℝ) :
      (∑ i : Fin (D.size j), if times (D.familyItem ⟨j,i⟩) < t then
        (if D.familyItem ⟨j,i⟩ ∈ S then 1/(D.size j : ℝ) else 0) else 0) =
      D.beforeFraction times S j t := by
    unfold beforeFraction selectedBeforeSlots
    rw [FanBound.filter_card_sum_univ,sum_div]
    apply sum_congr rfl
    intro i _
    by_cases hi : D.familyItem ⟨j,i⟩ ∈ S <;>
      by_cases htt : times (D.familyItem ⟨j,i⟩) < t <;> simp [hi,htt]
  simp only [FanBound.groupedPairScore,FanBound.levelKernel,
    FanBound.GroupedLevelFamily.rejected,FanBound.GroupedLevelFamily.ownerTimes,
    FanBound.GroupedLevelFamily.owner,toFamily,FanBound.rejectionStepWeights,
    mem_compl,mem_filter,mem_univ,true_and,not_not,FanBound.arrivalStepPath,hclock]
  simp_rw [hp]
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  unfold ownerPairRow
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : D.familyItem ⟨j,i⟩ ∈ S <;> simp [hi]

theorem familyFixed_le_N (S : Finset (Fin D.groundSize)) : D.familyFixed S ≤ N := by
  classical
  have hc : ((univ.filter (fun j : Fin m => j.val < N)).card : ℝ) ≤ N := by
    have h := FanBound.boundary_count_margins m N 0
    simpa using (show ((univ.filter (fun j : Fin m =>
      ¬(N ≤ j.val ∧ j.val+0 < m))).card : ℝ) ≤ N+0 by exact_mod_cast h)
  calc
    D.familyFixed S ≤ ∑ j : Fin m, if j.val < N then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      split_ifs
      · apply (div_le_one (by exact_mod_cast D.size_pos j : (0 : ℝ) < D.size j)).mpr
        exact_mod_cast (card_filter_le (univ : Finset (Fin (D.size j))) _).trans_eq (card_fin _)
      · exact le_refl _
    _ ≤ N := by simpa using hc

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## Transfer.PriorAlgebra -/
section
namespace SubmodularSecretary.Transfer
open Finset

 theorem uniformAverage_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAverage (fun x => f x+g x) = uniformAverage f+uniformAverage g := by
  simp [uniformAverage, sum_add_distrib, mul_add]

 theorem uniformAverage_sum {α ι : Type*} [Fintype α] (I : Finset ι) (f : ι → α → ℝ) :
    uniformAverage (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, uniformAverage (f i) := by
  unfold uniformAverage
  rw [sum_comm, mul_sum]

 theorem mixture_loss_error_sum {N : ℕ} {δ : ℚ} {π : Fin N → ℚ}
    (hπ : ∑ d, π d = 1) (Y : ℝ) (p : Fin N → ℝ) :
    (∑ d, ((δ : ℝ)*(π d : ℝ)*p d +
      ((δ : ℝ)*(π d : ℝ)/(4*Y^2)+2/Y^2))) =
      (∑ d, (δ : ℝ)*(π d : ℝ)*p d) + (δ : ℝ)/(4*Y^2) + 2*N/Y^2 := by
  have hp : (∑ d, (π d : ℝ)) = 1 := by exact_mod_cast hπ
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, hp, mul_one, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end SubmodularSecretary.Transfer
end

/-! ## Transfer.PriorWeightedSum -/
section
/-! Finite prior averaging commutes with weighted owner sums. -/
namespace SubmodularSecretary.Transfer
open Finset

 theorem uniformAverage_mul {α : Type*} [Fintype α] (q : ℝ) (f : α → ℝ) :
    uniformAverage (fun x => q*f x) = q*uniformAverage f := by
  simp only [uniformAverage, mul_sum]
  ring

 theorem uniformAverage_weighted_sum_bound {α : Type*} [Fintype α] {ν : ℕ}
    (hν : 0 < ν) (f g : Fin ν → α → ℝ) (q ε : ℝ) (hq : 0 ≤ q)
    (h : ∀ i, uniformAverage (f i) ≤ uniformAverage (g i)+ε) :
    uniformAverage (fun x => ∑ i, (q/(ν : ℝ))*f i x) ≤
      q*uniformAverage (fun x => ∑ i, g i x/(ν : ℝ))+q*ε := by
  rw [uniformAverage_sum, uniformAverage_sum]
  simp only [uniformAverage_mul, uniformAverage_div]
  have hh := sum_le_sum (s := (univ : Finset (Fin ν)))
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (div_nonneg hq (Nat.cast_nonneg ν)))
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  simp only [mul_add,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum] at hh
  simp only [← mul_sum, ← sum_div]
  convert hh using 1 <;> field_simp <;> ring

end SubmodularSecretary.Transfer
end

/-! ## FanGlue.FamilyPairReward -/
section
/-! Convert the actual full-policy deficit to a reward estimate, pointwise
in the private seed and distinct arrival clocks. -/
namespace SubmodularSecretary.FanGlue
open Finset
set_option backward.isDefEq.respectTransparency false
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

noncomputable def pairBeforeFraction (hq : 0 < q)
    (π : ∀ j, Equiv.Perm (Fin (D.size j))) (j : Fin m) (hj : N ≤ j.val)
    (i : Fin (D.size j)) (d : Fin N)
    (times : Fin D.groundSize → ℝ) (S : Finset (Fin D.groundSize)) : ℝ :=
  let ℓ := FanBound.cyclicPrevious j (d.val+1)
  let Q := D.familyPairRoles hq j hj i d
  ((Q.image (π ℓ).symm ∩ D.selectedBeforeSlots times S ℓ (times (D.familyItem ⟨j,i⟩))).card : ℝ)/Q.card

theorem family_pair_prior_reward {Ω : Type} (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {Y : ℕ} (hY : 0 < Y) (hprecise : ∀ d, Y^2 ≤ 12*a d)
    {ε : ℝ}
    (hsmall : ∀ ℓ, (Fintype.card {x // (D.place x).1 = ℓ} : ℝ)/(D.size ℓ : ℝ) ≤ ε)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q)))
    (j : Fin m) (hj : N ≤ j.val) (i : Fin (D.size j)) (d : Fin N)
    (P : TimedPolicy Ω D.groundSize) (k : ℕ) (seed : Ω)
    (times : Fin D.groundSize → ℝ) (ht : Function.Injective times) :
    let S := fun π => timedOutput P k ((D.toFamily hq hm hfrac hocc).objective τ π) seed times
    let ac := fun π => if D.familyItem ⟨j,i⟩ ∈ S π then (1 : ℝ) else 0
    Transfer.uniformAverage (fun π => ac π * (1-D.pairBeforeFraction hq π j hj i d times (S π))) ≤
      Transfer.uniformAverage (fun π => ac π *
        (1-D.beforeFraction times (S π) (FanBound.cyclicPrevious j (d.val+1))
          (times (D.familyItem ⟨j,i⟩)))) + (ε+1/(Y : ℝ)) := by
  classical
  let F := FanBound.multiLevelFanObjective (fun c => 12*(D.componentBlocks c+1)) D.size
    (D.familyGood hq τ) D.familyItem (D.componentSlot hq) D.familyValue D.familyWeight D.familyFixed
  let S := fun π => timedOutput P k (F π) seed times
  let owner := D.familyItem ⟨j,i⟩
  let history := Transfer.historyBefore (timedArrivals univ times) owner
  let ac := fun π => if owner ∈ S π then (1 : ℝ) else 0
  have ho : owner ∉ history.toFinset := by
    simpa only [List.mem_toFinset] using
      Transfer.not_mem_historyBefore (timedArrivals univ times) owner
  have ha' π : 0 ≤ ac π ∧ ac π ≤ 1 := by
    dsimp [ac]
    split_ifs <;> norm_num
  have hb := D.family_pair_prior_deficit hq ha hm hfrac hocc hY hprecise hsmall
    τ j hj i d P k seed times history ho ac ha'
  dsimp only at hb
  have he π :
      Transfer.prefixAcceptedSlots P k seed times history
        (fun x => D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),x⟩) (F π) =
      D.selectedBeforeSlots times (S π) (FanBound.cyclicPrevious j (d.val+1)) (times owner) :=
    prefix_slots_eq_final_before P k (F π) seed times ht owner _
  change Transfer.uniformAverage (fun π => ac π *
    ((Transfer.prefixAcceptedSlots P k seed times history
      (fun x => D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),x⟩) (F π)).card /
       (D.size (FanBound.cyclicPrevious j (d.val+1)) : ℝ) -
     (((D.familyPairRoles hq j hj i d).image (π (FanBound.cyclicPrevious j (d.val+1))).symm ∩
       Transfer.prefixAcceptedSlots P k seed times history
         (fun x => D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),x⟩) (F π)).card : ℝ) /
       (D.familyPairRoles hq j hj i d).card)) ≤ _ at hb
  simp_rw [he] at hb
  exact pair_reward_of_prior_deficit ac
    (fun π => D.beforeFraction times (S π) (FanBound.cyclicPrevious j (d.val+1)) (times owner))
    (fun π => D.pairBeforeFraction hq π j hj i d times (S π)) _ hb

theorem pair_weight_group (hq : 0 < q)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (j : Fin m) (hj : N ≤ j.val) (d : Fin N) (z : ℝ) :
    D.familyWeight (pairComponent j) * (12*a d : ℕ) * z =
      (FanBound.harmonicWeight N d/(2*(D.size j : ℝ))) * z := by
  simp only [familyWeight,componentOwner_pair,if_pos hj]
  rw [← hfrac]
  have hn : (D.size j : ℝ) ≠ 0 := by exact_mod_cast (D.size_pos j).ne'
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  <;> ring

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.PairRowAlgebra -/
section
/-! Finite weighted sums for the half-weighted pair rows. -/
namespace SubmodularSecretary.FanGlue
open Finset Transfer

theorem pair_coefficient_sum {n N : ℕ} (hn : 0 < n) (w : Fin N → ℝ)
    (hw : ∑ d, w d = 1) :
    (∑ _i : Fin n, ∑ d : Fin N, w d/(2*(n : ℝ))) = 1/2 := by
  simp_rw [← sum_div,hw]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem pair_score_sum {n N : ℕ} (hn : 0 < n) (w : Fin N → ℝ)
    (hw : ∑ d, w d = 1) (ac : Fin n → ℝ) (p : Fin n → Fin N → ℝ) :
    (∑ i : Fin n, ∑ d : Fin N, (w d/(2*(n : ℝ)))*ac i*(1-p i d)) =
      (∑ i, (ac i/(n : ℝ))*(1-∑ d, w d*p i d))/2 := by
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  have he d : (w d/(2*(n : ℝ)))*ac i*(1-p i d) =
      (ac i/(2*(n : ℝ)))*(w d-w d*p i d) := by ring
  simp_rw [he]
  rw [← mul_sum,sum_sub_distrib,hw]
  ring

theorem weighted_pair_prior_sum {α : Type*} [Fintype α] {n N : ℕ}
    (hn : 0 < n) (w : Fin N → ℝ) (hw : ∑ d, w d = 1) (hw0 : ∀ d, 0 ≤ w d)
    (f g : Fin n → Fin N → α → ℝ) (ε : ℝ)
    (h : ∀ i d, uniformAverage (f i d) ≤ uniformAverage (g i d)+ε) :
    uniformAverage (fun π => ∑ i : Fin n, ∑ d : Fin N, (w d/(2*(n : ℝ)))*f i d π) ≤
      uniformAverage (fun π => ∑ i : Fin n, ∑ d : Fin N, (w d/(2*(n : ℝ)))*g i d π)+ε/2 := by
  simp_rw [uniformAverage_sum,uniformAverage_mul]
  have hh := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    sum_le_sum (s := (univ : Finset (Fin N))) (fun d _ =>
      mul_le_mul_of_nonneg_left (h i d) (show 0 ≤ w d/(2*(n : ℝ)) from div_nonneg (hw0 d) (by positivity))))
  simp only [mul_add,sum_add_distrib] at hh
  have he : (∑ _i : Fin n, ∑ d : Fin N, (w d/(2*(n : ℝ)))*ε) = ε/2 := by
    simp_rw [← sum_mul]
    rw [pair_coefficient_sum hn w hw]
    ring
  rwa [he] at hh

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyPairRow -/
section
/-! Each active pair row, evaluated under the full policy oracle, is bounded
by its accepted-owner score plus half the finite sampling error. -/
namespace SubmodularSecretary.FanGlue
open Finset
set_option backward.isDefEq.respectTransparency false
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

noncomputable def pairContribution (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (S : Finset (Fin D.groundSize)) : ℝ :=
  D.familyWeight (pairComponent j) * D.familyValue (pairComponent j)
    (FanBound.fanCarriedAtoms
      (FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ (pairComponent j))
        D.familyItem (D.componentSlot hq (pairComponent j)) π) S)

theorem pairContribution_zero (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (hj : ¬N ≤ j.val) (S : Finset (Fin D.groundSize)) :
    D.pairContribution hq τ π j S = 0 := by
  simp [pairContribution,familyWeight,hj]

theorem pairContribution_pointwise (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (j : Fin m) (hj : N ≤ j.val) (times : Fin D.groundSize → ℝ)
    (S : Finset (Fin D.groundSize)) :
    D.pairContribution hq τ π j S ≤
      ∑ i : Fin (D.size j), ∑ d : Fin N,
        (FanBound.harmonicWeight N d/(2*(D.size j : ℝ))) *
        ((if D.familyItem ⟨j,i⟩ ∈ S then (1 : ℝ) else 0) *
          (1-D.pairBeforeFraction hq π j hj i d times S)) := by
  classical
  unfold pairContribution
  rw [D.familyValue_pair,parallelPairValue_carried,D.familyPairGroup_sum hq j hj,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  let T := S.filter (fun x => times x < times (D.familyItem ⟨j,i⟩))
  have h := D.familyPairGroup_value_bound hq ha τ π j hj i d S T (filter_subset _ _)
  dsimp only at h
  have he :
      univ.filter (fun r => D.familyItem ⟨FanBound.cyclicPrevious j (d.val+1),r⟩ ∈ T) =
      D.selectedBeforeSlots times S (FanBound.cyclicPrevious j (d.val+1))
        (times (D.familyItem ⟨j,i⟩)) := by
    ext r
    simp [T,selectedBeforeSlots]
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_left h (D.familyWeight_nonnegative (pairComponent j))
  refine hh.trans_eq ?_
  change D.familyWeight (pairComponent j) *
    ((12*a d : ℕ) * (if D.familyItem ⟨j,i⟩ ∈ S then (1 : ℝ) else 0) *
      (1-D.pairBeforeFraction hq π j hj i d times S)) = _
  rw [← mul_assoc,← mul_assoc,D.pair_weight_group hq hfrac j hj]
  ring

theorem pairContribution_prior {Ω : Type} (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (hN : 1 ≤ N) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {Y : ℕ} (hY : 0 < Y) (hprecise : ∀ d, Y^2 ≤ 12*a d)
    {ε : ℝ}
    (hsmall : ∀ ℓ, (Fintype.card {x // (D.place x).1 = ℓ} : ℝ)/(D.size ℓ : ℝ) ≤ ε)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (j : Fin m) (hj : N ≤ j.val)
    (P : TimedPolicy Ω D.groundSize) (k : ℕ) (seed : Ω)
    (times : Fin D.groundSize → ℝ) (ht : Function.Injective times) :
    let S := fun π => timedOutput P k ((D.toFamily hq hm hfrac hocc).objective τ π) seed times
    Transfer.uniformAverage (fun π => D.pairContribution hq τ π j (S π)) ≤
      Transfer.uniformAverage (fun π => D.ownerPairRow times (S π) j)+(ε+1/(Y : ℝ))/2 := by
  classical
  let S := fun π => timedOutput P k ((D.toFamily hq hm hfrac hocc).objective τ π) seed times
  let ac := fun i π => if D.familyItem ⟨j,i⟩ ∈ S π then (1 : ℝ) else 0
  let f := fun i d π => ac i π*(1-D.pairBeforeFraction hq π j hj i d times (S π))
  let g := fun i (d : Fin N) π => ac i π*(1-D.beforeFraction times (S π)
    (FanBound.cyclicPrevious j (d.val+1)) (times (D.familyItem ⟨j,i⟩)))
  have hh := weighted_pair_prior_sum (D.size_pos j) (FanBound.harmonicWeight N)
    (FanBound.harmonicWeight_sum hN) (FanBound.harmonicWeight_nonneg N) f g (ε+1/(Y : ℝ))
    (fun i d => D.family_pair_prior_reward hq ha hm hfrac hocc hY hprecise hsmall
      τ j hj i d P k seed times ht)
  have hp := Transfer.uniformAverage_mono (fun π =>
    D.pairContribution_pointwise hq ha hfrac τ π j hj times (S π))
  have hg π : (∑ i : Fin (D.size j), ∑ d : Fin N,
      (FanBound.harmonicWeight N d/(2*(D.size j : ℝ)))*g i d π) =
      D.ownerPairRow times (S π) j := by
    simpa only [g,ownerPairRow,ac,mul_assoc] using
      pair_score_sum (D.size_pos j) (FanBound.harmonicWeight N) (FanBound.harmonicWeight_sum hN)
        (fun i => ac i π)
        (fun i d => D.beforeFraction times (S π) (FanBound.cyclicPrevious j (d.val+1))
          (times (D.familyItem ⟨j,i⟩)))
  simp_rw [hg] at hh
  exact hp.trans hh

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyRawPair -/
section
/-! Identify the exact W6 remainder and sum the actual pair-row estimates. -/
namespace SubmodularSecretary.FanGlue
open Finset
set_option backward.isDefEq.respectTransparency false
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

theorem toFamily_remainder (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (S : Finset (Fin D.groundSize)) :
    (D.toFamily hq hm hfrac hocc).remainder τ π S =
      D.familyFixed S + ∑ j, D.pairContribution hq τ π j S := by
  classical
  let F := D.toFamily hq hm hfrac hocc
  have hf j : fanComponent j ∈ F.activeComponents ↔ N ≤ j.val := by
    change fanComponent j ∈ (univ.filter (fun k : Fin m => N ≤ k.val)).image fanComponent ↔ _
    constructor
    · rintro hk
      obtain ⟨k,hk,he⟩ := mem_image.mp hk
      have he' := fanComponent_injective he
      subst k
      exact (mem_filter.mp hk).2
    · intro hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hp j : pairComponent j ∉ F.activeComponents := by
    intro hh
    obtain ⟨k,_,he⟩ := mem_image.mp hh
    have hs : Sum.inl k = (Sum.inr j : Fin m ⊕ Fin m) :=
      finSumFinEquiv.injective he
    cases hs
  change F.fixed S + ∑ c ∈ univ \ F.activeComponents, F.contribution τ π S c = _
  simp only [sdiff_eq_filter,mem_univ,true_and,sum_filter]
  rw [sum_fan_pair_components]
  apply congrArg (D.familyFixed S + ·)
  apply sum_congr rfl
  intro j _
  simp only [hp,not_false_eq_true,ite_true,hf]
  by_cases hj : N ≤ j.val
  · simp only [hj,not_true_eq_false,ite_false,zero_add]
    rfl
  · have hz : F.contribution τ π S (fanComponent j) = 0 := by
      change D.familyWeight (fanComponent j) * _ = 0
      simp [familyWeight,hj]
    simp only [hj,not_false_eq_true,ite_true,hz,zero_add]
    rfl

theorem toFamily_rawPairBound (hq : 0 < q) (ha : ∀ d, 0 < a d)
    (hN : 1 ≤ N) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {Y : ℕ} (hY : 0 < Y) (hprecise : ∀ d, Y^2 ≤ 12*a d)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ ℓ, (Fintype.card {x // (D.place x).1 = ℓ} : ℝ)/(D.size ℓ : ℝ) ≤ ε) :
    (D.toFamily hq hm hfrac hocc).RawPairBound ((N : ℝ)+(m : ℝ)*(ε+1/(Y : ℝ))) := by
  classical
  intro Ω P k seed times ht hcc hlt
  let F := D.toFamily hq hm hfrac hocc
  let S := fun τ π => timedOutput P k (F.objective τ π) seed times
  have herr : 0 ≤ ε+1/(Y : ℝ) := add_nonneg hε (by positivity)
  have hrow τ j :
      Transfer.uniformAverage (fun π => D.pairContribution hq τ π j (S τ π)) ≤
      Transfer.uniformAverage (fun π => D.ownerPairRow times (S τ π) j)+(ε+1/(Y : ℝ)) := by
    by_cases hj : N ≤ j.val
    · exact (D.pairContribution_prior hq ha hN hm hfrac hocc hY hprecise hsmall
        τ j hj P k seed times ht).trans (by linarith)
    · simp only [D.pairContribution_zero hq τ _ j hj,Transfer.uniformAverage_const]
      have hn := Transfer.uniformAverage_mono
        (fun π => D.ownerPairRow_nonnegative hN times (S τ π) j)
      rw [Transfer.uniformAverage_const] at hn
      exact add_nonneg hn herr
  have hτ τ :
      Transfer.uniformAverage (fun π => F.remainder τ π (S τ π)) ≤
      Transfer.uniformAverage (fun π => FanBound.groupedPairScore N D.size
        (F.ownerTimes times) (F.rejected (S τ π))) + ((N : ℝ)+(m : ℝ)*(ε+1/(Y : ℝ))) := by
    have hfixed := Transfer.uniformAverage_mono (fun π => D.familyFixed_le_N (S τ π))
    rw [Transfer.uniformAverage_const] at hfixed
    have hsumrows := sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => hrow τ j)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsumrows
    have he π : F.remainder τ π (S τ π) =
        D.familyFixed (S τ π)+∑ j, D.pairContribution hq τ π j (S τ π) :=
      D.toFamily_remainder hq hm hfrac hocc τ π (S τ π)
    have hs π : FanBound.groupedPairScore N D.size (F.ownerTimes times)
        (F.rejected (S τ π)) = ∑ j, D.ownerPairRow times (S τ π) j :=
      D.toFamily_pairScore hq hm hfrac hocc (S τ π) times hcc
    simp_rw [he,hs,Transfer.uniformAverage_add,Transfer.uniformAverage_sum]
    have hh := add_le_add hfixed hsumrows
    convert hh using 1 <;> first | rfl | ring
  have hh := Transfer.uniformAverage_mono hτ
  rw [Transfer.uniformAverage_add,Transfer.uniformAverage_const] at hh
  exact hh

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyLower -/
section
/-! Clean items realize almost all owner mass for every role permutation. -/
namespace SubmodularSecretary.FanGlue
open Finset
namespace PairedRouting
variable {m N q : ℕ} {a : Fin N → ℕ} {hsum : (∑ d, a d) = q}
variable (D : PairedRouting m N q a hsum)

noncomputable def cleanItems (π : ∀ j, Equiv.Perm (Fin (D.size j))) :
    Finset (Fin D.groundSize) := by
  classical
  exact univ.filter (fun z => ∀ x, D.familyItem
    ((Equiv.sigmaCongrRight (fun j => (π j).symm)) (D.place x)) ≠ z)

theorem cleanItems_bad_absent (hq : 0 < q)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j)))
    (c : Fin (m+m)) (i : Fin (12*(D.componentBlocks c+1))) :
    FanBound.multiLevelFanCarrier D.size (D.familyGood hq τ c)
      D.familyItem (D.componentSlot hq c) π (.inr i) ∉ D.cleanItems π := by
  classical
  intro hi
  have h := (mem_filter.mp hi).2 (D.componentIndex hq ⟨c,i⟩)
  exact h rfl

theorem cleanItems_owner_count (π : ∀ j, Equiv.Perm (Fin (D.size j))) (j : Fin m) :
    D.size j ≤
      (univ.filter (fun i : Fin (D.size j) => D.familyItem ⟨j,i⟩ ∈ D.cleanItems π)).card +
      Fintype.card {x // (D.place x).1 = j} := by
  classical
  let P := fun i : Fin (D.size j) => ∃ x, D.familyItem
    ((Equiv.sigmaCongrRight (fun j => (π j).symm)) (D.place x)) = D.familyItem ⟨j,i⟩
  let f : {i // P i} → {x // (D.place x).1 = j} := fun i =>
    ⟨Classical.choose i.property,by
      have h := D.familyItem.injective (Classical.choose_spec i.property)
      exact congrArg Sigma.fst h⟩
  have hf : Function.Injective f := by
    intro i k hik
    have he : Classical.choose i.property = Classical.choose k.property :=
      congrArg Subtype.val hik
    apply Subtype.ext
    have hi := Classical.choose_spec i.property
    have hk := Classical.choose_spec k.property
    rw [he] at hi
    have hh := D.familyItem.injective (hi.symm.trans hk)
    exact eq_of_heq (Sigma.mk.inj hh).2
  have hcard := Fintype.card_le_of_injective f hf
  have he : univ.filter (fun i : Fin (D.size j) =>
      D.familyItem ⟨j,i⟩ ∈ D.cleanItems π) = univ.filter (fun i => ¬P i) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,cleanItems,P,not_exists]
  rw [he]
  have hcount := card_filter_add_card_filter_not (s := (univ : Finset (Fin (D.size j)))) P
  have hc : (univ.filter P).card ≤ Fintype.card {x // (D.place x).1 = j} := by
    simpa only [Fintype.card_subtype] using hcard
  rw [card_fin] at hcount
  calc
    D.size j = (univ.filter P).card + (univ.filter (fun i => ¬P i)).card := hcount.symm
    _ ≤ Fintype.card {x // (D.place x).1 = j} + (univ.filter (fun i => ¬P i)).card :=
      Nat.add_le_add_right hc _
    _ = _ := Nat.add_comm _ _

theorem cleanItems_fraction (π : ∀ j, Equiv.Perm (Fin (D.size j))) {ε : ℝ}
    (hsmall : ∀ j, (Fintype.card {x // (D.place x).1 = j} : ℝ)/(D.size j : ℝ) ≤ ε)
    (j : Fin m) :
    1-ε ≤ ((univ.filter (fun i : Fin (D.size j) =>
      D.familyItem ⟨j,i⟩ ∈ D.cleanItems π)).card : ℝ)/D.size j := by
  have hn : (0 : ℝ) < D.size j := by exact_mod_cast D.size_pos j
  have hc : (D.size j : ℝ) ≤
      ((univ.filter (fun i : Fin (D.size j) => D.familyItem ⟨j,i⟩ ∈ D.cleanItems π)).card : ℝ) +
      (Fintype.card {x // (D.place x).1 = j} : ℝ) := by
    exact_mod_cast D.cleanItems_owner_count π j
  have hs := (div_le_iff₀ hn).mp (hsmall j)
  apply (le_div_iff₀ hn).mpr
  nlinarith

theorem toFamily_clean_value (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j))) :
    (D.toFamily hq hm hfrac hocc).objective τ π (D.cleanItems π) =
      D.ownerMass (D.cleanItems π) := by
  classical
  rw [← D.ownerMass_decomposition hq τ]
  apply congrArg (D.familyFixed (D.cleanItems π) + ·)
  apply sum_congr rfl
  intro c _
  congr 1
  exact D.familyValue_carried_clean c _ _ (D.cleanItems_bad_absent hq τ π c)

theorem toFamily_optimum_lower (hq : 0 < q) (hm : 2*N < m)
    (hfrac : ∀ d, (a d : ℝ)/(q : ℝ) = FanBound.harmonicWeight N d)
    (hocc : ∀ ℓ, Fintype.card {x // (D.place x).1 = ℓ} < D.size ℓ)
    {ε : ℝ}
    (hsmall : ∀ j, (Fintype.card {x // (D.place x).1 = j} : ℝ)/(D.size j : ℝ) ≤ ε)
    (τ : ∀ j, Equiv.Perm (Fin (D.size j*q))) (π : ∀ j, Equiv.Perm (Fin (D.size j))) :
    (m : ℝ)*(1-ε) ≤ optimum D.groundSize ((D.toFamily hq hm hfrac hocc).objective τ π) := by
  have hl : (m : ℝ)*(1-ε) ≤ D.ownerMass (D.cleanItems π) := by
    calc
      _ = ∑ _j : Fin m, (1-ε) := by simp; ring
      _ ≤ _ := sum_le_sum (fun j _ => D.cleanItems_fraction π hsmall j)
  rw [← D.toFamily_clean_value hq hm hfrac hocc τ π] at hl
  exact hl.trans (le_optimum _ _ _ (by
    exact (card_le_card (subset_univ _)).trans_eq (card_fin _)))

end PairedRouting
end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.FamilyExistence -/
section
/-! All static and objective-validity clauses of the exact grouped
construction. The online RawPairBound clause is deliberately separate. -/
namespace SubmodularSecretary.FanGlue
open Finset

/-- The exact construction statement with only its RawPairBound clause
omitted. This supporting theorem does not discharge TransferGroupedConstruction. -/
theorem exists_grouped_family_valid (m N n₀ Q : ℕ) (hN : 1 ≤ N) (hm : 2*N < m)
    {δ : ℝ} (hδ : 0 < δ) (Y : ℕ) (hY : 1 ≤ Y) :
    ∃ q g : ℕ, ∃ D : FanBound.GroupedLevelFamily m N q (m+m) g,
      Q ≤ q ∧ 1 ≤ g ∧ (∀ j, n₀ ≤ D.size j) ∧ D.HasLoads δ δ ∧
      ∀ τ π, Normalized (D.objective τ π) ∧ Nonnegative (D.objective τ π) ∧
        Submodular (D.objective τ π) ∧ (∀ x, D.objective τ π {x} ≤ 1/(Y : ℝ)) ∧
        (m : ℝ)*(1-1/(4*(Y : ℝ)^2)) ≤ optimum g (D.objective τ π) ∧
        optimum g (D.objective τ π) ≤ m := by
  obtain ⟨q,a,hQ,hq,ha,hsum,hfrac,hprecise⟩ := grouped_token_counts_precise N Q Y hN
  let ε : ℝ := min (min (δ/2) (1/2)) (1/(4*(Y : ℝ)^2))
  have hε : 0 < ε := by
    have : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
    dsimp [ε]
    positivity
  obtain ⟨R,hsize,hocc⟩ := exists_paired_routing m N q (max n₀ Y) a hsum hm hε
  let D := R.toFamily hq hm hfrac (fun j => (hocc j).1)
  have hload := R.toFamily_hasLoads hq hm hfrac (fun j => (hocc j).1) hδ
    (fun j => (hocc j).2.trans (min_le_left _ _))
  refine ⟨q,R.groundSize,D,hQ,R.groundSize_pos (by omega),
    (fun j => (le_max_left _ _).trans (hsize j)),hload,?_⟩
  intro τ π
  have hb := R.toFamily_basic hq hm hfrac (fun j => (hocc j).1) τ π
  refine ⟨hb.1,hb.2.1,hb.2.2,?_,?_,?_⟩
  · exact R.toFamily_singleton hq hm hfrac (fun j => (hocc j).1) hY
      (fun j => (le_max_right _ _).trans (hsize j)) τ π
  · exact R.toFamily_optimum_lower hq hm hfrac (fun j => (hocc j).1)
      (fun j => (hocc j).2.trans (min_le_right _ _)) τ π
  · exact R.toFamily_optimum_le_m hq hm hfrac (fun j => (hocc j).1) τ π

end SubmodularSecretary.FanGlue
end

/-! ## FanGlue.Construction -/
section
namespace SubmodularSecretary.FanGlue
open Finset

/-- Exact W6 grouped construction, including its full-policy raw pair bound.
The family and both independent finite priors are chosen before the policy. -/
theorem groupedConstruction : GroupedConstruction := by
  intro m N n₀ Q hN hm hn₀ hQ₀ δ hδ Y hY
  obtain ⟨q,a,hQ,hq,ha,hsum,hfrac,hprecise⟩ := grouped_token_counts_precise N Q Y hN
  let ε : ℝ := min (min (δ/2) (1/2)) (1/(4*(Y : ℝ)^2))
  have hε : 0 < ε := by
    have : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
    dsimp [ε]
    positivity
  obtain ⟨R,hsize,hocc⟩ := exists_paired_routing m N q (max n₀ Y) a hsum hm hε
  let D := R.toFamily hq hm hfrac (fun j => (hocc j).1)
  have hload := R.toFamily_hasLoads hq hm hfrac (fun j => (hocc j).1) hδ
    (fun j => (hocc j).2.trans (min_le_left _ _))
  have hsmall : ∀ j, (Fintype.card {x // (R.place x).1 = j} : ℝ)/(R.size j : ℝ) ≤
      1/(4*(Y : ℝ)^2) := fun j => (hocc j).2.trans (min_le_right _ _)
  have hraw := R.toFamily_rawPairBound hq ha hN hm hfrac (fun j => (hocc j).1)
    hY hprecise (by positivity : (0 : ℝ) ≤ 1/(4*(Y : ℝ)^2)) hsmall
  refine ⟨q,m+m,R.groundSize,D,hQ,R.groundSize_pos (by omega),
    (fun j => (le_max_left _ _).trans (hsize j)),hload,hraw,?_⟩
  intro τ π
  have hb := R.toFamily_basic hq hm hfrac (fun j => (hocc j).1) τ π
  refine ⟨hb.1,hb.2.1,hb.2.2,?_,?_,?_⟩
  · exact R.toFamily_singleton hq hm hfrac (fun j => (hocc j).1) hY
      (fun j => (le_max_right _ _).trans (hsize j)) τ π
  · exact R.toFamily_optimum_lower hq hm hfrac (fun j => (hocc j).1) hsmall τ π
  · exact R.toFamily_optimum_le_m hq hm hfrac (fun j => (hocc j).1) τ π

end SubmodularSecretary.FanGlue
end
