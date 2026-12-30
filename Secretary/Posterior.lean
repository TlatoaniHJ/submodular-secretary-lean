import Secretary.Balance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Calendar dependence of the history likelihood formula from §3. This
module analyzes the formula as a function of the births. Identifying the
formula with the law of the stochastic process is a separate obligation. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary
variable {n : ℕ}

theorem Constraint.rank_mono (M : Constraint n) : Monotone M.rank := by
  intro S T h
  apply Finset.sup_mono
  intro B hB
  obtain ⟨hb,hi⟩ := mem_filter.mp hB
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hb).trans h),hi⟩

namespace Calendar
open Arrival Payments
noncomputable section

abbrev Log (n : ℕ) := List (ℝ × Fin n)

def visible (τ : Fin n → ℝ) (t : ℝ) : Items n := univ.filter (fun x => τ x ≤ t)
def prior (l : Log n) (t : ℝ) : Items n := bought (l.filter (fun p => decide (p.1 < t)))

@[simp] theorem mem_visible (τ : Fin n → ℝ) (t : ℝ) (x : Fin n) :
    x ∈ visible τ t ↔ τ x ≤ t := by simp [visible]

theorem visible_mono (τ : Fin n → ℝ) : Monotone (visible τ) := by
  intro s t h x hx
  exact (mem_visible _ _ _).mpr (((mem_visible _ _ _).mp hx).trans h)

theorem prior_mono (l : Log n) : Monotone (prior l) := by
  intro s t h x hx
  simp only [prior,bought,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at *
  obtain ⟨p,⟨hp,ht⟩,hpx⟩ := hx
  exact ⟨p,⟨hp,ht.trans_le h⟩,hpx⟩

variable (M : Constraint n) (f : Objective n)

def compatible (τ : Fin n → ℝ) : Items n → Log n → Prop
  | _, [] => True
  | A, (t,x)::xs =>
    x ∈ ((nominees A (visible τ t) (fun i => f (insert i A))).run M univ).1 ∧
    compatible τ (insert x A) xs

/-- Postponement holds simultaneously in any number of unpurchased coordinates. -/
theorem compatible_later {τ υ : Fin n → ℝ} {l : Log n} {A : Items n}
    (h : τ ≤ υ) (same : ∀ i ∈ bought l, υ i = τ i)
    (old : ∀ t x, (t,x) ∈ l → A ⊆ visible τ t)
    (order : l.Pairwise (fun p q => p.1 < q.1))
    (fixedA : ∀ i ∈ A, υ i = τ i) (hi : M.indep A = true)
    (hc : compatible M f τ A l) : compatible M f υ A l := by
  induction l generalizing A with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨t,x⟩ := p
    rw [compatible] at hc ⊢
    obtain ⟨hx,ht⟩ := hc
    have hb := nominee_basis M univ A (visible τ t) (fun i => f (insert i A))
      (old t x (by simp)) (subset_univ _) hi
    have hxt := (mem_visible _ _ x).mp (mem_sdiff.mp (hb.1 hx)).1
    have hxe : υ x = τ x := same x (by simp [bought])
    have hs : A ⊆ visible υ t := by
      intro i ha
      rw [mem_visible,fixedA i ha]
      exact (mem_visible _ _ i).mp (old t x (by simp) ha)
    have sub : visible υ t ⊆ visible τ t := by
      intro i hy
      exact (mem_visible _ _ _).mpr ((h i).trans ((mem_visible _ _ _).mp hy))
    refine ⟨nominees_restrict M univ A _ hs sub (subset_univ _) hi
      (mem_inter.mpr ⟨hx, by rwa [mem_visible,hxe]⟩), ?_⟩
    obtain ⟨he,ho⟩ := List.pairwise_cons.mp order
    refine ih (fun i hi => same i (by simp [bought] at hi ⊢; exact Or.inr hi))
      ?_ ho ?_ (M.hereditary (insert_subset (mem_union_right _ hx) subset_union_left) hb.2.1.2.1) ht
    · intro s y hy
      exact insert_subset ((mem_visible _ _ _).mpr (hxt.trans (he (s,y) hy).le))
        (old s y (List.mem_cons_of_mem _ hy))
    · intro i hi
      rcases mem_insert.mp hi with rfl|ha
      · exact hxe
      · exact fixedA i ha

def hazard (l : Log n) (τ : Fin n → ℝ) (t : ℝ) :=
  ((M.rank (visible τ t) : ℝ) - (prior l t).card) * t⁻¹

theorem hazard_integrable (l : Log n) (τ : Fin n → ℝ) {s : ℝ} (hs : cutoff ≤ s) :
    IntervalIntegrable (hazard M l τ) volume cutoff s := by
  have hr : Monotone (fun t => (M.rank (visible τ t) : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (M.rank_mono (visible_mono τ h))
  have hc : Monotone (fun t => ((prior l t).card : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (card_le_card (prior_mono l h))
  have ht : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc cutoff s) := by
    rw [Set.uIcc_of_le hs]
    exact continuousOn_id.inv₀ (fun _ h => (cutoff_bounds.1.trans_le h.1).ne')
  exact (hr.intervalIntegrable.sub hc.intervalIntegrable).mul_continuousOn ht

open scoped Classical in
def weight (l : Log n) (s : ℝ) (τ : Fin n → ℝ) : ℝ :=
  if compatible M f τ ∅ l then
    (l.map (fun p => p.1⁻¹)).prod * Real.exp (-(∫ t in cutoff..s, hazard M l τ t))
  else 0

theorem weight_later {τ υ : Fin n → ℝ} {l : Log n} {s : ℝ}
    (hs : cutoff ≤ s) (hp : ∀ p ∈ l, 0 < p.1)
    (order : l.Pairwise (fun p q => p.1 < q.1))
    (h : τ ≤ υ) (same : ∀ i ∈ bought l, υ i = τ i) :
    weight M f l s τ ≤ weight M f l s υ := by
  have hprod : 0 ≤ (l.map (fun p => p.1⁻¹)).prod := by
    apply List.prod_nonneg
    intro a ha
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp ha
    exact inv_nonneg.mpr (hp p hm).le
  have hle : (∫ t in cutoff..s, hazard M l υ t) ≤ ∫ t in cutoff..s, hazard M l τ t := by
    apply intervalIntegral.integral_mono_on hs (hazard_integrable M l υ hs)
      (hazard_integrable M l τ hs)
    intro t ht
    have hsub : visible υ t ⊆ visible τ t := fun i hi =>
      (mem_visible _ _ _).mpr ((h i).trans ((mem_visible _ _ _).mp hi))
    exact mul_le_mul_of_nonneg_right (sub_le_sub (Nat.cast_le.mpr
      (M.rank_mono hsub)) le_rfl) (inv_nonneg.mpr (cutoff_bounds.1.le.trans ht.1))
  unfold weight
  split
  next hc =>
    have hx := compatible_later M f h same (fun _ _ _ => empty_subset _) order
      (fun _ h => by simp at h) M.empty hc
    simp only [hx,ite_true]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle)) hprod
  next =>
    split
    · exact mul_nonneg hprod (Real.exp_pos _).le
    · exact le_rfl

/-- The integral over the early interval is bounded by its share of the
full integral. This form also covers zero mass and a zero-length interval. -/
theorem posterior_integral {g : ℝ → ℝ} (hg : Monotone g)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (∫ x in (0 : ℝ)..a, g x) ≤ a * (∫ x in (0 : ℝ)..b, g x) := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) ha hg.intervalIntegrable
    (intervalIntegrable_const (c := g a)) (fun _ h => hg h.2)
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := g a)) hg.intervalIntegrable (fun _ h => hg h.1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h₁
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (a := 0) (b := a)) (hg.intervalIntegrable (a := a) (b := b))]
  have hn := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab)
  have hm := mul_le_mul_of_nonneg_left h₂ ha
  linarith

theorem posterior_coordinate {l : Log n} {s : ℝ}
    (hs : cutoff ≤ s) (hp : ∀ p ∈ l, 0 < p.1)
    (order : l.Pairwise (fun p q => p.1 < q.1))
    (τ : Fin n → ℝ) (i : Fin n) (hi : i ∉ bought l)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b * (∫ x in (0 : ℝ)..a, weight M f l s (Function.update τ i x)) ≤
    a * (∫ x in (0 : ℝ)..b, weight M f l s (Function.update τ i x)) := by
  apply posterior_integral _ ha hab
  intro x y hxy
  apply weight_later M f hs hp order
  · intro j
    by_cases h : j = i
    · simpa [h] using hxy
    · simp [h]
  · intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    simp [h]

end
end Calendar
end Secretary
