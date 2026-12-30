import Secretary.ActiveOwners

/-! At a purchase the drop in the number of high owners covers both a
high owner buyer and the owners who become low nonloops. Credit that
dropped earlier is carried forward at the decreasing price gamma. -/
open Finset SubmodularSecretary
namespace Secretary.Payments
open Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (A : Items n) (x : Fin n) (v : ℝ)
variable (hm : MonotoneObjective f) (hf : Submodular f)

def lost := (active f V z O A \ active f V z O (insert x A)).filter fun i =>
  i ∉ insert x A ∧ M.indep (insert i (insert x A)) = true

include hm hf in
theorem active_anti {B : Items n} (h : A ⊆ B) :
    active f V z O B ⊆ active f V z O A := by
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hg.trans (diminishing f V hm hf h i)⟩

include hm hf in
theorem drop_covers (hz : 0 < z) :
    ((lost M f V z O A x).card : ℝ) +
      (if x ∈ active f V z O A then 1 else 0) ≤
    ((active f V z O A).card : ℝ) - (active f V z O (insert x A)).card := by
  have ht := active_anti f V z O A hm hf (subset_insert x A)
  have hh : lost M f V z O A x ⊆ active f V z O A \ active f V z O (insert x A) :=
    filter_subset _ _
  have he := card_sdiff_add_card_eq_card ht
  rw [le_sub_iff_add_le]
  split
  next hx =>
    have h' : x ∉ active f V z O (insert x A) := by
      intro hg
      have h := (mem_filter.mp hg).2
      simp [gain,hz.not_ge] at h
    have hn : x ∉ lost M f V z O A x :=
      fun h => (mem_filter.mp h).2.1 (mem_insert_self ..)
    have h := card_le_card (insert_subset (mem_sdiff.mpr ⟨hx,h'⟩) hh)
    rw [card_insert_of_notMem hn] at h
    exact_mod_cast (Nat.add_le_add_right h _).trans_eq he
  · rw [add_zero]
    exact_mod_cast (Nat.add_le_add_right (card_le_card hh) _).trans_eq he

def target :=
  layer (gain f V A x) z -
    (if x ∈ exterior f V z M O then gamma v * layer (gain f V A x) z else 0) +
    gamma v * ((lost M f V z O A x).card : ℝ)

theorem gamma_nonneg (hv : v ∈ Set.Icc cutoff 1) : 0 ≤ gamma v := by
  have he : clip v = v := by rw [clip,max_eq_right hv.1,min_eq_right hv.2]
  exact he ▸ (gamma_bounds v).1

include hm hf in
theorem step_charge (hz : 0 < z) (hv : v ∈ Set.Icc cutoff 1)
    (hi : M.indep (insert x A) = true) :
    target M f V z O A x v + gamma v * reserve f V z O (insert x A) ≤
    payment f V O A x v z + gamma v * reserve f V z O A := by
  have hc := mul_le_mul_of_nonneg_left (drop_covers M f V z O A x hm hf hz) (gamma_nonneg v hv)
  unfold target payment reserve
  by_cases hx : z ≤ gain f V A x
  · have he : layer (gain f V A x) z = 1 := by simp [layer,Set.indicator,hz,hx]
    rw [he]
    by_cases hp : x ∈ ownerSet f V z O ∅
    · have ha : x ∈ active f V z O A := mem_filter.mpr ⟨hp,hx⟩
      have hn : x ∉ exterior f V z M O := fun h => (mem_filter.mp h).2.2.2 hp
      rw [ite_eq_left ha] at hc
      rw [ite_eq_right hn]
      linarith only [hc]
    · have ha : x ∉ active f V z O A := fun h => hp (mem_filter.mp h).1
      have h := (mem_union.mp (high_nonloop f V z M O hm hf A x hi hx)).resolve_left hp
      rw [ite_eq_right ha] at hc
      rw [ite_eq_left h]
      linarith only [hc]
  · have ha : x ∉ active f V z O A := fun h => hx (mem_filter.mp h).2
    rw [ite_eq_right ha] at hc
    have he : layer (gain f V A x) z = 0 := by simp [layer,Set.indicator,hx]
    rw [he,mul_zero,ite_self]
    linarith only [hc]

end
end Secretary.Payments
