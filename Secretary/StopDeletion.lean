import Secretary.StopWeights

/-! Removing an unpurchased element can only increase the probability
of any specified purchase sequence. Empty positions are pooled. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (f : Objective n)

theorem live_card_eq (A P : Items n) (ℓ : ℕ) :
    (live f A P ℓ).card = min ℓ (livePool f A P).card := by
  rw [live,winners,List.toFinset_card_of_nodup (Arrival.ordered_nodup _ _).take,
    List.length_take,Arrival.ordered_length]

variable {P Q : ℝ → Items n}

theorem idleWeight_restrict (e : Stop) (r : Purchases n)
    (h : Q e.time ⊆ P e.time) : idleWeight f P e r ≤ idleWeight f Q e r := by
  have hs : livePool f r.toFinset (Q e.time) ⊆ livePool f r.toFinset (P e.time) :=
    filter_subset_filter _ h
  simp only [idleWeight,options,live_card_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left
    (min_le_min_left _ (card_le_card hs)) _)) (by positivity)

theorem weightAt_delete (x : Fin n) (l : List Stop) (r u : Purchases n)
    (hx : x ∉ u) (hs : ∀ e ∈ l, Q e.time ⊆ P e.time)
    (he : ∀ e ∈ l, ∀ i ∈ P e.time, i ≠ x → i ∈ Q e.time) :
    weightAt f P l r u ≤ weightAt f Q l r u := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    have hi (v : Purchases n) := ih v (fun a ha => hs a (by simp [ha]))
      (fun a ha => he a (by simp [ha]))
    have h := hs e (by simp)
    rw [weightAt_cons,weightAt_cons]
    apply add_le_add (mul_le_mul (idleWeight_restrict f e r h) (hi r)
      (weightAt_bounds _ _ _ _ _).1 (idleWeight_nonneg _ _ _ _))
    apply div_le_div_of_nonneg_right _ (by positivity)
    let G := options f P e r
    have hsub : G.erase x ⊆ options f Q e r := by
      intro i hi
      obtain ⟨hne,hw⟩ := mem_erase.mp hi
      exact live_restrict _ _ _ _ h i (he e (by simp) i (live_mem _ _ _ _ _ hw).1 hne) hw
    have hz : weightAt f P l (x :: r) u = 0 := by
      by_contra hh
      exact hx ((weightAt_support f P hh).1.subset (by simp))
    rw [← sum_erase G (f := fun i => weightAt f P l (i :: r) u) hz]
    exact (sum_le_sum (fun i _ => hi (i :: r))).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (weightAt_bounds _ _ _ _ _).1))

end
end Secretary.RankStop
