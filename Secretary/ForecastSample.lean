import Secretary.Forecast

/-! Removing an available element and comparing the resulting forecasts.
The sample functional is H₀ in the scalar argument. -/
open Finset SubmodularSecretary
namespace Secretary.General.Forecast
noncomputable section
variable {n : ℕ} {f : Objective n} {d : Fin n → ℝ} {A B C D J K U : Items n} {i : Fin n}

theorem widen (f : Objective n) (d : Fin n → ℝ) (J : Items n)
    (h₁ : A ⊆ C) (h₂ : C ⊆ D) (h₃ : D ⊆ B) :
    value f d A B J ≤ value f d C D J := by
  obtain ⟨X,hX,hx,he⟩ := realize f d h₂ J
  rw [he]
  exact test _ _ _ (h₁.trans hX) (hx.trans h₃)

theorem available_step (f : Objective n) (d : Fin n → ℝ) (U A J : Items n) (i : Fin n) :
    capped f d (insert i U) A J = capped f d U A J + min 0 (pin f d U A i J) := by
  rw [pin,← min_add_add_left,add_zero,add_sub_cancel]
  unfold capped
  have h : A ∪ insert i U = insert i A ∪ U := by ext; simp
  apply le_antisymm
  · apply le_min
    · exact widen _ _ _ Subset.rfl subset_union_left (union_subset_union Subset.rfl (subset_insert _ _))
    · rw [h]
      exact widen _ _ _ (subset_insert _ _) subset_union_left Subset.rfl
  obtain ⟨X,hX,hx,he⟩ := realize f d (show A ⊆ A ∪ insert i U from subset_union_left) J
  rw [he]
  by_cases hi : i ∈ X
  · rw [h] at hx
    exact min_le_of_right_le (test f d J (insert_subset hi hX) hx)
  apply min_le_of_left_le
  apply test f d J hX
  intro a ha
  have := hx ha
  simp at this ⊢
  grind

theorem marginal_release (hs : Submodular f) (hd : ∀ a, 0 ≤ d a)
    (U A J : Items n) (i x : Fin n) :
    capped f d (insert x U) A (insert i J) - capped f d (insert x U) A J ≤
      capped f d U A (insert i J) - capped f d U A J := by
  rw [available_step,available_step]
  have h := min_le_min_right (0:ℝ) (pin_antitone hs hd U A x (subset_insert i J))
  rw [min_comm _ 0,min_comm _ 0] at h
  linarith

theorem sample_upper (f : Objective n) (hd : ∀ a, 0 ≤ d a) (hj : J ⊆ K) (hk : K ⊆ U) :
    capped f d U ∅ J ≤ sample f d K := by
  apply le_trans (capped_mono hd f U ∅ hj)
  exact widen f d K Subset.rfl (empty_subset _) (hk.trans subset_union_right)

theorem sample_lower (f : Objective n) (d : Fin n → ℝ) (ha : A ∪ U ⊆ K) (hj : J ⊆ K)
    (hd : ∀ i ∈ K, i ∉ A → i ∉ J → d i = 0) : sample f d K ≤ capped f d U A J := by
  obtain ⟨X,hX,hx,he⟩ := capped_min f d U A J
  have hl : loss d J X = loss d K X := by
    apply sum_subset (sdiff_subset_sdiff hj Subset.rfl)
    intro i hi h
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    exact hd i hi (fun hh => hx (hX hh)) (fun hh => h (mem_sdiff.mpr ⟨hh,hx⟩))
  rw [he,hl]
  exact test _ _ _ (empty_subset _) (hx.trans ha)

theorem sample_bound (hs : Submodular f) (hd : ∀ a, 0 ≤ d a) (ha : A ⊆ K) :
    sample f d K ≤ f A + ∑ i ∈ K, min (d i) (gain f A i) := by
  have h (J : Items n) (hj : J ⊆ K) :
      capped f d K A J ≤ f A + ∑ i ∈ J, min (d i) (gain f A i) := by
    induction J using Finset.induction_on with
    | empty => simpa using empty_le f d K A
    | @insert i J hi ih =>
      have hp := capped_marginal hs hd A (hj (mem_insert_self _ _)) hi
      have hr := ih ((subset_insert _ _).trans hj)
      rw [sum_insert hi]
      linarith
  apply le_trans _ (h K Subset.rfl)
  exact widen f d K (empty_subset A) subset_union_left (union_subset ha Subset.rfl)

end
end Secretary.General.Forecast
