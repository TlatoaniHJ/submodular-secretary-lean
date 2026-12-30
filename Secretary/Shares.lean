import Secretary.Payments

/-! Additive shares of an optimum for a general nonnegative submodular
objective. The first share absorbs the empty-set value. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Profiles
noncomputable section
variable {n k : ℕ} {f : Objective n} {O : Items n}

structure Shares (f : Objective n) (O : Items n) (q : Fin n → ℝ) : Prop where
  total : ∑ i ∈ O, q i = f O
  lower : ∀ C ⊆ O, ∑ i ∈ C, q i ≤ f C

theorem shares_exist (hf : Nonnegative f) (hs : Submodular f) (ho : O.Nonempty) :
    ∃ q, Shares f O q := by
  induction O using Finset.induction_on with
  | empty => simp at ho
  | @insert x S hx ih =>
    rcases S.eq_empty_or_nonempty with e|hne
    · subst S
      refine ⟨fun _ => f {x},by simp,?_⟩
      intro C hc
      rcases subset_singleton_iff.mp hc with rfl|rfl
      · simpa using hf ∅
      · simp
    obtain ⟨q,hq⟩ := ih hne
    let q' := Function.update q x (f (insert x S) - f S)
    have agrees (C : Items n) (h : C ⊆ S) : ∑ i ∈ C, q' i = ∑ i ∈ C, q i := by
      apply sum_congr rfl
      intro i hi
      exact Function.update_of_ne (show i ≠ x from fun he => hx (he ▸ h hi)) _ _
    refine ⟨q',?_,?_⟩
    · rw [sum_insert hx,agrees S Subset.rfl,hq.total]
      simp [q']
    intro C hc
    by_cases he : x ∈ C
    · have hd : C.erase x ⊆ S := by
        intro i hi
        obtain ⟨hne,hin⟩ := mem_erase.mp hi
        exact (mem_insert.mp (hc hin)).resolve_left hne
      have hcu : C ∪ S = insert x S := by ext; simp; grind
      have hci : C ∩ S = C.erase x := by ext; simp; grind
      have hh := hs C S
      rw [hcu,hci] at hh
      rw [← sum_erase_add _ _ he,agrees _ hd]
      have hq' : q' x = f (insert x S) - f S := Function.update_self _ _ _
      rw [hq']
      linarith [hq.lower _ hd]
    · have hd : C ⊆ S := by
        intro i hi
        exact (mem_insert.mp (hc hi)).resolve_left (fun h => he (h ▸ hi))
      rw [agrees _ hd]
      exact hq.lower C hd

variable {q : Fin n → ℝ}

theorem Shares.upper (h : Shares f O q) (i : Fin n) (hi : i ∈ O) : q i ≤ f {i} := by
  simpa using h.lower {i} (singleton_subset_iff.mpr hi)

theorem Shares.nonneg (h : Shares f O q) (ho : IsOptimum k f O) (i : Fin n)
    (hi : i ∈ O) : 0 ≤ q i := by
  have h1 := (h.lower _ (erase_subset i O)).trans
    (ho.2 _ ((card_le_card (erase_subset i O)).trans ho.1))
  rw [← h.total,← sum_erase_add _ _ hi] at h1
  linarith

def above (S : Items n) (a : Fin n → ℝ) (z : ℝ) := S.filter fun i => 0 < z ∧ z ≤ a i

def height (O : Items n) (q : Fin n → ℝ) (z : ℝ) : ℝ := (above O q z).card

theorem Shares.mass (h : Shares f O q) (ho : IsOptimum k f O) :
    Payments.Mass (height O q) (f O) := by
  have he : height O q = fun z => ∑ i ∈ O, Payments.layer (q i) z := by
    funext z
    simp [height,above,Payments.layer,Set.indicator]
  have hi (i : Fin n) (hi : i ∈ O) := Payments.layer_mass (q i) (h.nonneg ho i hi)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i hi' => (hi i hi').1),?_⟩
  rw [integral_finsetSum _ (fun i hi' => (hi i hi').1),← h.total]
  exact sum_congr rfl fun i hi' => (hi i hi').2

end
end Secretary.Profiles
