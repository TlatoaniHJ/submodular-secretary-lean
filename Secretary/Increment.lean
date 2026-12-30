import Secretary.Flow

/-! Between master-clock rings the purchased set stays fixed.
The residual rank increase is bounded by counting elements of the
new batch which individually would have raised the old rank. -/
open Finset SubmodularSecretary
namespace Secretary.Residual
open Arrival Payments Calendar Coupling
open scoped Classical
noncomputable section
variable {n : ℕ} (M : Constraint n) (X : Items n) (f : Objective n) (V z : ℝ)

theorem earlier {S T : Items n} (h : S ⊆ T) (L : Log n)
    (hi : M.indep (bought L) = true) (x : Fin n) (hx : x ∉ T)
    (hup : rank M (bought L) T X f V z < rank M (bought L) (insert x T) X f V z) :
    exposed M (insert x S) X f V z L x := by
  let A := bought L
  have hk : x ∉ A ∧ x ∈ X ∧ z ≤ gain f V A x := by
    by_contra hn
    have heq : high A (insert x T) X f V z = high A T X f V z := by
      ext j
      by_cases hj : j = x
      · subst j; simp [high,hx,hn]
      · simp [high,hj]
    change rank M A T X f V z < rank M A (insert x T) X f V z at hup
    unfold rank at hup
    rw [heq] at hup
    exact lt_irrefl _ hup
  have heq (B : Items n) :
      A ∪ high A (insert x B) X f V z = insert x (A ∪ high A B X f V z) := by
    ext j
    by_cases hj : j = x
    · subst j; simp [high,hk.1,hk.2.1,hk.2.2]
    · simp [high,hj]
  let U := fun B => A ∪ high A B X f V z
  have hU : U S ⊆ U T := by
    apply union_subset_union Subset.rfl
    exact filter_subset_filter _ (sdiff_subset_sdiff h Subset.rfl)
  have hnx : x ∉ U T := by simp [U,high,hk.1,hx]
  have hxs : x ∉ S := fun hs => hx (h hs)
  obtain ⟨_,hb,_⟩ := nominee_basis M univ ∅ (U S) (fun _ => 0) (empty_subset _)
    (subset_univ _) M.empty
  refine ⟨hk.2.1,hk.2.2,?_⟩
  rw [erase_insert hxs]
  change rank M A S X f V z < rank M A (insert x S) X f V z
  change rank M A T X f V z < rank M A (insert x T) X f V z at hup
  unfold rank at *
  rw [heq] at hup ⊢
  have hlo : A.card ≤ M.rank (U S) := M.rank_lower _ _ hi subset_union_left
  rw [hb.rank_add (show x ∉ U S from fun h' => hnx (hU h'))]
  split
  · change M.rank (U S) - A.card < M.rank (U S) + 1 - A.card
    omega
  next h' =>
    change M.rank (U T) - A.card < M.rank (insert x (U T)) - A.card at hup
    rw [hb.closed_above hU hnx h'] at hup
    exact (lt_irrefl _ hup).elim

theorem batch (S B : Items n) (h : Disjoint S B) (L : Log n)
    (hi : M.indep (bought L) = true) :
    (rank M (bought L) (S ∪ B) X f V z : ℝ) ≤
      rank M (bought L) S X f V z +
      ∑ x ∈ B, if exposed M (insert x S) X f V z L x then (1:ℝ) else 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    obtain ⟨hxs,hb⟩ := disjoint_insert_right.mp h
    rw [union_insert,sum_insert hx]
    by_cases hu : rank M (bought L) (S ∪ B) X f V z <
        rank M (bought L) (insert x (S ∪ B)) X f V z
    · have he := earlier M X f V z (subset_union_left : S ⊆ S ∪ B) L hi x
        (by simp [hxs,hx]) hu
      rw [ite_eq_left he]
      have h1 := birth M (bought L) (S ∪ B) X f V z x
      linarith [ih hb,show (rank M (bought L) (insert x (S ∪ B)) X f V z : ℝ)
        ≤ rank M (bought L) (S ∪ B) X f V z + (1:ℝ) by exact_mod_cast h1]
    · refine (Nat.cast_le.mpr (not_lt.mp hu)).trans ((ih hb).trans ?_)
      exact add_le_add le_rfl (le_add_of_nonneg_left (by split <;> simp))

end
end Secretary.Residual
