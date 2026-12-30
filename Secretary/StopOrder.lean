import Secretary.StopLawBound

/-! Rank by the number of strictly earlier competitors, including
the fixed tie order. This also gives stability under deletion. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}

open Arrival (ordered ordered_mem ordered_pairwise before_antisymm)

open scoped Classical
def ahead (g : Fin n → ℝ) (S : Items n) (i : Fin n) :=
  S.filter fun j => ¬Arrival.before g i j

theorem winner_before {g : Fin n → ℝ} {S : Items n} {ℓ : ℕ} {i j : Fin n}
    (hi : i ∈ S) (ho : i ∉ winners ℓ S g) (hj : j ∈ winners ℓ S g) :
    Arrival.before g j i := by
  have h : i ∈ ordered S g := (ordered_mem S g _).mpr hi
  have hp := ordered_pairwise S g
  rw [← List.take_append_drop ℓ (ordered S g),List.pairwise_append] at hp
  rw [← List.take_append_drop ℓ (ordered S g),List.mem_append] at h
  exact hp.2.2 _ (List.mem_toFinset.mp hj) _ (h.resolve_left fun e =>
    ho (List.mem_toFinset.mpr e))

theorem winners_iff (g : Fin n → ℝ) (S : Items n) (ℓ : ℕ) (i : Fin n) :
    i ∈ winners ℓ S g ↔ i ∈ S ∧ (ahead g S i).card < ℓ := by
  constructor
  · intro hi
    refine ⟨winners_subset ℓ S g hi,lt_of_lt_of_le (card_lt_card ?_) (winners_card ℓ S g)⟩
    constructor
    · intro j hj
      obtain ⟨hj,hb⟩ := mem_filter.mp hj
      exact by_contra fun h => hb (winner_before hj h hi)
    intro h
    exact (mem_filter.mp (h hi)).2 (Or.inr ⟨rfl,le_rfl⟩)
  · rintro ⟨hi,hc⟩
    by_contra ho
    have hs : winners ℓ S g ⊆ ahead g S i := by
      intro j hj
      refine mem_filter.mpr ⟨winners_subset ℓ S g hj,fun hb => ?_⟩
      exact ho ((before_antisymm (winner_before hi ho hj) hb) ▸ hj)
    exact hc.not_ge ((ranked ℓ S g i hi ho).1 ▸ card_le_card hs)

theorem winner_restrict {g : Fin n → ℝ} {S T : Items n} {ℓ : ℕ} {i : Fin n}
    (hs : T ⊆ S) (hi : i ∈ T) (hw : i ∈ winners ℓ S g) : i ∈ winners ℓ T g :=
  (winners_iff g T ℓ i).mpr ⟨hi,lt_of_le_of_lt (card_le_card (filter_subset_filter _ hs))
    ((winners_iff g S ℓ i).mp hw).2⟩

end
end Secretary.RankStop
