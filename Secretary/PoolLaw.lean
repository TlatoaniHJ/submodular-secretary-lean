import Secretary.PoolMoment

/-! The prefix law of uniform draws without replacement from a pool.
Weights are allowed to have arbitrary total mass, as the law will be
restricted to a specific sample threshold. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

structure PoolLaw (T : Items n) (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  path : ℕ → Ω → List (Fin n)
  start : ∀ ω, w ω ≠ 0 → path 0 ω = []
  support : ∀ j, j ≤ T.card → ∀ ω, w ω ≠ 0 →
    (path j ω).toFinset ⊆ T ∧ (path j ω).toFinset.card = j
  draw : ∀ j, j < T.card → ∀ F : List (Fin n) → ℝ,
    ↑(T.card - j) * (∑ ω, w ω * F (path (j+1) ω)) =
      ∑ ω, w ω * ∑ i ∈ T \ (path j ω).toFinset, F (path j ω ++ [i])

def owned (G : Items n) (l : List (Fin n)) := (G ∩ l.toFinset).card

variable (L : PoolLaw T Ω) (G : Items n)

def slice (j x : ℕ) (ω : Ω) := if owned G (L.path j ω) = x then L.w ω else 0

theorem slice_pos (j x : ℕ) (ω : Ω) : 0 ≤ slice L G j x ω := by
  unfold slice
  split
  · exact L.nonneg ω
  · exact le_rfl

theorem slice_mem {j x : ℕ} {ω : Ω} (h : slice L G j x ω ≠ 0) :
    L.w ω ≠ 0 ∧ owned G (L.path j ω) = x := by
  unfold slice at h
  split at h
  · exact ⟨h,‹_›⟩
  · contradiction

theorem slice_left {j x : ℕ} {ω : Ω} (h : slice L G j x ω ≠ 0) :
    (G \ (L.path j ω).toFinset).card = G.card - x := by
  rw [card_sdiff,inter_comm,← (slice_mem L G h).2,owned]

theorem slice_used {j x : ℕ} (hj : j ≤ T.card) {ω : Ω} (h : slice L G j x ω ≠ 0) :
    ((L.path j ω).toFinset \ G).card = j - x := by
  rw [card_sdiff,(L.support j hj ω (slice_mem L G h).1).2,
    ← (slice_mem L G h).2,owned]

theorem slice_right {j x : ℕ} (hj : j ≤ T.card) {ω : Ω} (h : slice L G j x ω ≠ 0) :
    ((T \ G) \ (L.path j ω).toFinset).card = (T \ G).card - (j-x) := by
  have hs := (L.support j hj ω (slice_mem L G h).1).1
  have he : (T \ G) ∩ (L.path j ω).toFinset = (L.path j ω).toFinset \ G := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  rw [card_sdiff,inter_comm,he,slice_used L G hj h]

theorem slice_support {j x : ℕ} (hj : j ≤ T.card) {ω : Ω} (h : slice L G j x ω ≠ 0) :
    x ≤ j ∧ x ≤ G.card ∧ j-x ≤ (T \ G).card := by
  have hp := L.support j hj ω (slice_mem L G h).1
  refine ⟨?_,?_,?_⟩
  · rw [← (slice_mem L G h).2,owned]
    exact (card_le_card inter_subset_right).trans_eq hp.2
  · rw [← (slice_mem L G h).2,owned]
    exact card_le_card inter_subset_left
  · rw [← slice_used L G hj h]
    exact card_le_card (sdiff_subset_sdiff hp.1 (Subset.refl G))


end
end Secretary.RankStop
