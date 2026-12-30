import Secretary.LayerRevenue
import Secretary.LayerSizes

/-! Assemble the hard family in the required quantifier order. The tolerance
determines the law of one row, a common clock resolution and a table size.
The number of layers then determines how fast the row counts must grow. -/
open Finset
namespace Secretary.Partition
noncomputable section

theorem row_cap {k : ℕ} {ρ B : ℝ} (D : Row.Hard k ρ B) :
    ∃ M : ℝ, 0 < M ∧ ∀ a j, D.pay a j ≤ M := by
  obtain ⟨R,hR⟩ := (Set.finite_range (fun p : D.Ticket × Fin k => D.pay p.1 p.2)).bddAbove
  exact ⟨max 1 R,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun a j =>
    (hR (Set.mem_range_self (a,j))).trans (le_max_right _ _)⟩

theorem error_budget (k : ℕ) {δ M : ℝ} (hd : 0 < δ) (hM : 0 < M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ/2 ∧ τ*M*M ≤ δ ∧ M*τ + k*M*τ ≤ δ/2 := by
  let τ := min (δ/2) (min (δ/(M*M)) ((δ/2)/(M + k*M)))
  have hn : 0 < M + k*M := by positivity
  have ht : τ ≤ min (δ/(M*M)) ((δ/2)/(M + k*M)) := min_le_right _ _
  refine ⟨τ,by unfold τ; positivity,min_le_left _ _,?_,?_⟩
  · rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hM hM)).mp (ht.trans (min_le_left _ _))
  · rw [← add_mul,mul_comm]
    exact (le_div_iff₀ hn).mp (ht.trans (min_le_right _ _))

theorem construction : Construction := by
  intro δ hd
  have hd' : 0 < δ / 2 := by positivity
  obtain ⟨k,hk,hD⟩ := Row.hard_row _ hd'
  let B := max 2 (2 / δ)
  have hB : 1 < B := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left _ _)
  have hg : 1/B ≤ δ/2 := by
    rw [div_le_iff₀ (zero_lt_one.trans hB)]
    have h := (div_le_iff₀ hd).mp (show 2 / δ ≤ B from le_max_right _ _)
    linarith
  obtain ⟨D⟩ := hD B hB
  obtain ⟨M,hM,hm⟩ := row_cap D
  obtain ⟨τ,he,hτ,h₁,h₃⟩ := error_budget k hd hM
  obtain ⟨T,hT,hsize⟩ := large_count (M^2) (pow_pos he 2)
  obtain ⟨l₁,hl₁,hl⟩ := large_count 1 hd
  obtain ⟨l₂,_,hl'⟩ := large_count ((k*M)^2) hd'
  let l := l₁+l₂
  have hpos : 0 < l := by unfold l; omega
  refine ⟨l,hpos,hl l (Nat.le_add_right _ _),?_⟩
  intro m A hpos' ha hb
  obtain ⟨n,G,hs,hx,hc⟩ := choose_grid m k T hk M he hd'
  refine G.assemble D A hpos hpos' ha hb (by positivity)
    (div_nonneg zero_le_one (zero_lt_one.trans hB).le) hM.le hm he hT
    (hsize T le_rfl) hs hx ?_ h₁ ?_ ?_
  · intro i
    exact (add_le_add (hc i) (hl' l (Nat.le_add_left _ _))).trans_eq (add_halves δ)
  · linarith only [hτ]
  · linarith only [h₃,hg]

end
end Secretary.Partition
