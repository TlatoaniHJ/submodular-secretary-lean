import Secretary.LayerGrid

/-! Choose a geometric sequence of row counts after fixing the number of
layers. The earlier choices of table size and clock resolution remain valid. -/
open Finset
namespace Secretary.Partition
noncomputable section

theorem large_count (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : ℕ, N ≤ q → x / q ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (x / ε))
  have h : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast h,?_⟩
  intro q hq
  have h' : (N:ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (h.trans_le h'),mul_comm]
  exact (div_le_iff₀ he).mp (((le_max_right _ _).trans hN.le).trans h')

theorem choose_grid (m k T : ℕ) (hk : 0 < k) (M : ℝ) {τ δ : ℝ} (he : 0 < τ) (hd : 0 < δ) :
    ∃ n : ℕ, ∃ G : Grid m k n,
      (∀ i, M^2 / G.r i ≤ τ^2) ∧
      (∀ (y : G.Tables T) i, ((G.exposed y i).card : ℝ) ≤ G.r i * τ) ∧
      ∀ i, k * M^2 / G.r i ≤ δ := by
  obtain ⟨N,hN,hn⟩ := large_count (M^2) (pow_pos he 2)
  obtain ⟨R,_,hr⟩ := large_count (k * M^2) hd
  obtain ⟨S,_,hs⟩ := large_count ((m:ℝ) * (k*T : ℕ)) he
  let q := N+R+S
  have hq : 0 < q := by unfold q; omega
  let r := fun i : Fin m => q^(i.val+1)
  have hlo (i : Fin m) : q ≤ r i := by
    exact le_self_pow₀ (by omega) (by omega)
  let L := Σ i, Fin (r i) × Fin k
  let G : Grid m k (Fintype.card L) := ⟨r,fun i => hq.trans_le (hlo i),⟨0,hk⟩,Fintype.equivFin L⟩
  refine ⟨_,G,fun i => hn _ (le_trans (by unfold q; omega : N ≤ q) (hlo i)),?_,
    fun i => hr _ (le_trans (by unfold q; omega : R ≤ q) (hlo i))⟩
  intro y i
  have h₁ : (∑ j ∈ Iio i, G.r j) ≤ m * q^i.val := by
    have h (j : Fin m) (hj : j ∈ Iio i) : G.r j ≤ q^i.val :=
      Nat.pow_le_pow_right hq (show j.val+1 ≤ i.val from mem_Iio.mp hj)
    apply le_trans (sum_le_sum h)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin m))
  have h₂ := (G.exposed_card y i).trans (Nat.mul_le_mul_right _ h₁)
  have h₃ := (div_le_iff₀ (show (0:ℝ) < q by positivity)).mp (hs q (by unfold q; omega))
  apply le_trans (Nat.cast_le.mpr h₂)
  change ((↑(m * q^i.val * (k*T)) : ℝ)) ≤ ↑(q^(i.val+1)) * τ
  simp only [Nat.cast_mul,Nat.cast_pow,pow_succ] at *
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ q^i.val by positivity)]

end
end Secretary.Partition
