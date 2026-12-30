import Secretary.StopTable
import Secretary.StopCheck

/-! Exact link between the integer grid certificate and the terminal
sum for any ordinary flow obeying the schedule on these cells. -/
namespace Secretary.RankStop

section
variable {k : ℕ}

theorem gridTotal_eq (k : ℕ) : gridTotal k =
    gridSum (precision k) (gridSize k) (firstTick k) (ranks k) (orderAt k) := by
  unfold gridTotal gridSum gridOutput
  simp only [runTable_eq, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

theorem ranks_le (k i : ℕ) (j : Row k) : ranks k i j ≤ k :=
  min_le_left _ _

theorem ranks_end (k i : ℕ) (hk : 25 ≤ k) : ranks k i ⟨k, Nat.lt_succ_self k⟩ = 0 := by
  have hz : ¬ k ≤ 2 := by omega
  simp only [ranks,hz,and_false,ite_false,zero_add,Nat.sub_self,mul_zero,zero_mul]
  have h (d : ℕ) : roundRatio 0 d = 0 := by
    unfold roundRatio
    by_cases hd : d = 0
    · simp [hd]
    · exact Nat.div_eq_of_lt (by omega)
  simp [h]

theorem precision_pos (k : ℕ) : 0 < precision k := by
  unfold precision
  split_ifs <;> decide

theorem firstTick_bounds (k : ℕ) : 0 < firstTick k ∧ firstTick k < gridSize k := by
  unfold firstTick gridSize
  split_ifs <;> decide

theorem ordinary_certificate (h₁ : 25 ≤ k) (h₂ : k < 92)
    {X : ℝ → Slot k → ℝ}
    (h : OrdinaryFlow (precision k) (gridSize k) (firstTick k) (ranks k) X) :
    (32337:ℝ)/100000 ≤ ∑ j : Row k, X 1 (j,lastColumn k) := by
  have hn := grid_check ⟨k-25, by omega⟩
  dsimp only at hn
  rw [Nat.sub_add_cancel h₁] at hn
  obtain ⟨ha,hb⟩ := firstTick_bounds k
  have hQ := precision_pos k
  refine le_trans ?_ (gridSum_lower _ _ _ _ (orderAt k) hQ ha hb.le h)
  rw [← gridTotal_eq,units,div_le_div_iff₀ (by norm_num) (by exact_mod_cast hQ)]
  exact_mod_cast hn


end
end Secretary.RankStop
