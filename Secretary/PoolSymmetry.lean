import Secretary.PoolLaw

/-! Exchangeability of the pool law follows from its one-step rule.
In any slice, all outside labels have the same chance of appearing. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (L : PoolLaw T Ω) (G : Items n)

theorem pool_permute (e : Equiv.Perm (Fin n)) (he : ∀ i, i ∈ T ↔ e i ∈ T)
    {j : ℕ} (hj : j ≤ T.card) (F : List (Fin n) → ℝ) :
    (∑ ω, L.w ω * F ((L.path j ω).map e)) = ∑ ω, L.w ω * F (L.path j ω) := by
  induction j generalizing F with
  | zero =>
    apply sum_congr rfl
    intro ω _
    by_cases h : L.w ω = 0
    · simp [h]
    simp [L.start ω h]
  | succ j ih =>
    have hp : (0:ℝ) < ↑(T.card-j) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hj)
    apply mul_left_cancel₀ hp.ne'
    rw [L.draw j hj (fun l => F (l.map e)),L.draw j hj F]
    rw [← ih (by omega) (fun l => ∑ i ∈ T \ l.toFinset, F (l ++ [i]))]
    apply sum_congr rfl
    intro ω _
    congr 1
    apply Finset.sum_equiv e
    · intro i
      simp only [mem_sdiff,List.mem_toFinset,List.mem_map,e.injective.eq_iff,
        exists_eq_right,he i]
    · intro i _
      simp

theorem owned_swap {i r : Fin n} (hi : i ∉ G) (hr : r ∉ G) (l : List (Fin n)) :
    owned G (l.map (Equiv.swap i r)) = owned G l := by
  suffices h : G ∩ (l.map (Equiv.swap i r)).toFinset = G ∩ l.toFinset by
    unfold owned
    rw [h]
  ext a
  by_cases ha : a ∈ G
  · have hs := Equiv.swap_apply_of_ne_of_ne (a := i) (b := r)
      (show a ≠ i by rintro rfl; contradiction) (show a ≠ r by rintro rfl; contradiction)
    simp [ha,← Equiv.eq_symm_apply,hs]
  · simp [ha]

def poolHit (j x : ℕ) (i : Fin n) :=
  ∑ ω, if i ∈ (L.path j ω).toFinset \ G then slice L G j x ω else 0

theorem poolHit_eq {i r : Fin n} (hi : i ∈ T \ G) (hr : r ∈ T \ G)
    {j : ℕ} (hj : j ≤ T.card) (x : ℕ) : poolHit L G j x i = poolHit L G j x r := by
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hr,hr'⟩ := mem_sdiff.mp hr
  have he (a : Fin n) : a ∈ T ↔ Equiv.swap i r a ∈ T := by
    by_cases h : a = i
    · simp [h,hi,hr]
    by_cases h' : a = r
    · simp [h',hi,hr]
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have h := pool_permute L (Equiv.swap i r) he hj (fun l =>
    if r ∈ l then (if owned G l = x then (1:ℝ) else 0) else 0)
  simpa only [poolHit,slice,mem_sdiff,List.mem_toFinset,hi',hr',not_false_eq_true,
    and_true,List.mem_map,← Equiv.eq_symm_apply,Equiv.symm_swap,Equiv.swap_apply_right,
    exists_eq_right,owned_swap G hi' hr',mul_ite,mul_one,mul_zero] using h

theorem poolHit_sum {j : ℕ} (hj : j ≤ T.card) (x : ℕ) :
    ∑ i ∈ T \ G, poolHit L G j x i =
      (j-x:ℕ) * (∑ ω, slice L G j x ω) := by
  unfold poolHit
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases h : slice L G j x ω = 0
  · simp [h]
  have ht := (L.support j hj ω (slice_mem L G h).1).1
  have hs : ((T \ G).filter fun i => i ∈ (L.path j ω).toFinset \ G) =
      (L.path j ω).toFinset \ G := by
    ext a
    simp only [mem_filter,mem_sdiff]
    exact ⟨fun h => h.2,fun h => ⟨⟨ht h.1,h.2⟩,h⟩⟩
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul,slice_used L G hj h]

theorem poolHit_le {j : ℕ} (hj : j ≤ T.card) (x : ℕ) (i : Fin n) :
    poolHit L G j x i ≤ (↑(j-x) / ((T \ G).card:ℝ)) * ∑ ω, slice L G j x ω := by
  by_cases hi : i ∈ T \ G
  · have h := poolHit_sum L G hj x
    rw [sum_congr rfl (fun r hr => poolHit_eq L G hr hi hj x),sum_const,nsmul_eq_mul] at h
    have hm : (0:ℝ) < ((T \ G).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    exact le_of_eq (by rw [div_mul_eq_mul_div,eq_div_iff hm.ne',mul_comm,h])
  · apply le_trans (b := 0)
    · apply le_of_eq
      apply sum_eq_zero
      intro ω _
      by_cases hw : slice L G j x ω = 0
      · simp [hw]
      have hs := (L.support j hj ω (slice_mem L G hw).1).1
      exact ite_eq_right fun h => hi ((sdiff_subset_sdiff hs (Subset.refl G)) h)
    · exact mul_nonneg (by positivity) (sum_nonneg fun ω _ => slice_pos L G j x ω)


end
end Secretary.RankStop
