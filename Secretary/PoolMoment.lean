import Secretary.PoolGreedy

/-! The random-union inequality with the mass of a slice retained.
This lets us propagate joint moments without dividing by the chance
of a particular number of core draws. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} (f : Objective n)

variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
  (l : Ω → List (Fin n)) (G : Items n)

include hw in
theorem pool_union (hn : Nonnegative f) (hf : Submodular f) {q : ℝ} (hq : 0 ≤ q)
    (hout : ∀ i, (∑ ω, if i ∈ (l ω).toFinset \ G then w ω else 0) ≤ q * ∑ ω, w ω) :
    (1-q) * (∑ ω, w ω) * f G ≤ ∑ ω, w ω * f (G ∪ poolBuy f (l ω)) := by
  let M := ∑ ω, w ω
  have hm : 0 ≤ M := sum_nonneg (fun ω _ => hw ω)
  rcases hm.eq_or_lt with he|hp
  · rw [show (∑ ω, w ω) = 0 from he.symm,mul_zero,zero_mul]
    exact sum_nonneg (fun ω _ => mul_nonneg (hw ω) (hn _))
  have ht : ∑ ω, w ω / M = 1 := by rw [← sum_div,div_self hp.ne']
  have h := random_union_monotonicity_bound f hf G 0
    (fun B _ => by simpa using hn B) (fun ω => w ω / M)
    (fun ω => div_nonneg (hw ω) hp.le) ht (fun ω => poolBuy f (l ω) \ G) q hq (by
      intro i
      have hdiv (P : Prop) [Decidable P] (x : ℝ) : (if P then x / M else 0) =
          (if P then x else 0) / M := by split <;> simp
      simp only [hdiv,← sum_div]
      rw [div_le_iff₀ hp]
      apply le_trans _ (hout i)
      apply sum_le_sum
      intro ω _
      split
      next he =>
        rw [ite_eq_left (mem_sdiff.mpr ⟨poolBuy_sub f _ (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩)]
      · split
        · exact hw ω
        · exact le_rfl)
  have he (ω : Ω) : G ∪ (poolBuy f (l ω) \ G) = G ∪ poolBuy f (l ω) := by ext; simp
  simp only [he,zero_add,sub_zero,one_mul,div_mul_eq_mul_div,← sum_div] at h
  apply le_trans _ ((le_div_iff₀ hp).mp h)
  change _ ≤ (1-q) * f G * (∑ ω, w ω)
  exact le_of_eq (by ring)

def poolMoment := ∑ ω, w ω * f (poolBuy f (l ω))

def poolBranch (S : Items n) :=
  ∑ ω, w ω * ∑ i ∈ S \ (l ω).toFinset, f (poolBuy f (l ω ++ [i]))

include hw in
theorem pool_identity (S : Items n) {c : ℕ}
    (hc : ∀ ω, w ω ≠ 0 → (S \ (l ω).toFinset).card = c) :
    c * poolMoment f w l ≤ poolBranch f w l S := by
  unfold poolMoment poolBranch
  rw [mul_sum]
  apply sum_le_sum
  intro ω _
  by_cases h : w ω = 0
  · simp [h]
  have ha := sum_le_sum (s := S \ (l ω).toFinset)
    (fun i _ => pool_keep f (l ω) i)
  rw [sum_const,nsmul_eq_mul,hc ω h] at ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ha (hw ω)

include hw in
theorem pool_progress (hn : Nonnegative f) (hf : Submodular f)
    {c : ℕ} (hc : ∀ ω, w ω ≠ 0 → (G \ (l ω).toFinset).card = c)
    {q : ℝ} (hq : 0 ≤ q)
    (hout : ∀ i, (∑ ω, if i ∈ (l ω).toFinset \ G then w ω else 0) ≤ q * ∑ ω, w ω) :
    ((c:ℝ)-1) * poolMoment f w l + (1-q) * (∑ ω, w ω) * f G ≤
      poolBranch f w l G := by
  apply le_trans (add_le_add le_rfl (pool_union f w hw l G hn hf hq hout))
  unfold poolMoment poolBranch
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases h : w ω = 0
  · simp [h]
  rw [mul_left_comm,← mul_add,← hc ω h]
  exact mul_le_mul_of_nonneg_left (pool_core_step f hf _ _) (hw ω)

include hw in
theorem pool_outside (S : Items n) (hs : ∀ ω, w ω ≠ 0 → l ω = []) :
    (∑ ω, w ω) * (∑ i ∈ S, f {i}) ≤ poolBranch f w l S := by
  unfold poolBranch
  rw [sum_mul]
  apply sum_le_sum
  intro ω _
  by_cases h : w ω = 0
  · simp [h]
  simp only [hs ω h,List.toFinset_nil,sdiff_empty,List.nil_append]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => pool_singleton f i) (hw ω)


end
end Secretary.RankStop
