import SubmodularSecretary.Single

/-! Fractional stopping decisions on a single part. The input vector is in chronological order. For a fixed arrival schedule, even a policy told the entire schedule in advance is subject to these constraints. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

abbrev Plan (n : ℕ) := (Fin n → ℝ) → Fin n → ℝ

def plans (n : ℕ) : Set (Plan n) :=
  {X | X ∈ Set.Icc 0 1 ∧ (∀ w, ∑ i, X w i ≤ 1) ∧
    ∀ w v i, (∀ j, j.val ≤ i.val → w j = v j) → X w i = X v i}

theorem empty_plan (n : ℕ) : 0 ∈ plans n :=
  ⟨⟨le_rfl,fun _ _ => zero_le_one⟩,fun _ => by simp,fun _ _ _ _ => rfl⟩

theorem compact_plans (n : ℕ) : IsCompact (plans n) := by
  have hc : IsClosed {X : Plan n | ∀ w, ∑ i, X w i ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le (by fun_prop) continuous_const
  have hp : IsClosed {X : Plan n | ∀ w v i, (∀ j, j.val ≤ i.val → w j = v j) → X w i = X v i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun v => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  exact isCompact_Icc.inter_right (hc.inter hp)

theorem convex_plans (n : ℕ) : Convex ℝ (plans n) := by
  intro X hx Y hy a b ha hb hab
  refine ⟨convex_Icc (0 : Plan n) 1 hx.1 hy.1 ha hb hab,?_,?_⟩
  · intro w
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 w) ha)
      (mul_le_mul_of_nonneg_left (hy.2.1 w) hb)).trans (by simpa using hab.le)
  · intro w v i he
    simp only [Pi.add_apply,Pi.smul_apply,hx.2.2 w v i he,hy.2.2 w v i he]

def entry (X : Plan n) (w : Fin n → ℝ) (i : Fin n) (π : Equiv.Perm (Fin n)) :=
  X (w ∘ π) (π.symm i)

theorem locality {X : Plan n} (hx : X ∈ plans n)
    {w v : Fin n → ℝ} {j : Fin n} {π : Equiv.Perm (Fin n)}
    (he : ∀ i, (π.symm i).val ≤ (π.symm j).val → w i = v i) :
    entry X w j π = entry X v j π :=
  hx.2.2 _ _ _ fun i hi => he (π i) (by simpa using hi)

theorem cap {X : Plan n} (hx : X ∈ plans n) (w : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    ∑ i ∈ S, entry X w i π ≤ 1 := by
  refine le_trans (b := ∑ i, entry X w i π) (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_) ?_
  · exact fun i _ _ => hx.1.1 (w ∘ π) (π.symm i)
  exact (Equiv.sum_comp π.symm (X (w ∘ π))).trans_le (hx.2.1 _)

end
end Secretary.Partition.Row
