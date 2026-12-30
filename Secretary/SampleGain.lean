import Secretary.SamplePriority

/-! Summing a disjoint family of threshold events. No charge is
needed for the other cases, including a sample that is too small. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (s : Fin n → ℝ) (p : ℝ) (b k : ℕ) (f : Objective n)

def samplePurchase (ω : SampleSpace n) :=
  poolBuy f ((poolOrder (qualifies s b ω.1) ω.2).take k)

def sampleGain :=
  ∑ ω : SampleSpace n, sampleWeight p ω * f (samplePurchase s b k f ω)

def thresholdGain (x : Fin n) :=
  ∑ ω, thresholdWeight p (ahead s univ x) x b ω * f (samplePurchase s b k f ω)

theorem threshold_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (hn : Nonnegative f) (hf : Submodular f)
    (x : Fin n) (hG : G ⊆ ahead s univ x) :
    let P := ahead s univ x
    let j := min k (P.card-b)
    poolValue P G f (poolNumerator G.card (P \ G).card j) * thresholdProb p P.card b ≤
      poolScale (P \ G).card * (P.card.descFactorial j : ℝ) * thresholdGain s p b k f x := by
  dsimp only
  apply le_trans (threshold_bound p _ x b hp (ahead_self s _ x) f hn hf hG k)
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro ω _
  by_cases h : thresholdEvent (ahead s univ x) x b ω.1
  · rw [samplePurchase,qualifies_eq s h]
  · simp [thresholdWeight,h]

def sampleLabel {m : ℕ} (hm : m ≤ n) (i : Fin m) := priorityLabel s (Fin.castLE hm i)

theorem sampleLabel_rank {m : ℕ} (hm : m ≤ n) (i : Fin m) :
    (ahead s univ (sampleLabel s hm i)).card = i.val := priority_size s _

theorem threshold_sum (hp : p ∈ Set.Icc (0:ℝ) 1) (hn : Nonnegative f)
    {m : ℕ} (hm : m ≤ n) :
    (∑ i : Fin m, thresholdGain s p b k f (sampleLabel s hm i)) ≤ sampleGain s p b k f := by
  unfold thresholdGain sampleGain
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  let a := sampleLabel s hm
  by_cases h : ∃ i : Fin m, thresholdEvent (ahead s univ (a i)) (a i) b ω.1
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [thresholdWeight,show thresholdEvent (ahead s univ (sampleLabel s hm i))
        (sampleLabel s hm i) b ω.1 from hi]
    · intro j _ hj
      have he : ¬ thresholdEvent (ahead s univ (a j)) (a j) b ω.1 := by
        intro hh
        have hji : a j = a i := threshold_unique s hh hi
        have hr := sampleLabel_rank s hm j
        rw [show sampleLabel s hm j = sampleLabel s hm i from hji,sampleLabel_rank] at hr
        exact hj (Fin.ext hr.symm)
      change thresholdWeight p (ahead s univ (a j)) (a j) b ω * _ = 0
      simp only [thresholdWeight,he,ite_false,zero_mul]
  · push Not at h
    change (∑ i, thresholdWeight p (ahead s univ (a i)) (a i) b ω * _) ≤ _
    simp only [thresholdWeight,h,ite_false,zero_mul,sum_const_zero]
    exact mul_nonneg (sampleWeight_pos p hp ω) (hn _)


end
end Secretary.RankStop
