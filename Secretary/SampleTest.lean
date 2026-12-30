import Secretary.SampleLayers

/-! One finite family of inequalities for the profile rates at a
given threshold rank. The payoff denominators stay on the left. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

open Profiles
open MeasureTheory
variable (s q : Fin n → ℝ) (O : Items n) (cap : ℕ)

variable (p : ℝ) (b k : ℕ)

def sampleTest (N : ℕ) (R : Rate) : Prop :=
  ∀ u a v, valid k cap u a v → ∀ g m, g ≤ k → g + m = N → poolFits cap a v g m →
    let j := min k (N-b)
    let pay := poolNumerator g m j
    poolScale m * (N.descFactorial j : ℝ) * (R u a v * u) ≤
      ((pay.core:ℝ) * credited u a g + pay.outside * (min v m:ℕ)) * thresholdProb p N b

theorem thresholdProb_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    0 ≤ thresholdProb p N b := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold thresholdProb
  positivity

theorem sample_layer (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i ∈ O, q i ≤ s i)
    (hk : O.card = k) (x : Fin n) {R : Rate}
    (h : sampleTest cap p b k (ahead s univ x).card R) (z : ℝ) :
    let P := ahead s univ x
    let C := P ∩ O
    let D := P \ C
    let j := min k (P.card-b)
    poolScale D.card * (P.card.descFactorial j : ℝ) * sampleReward s q O cap R z ≤
      poolLayers s q P C (poolNumerator C.card D.card j) z * thresholdProb p P.card b := by
  let P := ahead s univ x
  let C := P ∩ O
  let D := P \ C
  have ht := thresholdProb_nonneg p b hp P.card
  by_cases hu : shareCount O q z = 0
  · have hz : height O q z = 0 := by simp [height,show (above O q z).card = 0 from hu]
    simp only [sampleReward,hz,mul_zero,poolLayers]
    unfold height
    exact mul_nonneg (by positivity) ht
  obtain ⟨h₁,h₂,h₃⟩ := sample_fit s q O x hq cap z
  have hv := sample_valid s q O cap hq z hu
  rw [hk] at hv
  have hc : C.card ≤ k := (card_le_card inter_subset_right).trans_eq hk
  have hd : C.card + D.card = P.card := by
    rw [show D = P \ C from rfl,add_comm,card_sdiff_add_card_eq_card inter_subset_left]
  apply le_trans (h _ _ _ hv _ _ hc hd h₁)
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₃) (Nat.cast_nonneg _))) ht

end
end Secretary.RankStop
