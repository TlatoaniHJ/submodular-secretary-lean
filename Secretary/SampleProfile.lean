import Secretary.SampleTest

/-! The profile guarantee for the sampled pool, before removing
virtual labels and implementing the policy on real arrivals. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

open Profiles
open MeasureTheory
variable (s q : Fin n → ℝ) (O : Items n) (cap : ℕ)

variable (p : ℝ) (b k : ℕ) (f : Objective n)

theorem threshold_profile (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, 0 ≤ s i)
    (hsf : ∀ i, s i ≤ f {i}) (hqs : ∀ i ∈ O, q i ≤ s i)
    (hn : Nonnegative f) (hf : Submodular f) (hk : O.card = k)
    (hq : Shares f O q) (ho : IsOptimum k f O) (x : Fin n)
    {R : Rate} (h : sampleTest cap p b k (ahead s univ x).card R) :
    (∫ z, sampleReward s q O cap R z) ≤ thresholdGain s p b k f x := by
  let P := ahead s univ x
  let C := P ∩ O
  let D := P \ C
  let j := min k (P.card-b)
  let a := poolNumerator C.card D.card j
  let scale : ℝ := (poolScale D.card:ℝ) * P.card.descFactorial j
  have h₀ : 0 < scale := mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))))
  have hi := sampleReward_integrable s q O cap (hq.nonneg ho) R
  have hm := poolLayers_mass (T := P) (G := C) s q hs
    (fun i hi => hq.nonneg ho i (mem_inter.mp hi).2) a
  have hl := integral_mono (hi.const_mul scale) (hm.1.mul_const (thresholdProb p P.card b))
    (sample_layer s q O cap p b k hp hqs hk x h)
  rw [integral_const_mul,integral_mul_const,hm.2] at hl
  apply le_of_mul_le_mul_left _ h₀
  apply le_trans hl
  apply le_trans _ (threshold_lower s p b k f hp hn hf x (G := C) inter_subset_left)
  exact mul_le_mul_of_nonneg_right (poolLayers_le s q O f hq hsf inter_subset_right _)
    (thresholdProb_nonneg p b hp _)

def sampledRate {m : ℕ} (R : Fin m → Rate) : Rate :=
  fun u a v => ∑ i, R i u a v

theorem sampled_profile (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i, 0 ≤ s i)
    (hsf : ∀ i, s i ≤ f {i}) (hqs : ∀ i ∈ O, q i ≤ s i)
    (hn : Nonnegative f) (hf : Submodular f) (hk : O.card = k)
    (hq : Shares f O q) (ho : IsOptimum k f O)
    {m : ℕ} (hm : m ≤ n) (R : Fin m → Rate)
    (h : ∀ i, sampleTest cap p b k i.val (R i)) :
    (∫ z, sampleReward s q O cap (sampledRate R) z) ≤ sampleGain s p b k f := by
  have he (z : ℝ) : sampleReward s q O cap (sampledRate R) z =
      ∑ i, sampleReward s q O cap (R i) z := by
    simp only [sampleReward,sampledRate,sum_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => sampleReward_integrable s q O cap (hq.nonneg ho) (R i))]
  apply le_trans _ (threshold_sum s p b k f hp hn hm)
  apply sum_le_sum
  intro i _
  apply threshold_profile s q O cap p b k f hp hs hsf hqs hn hf hk hq ho
  rw [sampleLabel_rank]
  exact h i


end
end Secretary.RankStop
