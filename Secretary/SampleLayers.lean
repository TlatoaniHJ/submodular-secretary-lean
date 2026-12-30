import Secretary.SampleFit

/-! Integrate the profile inequalities for a threshold. Scores need
only be nonnegative lower bounds on singleton values that dominate
the core shares, so additional dummy scores can be zero. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

open Profiles
open MeasureTheory
variable (s q : Fin n → ℝ) (O : Items n) (cap : ℕ)

def sampleReward (R : Rate) (z : ℝ) :=
  R (shareCount O q z) (above O s z).card (min cap (above (univ \ O) s z).card) *
    height O q z

theorem layer_total (hs : ∀ i ∈ O, 0 ≤ s i) :
    Payments.Mass (height O s) (∑ i ∈ O, s i) := by
  have he : height O s = fun z => ∑ i ∈ O, Payments.layer (s i) z := by
    funext z
    simp [height,above,Payments.layer,Set.indicator]
  have hi (i : Fin n) (hi : i ∈ O) := Payments.layer_mass (s i) (hs i hi)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i hi' => (hi i hi').1),?_⟩
  rw [integral_finsetSum _ (fun i hi' => (hi i hi').1)]
  exact sum_congr rfl fun i hi' => (hi i hi').2

theorem sampleReward_integrable (hq : ∀ i ∈ O, 0 ≤ q i) (R : Rate) :
    Integrable (sampleReward s q O cap R) volume := by
  have hi := reward_integrable (fun A => ∑ i ∈ A, s i) O q cap (layer_total q O hq).1 R
  unfold reward coreCount outsiders at hi
  unfold sampleReward
  simpa only [sum_singleton] using hi

theorem sample_valid (hq : ∀ i ∈ O, q i ≤ s i) (z : ℝ) (hu : shareCount O q z ≠ 0) :
    valid O.card cap (shareCount O q z) (above O s z).card
      (min cap (above (univ \ O) s z).card) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr hu,card_le_card ?_,card_filter_le _ _,min_le_left _ _⟩
  intro i hi
  obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ha,hb,hc.trans (hq _ ha)⟩

def poolLayers (T G : Items n) (a : PoolPay) (z : ℝ) :=
  a.core * height G q z + a.outside * height (T \ G) s z

theorem poolLayers_mass (hs : ∀ i, 0 ≤ s i) (hq : ∀ i ∈ G, 0 ≤ q i) (a : PoolPay) :
    Payments.Mass (poolLayers s q T G a)
      (a.core * (∑ i ∈ G, q i) + a.outside * (∑ i ∈ T \ G, s i)) := by
  obtain ⟨h₁,h₂⟩ := layer_total q G hq
  obtain ⟨h₃,h₄⟩ := layer_total s (T \ G) (fun i _ => hs i)
  unfold poolLayers
  have hi := h₁.const_mul (a.core:ℝ)
  have hj := h₃.const_mul (a.outside:ℝ)
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,h₂,h₄]

theorem poolLayers_le (f : Objective n) (hq : Shares f O q) (hs : ∀ i, s i ≤ f {i})
    (hG : G ⊆ O) (a : PoolPay) :
    (a.core:ℝ) * (∑ i ∈ G, q i) + a.outside * (∑ i ∈ T \ G, s i) ≤
      poolValue T G f a :=
  add_le_add (mul_le_mul_of_nonneg_left (hq.lower G hG) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hs i)) (Nat.cast_nonneg _))


end
end Secretary.RankStop
