import Secretary.Core
import Secretary.Regular

/-! Profiles for the general cardinality theorem. At height z, the
coordinates count core shares, core singletons and outsider singletons.
Only the last count is truncated. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Profiles
noncomputable section
variable {n k : ℕ} (f : Objective n) (O : Items n) (q : Fin n → ℝ) (cap : ℕ)

abbrev Rate := ℕ → ℕ → ℕ → ℝ

def valid (k cap : ℕ) (u a v : ℕ) := 1 ≤ u ∧ u ≤ a ∧ a ≤ k ∧ v ≤ cap

def shareCount (z : ℝ) := (above O q z).card
def coreCount (z : ℝ) := (above O (fun i => f {i}) z).card
def outsiders (z : ℝ) := min cap (above (univ \ O) (fun i => f {i}) z).card

theorem profile_valid (hq : Shares f O q) (hk : O.card = k) (z : ℝ)
    (hu : shareCount O q z ≠ 0) :
    valid k cap (shareCount O q z) (coreCount f O z) (outsiders f O cap z) := by
  refine ⟨Nat.one_le_iff_ne_zero.mpr hu,card_le_card ?_,?_,min_le_left _ _⟩
  · intro i hi
    obtain ⟨hi,hz,hq'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hz,hq'.trans (hq.upper i hi)⟩
  · exact (card_filter_le _ _).trans hk.le

def reward (R : Rate) (z : ℝ) :=
  R (shareCount O q z) (coreCount f O z) (outsiders f O cap z) * height O q z

private def bits (a : Fin n → ℝ) (z : ℝ) (i : Fin n) := decide (0 < z ∧ z ≤ a i)

private theorem measured (a : Fin n → ℝ) : Measurable (bits a) :=
  Measurable.of_eval fun _ => Arrival.measurable_decision
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const))

/-- Finite profiles make every real rate table integrable after
multiplication by the height, including on the zero-height region. -/
theorem reward_integrable (hi : Integrable (height O q) volume) (R : Rate) :
    Integrable (reward f O q cap R) volume := by
  let F := fun p : (Fin n → Bool) × (Fin n → Bool) =>
    R (O.filter (fun i => p.1 i)).card (O.filter (fun i => p.2 i)).card
      (min cap ((univ \ O).filter (fun i => p.2 i)).card)
  let B := fun z => (bits q z, bits (fun i => f {i}) z)
  have hm : Measurable B := (measured q).prodMk (measured _)
  have he : reward f O q cap R = fun z => F (B z) * height O q z := by
    funext z
    simp only [reward,B,F,bits,shareCount,coreCount,outsiders,above,decide_eq_true_eq]
  rw [he]
  obtain ⟨p,_,hp⟩ := univ.exists_max_image (fun p => ‖F p‖) univ_nonempty
  refine (hi.norm.const_mul ‖F p‖).mono' (((measurable_of_countable F).comp hm).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hp (B z) (mem_univ _)) (norm_nonneg _)

variable {ι : Type} [Fintype ι]

theorem weighted_lower (hq : Shares f O q) (hk : O.card = k) {V : ℝ}
    (hm : Payments.Mass (height O q) V)
    (R : ι → Rate) (w : ι → ℝ) (ρ : ℝ)
    (h : ∀ u a v, valid k cap u a v → ρ ≤ ∑ i, w i * R i u a v) :
    ρ * V ≤ ∑ i, w i * ∫ z, reward f O q cap (R i) z := by
  have hi := fun i => (reward_integrable f O q cap hm.1 (R i)).const_mul (w i)
  have hl (z : ℝ) : ρ * height O q z ≤ ∑ i, w i * reward f O q cap (R i) z := by
    simp only [reward,← mul_assoc,← sum_mul]
    by_cases hz : shareCount O q z = 0
    · simp [height,show (above O q z).card = 0 from hz]
    · exact mul_le_mul_of_nonneg_right (h _ _ _ (profile_valid f O q cap hq hk z hz))
        (Nat.cast_nonneg _)
  have ht := integral_mono (hm.1.const_mul ρ) (integrable_finsetSum _ (fun i _ => hi i)) hl
  rw [integral_const_mul,hm.2,integral_finsetSum _ (fun i _ => hi i)] at ht
  simpa only [integral_const_mul] using ht

end
end Secretary.Profiles
