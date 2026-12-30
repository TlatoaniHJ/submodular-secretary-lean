import Secretary.StopComparison

/-! Remove the diagonal shift on a cell and account for the final
multiplicative decay. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

open Set
variable {I : Type} {a b : ℝ} (M : (I → ℝ) →ₗ[ℝ] (I → ℝ))
variable (R : ℕ) {X : ℝ → I → ℝ}

structure FlowCell (a b : ℝ) (X : ℝ → I → ℝ) : Prop where
  nonneg : ∀ t ∈ Icc a b, 0 ≤ X t
  cont : ∀ i, ContinuousOn (fun t => X t i) (Icc a b)
  rate : ∀ t ∈ Ioo a b, ∀ i, ∃ d, HasDerivAt (fun u => X u i) d t ∧
    M (X t) i ≤ t*d + R * X t i

theorem scale_growth (ha : 0 < a) (h : FlowCell M R a b X) :
    Growth M a b (fun t => (t/a)^R • X t) := by
  constructor
  · intro t ht i
    have hp := ha.trans_le ht.1
    exact mul_nonneg (by positivity : 0 ≤ (t/a)^R) (h.nonneg t ht i)
  · intro i
    exact ((continuousOn_id.div_const a).pow R).mul (h.cont i)
  · intro t ht i
    have hp := ha.trans ht.1
    obtain ⟨d,hd,hx⟩ := h.rate t ht i
    refine ⟨_, ((((hasDerivAt_id' t).div_const a).fun_pow R).fun_mul hd), ?_⟩
    rw [map_smul, Pi.smul_apply,smul_eq_mul]
    have he : t * ((R:ℝ) * (t/a)^(R-1) * (1/a)) = (t/a)^R * R := by
      cases R
      · simp
      · rw [Nat.succ_sub_one,pow_succ]
        ring
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (t/a)^R)).trans
    exact le_of_eq (by linear_combination - X t i * he)

theorem cell_lower (hm : Monotone M) (ha : 0 < a) (hb : a < b)
    (h : FlowCell M R a b X) {T : ℕ → I → ℝ} (h0 : T 0 ≤ X a)
    {r : ℕ} (hs : Terms T M a b r) :
    (a/b)^R • (∑ j ∈ range (r+1), T j) ≤ X b := by
  have hp := ha.trans hb
  have hx : T 0 ≤ (a/a)^R • X a := by simpa [div_self ha.ne'] using h0
  have hh := shifted_lower T M hm ha hb (scale_growth M R ha h) hx r hs
  intro i
  specialize hh i
  simp only [Pi.smul_apply, smul_eq_mul] at hh ⊢
  apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (a/b)^R)).trans
  rw [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hp.ne', div_self ha.ne', one_pow,one_mul]


end
end Secretary.RankStop
