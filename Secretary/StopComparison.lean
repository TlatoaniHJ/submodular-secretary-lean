import Secretary.StopSeries

/-! Comparison with a rounded Taylor sum for any positive linear
operator, after removing the negative diagonal of a cell generator. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

open Set
variable {I : Type} {a b : ℝ} (T : ℕ → I → ℝ)
variable (M : (I → ℝ) →ₗ[ℝ] (I → ℝ))

structure Growth (a b : ℝ) (Y : ℝ → I → ℝ) : Prop where
  nonneg : ∀ t ∈ Icc a b, 0 ≤ Y t
  cont : ∀ i, ContinuousOn (fun t => Y t i) (Icc a b)
  rate : ∀ t ∈ Ioo a b, ∀ i, ∃ d, HasDerivAt (fun u => Y u i) d t ∧ M (Y t) i ≤ t*d

theorem compare_approx (ha : 0 < a) (hb : a < b) {Y : ℝ → I → ℝ}
    (hy : Growth M a b Y) (h0 : T 0 ≤ Y a) (r : ℕ)
    (hd : ∀ t ∈ Ioo a b, ∀ i, t * slope T a b r t i ≤ M (Y t) i) :
    ∀ t ∈ Icc a b, approx T a b r t ≤ Y t := by
  intro t ht i
  let g := fun s => Y s i - approx T a b r s i
  have h : MonotoneOn g (Icc a b) := by
    have hc : ContinuousOn (fun s => approx T a b r s i) (Icc a b) :=
      fun s hs => (approx_deriv T ha b r (ha.trans_le hs.1) i).continuousAt.continuousWithinAt
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((hy.cont i).sub hc)
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d,hg,_⟩ := hy.rate s hs i
      exact (hg.fun_sub (approx_deriv T ha b r (ha.trans hs.1) i)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d,hg,he⟩ := hy.rate s hs i
      have hp := ha.trans hs.1
      change 0 ≤ deriv (fun u => Y u i - approx T a b r u i) s
      rw [(hg.fun_sub (approx_deriv T ha b r hp i)).deriv]
      exact sub_nonneg.mpr (le_of_mul_le_mul_left ((hd s hs i).trans he) hp)
  have h1 : 0 ≤ g a := by
    dsimp [g]
    rw [approx_left]
    exact sub_nonneg.mpr (h0 i)
  exact sub_nonneg.mp (h1.trans (h (left_mem_Icc.mpr hb.le) ht ht.1))

theorem all_approx (hm : Monotone M) (ha : 0 < a) (hb : a < b) {Y : ℝ → I → ℝ}
    (hy : Growth M a b Y) (h0 : T 0 ≤ Y a) (r : ℕ) (h : Terms T M a b r) :
    ∀ t ∈ Icc a b, approx T a b r t ≤ Y t := by
  induction r with
  | zero =>
    apply compare_approx T M ha hb hy h0
    intro t ht i
    have hu := hm (hy.nonneg t (Ioo_subset_Icc_self ht))
    rw [map_zero] at hu
    simpa [slope] using hu i
  | succ r ih =>
    have h' : Terms T M a b r :=
      ⟨fun j hj => h.nonneg j (Nat.le_succ_of_le hj),
       fun j hj => h.next j (Nat.lt_succ_of_lt hj)⟩
    apply compare_approx T M ha hb hy h0
    intro t ht i
    exact (slope_bound T M hm ha hb ht.1.le r h i).trans
      (hm (ih h' t (Ioo_subset_Icc_self ht)) i)

theorem shifted_lower (hm : Monotone M) (ha : 0 < a) (hb : a < b) {Y : ℝ → I → ℝ}
    (hy : Growth M a b Y) (h0 : T 0 ≤ Y a) (r : ℕ) (h : Terms T M a b r) :
    ∑ j ∈ range (r+1), T j ≤ Y b := by
  rw [← approx_right T ha hb r]
  exact all_approx T M hm ha hb hy h0 r h b (right_mem_Icc.mpr hb.le)

end
end Secretary.RankStop
