import Secretary.DetailTable

/-! Reduction to the greatest feasible number of positive shares. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


theorem positions_compare (g : ℝ → ℕ) (hg : ∀ t, g t ≤ k)
    {u a : ℕ} (hu : 1 ≤ u) (hua : u ≤ a) (ha : a ≤ k) (v : ℕ) (l : List Stop) :
    let X := positions k (special k a a v) g l
    let Y := positions k (special k u a v) g l
    X.1 = Y.1 ∧ X.2 ≤ Y.2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl,le_rfl⟩
  | append_singleton l e ih =>
    by_cases he : l = []
    · subst l
      refine ⟨rfl,?_⟩
      have hx := (special_controlled ha (le_refl 1) v e _ (hg e.time)).2.1
      simp only [special,startX,Nat.cast_one,div_one] at hx
      exact div_le_div_of_nonneg_left hx (by exact_mod_cast hu : (0:ℝ) < u)
        (by exact_mod_cast hua : (u:ℝ) ≤ a)
    dsimp only at ih ⊢
    rw [positions_snoc _ _ _ _ _ he,positions_snoc _ _ _ _ _ he]
    simp only [stepPair,ih.1]
    exact ⟨trivial,update_mono _ _ (positions_bounds (special_controlled ha hu v) g hg l).1.1
      ih.2 le_rfl⟩

theorem scheduleRate_compare {u a : ℕ} (hu : 1 ≤ u) (hua : u ≤ a) (ha : a ≤ k)
    (v : ℕ) (l : List Stop) : scheduleRate l k a a v ≤ scheduleRate l k u a v := by
  rw [← refined_terminal,← refined_terminal]
  exact integral_mono (curve_integrable l _ (position_depends k _ l Prod.snd) 1 k)
    (curve_integrable l _ (position_depends k _ l Prod.snd) 1 k)
    (fun b => (positions_compare (counts 1 b)
      (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _)) hu hua ha v l).2)

theorem planRate_compare (p : Plan k) {u a : ℕ} (hu : 1 ≤ u) (hua : u ≤ a)
    (ha : a ≤ k) (v : ℕ) : planRate p a a v ≤ planRate p u a v := by
  have hi (m : ℕ) (hm : 1 ≤ m) :
      Integrable (fun w => scheduleRate (pathAt p 1 w) k m a v) (pathLaw p) := by
    have h := pathAt_meas p (t := fun _ => 1) measurable_const measurable_id
    apply Integrable.of_bound
      (scheduleRate_meas k h measurable_const measurable_const measurable_const).aestronglyMeasurable 1
    filter_upwards with w
    have hb := scheduleRate_bounds (pathAt p 1 w) hm ha v
    rw [id_eq,Real.norm_of_nonneg hb.1]
    exact hb.2
  exact integral_mono (hi a (hu.trans hua)) (hi u hu) (fun _ => scheduleRate_compare hu hua ha v _)


end
end Secretary.RankStop
