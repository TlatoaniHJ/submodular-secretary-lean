import Secretary.MixChord

/-! The survival components coincide at the opening and hence along
the whole schedule. The gain update is affine for that fixed survival
component. Propagate the chord to the final expected value. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


def blended (A B : ℝ) (x y z : ℝ × ℝ) : Prop :=
  x.1 = z.1 ∧ y.1 = z.1 ∧ A*x.2+B*y.2 ≤ (A+B)*z.2

variable {A B : ℝ} {X Y Z : Opening}

theorem blended_step (k : ℕ) (e : Stop) (c : ℕ) {x y z : ℝ × ℝ}
    (h : blended A B x y z) :
    blended A B (stepPair k e c x) (stepPair k e c y) (stepPair k e c z) := by
  obtain ⟨hx,hy,hg⟩ := h
  simp only [blended,stepPair,hx,hy,true_and,update]
  split
  · exact hg
  have hp : (1:ℝ) ≤ (max c e.rank : ℕ) := by
    exact_mod_cast (show 1 ≤ max c e.rank from e.pos.trans_le (le_max_right _ _))
  have hm := sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hp)
  rw [one_div_one] at hm
  linarith only [mul_le_mul_of_nonneg_left hg hm]

theorem blended_run (g : ℝ → ℕ) (hg : ∀ t, g t ≤ k)
    (h : ∀ e c, c ≤ k → blended A B (X e c) (Y e c) (Z e c)) (l : List Stop) :
    blended A B (positions k X g l) (positions k Y g l) (positions k Z g l) := by
  induction l using List.reverseRecOn with
  | nil => simp [positions,blended]
  | append_singleton l e ih =>
    by_cases he : l = []
    · subst l
      exact h e _ (hg e.time)
    rw [positions_snoc _ _ _ _ _ he,positions_snoc _ _ _ _ _ he,positions_snoc _ _ _ _ _ he]
    exact blended_step _ _ _ ih

theorem blend_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Ω → ℝ} (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ)
    (h : ∀ w, A*x w+B*y w ≤ (A+B)*z w) :
    A*(∫ w, x w ∂μ) + B*(∫ w, y w ∂μ) ≤ (A+B)*(∫ w, z w ∂μ) := by
  have ht := integral_mono ((hx.const_mul A).add (hy.const_mul B)) (hz.const_mul (A+B)) h
  simp only [Pi.add_apply] at ht
  rw [integral_add (hx.const_mul A) (hy.const_mul B)] at ht
  simpa only [integral_const_mul] using ht

theorem schedule_integrable (p : Plan k) {u a : ℕ} (hu : 1 ≤ u) (ha : a ≤ k) (v : ℕ) :
    Integrable (fun w => scheduleRate (pathAt p 1 w) k u a v) (pathLaw p) := by
  have h := pathAt_meas p (t := fun _ => 1) measurable_const measurable_id
  apply Integrable.of_bound
    (scheduleRate_meas k h measurable_const measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with w
  have hb := scheduleRate_bounds (pathAt p 1 w) hu ha v
  rw [id_eq,Real.norm_of_nonneg hb.1]
  exact hb.2

theorem plan_blended (p : Plan k) {u d a b v l r : ℕ}
    (hu : 1 ≤ u) (hd : 1 ≤ d) (ha : a ≤ k) (hb : b ≤ k)
    (h : ∀ e c, c ≤ k → blended A B (special k d b l e c) (special k d b r e c)
      (special k u a v e c)) :
    A*planRate p d b l + B*planRate p d b r ≤ (A+B)*planRate p u a v := by
  apply blend_integral (schedule_integrable p hd hb l) (schedule_integrable p hd hb r)
    (schedule_integrable p hu ha v)
  intro w
  rw [← refined_terminal,← refined_terminal,← refined_terminal]
  apply blend_integral (curve_integrable _ _ (position_depends k _ _ Prod.snd) 1 k)
    (curve_integrable _ _ (position_depends k _ _ Prod.snd) 1 k)
    (curve_integrable _ _ (position_depends k _ _ Prod.snd) 1 k)
  intro s
  exact (blended_run (counts 1 s)
    (fun _ => (card_le_univ _).trans_eq (Fintype.card_fin _)) h _).2.2

theorem plan_empty (p : Plan k) {u d a : ℕ}
    (hu : 1 ≤ u) (hud : u ≤ d) (ha : a ≤ k) :
    planRate p d a 0 ≤ planRate p u a 0 := by
  suffices 1*planRate p d a 0 + 0*planRate p d a 0 ≤ (1+0)*planRate p u a 0 by simpa
  apply plan_blended p hu (hu.trans hud) ha ha
  intro e c hc
  refine ⟨rfl,rfl,?_⟩
  have hn := (special_controlled ha (le_refl 1) 0 e c hc).2.1
  simp only [special,startX,Nat.cast_one,div_one,one_mul,zero_mul,add_zero] at hn ⊢
  exact div_le_div_of_nonneg_left hn (by exact_mod_cast hu : (0:ℝ) < u) (by exact_mod_cast hud)

theorem plan_chord (p : Plan k) {u a d l r v : ℕ}
    (hu : 1 ≤ u) (ha : a ≤ k) (hd : 1 ≤ d) (hk : 1 ≤ k) (h : k*u ≤ d*a)
    (hp : 0 < l) (hl : l ≤ v) (hr : v ≤ r) :
    ((r-v:ℕ):ℝ) * planRate p d k l + ((v-l:ℕ):ℝ) * planRate p d k r ≤
      ((r-l:ℕ):ℝ) * planRate p u a v := by
  have hw : ((r-l:ℕ):ℝ) = ((r-v:ℕ):ℝ) + ((v-l:ℕ):ℝ) := by exact_mod_cast (by omega : r-l=r-v+(v-l))
  rw [hw]
  apply plan_blended p hu hd ha le_rfl
  intro e c hc
  have hv := hp.trans_le hl
  refine ⟨(startD_positive e le_rfl hc hp).trans (startD_positive e ha hc hv).symm,
    (startD_positive e le_rfl hc (hv.trans_le hr)).trans (startD_positive e ha hc hv).symm,?_⟩
  rw [← hw]
  exact (startX_chord e hc hl hr).trans
    (mul_le_mul_of_nonneg_left (startX_scaled e ha hc hu hd hk h v) (Nat.cast_nonneg _))

end
end Secretary.RankStop
