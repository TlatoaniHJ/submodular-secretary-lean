import Secretary.RefinedMeas

/-! Average the profile guarantee over the marked Poisson calendar.
The integrable majorant is the height of the shares of the fixed core. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable {Ω : Type} [MeasurableSpace Ω]
variable {l : Ω → List Stop} {t : Ω → ℝ}

theorem scheduleRate_meas (k : ℕ) (hl : Measurable l) {u a v : Ω → ℕ}
    (hu : Measurable u) (ha : Measurable a) (hv : Measurable v) :
    Measurable (fun w => scheduleRate (l w) k (u w) (a w) (v w)) := by
  refine select_nat hu (fun w i => scheduleRate (l w) k i (a w) (v w)) ?_
  intro i
  refine select_nat ha (fun w j => scheduleRate (l w) k i j (v w)) ?_
  intro j
  refine select_nat hv (fun w h => scheduleRate (l w) k i j h) ?_
  intro h
  simp only [← refined_terminal]
  exact (special_moments_meas k i j h k hl measurable_const).snd

theorem scheduleRate_bounds (l : List Stop) {u a : ℕ} (hu : 1 ≤ u)
    (ha : a ≤ k) (v : ℕ) : scheduleRate l k u a v ∈ Set.Icc (0:ℝ) 1 := by
  rw [← refined_terminal]
  exact (moments_bounds (special_controlled ha hu v) l 1 le_rfl).2

theorem above_count_meas (S : Items n) (q : Fin n → ℝ) :
    Measurable (fun z => (above S q z).card) := by
  have h : Measurable (above S q) := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [above,mem_filter]
    by_cases hi : i ∈ S
    · simp only [hi,true_and]
      exact measurableSet_setOfPred.mp ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const))
    · simp only [hi,false_and]
      exact measurable_const
  exact (measurable_of_countable Finset.card).comp h

variable (f : Objective n) (O : Items n) (q : Fin n → ℝ) (cap : ℕ)

theorem schedule_joint {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hl : Measurable l) (hk : O.card = k) (ho : IsOptimum k f O) (hq : Shares f O q) :
    Integrable (Function.uncurry fun w => reward f O q cap (scheduleRate (l w) k))
      (μ.prod volume) := by
  have hu : Measurable (shareCount O q) := above_count_meas O q
  have ha : Measurable (coreCount f O) := above_count_meas O _
  have hv : Measurable (outsiders f O cap) :=
    measurable_const.min (above_count_meas _ _)
  have hh : Measurable (height O q) := realCast_meas hu
  apply ((hq.mass ho).1.comp_snd μ).mono'
  · exact ((scheduleRate_meas k (hl.comp measurable_fst) (hu.comp measurable_snd)
      (ha.comp measurable_snd) (hv.comp measurable_snd)).mul
        (hh.comp measurable_snd)).aestronglyMeasurable
  refine Filter.Eventually.of_forall ?_
  rintro ⟨w,z⟩
  simp only [Function.uncurry,reward]
  by_cases hz : shareCount O q z = 0
  · simp [height,show (above O q z).card = 0 from hz]
  have h := profile_valid f O q cap hq hk z hz
  have h' := scheduleRate_bounds (l w) h.1 h.2.2.1 (outsiders f O cap z)
  have hn : 0 ≤ height O q z := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg h'.1 hn)]
  exact mul_le_of_le_one_left hn h'.2


def planRate (p : Plan k) : Rate := fun u a v =>
  ∫ w, scheduleRate (pathAt p 1 w) k u a v ∂pathLaw p

theorem plan_reward (p : Plan k) (hk : O.card = k) (ho : IsOptimum k f O)
    (hq : Shares f O q) :
    (∫ z, reward f O q cap (planRate p) z) =
      ∫ w, (∫ z, reward f O q cap (scheduleRate (pathAt p 1 w) k) z) ∂pathLaw p := by
  have hi := schedule_joint f O q cap (μ := pathLaw p)
    (pathAt_meas p (t := fun _ => 1) measurable_const measurable_id) hk ho hq
  simp only [id_eq] at hi
  rw [integral_integral_swap hi]
  simp only [reward,planRate,integral_mul_const]

theorem plan_guarantee (p : Plan k) (hp : 0 < k) (hc : 0 < cap) :
    Guarantee k cap (birthLaw n) (Budget.traced (treePolicy p n)) (planRate p) := by
  intro g hn hf S r hs ho hq
  rw [Budget.traced_policy,tree_calendar p g hp hf,
    plan_reward _ _ _ _ p hs ho hq]
  have hm := pathAt_meas p (t := fun _ => 1) (w := id) measurable_const measurable_id
  apply integral_mono (schedule_joint _ _ _ _ hm hs ho hq).integral_prod_left
    (scheduleValue_integrable g hm)
  intro w
  simp only [Function.uncurry,id_eq]
  rw [← scheduleValue_pad g hf k]
  exact schedule_refined _ _ k _ _ _ hs ho hq (fun _ => hn _) (pad_submodular k g hf)
    (Finset.card_pos.mp (by omega)) hc (pathAt_valid p 1 w).2


end
end Secretary.RankStop
