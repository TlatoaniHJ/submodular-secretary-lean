import Secretary.RingAugPath

/-! Lower bound on the retained exterior correction at the final time. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (d : Fin n → ℝ)

def jointArea (t : ℝ) (z : Seeds n) :=
  ∫ v, jointRank M (exteriors f d v) (owners f d v) (atTime M f t z) (shown z t) (shown z t)

theorem joint_empty (t : ℝ) (z : Seeds n) :
    jointRank M blank.1 blank.2 (atTime M f t z) (shown z t) (shown z t) = 0 := by
  have hb (q : Snapshot n) : buyers blank.1 q = ∅ := by ext i; simp [buyers,blank]
  have hr (q : Snapshot n) : retained M blank.1 q = ∅ := by simp [retained,blank]
  simp [jointRank,contracted,barred,hb,hr]

theorem jointArea_int (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    Integrable (jointArea M f d t) (joint n) := by
  let g := fun (b : Bands n) (z : Seeds n) =>
    jointRank M b.1 b.2 (atTime M f t z) (shown z t) (shown z t)
  have e : jointArea M f d t = fun z => aggregate f d (fun b => g b z) :=
    funext fun z => aggregate_eq f d hd (fun b => g b z) (joint_empty M f t z)
  rw [e]
  exact integrable_finsetSum _ fun b _ =>
    (jointMean_int M f b.1 b.2 t t t).const_mul (weightOf f d b)

variable {f d} {O : Items n} {s t : ℝ}

theorem jointArea_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (ho : M.indep O = true) (ht : start ≤ t) :
    (1 - horizon t) * (N M f d t + R M f d t) ≤ ∫ z, jointArea M f d t z ∂joint n := by
  have he := band_swap f d hd.nonneg (g:=fun b z =>
    jointRank M b.1 b.2 (atTime M f t z) (shown z t) (shown z t)) (joint_empty M f t)
    (fun b => jointMean_int M f b.1 b.2 t t t)
  simp only [bands] at he
  unfold jointArea
  rw [← level_height M f d hn hf hd t,← integral_const_mul,← he]
  have hi := band_int f d hd.nonneg (g:=fun b => level M f b.1 t t) (blank_level M f t t)
  have hj := band_int f d hd.nonneg (g:=fun b => jointMean M f b.1 b.2 t t t) (blank_joint M f t t)
  refine integral_mono (hi.const_mul _) hj fun v => ?_
  have hc := band_conditions M hf hd ho v
  have hdis : Disjoint (owners f d v ∅) (exteriors f d v ∅) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact (Finset.mem_filter.mp hj).2.1.not_ge
      ((Finset.mem_filter.mp hi).2.2.trans (min_le_left _ _))
  have ha := diagonal_lower M f _ _ hc.exterior hc.indep hdis t
  have hb := deficit_le M f _ _ hc.exterior hc.indep hdis ht le_rfl
  unfold jointMean at ha
  linarith only [ha,hb]

theorem aug_terminal (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (t : ℝ) (z : Seeds n) :
    jointArea M f d t z ≤ augCorr M f O d true (record t z) (shown z t) (options O t t z) := by
  have hi := band_int f d hd.nonneg (g:=fun b =>
    jointRank M b.1 b.2 (atTime M f t z) (shown z t) (shown z t)) (joint_empty M f t z)
  exact integral_mono hi (augCorr_int M hf hd true _ _ _) fun v =>
    correction_lower M f _ _ (initial_owners M f hd ho v)
      (orderedLayer_stored M hf hd ho _ v _ _)

theorem aug_diagonal (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    ∀ᵐ t ∂window, speed t * augMean M f O d t t ≤ deriv (G M f) t := by
  filter_upwards [interior,gains M f d hn hf hd.nonneg] with t ht he
  rw [he.1,nomineeRate]
  refine mul_le_mul_of_nonneg_left (integral_mono (augValue_int M f O d t t)
    (nomineesValue_int M f 0 t) ?_) (speed_positive ht.1.le).le
  intro z
  obtain ⟨hq,hs⟩ := replay_valid M f t z
  exact (augWorth_le M hf hd hq _ _).trans (area_bounds M f 0 hq hs (fun _ => le_rfl)).2

end
end Secretary.General.Forecast.Rings
