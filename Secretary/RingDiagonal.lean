import Secretary.RingWitness

/-! Replacing tracked exteriors by a basis at the earlier horizon.
The resulting surplus can only decrease when more owners are contracted. -/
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

variable {P D E S T : Items n}

theorem contracted_increment (h : D ⊆ E) (hst : S ⊆ T) :
    contracted M P E T + contracted M P D S ≤
      contracted M P E S + contracted M P D T := by
  have hh := M.rank_increment (Finset.union_subset_union
    (Finset.inter_subset_inter (Finset.Subset.refl P) hst) (Finset.Subset.refl D)) E
  simp only [Finset.union_assoc,Finset.union_eq_right.mpr h] at hh
  have he : (M.rank (P ∩ T ∪ E) : ℝ) + M.rank (P ∩ S ∪ D) ≤
      (M.rank (P ∩ S ∪ E) : ℝ) + M.rank (P ∩ T ∪ D) := by exact_mod_cast hh
  unfold contracted
  linarith only [he]

variable (H G : Items n → Items n)

theorem combined_le (hh : Antitone H) (s t : ℝ) :
    (∫ z, residualRank M f (retained M G) (combined M H) s t z ∂joint n) ≤
      jointMean M f H G s s t := by
  apply integral_mono (residualRank_int M f _ _ s t) (jointMean_int M f H G s s t)
  intro z
  refine sub_le_sub ?_ le_rfl
  exact Nat.cast_le.mpr (M.rank_mono (Finset.union_subset_union Finset.Subset.rfl
    (combined_barred M f H hh (record s z) _ (atTime_indep M f s z))))

theorem combined_increment (hh : Antitone H) {s t : ℝ} (hst : s ≤ t) :
    jointMean M f H G s s t +
        (∫ z, residualRank M f (retained M G) (combined M H) s s z ∂joint n) ≤
      jointMean M f H G s s s +
        (∫ z, residualRank M f (retained M G) (combined M H) s t z ∂joint n) := by
  have hi := jointMean_int M f H G s s
  have hj := residualRank_int M f (retained M G) (combined M H) s
  rw [jointMean,jointMean,← integral_add (hi t) (hj s),← integral_add (hi s) (hj t)]
  apply integral_mono ((hi t).add (hj s)) ((hi s).add (hj t))
  intro z
  exact contracted_increment M (P:=retained M G (atTime M f s z))
    (combined_barred M f H hh (record s z) (shown z s) (atTime_indep M f s z))
    (shown_mono z hst)

variable {s t : ℝ}

theorem diagonal_lower (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (s : ℝ) :
    level M f H s s - deficit M f H G s s ≤ jointMean M f H G s s s := by
  have ha := combined_admissible M f H G hh hg hd s
  have he := residualRank_eq M f _ _ ha le_rfl
  rw [combined_mean] at he
  unfold deficit
  linarith only [he,combined_le M f H G hh s s]

theorem diagonal_loss (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hs : start ≤ s) (hst : s ≤ t) :
    jointMean M f H G s s t ≤ jointMean M f H G s s s -
      (horizon t / horizon s - 1) * deficit M f H G s s := by
  have ha := combined_admissible M f H G hh hg hd s
  have he := residualRank_eq M f _ _ ha hst
  have he' := residualRank_eq M f _ _ ha le_rfl
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs).1
  have hx : horizon t / horizon s * deficit M f H G s s ≤ deficit M f H G s t := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (horizon s)]
    exact xi_growth M f _ _ (combined_stable M H G hh hd) hs hst
  unfold deficit at hx ⊢
  linarith only [he,he',hx,combined_increment M f H G hh hst]

theorem diagonal_debit (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hs : start ≤ s) (hst : s ≤ t) :
    let r := horizon t / horizon s
    jointMean M f H G s t t ≤ r * jointMean M f H G s s s -
      r * (r - 1) * deficit M f H G s s + (r - 1) * horizon t * paid M f H s := by
  have hr := div_nonneg (hor_mem (hs.trans hst)).1 (hor_mem hs).1
  dsimp only
  rw [mul_assoc (horizon t / horizon s) (horizon t / horizon s - 1),← mul_sub]
  exact (joint_debit M f H G hh hg hd hs hst).trans (add_le_add
    (mul_le_mul_of_nonneg_left (diagonal_loss M f H G hh hg hd hs hst) hr) le_rfl)

end
end Secretary.General.Forecast.Rings
