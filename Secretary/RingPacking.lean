import Secretary.RingMarkedLoss

/-! Greedy weighted extensions of any independent purchased set.
Their value is the integral of the residual rank of threshold sets. -/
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

variable (A T : Items n) (w : Fin n → ℝ)

def packing := ((Arrival.nominees A (A ∪ T) w).run M Finset.univ).1

def worth := ∑ i ∈ packing M A T w, w i

def above (v : ℝ) := T.filter fun i => v ∈ Ioc 0 (w i)

def extensionRank (v : ℝ) := (M.rank (A ∪ above T w v) : ℝ) - A.card

theorem packing_valid (ha : M.indep A = true) :
    packing M A T w ⊆ T \ A ∧ M.indep (A ∪ packing M A T w) = true := by
  obtain ⟨hc,hb,_⟩ := Arrival.nominee_basis M Finset.univ A (A ∪ T) w
    Finset.subset_union_left (Finset.subset_univ _) ha
  refine ⟨fun i hi => ?_,hb.2.1⟩
  obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp (hc hi)
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp ht).resolve_left hn,hn⟩

theorem above_integral (hw : ∀ i, 0 ≤ w i) :
    Integrable (fun v => ((above T w v).card : ℝ)) volume ∧
      (∫ v, ((above T w v).card : ℝ)) = ∑ i ∈ T, w i := by
  have hi (i : Fin n) : Integrable ((Ioc 0 (w i)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have he (v : ℝ) : ((above T w v).card : ℝ) =
      ∑ i ∈ T, (Ioc 0 (w i)).indicator (fun _ => (1:ℝ)) v := by
    simp only [Set.indicator,Finset.sum_boole,above]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,Real.volume_real_Ioc,
    sub_zero,max_eq_left (hw i)]

theorem packing_above (ha : M.indep A = true) (v : ℝ) :
    extensionRank M A T w v = ((above (packing M A T w) w v).card : ℝ) := by
  by_cases hv : 0 < v
  · have hh := (Arrival.nominees_high M Finset.univ A (S:=A ∪ T) w v
      Finset.subset_union_left (Finset.subset_univ _) ha).card
    have he : A ∪ ((A ∪ T) \ A).filter (fun i => v ≤ w i) = A ∪ above T w v := by
      ext i
      simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_sdiff,above,Set.mem_Ioc,hv,true_and]
      tauto
    have hd : Disjoint A (above (packing M A T w) w v) :=
      Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp
        ((packing_valid M A T w ha).1 (Finset.mem_filter.mp hj).1)).2 hi
    have hb (U : Items n) : U.filter (fun i => v ≤ w i) = above U w v := by
      simp [above,Set.mem_Ioc,hv]
    rw [he] at hh
    change (A ∪ (packing M A T w).filter (fun i => v ≤ w i)).card = _ at hh
    rw [hb,Finset.card_union_of_disjoint hd] at hh
    rw [extensionRank,← hh,Nat.cast_add,add_sub_cancel_left]
  have he (U : Items n) : above U w v = ∅ := by
    simp [above,Set.mem_Ioc,hv]
  simp [extensionRank,he,Payments.independent_rank M A ha]

theorem worth_integral (ha : M.indep A = true) (hw : ∀ i, 0 ≤ w i) :
    Integrable (extensionRank M A T w) volume ∧
      (∫ v, extensionRank M A T w v) = worth M A T w := by
  rw [funext (packing_above M A T w ha)]
  exact above_integral _ w hw

theorem worth_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ worth M A T w :=
  Finset.sum_nonneg fun i _ => hw i

theorem worth_upper (hw : ∀ i, 0 ≤ w i) {K : Items n}
    (hk : K ⊆ T \ A) (hi : M.indep (A ∪ K) = true) :
    ∑ i ∈ K, w i ≤ worth M A T w := by
  have ha := M.hereditary Finset.subset_union_left hi
  obtain ⟨hi₁,he₁⟩ := above_integral K w hw
  obtain ⟨hi₂,he₂⟩ := worth_integral M A T w ha hw
  rw [← he₁,← he₂]
  apply integral_mono hi₁ hi₂
  intro v
  have hh : above K w v ⊆ K := Finset.filter_subset _ _
  have hs : above K w v ⊆ above T w v :=
    Finset.filter_subset_filter _ (hk.trans Finset.sdiff_subset)
  have hd : Disjoint A (above K w v) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hk (hh hy))).2 hx
  have h₁ := M.hereditary (Finset.union_subset_union (Finset.Subset.refl A) hh) hi
  have h₂ := M.rank_lower _ _ h₁ (Finset.union_subset_union (Finset.Subset.refl A) hs)
  rw [Finset.card_union_of_disjoint hd,add_comm] at h₂
  change ((above K w v).card : ℝ) ≤ extensionRank M A T w v
  rw [extensionRank,le_sub_iff_add_le]
  exact_mod_cast h₂


end
end Secretary.General.Forecast.Rings
