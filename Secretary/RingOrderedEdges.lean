import Secretary.RingContractMean

/-! Initial and diagonal values for the ordered maximum extension
before adding the exteriors at each threshold. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {t : ℝ}

theorem initial_value (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (t : ℝ) (z : Seeds n) :
    orderedValue M f O d start t z = initialWeight M f O d t z := by
  let w := orderedWeight f O d (options O start t z) ∅
  have hw (i) : 0 ≤ w i := (ordered_range hf hd _ _ _).1
  have hi := M.hereditary (Finset.inter_subset_left (s₂:=shown z t)) ho
  simp only [orderedValue,initialWeight,forecastWorth,orderedAt,replay,schedule_start,List.foldl_nil]
  change worth M ∅ (O ∩ shown z t) w = ∑ i ∈ O ∩ shown z t, w i
  apply le_antisymm
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      ((packing_valid M ∅ (O ∩ shown z t) w M.empty).1.trans Finset.sdiff_subset)
      (fun i _ _ => hw i)
  exact worth_upper M ∅ _ w hw (by simp) (by simpa using hi)

theorem orderedMean_start (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : M.indep O = true) (ht : t ∈ Icc start 1) :
    (1 - prob t) * f O ≤ speed t * orderedMean M f O d t start := by
  unfold orderedMean
  simp_rw [initial_value M hf hd ho]
  exact ordered_start M hn hp hf hd ht.1 ht.2

theorem orderedMean_diagonal (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    ∀ᵐ t ∂window, speed t * orderedMean M f O d t t ≤ deriv (G M f) t := by
  filter_upwards [forecast_selection M d hn hf hd.nonneg] with t h
  let K := fun z => packing M (replay M f t z).1 (O ∩ shown z t) (orderedAt M f O d t t z)
  have hk (z) := packing_valid M (replay M f t z).1 (O ∩ shown z t) (orderedAt M f O d t t z)
    (replay_valid M f t z).1.2
  have he := h t le_rfl K (orderedAt M f O d t t) (orderedValue_int M f O d t t)
    (Filter.Eventually.of_forall fun z => ⟨(hk z).1.trans
      (Finset.sdiff_subset_sdiff Finset.inter_subset_right Finset.Subset.rfl),
      (hk z).2,fun i _ => (ordered_range hf hd _ _ i).2⟩)
  rw [sub_self,zero_mul,add_zero] at he
  exact he


end
end Secretary.General.Forecast.Rings
