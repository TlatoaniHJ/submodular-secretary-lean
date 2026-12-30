import Secretary.RingContraction

/-! At a visible mark, the loss of the maximum extension is bounded
by a contraction loss followed by the ordered weight decreases.
Summing the contraction costs over possible marks at a given time
costs at most the current value of the maximum extension. -/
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

variable (O : Items n) (d : Fin n → ℝ)

def forecastWorth (q : State n) (T U : Items n) :=
  worth M q.1 (O ∩ T) (orderedWeight f O d U q.2)

def contractFee : Assessment n := fun c q S T U =>
  if c ∈ choices M f S q then
    max 0 (contraction M q.1 (O ∩ T) (orderedWeight f O d (insert c U) q.2) c)
  else 0

theorem contractFee_nonneg (c : Fin n) (q : State n) (S T U : Items n) :
    0 ≤ contractFee M f O d c q S T U := by
  unfold contractFee
  split
  · exact le_max_left _ _
  exact le_rfl

theorem contractFee_bounded (t : ℝ) :
    BoundedFee (assess M f O (contractFee M f O d) t) :=
  assess_bounded M f O _ (contractFee_nonneg M f O d) t

variable {O d f} {q : State n} {S : Items n}

theorem forecastWorth_step (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (T U : Items n) (c : Fin n) :
    forecastWorth M f O d q T (insert c U) ≤
      forecastWorth M f O d (purchase M f S c q) T U +
        contractFee M f O d c q S T U + orderedFee M f O d c q S T U := by
  by_cases hc : c ∈ choices M f S q
  · have he : (purchase M f S c q).1 = insert c q.1 := by simp [purchase,hc]
    have hi := (purchase_valid M f hq hs c).1.2
    rw [he] at hi
    have hw (i) := (ordered_range hf hd (insert c U) q.2 i).1
    have hu (i) := (ordered_range hf hd U (purchase M f S c q).2 i).1
    rw [forecastWorth,forecastWorth,he,contractFee,ite_eq_left hc,
      max_eq_right (contraction_nonneg M _ hw hi),orderedFee,Finset.sum_ite_mem,Finset.erase_inter]
    exact worth_step M _ hu hi
  rw [orderedFee_zero M hf hd c q S T U hc,contractFee,ite_eq_right hc,add_zero,add_zero,
    purchase,ite_eq_right hc]
  have h := packing_valid M q.1 (O ∩ T) (orderedWeight f O d (insert c U) q.2) hq.2
  exact (Finset.sum_le_sum (s:=packing M q.1 (O ∩ T) (orderedWeight f O d (insert c U) q.2))
    (fun i _ => ordered_release O d hf hd.nonneg U q.2 c i)).trans
    (worth_upper M _ _ _ (fun i => (ordered_range hf hd U q.2 i).1) h.1 h.2)

theorem contractFee_sum (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (T U : Items n) :
    ∑ c, contractFee M f O d c q S T U ≤ forecastWorth M f O d q T U := by
  obtain ⟨hc,hb,_⟩ := Arrival.nominee_basis M S q.1 S (fun i => f (insert i q.2))
    hs Finset.Subset.rfl hq.2
  have hdis : Disjoint q.1 (choices M f S q) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hc hj)).2 hi
  have hw (i) := (ordered_range hf hd U q.2 i).1
  simp only [contractFee,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  refine le_trans ?_ (contraction_sum M (O ∩ T) hw hdis hb.2.1)
  refine Finset.sum_le_sum fun c h => ?_
  have hi := M.hereditary (Finset.insert_subset (Finset.mem_union_right _ h)
    Finset.subset_union_left) hb.2.1
  exact max_le (contraction_nonneg M _ hw hi)
    (contraction_mono M _ (fun i => (ordered_range hf hd (insert c U) q.2 i).1)
      (ordered_release O d hf hd.nonneg U q.2 c) Finset.Subset.rfl
      (Finset.mem_sdiff.mp (hc h)).2 hi)


end
end Secretary.General.Forecast.Rings
