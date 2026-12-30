import Secretary.RingPin

/-! Ordered weights at a visible ring. The ringing element is available
in the envelope immediately before the decision. Positive losses on all
other owners are paid from the excess gain and the buyer's own shortfall. -/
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

/-- U lists the options remaining after the mark. -/
def orderedLoss (q : State n) (S U : Items n) (c i : Fin n) :=
  max 0 (orderedWeight f O d (insert c U) q.2 i -
    orderedWeight f O d U (purchase M f S c q).2 i)

def orderedCharge (q : State n) (S U : Items n) (c : Fin n) :=
  award M f d c S q + if c ∈ choices M f S q then
    capped f d q c - orderedWeight f O d U q.2 c else 0

theorem own_weight (U A : Items n) (c : Fin n) :
    orderedWeight f O d (insert c U) A c = orderedWeight f O d U A c := by
  by_cases hc : c ∈ O
  · simp only [orderedWeight,Finset.union_insert,
      Finset.insert_eq_of_mem (Finset.mem_union_left U hc)]
  simp [orderedWeight,ordered,hc]

variable {f O d}

theorem orderedLoss_zero (hf : Submodular f) (hd : Caps f O d)
    (q : State n) (S U : Items n) (c i : Fin n) (he : (purchase M f S c q).2 = q.2) :
    orderedLoss M f O d q S U c i = 0 := by
  rw [orderedLoss,he,max_eq_left (sub_nonpos.mpr (ordered_release O d hf hd.nonneg U q.2 c i))]

theorem orderedLoss_spent (hf : Submodular f) (hd : Caps f O d)
    (l : Record n) (S U : Items n) (c i : Fin n) (hi : i ∈ (runList M f l).1) :
    orderedLoss M f O d (runList M f l) S U c i = 0 := by
  have he := (ordered_range hf hd (insert c U) (runList M f l).2 i).2
  rw [spent M hf l i hi,min_eq_right (hd.nonneg i)] at he
  exact max_eq_left (sub_nonpos.mpr (he.trans (ordered_range hf hd U _ i).1))

variable (f O d) in
theorem orderedCharge_eq
    (q : State n) (S U : Items n) (c : Fin n) :
    orderedCharge M f O d q S U c = if c ∈ choices M f S q then
      gain f q.2 c - orderedWeight f O d (insert c U) q.2 c else 0 := by
  rw [orderedCharge,award,capped,own_weight]
  split
  · rcases le_total (gain f q.2 c) (d c) with h|h
    · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h),zero_add]
    rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  simp

theorem orderedCharge_nonneg (hf : Submodular f) (hd : Caps f O d)
    (q : State n) (S U : Items n) (c : Fin n) :
    0 ≤ orderedCharge M f O d q S U c := by
  rw [orderedCharge_eq]
  split
  · exact sub_nonneg.mpr ((ordered_range hf hd _ _ _).2.trans (min_le_right _ _))
  exact le_rfl

theorem orderedLoss_sum (hf : Submodular f) (hd : Caps f O d)
    (q : State n) (S U W : Items n) (c : Fin n) (hc : c ∉ W) :
    ∑ i ∈ W, orderedLoss M f O d q S U c i ≤ orderedCharge M f O d q S U c := by
  by_cases he : (purchase M f S c q).2 = q.2
  · simp only [fun i => orderedLoss_zero M hf hd q S U c i he,Finset.sum_const_zero]
    exact orderedCharge_nonneg M hf hd q S U c
  have hm : c ∈ choices M f S q := by
    by_contra h
    exact he (by rw [purchase,ite_eq_right h])
  have hp : (purchase M f S c q).2 = insert c q.2 := by
    rw [purchase,ite_eq_left hm] at he ⊢
    split
    · rfl
    next h => exact (he (by rw [ite_eq_right h])).elim
  have hh (i : Fin n) : orderedLoss M f O d q S U c i =
      orderedWeight f O d (insert c U) q.2 i - orderedWeight f O d U (insert c q.2) i := by
    rw [orderedLoss,hp,max_eq_right (sub_nonneg.mpr (ordered_pin O hf hd.nonneg U q.2 c i))]
  simp_rw [hh]
  rw [orderedCharge_eq,ite_eq_left hm]
  exact ordered_others O hf hd.nonneg U q.2 W c hc

end
end Secretary.General.Forecast.Rings
