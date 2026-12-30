import Secretary.RingUniformStep

/-! The total of the nonnegative one-mark losses is bounded by one
copy of the mean extension plus the two weight charges. -/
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

def uniformFee : Assessment n := fun c q S _ U =>
  max 0 (uniformTest M f O d S (insert c U) q - uniformTest M f O d S U (purchase M f S c q))

theorem uniformFee_bounded (t : ℝ) : BoundedFee (assess M f O (uniformFee M f O d) t) :=
  assess_bounded M f O _ (fun _ _ _ _ _ => le_max_left _ _) t

variable {f O d} {S : Items n} {q : State n} {c : Fin n}

theorem uniformFee_bound (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (U : Items n) (c : Fin n) :
    uniformFee M f O d c q S S U ≤
      (if c ∈ choices M f S q then ∫ r in (0:ℝ)..1, uniformContraction M f O d U q S c r else 0) +
      (gapCharge M f O d c S U q + slopeCharge M f O d c S U q) := by
  unfold uniformFee
  by_cases hc : c ∈ choices M f S q
  · rw [ite_eq_left hc]
    apply max_le
    · have hi := (purchase_valid M f hq hs c).1.2
      rw [purchase,ite_eq_left hc] at hi
      apply add_nonneg
      · exact intervalIntegral.integral_nonneg zero_le_one fun _ hr =>
          contraction_nonneg M _ (fun i => (thin_range hf hd U q.2 (fun _ => hr) i).1) hi
      simp only [gapCharge,gapTest,slopeCharge,hc,↓reduceIte,Finset.sum_ite_mem]
      exact add_nonneg (Finset.sum_nonneg fun i _ => gapTab_nonneg U _ _ hf hd i)
        (slopeTab_nonneg M U _ _ _ hf hd c)
    have h := uniformTest_step M hf hd hq hs hc U
    rw [add_assoc] at h
    exact sub_le_iff_le_add'.mpr h
  simp only [gapCharge,gapTest,slopeCharge,purchase,hc,↓reduceIte,ite_self,
    Finset.sum_const_zero,add_zero,max_le_iff,le_refl,true_and,sub_nonpos]
  exact intervalIntegral.integral_mono_on zero_le_one
    (uniformWorth_ac M (insert c U) _ _ _ hf hd hq.2).continuousOn.intervalIntegrable
    (uniformWorth_ac M U _ _ _ hf hd hq.2).continuousOn.intervalIntegrable fun _ hr =>
      worth_mono M _ hq.2 (fun i => (thin_range hf hd _ _ (fun _ => hr) i).1)
        (thinWeight_release hf hd (fun _ => hr) U _ c)

theorem uniformFee_sum (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (U : Items n) :
    ∑ c, uniformFee M f O d c q S S U ≤
      uniformTest M f O d S U q + (gapTotal M f O d S U q + slopeTotal M f O d S U q) := by
  refine (Finset.sum_le_sum (fun c _ => uniformFee_bound M hf hd hq hs U c)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter]
  apply add_le_add
  · let b := uniformContraction M f O d U q S
    have hi (c) (hc : c ∈ choices M f S q) : IntervalIntegrable (b c) volume 0 1 :=
      uniformContraction_int M hf hd hq hs hc U
    rw [← intervalIntegral.integral_finsetSum hi]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((IntervalIntegrable.sum _ hi).congr (fun _ _ => Finset.sum_apply ..))
      (uniformWorth_ac M U q.2 _ (O ∩ S) hf hd hq.2).continuousOn.intervalIntegrable ?_
    intro r hr
    obtain ⟨hc,hb,_⟩ := Arrival.nominee_basis M S q.1 S (fun i => f (insert i q.2))
      hs Finset.Subset.rfl hq.2
    have hdis : Disjoint q.1 (choices M f S q) :=
      Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hc hj)).2 hi
    exact contraction_sum M (O ∩ S) (fun i => (thin_range hf hd U q.2 (fun _ => hr) i).1)
      hdis hb.2.1
  refine add_le_add le_rfl (ge_of_eq (Finset.sum_subset (Finset.subset_univ O) ?_))
  intro c _ hc
  simp [slopeCharge,slopeTab,slopeBill,thinSlope,hc]

end
end Secretary.General.Forecast.Rings
