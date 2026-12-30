import Secretary.RingWorthPurchase

/-! The one-mark inequality after the switch. The charge for the mixed
derivative uses only the greedy extension before contraction. -/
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

variable {f} {O S : Items n} {d : Fin n → ℝ} {c : Fin n} {q : State n} {r : ℝ}

theorem thinWorth_step (hf : Submodular f) (hd : Caps f O d)
    (hq : Valid M q) (hs : q.1 ⊆ S) (hc : c ∈ choices M f S q)
    (U T : Items n) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    worth M q.1 (O ∩ T) (thinWeight f O d (insert c U) q.2 p) ≤
      worth M (insert c q.1) (O ∩ T) (thinWeight f O d U (purchase M f S c q).2 p) +
      contraction M q.1 (O ∩ T) (thinWeight f O d U q.2 p) c +
      ((∑ i ∈ (O ∩ T).erase c, gapCost f O d U q.2 c p i) +
        (1 - p c) * ∑ i ∈ packing M q.1 (O ∩ T) (thinWeight f O d U q.2 p),
          thinSlope f O d U q.2 p i c) := by
  have hn := (Finset.mem_sdiff.mp (choice_mem M f hq hs hc)).2
  have hi := (purchase_valid M f hq hs c).1.2
  rw [purchase,ite_eq_left hc] at hi
  let w := thinWeight f O d (insert c U) q.2 p
  let K := packing M q.1 (O ∩ T) w
  have hk : K ⊆ O ∩ T := (packing_valid M _ _ w hq.2).1.trans Finset.sdiff_subset
  have hw (i) : 0 ≤ w i := (thin_range hf hd _ _ hp i).1
  have hu (i) := (thin_range hf hd U (purchase M f S c q).2 hp i).1
  refine (worth_purchase M (O ∩ T) hw hu (thinWeight_release hf hd hp U _ _)
    hn hi).trans (add_le_add le_rfl ?_)
  have hsub := Finset.erase_subset_erase c hk
  refine (Finset.sum_le_sum (fun i hi => thinWeight_purchase M hf hd hp U S q
    (Finset.mem_erase.mp hi).1.symm (Finset.mem_inter.mp (Finset.mem_erase.mp (hsub hi)).2).1)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      gapCost_nonneg U q.2 c hf hd hp i
  by_cases he : c ∈ O
  · have hw' : w = thinWeight f O d U q.2 p := by
      funext i
      simp only [w,thinWeight,Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U he)]
    unfold K
    rw [hw']
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun i _ _ => thinSlope_nonneg U _ hf hd hp i c)) (sub_nonneg.mpr (hp c).2)
  simp [thinSlope,he]

theorem uniformWorth_step (hf : Submodular f) (hd : Caps f O d)
    (hq : Valid M q) (hs : q.1 ⊆ S) (hc : c ∈ choices M f S q)
    (U : Items n) (hr : r ∈ Icc (0:ℝ) 1) :
    uniformWorth M f O d (insert c U) q.2 q.1 (O ∩ S) r ≤
      uniformWorth M f O d U (purchase M f S c q).2 (insert c q.1) (O ∩ S) r +
      contraction M q.1 (O ∩ S) (thinWeight f O d U q.2 (fun _ => r)) c +
      ((∑ i ∈ (O ∩ S).erase c, gapCost f O d U q.2 c (fun _ => r) i) +
        slopeBill M f O d U q.2 q.1 (O ∩ S) r c) :=
  thinWorth_step M hf hd hq hs hc U S (p:=fun _ => r) (fun _ => hr)

variable (f O d) in
def uniformContraction (U : Items n) (q : State n) (S : Items n) (c : Fin n) (r : ℝ) :=
  contraction M q.1 (O ∩ S) (thinWeight f O d U q.2 (fun _ => r)) c

theorem uniformContraction_int (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (hc : c ∈ choices M f S q) (U : Items n) :
    IntervalIntegrable (uniformContraction M f O d U q S c) volume 0 1 := by
  have hi := (purchase_valid M f hq hs c).1.2
  rw [purchase,ite_eq_left hc] at hi
  exact (uniformWorth_ac M U q.2 _ (O ∩ S) hf hd hq.2).continuousOn.intervalIntegrable.sub
    (uniformWorth_ac M U q.2 (insert c q.1) (O ∩ S) hf hd hi).continuousOn.intervalIntegrable (μ:=volume)

theorem uniformTest_step (hf : Submodular f) (hd : Caps f O d)
    (hq : Valid M q) (hs : q.1 ⊆ S) (hc : c ∈ choices M f S q) (U : Items n) :
    uniformTest M f O d S (insert c U) q ≤ uniformTest M f O d S U (purchase M f S c q) +
      (∫ r in (0:ℝ)..1, uniformContraction M f O d U q S c r) +
      (gapCharge M f O d c S U q + slopeCharge M f O d c S U q) := by
  have he : (purchase M f S c q).1 = insert c q.1 := by simp [purchase,hc]
  have hb := (purchase_valid M f hq hs c).1.2
  rw [he] at hb
  have hi := (uniformWorth_ac M (insert c U) q.2 _ (O ∩ S) hf hd hq.2).continuousOn.intervalIntegrable (μ:=volume)
  have hj := (uniformWorth_ac M U (purchase M f S c q).2 _ (O ∩ S) hf hd hb).continuousOn.intervalIntegrable (μ:=volume)
  have hk := uniformContraction_int M hf hd hq hs hc U
  let a := fun i (r : ℝ) => gapCost f O d U q.2 c (fun _ => r) i
  have ha (i) : IntervalIntegrable (a i) volume 0 1 := gapCost_int f O d U q.2 c
    (P:=fun r _ => r) (fun _ => continuous_id') i
  have hg : IntervalIntegrable (fun r => ∑ i ∈ (O ∩ S).erase c, a i r) volume 0 1 :=
    (IntervalIntegrable.sum _ (fun i _ => ha i)).congr (fun _ _ => Finset.sum_apply ..)
  have h₁ := slopeBill_int M f O d U q.2 q.1 (O ∩ S) c
  have h := intervalIntegral.integral_mono_on zero_le_one hi ((hj.add hk).add (hg.add h₁))
    (fun _ hr => uniformWorth_step M hf hd hq hs hc U hr)
  rw [intervalIntegral.integral_add (hj.add hk) (hg.add h₁),intervalIntegral.integral_add hj hk,
    intervalIntegral.integral_add hg h₁,intervalIntegral.integral_finsetSum (f:=a) (fun i _ => ha i)] at h
  simp only [uniformTest,he,slopeCharge,gapCharge,gapTest,hc,↓reduceIte,Finset.sum_ite_mem,Finset.erase_inter]
  exact h

end
end Secretary.General.Forecast.Rings
