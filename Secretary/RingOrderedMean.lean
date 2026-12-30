import Secretary.RingConditional

/-! Expected ordered loss at a forced ring. First average over owners
visible at the terminal horizon, then over the nominees at the current
time. The two visibility probabilities cancel their respective speeds. -/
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

def bill (c : Fin n) (s t : ℝ) (z : Seeds n) :=
  ∑ i ∈ O.erase c, included i (readTest M f O s t (decrease M f O d c i)) t z

def charge (c : Fin n) (S U : Items n) (q : State n) := orderedCharge M f O d q S U c

theorem bill_int (c : Fin n) (s t : ℝ) :
    Integrable (bill M f O d c s t) (joint n) :=
  integrable_finsetSum _ fun i _ => included_int i (readTest_int M f O s t _) t

variable {f O d} {s t : ℝ}

theorem bill_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s) (h : s ≤ t)
    (c : Fin n) :
    speed t * (∫ z, bill M f O d c s t z ∂joint n) ≤
      ∫ z, readTest M f O s t (charge M f O d c) z ∂joint n := by
  let a := fun i => readTest M f O s t (decrease M f O d c i)
  have ha (i) : Integrable (a i) (joint n) := readTest_int M f O s t _
  trans ∑ i ∈ O.erase c, ∫ z, a i z ∂joint n
  · unfold bill
    rw [integral_finsetSum _ (fun i _ => included_int i (ha i) t),Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hu := outlook_posterior M f hi (decrease_test M hf hd (Ne.symm hne)) h (hs.trans h) t
    have he := mul_le_mul_of_nonneg_left hu (speed_positive (hs.trans h)).le
    rw [← mul_assoc,speed_horizon (hs.trans h),one_mul] at he
    exact he
  rw [← integral_finsetSum _ (fun i _ => ha i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => ha i)) (readTest_int M f O s t _)
  intro z
  exact orderedLoss_sum M hf hd (replay M f s z) (shown z s) (options O s t z)
    (O.erase c) c (Finset.notMem_erase _ _)

theorem charge_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s) (t : ℝ) :
    speed s * (∑ c, ∫ z, readTest M f O s t (charge M f O d c) z ∂joint n) ≤
      nomineeRate M f d s + ∫ z, shortfall M f O d s t z ∂joint n := by
  let a := fun c (S _ : Items n) (q : State n) => award M f d c S q
  let r := readTest M f O s t
  have hi (w) : Integrable (r w) (joint n) := readTest_int M f O s t w
  have he (c : Fin n) :
      (∫ z, readTest M f O s t (charge M f O d c) z ∂joint n) =
        (∫ z, r (a c) z ∂joint n) + ∫ z, r (unpaid M f O d c) z ∂joint n :=
    integral_add (hi (a c)) (hi (unpaid M f O d c))
  simp_rw [he]
  rw [Finset.sum_add_distrib,mul_add]
  apply add_le_add
  · rw [← integral_finsetSum _ (fun c _ => hi (a c))]
    unfold nomineeRate
    apply le_of_eq
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
      award_sum M f d (shown z s) (replay M f s z))
  rw [Finset.mul_sum]
  trans ∑ c, ∫ z, r (buyerGap f O d c) z ∂joint n
  · exact Finset.sum_le_sum fun c _ => unpaid_mean M hf hd hs t c
  rw [← integral_finsetSum _ (fun c _ => hi (buyerGap f O d c))]
  exact le_rfl

variable (f O d) in
def orderedLossRate (s t : ℝ) :=
  speed s * ∑ c, ∫ z, bill M f O d c s t z ∂joint n

theorem orderedLossRate_bound (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    speed t * orderedLossRate M f O d s t ≤
      nomineeRate M f d s + V M f d s - (1 - prob t) * f O := by
  rw [orderedLossRate,mul_left_comm,Finset.mul_sum,add_sub_assoc]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => bill_mean M hf hd hs h c)
    (speed_positive hs).le).trans ((charge_mean M hf hd hs t).trans
      (add_le_add le_rfl (shortfall_bound M hn hp hf hd hs h ht)))


end
end Secretary.General.Forecast.Rings
