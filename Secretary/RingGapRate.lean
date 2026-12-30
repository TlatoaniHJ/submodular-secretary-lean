import Secretary.RingGapIntegral

/-! Charge the residual loss to excess purchases. Erasing an
unpurchased owner preserves every other nominee. -/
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

def gapTest (c i : Fin n) (S U : Items n) (q : State n) :=
  if c ∈ choices M f S q then gapTab f O d U q.2 c i else 0

def gapCharge (c : Fin n) (S U : Items n) (q : State n) :=
  ∑ i ∈ O.erase c, if i ∈ S then gapTest M f O d c i S U q else 0

def gapTotal (S U : Items n) (q : State n) := ∑ c, gapCharge M f O d c S U q

variable {f O d} {s t : ℝ} {i c : Fin n}

theorem gapTest_eligible (hf : Submodular f) (hd : Caps f O d) (hi : i ∈ O) (hne : c ≠ i) :
    EligibleTest M f i (gapTest M f O d c i) := by
  refine ⟨?_,?_,?_⟩
  · intro S U q
    unfold gapTest
    split
    · exact gapTab_nonneg U _ _ hf hd _
    exact le_rfl
  · intro S U l hh
    simp [gapTest,gapTab_spent M U c hf hd l hi hh]
  intro S U q hq hs hx
  by_cases hc : c ∈ choices M f S q
  · simp [gapTest,hc,choice_erase M f hq hs hx hne hc]
  rw [gapTest,ite_eq_right hc,gapTest]
  split
  · exact gapTab_nonneg U _ _ hf hd _
  exact le_rfl

theorem gapTest_sum (hf : Submodular f) (hd : Caps f O d) (c : Fin n)
    (S U : Items n) (q : State n) :
    ∑ i ∈ O.erase c, gapTest M f O d c i S U q ≤ award M f d c S q := by
  by_cases hc : c ∈ choices M f S q
  · simp only [gapTest,award,hc,↓reduceIte]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset c O)
      (fun i _ _ => gapTab_nonneg U q.2 c hf hd i)).trans (gapTab_sum U q.2 c hf hd)
  simp [gapTest,award,hc]

theorem gapCharge_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s) (t : ℝ)
    (c : Fin n) :
    speed s * (∫ z, readTest M f O s t (gapCharge M f O d c) z ∂joint n) ≤
      ∫ z, award M f d c (shown z s) (replay M f s z) ∂joint n := by
  let w := gapTest M f O d c
  unfold gapCharge
  rw [readTest_sum,Finset.mul_sum]
  trans ∑ i ∈ O.erase c, ∫ z, readTest M f O s t (w i) z ∂joint n
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
    have hu := outlook_posterior M f hi (gapTest_eligible M hf hd hi (Ne.symm hne)) le_rfl hs t
    have he := mul_le_mul_of_nonneg_left hu (speed_positive hs).le
    rw [← mul_assoc,speed_horizon hs,one_mul] at he
    exact he
  rw [← readTest_sum]
  exact integral_mono (readTest_int ..) (readTest_int M f O s t (fun S _ q => award M f d c S q))
    fun _ => gapTest_sum M hf hd c _ _ _

theorem gapTotal_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s) (t : ℝ) :
    speed s * (∫ z, readTest M f O s t (gapTotal M f O d) z ∂joint n) ≤
      ∫ z, nomineesValue M f d (replay M f s z) (shown z s) ∂joint n := by
  unfold gapTotal
  rw [readTest_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun c _ => gapCharge_mean M hf hd hs t c)).trans_eq ?_
  have hi (c) : Integrable (fun z => award M f d c (shown z s) (replay M f s z)) (joint n) :=
    readTest_int M f O s t (fun S _ q => award M f d c S q)
  rw [← integral_finsetSum _ (fun c _ => hi c)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => award_sum ..)

theorem gap_rate (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) (t : ℝ) :
    ∀ᵐ s ∂window, freeze ≤ s → s ≤ t →
      speed t * (speed s * ∫ z, readTest M f O s t (gapTotal M f O d) z ∂joint n) ≤
        deriv (N M f d) s := by
  filter_upwards [interior,N_rate M f d hn hf hd.nonneg] with s hs h
  intro he hst
  have hh : speed t = speed s := by
    simp only [speed,horizon,min_eq_right he,min_eq_right (he.trans hst)]
  rw [hh,h,nomineeRate]
  exact mul_le_mul_of_nonneg_left (gapTotal_mean M hf hd hs.1.le t) (speed_positive hs.1.le).le

end
end Secretary.General.Forecast.Rings
