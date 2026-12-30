import Secretary.RingSlopeTab

/-! Conditional visibility for the pairwise loss after the switch.
The matroid contracts all purchases, while the envelope is evaluated
at the positive purchases only. -/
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

def slopeTest (c : Fin n) (S U : Items n) (q : State n) :=
  if c ∈ q.1 then 0 else slopeTab M f O d U q.2 q.1 (O ∩ S) c

def slopeCharge (c : Fin n) (S U : Items n) (q : State n) :=
  if c ∈ choices M f S q then slopeTab M f O d U q.2 q.1 (O ∩ S) c else 0

def slopeTotal (S U : Items n) (q : State n) :=
  ∑ c ∈ O, slopeCharge M f O d c S U q

def uniformTest (S U : Items n) (q : State n) :=
  uniformMean M f O d U q.2 q.1 (O ∩ S)

def emptyTest (S U : Items n) (q : State n) :=
  uniformWorth M f O d U q.2 q.1 (O ∩ S) 0

variable {f O d} {s t : ℝ}

theorem slopeTest_eligible (hf : Submodular f) (hd : Caps f O d) (c : Fin n) :
    EligibleTest M f c (slopeTest M f O d c) := by
  refine ⟨?_,fun _ _ _ hc => by simp [slopeTest,hc],?_⟩
  · intro S U q
    unfold slopeTest
    split
    · exact le_rfl
    exact slopeTab_nonneg M U _ _ _ hf hd c
  intro S U q hq _ hc
  simp only [slopeTest,hc,↓reduceIte]
  exact slopeTab_erase M U _ _ hf hd hq.2 c S

theorem slopeCharge_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s)
    (t : ℝ) {c : Fin n} (hc : c ∈ O) :
    speed s * (∫ z, readTest M f O s t (slopeCharge M f O d c) z ∂joint n) ≤
      ∫ z, readTest M f O s t (slopeTest M f O d c) z ∂joint n := by
  have hw := slopeTest_eligible M hf hd c
  have hi := readTest_int M f O s t (slopeTest M f O d c)
  have hj := readTest_int M f O s t (slopeCharge M f O d c)
  have hh : (∫ z, readTest M f O s t (slopeCharge M f O d c) z ∂joint n) ≤
        horizon s * ∫ z, readTest M f O s t (slopeTest M f O d c) z ∂joint n := by
    refine le_trans ?_ (outlook_posterior M f hc hw le_rfl hs t)
    apply integral_mono hj (included_int c hi s)
    intro z
    simp only [readTest,outlook,included,slopeCharge]
    have hv := replay_valid M f s z
    split
    next h =>
      obtain ⟨he,ha⟩ := Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 h)
      simp [he,slopeTest,ha]
    split
    · exact hw.nonneg _ _ _
    exact le_rfl
  simpa only [← mul_assoc,speed_horizon hs,one_mul] using
    mul_le_mul_of_nonneg_left hh (speed_positive hs).le

theorem readTest_sum (f : Objective n) (O T : Items n) (s t : ℝ)
    (w : Fin n → Items n → Items n → State n → ℝ) :
    (∫ z, readTest M f O s t (fun S U q => ∑ c ∈ T, w c S U q) z ∂joint n) =
      ∑ c ∈ T, ∫ z, readTest M f O s t (w c) z ∂joint n :=
  integral_finsetSum T (fun c _ => readTest_int M f O s t (w c))

theorem slopeTotal_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s)
    (t : ℝ) :
    speed s * (∫ z, readTest M f O s t (slopeTotal M f O d) z ∂joint n) ≤
      (∫ z, readTest M f O s t (emptyTest M f O d) z ∂joint n) -
        ∫ z, readTest M f O s t (uniformTest M f O d) z ∂joint n := by
  unfold slopeTotal
  rw [readTest_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (fun c hc => slopeCharge_mean M hf hd hs t hc)).trans ?_
  rw [← readTest_sum,← integral_sub (readTest_int ..) (readTest_int ..)]
  apply integral_mono (readTest_int ..) ((readTest_int ..).sub (readTest_int ..))
  intro z
  have hv := replay_valid M f s z
  simp only [readTest,outlook,emptyTest,uniformTest,Pi.sub_apply]
  rw [← slopeTab_total M _ _ _ _ hf hd hv.1.2]
  apply Finset.sum_le_sum
  intro c _
  unfold slopeTest
  split
  · exact slopeTab_nonneg M _ _ _ _ hf hd c
  exact le_rfl

end
end Secretary.General.Forecast.Rings
