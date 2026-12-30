import Secretary.RingWorthCalculus

/-! Pairwise losses of the thinned weights. After the switch the
probabilities are equal and the sum of losses is a single derivative. -/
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

variable (O : Items n) (d : Fin n → ℝ) (U A : Items n)

def thinSlope (p : Fin n → ℝ) (i c : Fin n) :=
  if i ∈ O \ A ∧ c ∈ O \ A then
    -coinMean (O \ A).toList p
      (coinDiff (coinDiff (Forecast.capped f d (O ∪ U) A) i) c) ∅
  else 0

theorem coinDiff_anti {F : Objective n} (hs : Submodular F) (i : Fin n)
    {J K : Items n} (h : J ⊆ K) : coinDiff F i K ≤ coinDiff F i J := by
  have h₁ : insert i J ∪ K.erase i = insert i K := by ext; simp; grind
  have h₂ : insert i J ∩ K.erase i = J.erase i := by ext; simp; grind
  have e := hs (insert i J) (K.erase i)
  rw [h₁,h₂] at e
  unfold coinDiff
  linarith

theorem thinSlope_self (p : Fin n → ℝ) (i : Fin n) : thinSlope f O d U A p i i = 0 := by
  have h (F : Objective n) : coinDiff (coinDiff F i) i = fun _ => 0 := by
    funext J
    simp [coinDiff,Finset.erase_insert_eq_erase]
  simp [thinSlope,h,coinMean_const]

variable {f O d} {p : Fin n → ℝ}

theorem thinSlope_nonneg (hs : Submodular f) (hd : Caps f O d)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (i c : Fin n) : 0 ≤ thinSlope f O d U A p i c := by
  unfold thinSlope
  split
  · apply neg_nonneg.mpr
    refine le_trans (coinMean_mono (fun i _ => hp i) (K:=fun _ => 0) ?_ ∅) (coinMean_const ..).le
    intro J
    exact sub_nonpos.mpr (coinDiff_anti (capped_submodular hs hd.nonneg _ _) i
      ((Finset.erase_subset c J).trans (Finset.subset_insert c J)))
  exact le_rfl

theorem thinWeight_deriv (f : Objective n) (O : Items n) (d : Fin n → ℝ)
    {P : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {x : ℝ}
    (hp : ∀ i, HasDerivAt (fun y => P y i) (v i) x) (i : Fin n) :
    HasDerivAt (fun y => thinWeight f O d U A (P y) i)
      (-(∑ c ∈ O, v c * thinSlope f O d U A (P x) i c)) x := by
  by_cases hi : i ∈ O \ A
  · have e := coinMean_deriv hp (O \ A).nodup_toList
      (coinDiff (Forecast.capped f d (O ∪ U) A) i) (A:=∅) (by simp)
    rw [Finset.toList_toFinset] at e
    rw [← Finset.sum_subset (Finset.sdiff_subset (s:=O) (t:=A))
        (fun c _ hc => by simp [thinSlope,hc]),← Finset.sum_neg_distrib]
    simp only [thinWeight,hi,ite_true]
    convert e using 1
    exact Finset.sum_congr rfl fun c hc => by simp [thinSlope,hi,hc]
  simp only [thinWeight,thinSlope,hi,false_and,ite_false,mul_zero,Finset.sum_const_zero,neg_zero]
  exact hasDerivAt_const x 0

theorem coinMean_ac (l : List (Fin n)) (F : Objective n) (J : Items n)
    {P : ℝ → Fin n → ℝ} {a b : ℝ}
    (hp : ∀ i, AbsolutelyContinuousOnInterval (fun x => P x i) a b) :
    AbsolutelyContinuousOnInterval (fun x => coinMean l (P x) F J) a b := by
  have hc (r : ℝ) : AbsolutelyContinuousOnInterval (fun _ => r) a b :=
    (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval
  induction l generalizing J with
  | nil => exact hc _
  | cons i l ih => exact (((hc 1).sub (hp i)).mul (ih J)).add ((hp i).mul (ih (insert i J)))

theorem thinWeight_ac (f : Objective n) (O : Items n) (d : Fin n → ℝ)
    {P : ℝ → Fin n → ℝ} {a b : ℝ}
    (hp : ∀ i, AbsolutelyContinuousOnInterval (fun x => P x i) a b) (i : Fin n) :
    AbsolutelyContinuousOnInterval (fun x => thinWeight f O d U A (P x) i) a b := by
  by_cases hi : i ∈ O \ A
  · simp only [thinWeight,hi,ite_true]
    exact coinMean_ac _ _ _ hp
  simp only [thinWeight,hi,ite_false]
  exact (LipschitzWith.const (0:ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval

variable (f O d) (B T : Items n)

def uniformWorth (r : ℝ) := worth M B T (thinWeight f O d U A (fun _ => r))

def slopeBill (r : ℝ) (c : Fin n) :=
  (1 - r) * ∑ i ∈ packing M B T (thinWeight f O d U A (fun _ => r)),
    thinSlope f O d U A (fun _ => r) i c

variable {f O d}

theorem uniformWorth_ac (hs : Submodular f) (hd : Caps f O d) (ha : M.indep B = true) :
    AbsolutelyContinuousOnInterval (uniformWorth M f O d U A B T) 0 1 := by
  unfold uniformWorth
  apply worth_ac M T (W:=fun x => thinWeight f O d U A (fun _ => x)) ha
  · rw [Set.uIcc_of_le zero_le_one]
    exact fun x hx i => (thin_range hs hd U A (fun _ => hx) i).1
  exact thinWeight_ac U A f O d (P:=fun x _ => x)
    (fun _ => LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval)

theorem slopeBill_integral (hs : Submodular f) (hd : Caps f O d) (ha : M.indep B = true) :
    (∫ r in (0:ℝ)..1, ∑ c ∈ O, slopeBill M f O d U A B T r c) =
      uniformWorth M f O d U A B T 0 - ∫ r in (0:ℝ)..1, uniformWorth M f O d U A B T r := by
  let W := fun x : ℝ => thinWeight f O d U A (fun _ => x)
  let V := fun (x : ℝ) i => -(∑ c ∈ O, (1:ℝ) * thinSlope f O d U A (fun _ => x) i c)
  have he := worth_deriv_ae M T (W:=W) (V:=V) ha
    (fun x hx i => (thin_range hs hd U A (fun _ => hx) i).1)
    (thinWeight_ac U A f O d (P:=fun x _ => x)
      (fun _ => LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval))
    (zero_le_one' ℝ) (Filter.Eventually.of_forall fun x =>
      thinWeight_deriv U A f O d (P:=fun x _ => x) (v:=fun _ => 1) (fun _ => hasDerivAt_id' x))
  rw [← tilt_integral (uniformWorth_ac M U A B T hs hd ha)]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [he] with x hx
  change _ = (1 - x) * -deriv (fun x => worth M B T (W x)) x
  rw [hx]
  simp only [V,one_mul,Finset.sum_neg_distrib,neg_neg,slopeBill,← Finset.mul_sum]
  rw [Finset.sum_comm]

end
end Secretary.General.Forecast.Rings
