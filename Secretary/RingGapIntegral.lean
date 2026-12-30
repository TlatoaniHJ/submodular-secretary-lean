import Secretary.RingPinGap

/-! The weighted residual costs telescope in the thinning parameter.
The statement permits different affine probabilities for each label. -/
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

variable (O : Items n) (d : Fin n → ℝ) (U A : Items n) (c : Fin n)
variable {P : ℝ → Fin n → ℝ} {v : Fin n → ℝ}

theorem coinMean_cont (l : List (Fin n)) (F : Objective n) (J : Items n)
    (hp : ∀ i, Continuous fun r => P r i) : Continuous fun r => coinMean l (P r) F J := by
  induction l generalizing J with
  | nil => exact continuous_const
  | cons i l ih =>
    exact ((continuous_const.sub (hp i)).mul (ih J)).add ((hp i).mul (ih (insert i J)))

theorem gapCost_int (hp : ∀ i, Continuous fun r => P r i) (i : Fin n) :
    IntervalIntegrable (fun r => gapCost f O d U A c (P r) i) volume 0 1 :=
  (coinMean_cont _ _ _ hp).neg.intervalIntegrable 0 1

theorem gapCost_integral (hp : ∀ x i, HasDerivAt (fun r => P r i) (v i) x) :
    (∑ i ∈ O, v i * ∫ r in (0:ℝ)..1, gapCost f O d U A c (P r) i) =
      coinMean O.toList (P 0) (pinGap f O d U A c) ∅ -
        coinMean O.toList (P 1) (pinGap f O d U A c) ∅ := by
  let B := fun i r => v i * gapCost f O d U A c (P r) i
  have hc (i) : Continuous fun r => P r i := continuous_iff_continuousAt.mpr
    fun x => (hp x i).continuousAt
  have hb (i) : Continuous (B i) := continuous_const.mul (coinMean_cont _ _ _ hc).neg
  have hi : IntervalIntegrable (fun r => ∑ i ∈ O, B i r) volume 0 1 := (continuous_finsetSum O (f:=B) (fun i _ => hb i)).intervalIntegrable (0:ℝ) 1
  have he (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun r => -coinMean O.toList (P r) (pinGap f O d U A c) ∅)
        (∑ i ∈ O, B i x) x := by
    have h := (coinMean_deriv (hp x) O.nodup_toList (pinGap f O d U A c) (A:=∅) (by simp)).fun_neg
    simpa only [B,gapCost,Finset.toList_toFinset,mul_neg,Finset.sum_neg_distrib] using h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt he hi
  rw [intervalIntegral.integral_finsetSum (f:=B) (fun i _ => (hb i).intervalIntegrable _ _)] at h
  simpa only [B,intervalIntegral.integral_const_mul,neg_sub_neg] using h

def gapTab (i : Fin n) := ∫ r in (0:ℝ)..1, gapCost f O d U A c (fun _ => r) i

variable {f O d}

theorem gapTab_nonneg (hf : Submodular f) (hd : Caps f O d) (i : Fin n) :
    0 ≤ gapTab f O d U A c i :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hr => gapCost_nonneg U A c hf hd (fun _ => hr) i

theorem gapTab_sum (hf : Submodular f) (hd : Caps f O d) :
    ∑ i ∈ O, gapTab f O d U A c i ≤ max 0 (gain f A c - d c) := by
  have h := gapCost_integral f O d U A c (P:=fun r _ => r) (v:=fun _ => 1)
    (fun x _ => hasDerivAt_id' x)
  simp only [one_mul] at h
  refine h.le.trans (le_trans (sub_le_self _ ?_) ?_)
  · rw [coinMean_full]
    exact pinGap_nonneg ..
  exact (coinMean_mono (p:=fun _ => (0:ℝ)) (K:=fun _ => max 0 (gain f A c - d c))
    (fun _ _ => ⟨le_rfl,zero_le_one⟩) (pinGap_upper U A c hf hd) ∅).trans_eq (coinMean_const ..)

theorem gapCost_le (hf : Submodular f) (hd : Caps f O d) {p : Fin n → ℝ}
    (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) {i : Fin n} (hi : i ∈ O) :
    gapCost f O d U A c p i ≤ min (d i) (gain f A i) := by
  rcases eq_or_ne c i with rfl|hne
  · rw [gapCost_self]
    exact le_min (hd.nonneg _) (le_max_left _ _)
  have he := thinWeight_drop U A c hd p hne hi
  have h₀ := (thin_range hf hd U (insert c A) hp i).1
  have h₁ := (thin_range hf hd (insert c U) A hp i).2
  have h₂ := mul_nonneg (sub_nonneg.mpr (hp c).2) (thinSlope_nonneg U A hf hd hp i c)
  linarith only [he,h₀,h₁,h₂]

theorem gapTab_spent (hf : Submodular f) (hd : Caps f O d) (l : Record n)
    {i : Fin n} (hi : i ∈ O) (hh : i ∈ (runList M f l).1) :
    gapTab f O d U (runList M f l).2 c i = 0 := by
  apply le_antisymm _ (gapTab_nonneg _ _ c hf hd i)
  have h := gapCost_int f O d U (runList M f l).2 c (P:=fun r _ => r) (fun _ => continuous_id') i
  refine le_trans (intervalIntegral.integral_mono_on (g:=fun _ => 0) zero_le_one h
    intervalIntegrable_const ?_) (by simp)
  intro _ hr
  exact (gapCost_le U _ c hf hd (fun _ => hr) hi).trans
    ((min_le_right _ _).trans_eq (spent M hf l i hh))

end
end Secretary.General.Forecast.Rings
