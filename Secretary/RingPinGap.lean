import Secretary.RingCoinFixed

/-! Split the decrease of an owner's weight at a purchase. The residual
pinning cost is an antitone function of the sample, bounded by the
excess of the gain over the cap. -/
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

def pinGap (J : Items n) := pin f d (O ∪ insert c U) A c (insert c J)

def gapCost (p : Fin n → ℝ) (i : Fin n) :=
  -coinMean O.toList p (coinDiff (pinGap f O d U A c) i) ∅

theorem pinGap_eq (J : Items n) :
    pinGap f O d U A c J = Forecast.capped f d (O ∪ U) (insert c A) J -
      Forecast.capped f d (O ∪ insert c U) A (insert c J) := by
  rw [pinGap,pin,cap_ignore f d _ _ (Finset.mem_insert_self c A)]
  simp [Forecast.capped,Finset.union_insert]

theorem pinGap_nonneg (J : Items n) : 0 ≤ pinGap f O d U A c J :=
  pin_nonneg f d A _ (Finset.mem_union_right _ (Finset.mem_insert_self c U))

theorem gapCost_self (p : Fin n → ℝ) : gapCost f O d U A c p c = 0 := by
  have e : ∀ J, pinGap f O d U A c (insert c J) = pinGap f O d U A c J := by
    simp [pinGap]
  simp [gapCost,coinDiff_zero e,coinMean_const]

variable {f O d} {p : Fin n → ℝ}

theorem pinGap_upper (hf : Submodular f) (hd : Caps f O d) (J : Items n) :
    pinGap f O d U A c J ≤ max 0 (gain f A c - d c) := by
  have hm := pin_antitone hf hd.nonneg (O ∪ insert c U) A c
  have he : pinGap f O d U A c J ≤ pinGap f O d U A c ∅ :=
    hm (Finset.insert_subset_insert c (Finset.empty_subset J))
  refine he.trans ?_
  rw [pinGap,pin,cap_ignore f d _ _ (Finset.mem_insert_self c A),
    capped_step f hd.nonneg A (Finset.mem_union_right O (Finset.mem_insert_self c U)) (by simp)]
  have hp := pin_le hf hd.nonneg (O ∪ insert c U) A ∅ c
  unfold pin at *
  simp only [min_def]
  split
  · exact le_trans (by linarith only [hp]) (le_max_right _ _)
  exact le_trans (by linarith only) (le_max_left _ _)

theorem gapCost_nonneg (hf : Submodular f) (hd : Caps f O d)
    (hp : ∀ j, p j ∈ Icc (0:ℝ) 1) (i : Fin n) : 0 ≤ gapCost f O d U A c p i := by
  apply neg_nonneg.mpr
  refine le_trans (coinMean_mono (fun j _ => hp j) (K:=fun _ => 0) ?_ ∅) (coinMean_const ..).le
  intro J
  exact sub_nonpos.mpr (pin_antitone hf hd.nonneg _ _ _
    (Finset.insert_subset_insert c ((Finset.erase_subset i J).trans (Finset.subset_insert i J))))

theorem gapCost_eq (f : Objective n) (O : Items n) (d : Fin n → ℝ) (p : Fin n → ℝ)
    {i : Fin n} (hne : c ≠ i) (hi : i ∈ O) :
    gapCost f O d U A c p i =
      coinMean O.toList p
        (fun J => coinDiff (Forecast.capped f d (O ∪ insert c U) A) i (insert c J)) ∅ -
      thinWeight f O d U (insert c A) p i := by
  have he : coinDiff (pinGap f O d U A c) i = fun J =>
      coinDiff (Forecast.capped f d (O ∪ U) (insert c A)) i J -
      coinDiff (Forecast.capped f d (O ∪ insert c U) A) i (insert c J) := by
    funext J
    simp only [coinDiff,pinGap_eq,Finset.insert_comm i c,Finset.erase_insert_of_ne hne]
    ring
  rw [gapCost,he,coinMean_sub,neg_sub,thinWeight_fixed f O d U _ _ hi]

theorem thinWeight_drop (hd : Caps f O d) (p : Fin n → ℝ)
    {i : Fin n} (hne : c ≠ i) (hi : i ∈ O) :
    thinWeight f O d (insert c U) A p i - thinWeight f O d U (insert c A) p i =
      gapCost f O d U A c p i + (1 - p c) * thinSlope f O d U A p i c := by
  rw [gapCost_eq U A c f O d p hne hi,thinWeight_fixed f O d _ A _ hi]
  by_cases hc : c ∈ O
  · rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U hc),
      thinSlope_fixed f O d U A p hi hc,mul_neg,
      ← coinMean_force O.nodup_toList (Finset.mem_toList.mpr hc)]
    ring
  have hfree (J : Items n) :
      Forecast.capped f d (O ∪ insert c U) A (insert c J) =
      Forecast.capped f d (O ∪ insert c U) A J := by
    by_cases hj : c ∈ J
    · rw [Finset.insert_eq_of_mem hj]
    have he := Finset.mem_union_right O (Finset.mem_insert_self c U)
    rw [capped_step f hd.nonneg A he hj,hd.outside _ hc,
      min_eq_left (pin_nonneg f d _ _ he),add_zero]
  simp only [coinDiff_ignore hfree i,thinSlope,Finset.mem_sdiff,hc,false_and,and_false,
    ite_false,mul_zero,add_zero]

end
end Secretary.General.Forecast.Rings
