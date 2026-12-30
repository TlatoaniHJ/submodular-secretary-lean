import Secretary.RingThinnedForecast

/-! Track the sampled capped value on the fixed set of owners.
At a nominee ring its increase pays both the initial gap and the
buyer's unsampled marginal. -/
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

variable (O : Items n) (d : Fin n → ℝ) (U A : Items n) (p : Fin n → ℝ) (c : Fin n)

def sampleWorth :=
  coinMean O.toList p (Forecast.capped f d (O ∪ U) A) ∅

def sampleRise :=
  coinMean O.toList p (pinGap f O d U A c) ∅ + (1 - p c) * thinWeight f O d U A p c

theorem sampleAt_fixed (u s t : ℝ) (z : Seeds n) :
    sampleAt M f O d u s t z =
      sampleWorth f O d (options O s t z) (replay M f s z).2 (thinProb s u 0 ∘ z) :=
  coinMean_fixed _ _ _ (fun _ hi => cap_ignore _ _ _ _ hi) _

theorem sampleWorth_release :
    ∀ J, Forecast.capped f d (O ∪ insert c U) A J ≤ Forecast.capped f d (O ∪ U) A J := by
  intro J
  obtain ⟨X,ha,hb,h⟩ := capped_min f d (O ∪ U) A J
  rw [h]
  exact Forecast.test _ _ _ ha (hb.trans
    (Finset.union_subset_union (Finset.Subset.refl A)
      (Finset.union_subset_union (Finset.Subset.refl O) (Finset.subset_insert c U))))

variable {f O d p}

theorem sampleRise_eq (hd : Caps f O d) (p : Fin n → ℝ) :
    sampleRise f O d U A p c =
      sampleWorth f O d U (insert c A) p - sampleWorth f O d (insert c U) A p := by
  have he : pinGap f O d U A c = fun J =>
      Forecast.capped f d (O ∪ U) (insert c A) J -
        Forecast.capped f d (O ∪ insert c U) A (insert c J) :=
    funext (pinGap_eq f O d U A c)
  rw [sampleRise,he,coinMean_sub,sampleWorth,sampleWorth]
  by_cases hc : c ∈ O
  · rw [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U hc),
      thinWeight_fixed f O d U A p hc,← coinMean_force O.nodup_toList (Finset.mem_toList.mpr hc)]
    ring
  have hfree (J : Items n) :
      Forecast.capped f d (O ∪ insert c U) A (insert c J) =
      Forecast.capped f d (O ∪ insert c U) A J := by
    by_cases hj : c ∈ J
    · rw [Finset.insert_eq_of_mem hj]
    have h := Finset.mem_union_right O (Finset.mem_insert_self c U)
    rw [capped_step f hd.nonneg A h hj,hd.outside _ hc,
      min_eq_left (pin_nonneg f d _ _ h),add_zero]
  simp only [hfree,thinWeight,Finset.mem_sdiff,hc,false_and,ite_false,mul_zero,add_zero]

theorem sampleRise_range (hf : Submodular f) (hd : Caps f O d)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) :
    sampleRise f O d U A p c ∈ Icc 0 (gain f A c) := by
  have h := thin_range hf hd U A hp c
  have hl : 0 ≤ coinMean O.toList p (pinGap f O d U A c) ∅ :=
    (coinMean_const ..).symm.le.trans (coinMean_mono (F:=fun _ => 0)
      (fun i _ => hp i) (pinGap_nonneg f O d U A c) ∅)
  have hu : coinMean O.toList p (pinGap f O d U A c) ∅ ≤ max 0 (gain f A c - d c) :=
    (coinMean_mono (K:=fun _ => max 0 (gain f A c - d c))
      (fun i _ => hp i) (pinGap_upper U A c hf hd) ∅).trans_eq (coinMean_const ..)
  refine ⟨add_nonneg hl (mul_nonneg (sub_nonneg.mpr (hp c).2) h.1),?_⟩
  refine (add_le_add hu ((mul_le_of_le_one_left h.1 (sub_le_self _ (hp c).1)).trans h.2)).trans ?_
  rcases le_total (d c) (gain f A c) with he|he
  · rw [min_eq_left he,max_eq_right (sub_nonneg.mpr he),sub_add_cancel]
  rw [min_eq_right he,max_eq_left (sub_nonpos.mpr he),zero_add]

theorem sampleWorth_purchase (hf : Submodular f) (hd : Caps f O d)
    (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (S : Items n) (q : State n) :
    sampleWorth f O d (insert c U) q.2 p +
        (if c ∈ choices M f S q then sampleRise f O d U q.2 p c else 0) ≤
      sampleWorth f O d U (purchase M f S c q).2 p := by
  by_cases hc : c ∈ choices M f S q
  · simp only [purchase,ite_eq_left hc,sampleRise_eq U q.2 c hd,add_sub_cancel]
    split
    · exact le_rfl
    next h =>
      refine coinMean_mono (fun i _ => hp i) (fun J => sub_nonpos.mp ?_) ∅
      exact (pin_le hf hd.nonneg (O ∪ U) q.2 J c).trans_eq
        (max_eq_left (sub_nonpos.mpr (le_of_not_gt h)))
  simp only [purchase,ite_eq_right hc,add_zero]
  exact coinMean_mono (fun i _ => hp i) (sampleWorth_release f O d U q.2 c) ∅

end
end Secretary.General.Forecast.Rings
