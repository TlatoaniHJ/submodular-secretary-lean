import Secretary.RingThinRank

/-! The thinned starting identity. Averaging over the parameter gives
the difference of the full envelope and the expected sample value. -/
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

def sampleAt (u s t : ℝ) (z : Seeds n) :=
  let A := (replay M f s z).2
  coinMean (O \ A).toList (thinProb s u 0 ∘ z)
    (Forecast.capped f d (O ∪ options O s t z) A) ∅

def sampleMean (u t s : ℝ) := ∫ z, sampleAt M f O d u s t z ∂joint n

theorem select_cont (F : Objective n) (L : List (Fin n)) (A : Items n) :
    Continuous (fun r => select L r F A) := by
  induction L generalizing A with
  | nil => exact continuous_const
  | cons j l ih =>
    simp only [select,mix]
    exact ((continuous_const.sub continuous_id).mul (ih A)).add
      (continuous_id.mul (ih (insert j A)))

theorem select_fundamental (F : Objective n) (p : ℝ) :
    (1 - p) * (∫ r in (0:ℝ)..1, ∑ i ∈ O,
      select O.toList (p + (1 - p) * r) (coinDiff F i) ∅) =
      F O - select O.toList p F ∅ := by
  let q := fun r => p + (1 - p) * r
  have hq : Continuous q := continuous_const.add (continuous_const.mul continuous_id)
  have hi : Continuous (fun r => (1-p) * ∑ i ∈ O, select O.toList (q r) (coinDiff F i) ∅) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => (select_cont _ _ _).comp hq)
  have he (x : ℝ) : HasDerivAt (fun r => select O.toList (q r) F ∅)
      ((1-p) * ∑ i ∈ O, select O.toList (q x) (coinDiff F i) ∅) x := by
    have h : HasDerivAt q (1 - p) x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).const_mul (1-p)).const_add p)
    have hd := coinMean_deriv (p:=fun r _ => q r) (v:=fun _ => 1-p)
      (fun _ => h) (Finset.nodup_toList O) F (A:=∅) (by simp)
    simpa only [coinMean_uniform,Finset.toList_toFinset,Finset.mul_sum] using hd
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x) (hi.intervalIntegrable 0 1)]
  simp only [q,mul_one,add_sub_cancel,mul_zero,add_zero]
  rw [← coinMean_uniform,coinMean_full,Finset.toList_toFinset,Finset.union_empty]

variable {f O d} {s t u : ℝ}

theorem sampleMean_initial (hu : u ∈ Icc start 1) (t : ℝ) :
    sampleMean M f O d u t start = select O.toList (prob u) (firstMean f O d t) ∅ := by
  have he (j : Fin n) (hj : j ∈ O.toList) (z : Seeds n) (x : Seed) :
      firstEnvelope f O d t (Function.update z j x) = firstEnvelope f O d t z := by
    simp only [firstEnvelope,options_update O (Finset.mem_toList.mp hj)]
  have h := coinMean_average (thinProb_meas le_rfl hu 0)
    (thinProb_range le_rfl hu.1 (left_mem_Icc.mpr zero_le_one)) (firstEnvelope_int f O d t)
    (Finset.nodup_toList O) he ∅
  simp only [thinProb_initial hu,mul_zero,add_zero] at h
  simp only [sampleMean,sampleAt,replay,schedule_start,List.foldl_nil,Finset.sdiff_empty]
  exact h

theorem start_thinned (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hu : u ∈ Icc start 1) (ht : start ≤ t) :
    (1 - prob u) * thinMean M f O d u t start =
      firstMean f O d t O - sampleMean M f O d u t start := by
  rw [sampleMean_initial M hu,← select_fundamental,thinMean]
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun r hr => thinRate_initial M hf hd ho hu hr ht

theorem firstMean_bound (M : Constraint n) (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ht : t ∈ Icc start 1) :
    (1 - prob t) * f O ≤ firstMean f O d t O := by
  apply scalar_lower hn hp hf hd ht.1
  have h := full_envelope M hd le_rfl ht.1 ht.2
  simp only [envelope,replay,schedule_start,List.foldl_nil,Finset.sdiff_empty] at h
  simpa only [firstMean,firstEnvelope,options,Finset.union_idempotent,
    ← Finset.union_assoc] using h

theorem sampleMean_bound (hd : Caps f O d) (hu : u ∈ Icc start 1) (ht : t ∈ Icc start 1) :
    sampleMean M f O d u t start ≤ H f d O (prob u) (prob t) := by
  rw [sampleMean_initial M hu,H]
  apply select_mono (prob_mem hu.1)
  intro B _ hB
  simp only [Finset.toList_toFinset,Finset.empty_union] at hB
  let E : Fin n → Set Seed := fun _ => (quiet start t)ᶜ
  have hm : ∀ i, MeasurableSet (E i) := fun _ => (quiet_meas _ _).compl
  have he := observe_list (J:=∅) hm (sample f d) (Finset.nodup_toList (Finset.univ \ O))
    (p:=prob t) (fun _ _ => visible_probability ht.1 ht.2) (by simp) B
  simp only [Finset.toList_toFinset,Finset.union_empty,show ∀ A z, observe E ∅ A z = A by
    simp [observe],integral_const,probReal_univ,one_smul] at he
  rw [← he]
  refine integral_mono (firstEnvelope_int f O d t B)
    (finite_int _ (observe_meas hm _ _)) fun z => ?_
  apply sample_upper f hd.nonneg Finset.subset_union_left
  apply Finset.union_subset (hB.trans Finset.subset_union_left)
  intro i hi
  simp only [Finset.mem_filter] at hi
  have hv : z i ∈ E i := hi.2
  exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i,hv⟩))

theorem start_sample_lower (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : M.indep O = true) (hu : u ∈ Icc start 1)
    (ht : t ∈ Icc start 1) :
    (1 - prob t) * f O ≤ (1 - prob u) * thinMean M f O d u t start +
      sampleMean M f O d u t start := by
  rw [start_thinned M hf hd ho hu ht.1,sub_add_cancel]
  exact firstMean_bound M hn hp hf hd ht

theorem start_thin_lower (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : M.indep O = true) (ht : t ∈ Icc switchTime 1) :
    (1 - prob t) * f O - prob t * star f d O ≤ thinMean M f O d switchTime t start := by
  have hs := start_lt.2.1.trans start_lt.2.2.1
  have hu : switchTime ∈ Icc start 1 := ⟨hs.le,start_lt.2.2.2.le⟩
  have ht' : t ∈ Icc start 1 := ⟨hs.le.trans ht.1,ht.2⟩
  have h₁ := start_sample_lower M hn hp hf hd ho hu ht'
  have h₂ := sampleMean_bound M hd hu ht'
  have h₃ := late_sample hn hp hf hd ht.1
  unfold slack at h₃
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (prob_range hs).2)
  linarith only [h₁,h₂,h₃]

end
end Secretary.General.Forecast.Rings
