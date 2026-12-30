import Secretary.RingThinInitial

/-! Thinned rank and its initial value, at a fixed thinning parameter. -/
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

def thinAt (u s t r : ℝ) (z : Seeds n) :=
  thinWeight f O d (options O s t z) (replay M f s z).2 (thinProb s u r ∘ z)

def thinValue (u s t r : ℝ) (z : Seeds n) :=
  worth M (replay M f s z).1 (O ∩ shown z t) (thinAt M f O d u s t r z)

def thinRate (u s t r : ℝ) :=
  speed t * ∫ z, thinValue M f O d u s t r z ∂joint n

def thinMean (u t s : ℝ) := ∫ r in (0:ℝ)..1, thinRate M f O d u s t r

variable {O d f} {s u t r : ℝ}

theorem thin_range (hf : Submodular f) (hd : Caps f O d)
    (U A : Items n) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    thinWeight f O d U A p i ∈ Icc 0 (min (d i) (gain f A i)) := by
  unfold thinWeight
  split
  next hi =>
    let F := Forecast.capped f d (O ∪ U) A
    have h₁ (J) : 0 ≤ coinDiff F i J := sub_nonneg.mpr
      (capped_mono hd.nonneg f _ _ (Finset.erase_subset _ _ |>.trans (Finset.subset_insert _ _)))
    have h₂ (J) : coinDiff F i J ≤ min (d i) (gain f A i) := by
      have h := capped_marginal hf hd.nonneg A (Finset.mem_union_left U (Finset.mem_sdiff.mp hi).1)
        (Finset.notMem_erase i J)
      rwa [Finset.insert_erase_eq_insert] at h
    have hm := fun j (_ : j ∈ (O \ A).toList) => hp j
    exact ⟨(coinMean_const _ _ _ _).symm.le.trans (coinMean_mono hm h₁ ∅),
      (coinMean_mono hm h₂ ∅).trans_eq (coinMean_const _ _ _ _)⟩
  exact ⟨le_rfl,le_min (hd.nonneg i) (le_max_left _ _)⟩

theorem thin_initial (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hu : start ≤ u) (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) (z : Seeds n) :
    thinValue M f O d u start t r z = ∑ i ∈ shown z t, firstThin f O d u t r z i := by
  let w := firstThin f O d u t r z
  have hw (i) : 0 ≤ w i := (thin_range hf hd _ _ (fun j =>
    thinProb_range le_rfl hu hr (z j)) i).1
  have hi := M.hereditary (Finset.inter_subset_left (s₂:=shown z t)) ho
  simp only [thinValue,thinAt,replay,schedule_start,List.foldl_nil]
  change worth M ∅ (O ∩ shown z t) w = ∑ i ∈ shown z t, w i
  have e : ∑ i ∈ O ∩ shown z t, w i = ∑ i ∈ shown z t, w i := by
    refine Finset.sum_subset Finset.inter_subset_right ?_
    intro i hi hn
    have h : i ∉ O := fun hx => hn (Finset.mem_inter.mpr ⟨hx,hi⟩)
    simp [w,firstThin_eq,h]
  rw [← e]
  apply le_antisymm
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      ((packing_valid M ∅ (O ∩ shown z t) w M.empty).1.trans Finset.sdiff_subset)
      (fun i _ _ => hw i)
  exact worth_upper M ∅ _ w hw (by simp) (by simpa using hi)

theorem thinRate_initial (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) (ht : start ≤ t) :
    thinRate M f O d u start t r = ∑ i ∈ O,
      select O.toList (prob u + (1 - prob u) * r) (coinDiff (firstMean f O d t) i) ∅ := by
  have hi := firstThin_int f O d hu hr t
  unfold thinRate
  simp_rw [thin_initial M hf hd ho hu.1 hr]
  rw [shown_mean ht hi (firstThin_update f O d u t r),integral_finsetSum _ (fun i _ => hi i)]
  refine Eq.trans (Finset.sum_subset (Finset.subset_univ O) ?_).symm
    (Finset.sum_congr rfl fun i hi => firstThin_mean f O d hu hr t hi)
  intro i _ hn
  simp [firstThin_eq,hn]

end
end Secretary.General.Forecast.Rings
