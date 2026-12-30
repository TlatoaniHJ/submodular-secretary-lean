import Secretary.RingRates

/-! Residual rank at a threshold in the auxiliary process. Closed and
open endpoints matter when a nominee is exactly at its cap. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
open scoped Classical
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def high (A T : Items n) (u : ℝ) := T.filter fun i => u ∈ Ioc (d i) (gain f A i)

def rank (S : Items n) (q : State n) (u : ℝ) :=
  M.rank (q.1 ∪ high f d q.2 (S \ q.1) u) - q.1.card

theorem rank_low {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S) (u : ℝ) :
    (high f d q.2 (choices M f S q) u).card ≤ rank M f d S q u := by
  let H := high f d q.2 (choices M f S q) u
  obtain ⟨hG,hB,_⟩ := Arrival.nominee_basis M S q.1 S (fun i => f (insert i q.2))
    hs Finset.Subset.rfl hq.2
  have hh : H ⊆ choices M f S q := Finset.filter_subset _ _
  have hI := M.hereditary (Finset.union_subset_union (Finset.Subset.refl q.1) hh) hB.2.1
  have hD : Disjoint q.1 H :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hG (hh hj))).2 hi
  have he : H ⊆ high f d q.2 (S \ q.1) u := Finset.filter_subset_filter _ hG
  have ht := M.rank_lower _ _ hI (Finset.union_subset_union (Finset.Subset.refl q.1) he)
  rw [Finset.card_union_of_disjoint hD] at ht
  exact Nat.le_sub_of_add_le' ht

theorem rank_high {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S)
    (hd : ∀ i, 0 ≤ d i) (u : ℝ) :
    rank M f d S q u ≤ (high f 0 q.2 (choices M f S q) u).card := by
  by_cases hu : 0 < u
  · let v := fun i => f (insert i q.2)
    have hb := Arrival.nominees_high M S q.1 v (u + f q.2) hs Finset.Subset.rfl hq.2
    have hc := hb.card
    have he (i : Fin n) : u ≤ gain f q.2 i ↔ u + f q.2 ≤ v i := by
      rw [gain,le_max_iff,or_iff_right hu.not_ge,le_sub_iff_add_le]
    have ht : high f d q.2 (S \ q.1) u ⊆ (S \ q.1).filter (fun i => u + f q.2 ≤ v i) := by
      intro i hi
      obtain ⟨h,h'⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨h,(he i).mp h'.2⟩
    have hx : high f 0 q.2 (choices M f S q) u =
        (choices M f S q).filter (fun i => u + f q.2 ≤ v i) := by
      ext i
      simp only [high,Finset.mem_filter,Set.mem_Ioc,Pi.zero_apply,hu,true_and,he]
    have hm := M.rank_mono (Finset.union_subset_union (Finset.Subset.refl q.1) ht)
    rw [← hc] at hm
    rw [rank,hx]
    apply Nat.sub_le_of_le_add
    rw [Nat.add_comm]
    exact hm.trans (Finset.card_union_le _ _)
  · have he : high f d q.2 (S \ q.1) u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hu ((hd i).trans_lt (Finset.mem_filter.mp hi).2.1)
    rw [rank,he,Finset.union_empty]
    have hb := (Arrival.nominee_basis M q.1 q.1 q.1 (fun _ => 0)
      Finset.Subset.rfl Finset.Subset.rfl hq.2).2.1
    have hr : M.rank q.1 ≤ q.1.card := hb.card.symm.le.trans (Finset.card_le_card hb.1)
    rw [Nat.sub_eq_zero_of_le hr]
    exact Nat.zero_le _

def massAt (A T : Items n) (u : ℝ) := ((high f d A T u).card : ℝ)

theorem massAt_eq (A T : Items n) (u : ℝ) :
    massAt f d A T u = ∑ i ∈ T, (Ioc (d i) (gain f A i)).indicator (fun _ => (1:ℝ)) u := by
  simp only [massAt,high,Set.indicator,Finset.sum_boole]

theorem massAt_int (A T : Items n) : Integrable (massAt f d A T) volume := by
  rw [funext (massAt_eq f d A T)]
  exact integrable_finsetSum _ (fun i _ => (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (measure_Ioc_lt_top.ne)))

def prize (A T : Items n) := ∑ i ∈ T, max 0 (gain f A i - d i)

theorem massAt_integral (A T : Items n) : (∫ u, massAt f d A T u) = prize f d A T := by
  have hi (i : Fin n) : Integrable
      ((Ioc (d i) (gain f A i)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (measure_Ioc_lt_top.ne))
  rw [funext (massAt_eq f d A T),integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,Real.volume_real_Ioc,max_comm]

def area (S : Items n) (q : State n) := ∫ u, (rank M f d S q u : ℝ)

theorem rank_meas (S : Items n) (q : State n) : Measurable (rank M f d S q) := by
  have hh : Measurable (high f d q.2 (S \ q.1)) := by
    rw [measurable_finset_iff]
    intro i
    simp only [high,Finset.mem_filter]
    exact measurable_const.and (measurableSet_setOfPred.mp measurableSet_Ioc)
  exact (measurable_of_countable fun T => M.rank (q.1 ∪ T) - q.1.card).comp hh

theorem rank_int {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S)
    (hd : ∀ i, 0 ≤ d i) :
    Integrable (fun u => (rank M f d S q u : ℝ)) volume := by
  refine (massAt_int f 0 q.2 (choices M f S q)).mono'
    ((measurable_of_countable fun k : ℕ => (k:ℝ)).comp (rank_meas M f d S q)).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),massAt]
  exact_mod_cast rank_high M f d hq hs hd u

theorem area_bounds {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S)
    (hd : ∀ i, 0 ≤ d i) :
    area M f d S q ∈ Icc (prize f d q.2 (choices M f S q))
      (prize f 0 q.2 (choices M f S q)) := by
  rw [← massAt_integral,← massAt_integral,area]
  have hi := rank_int M f d hq hs hd
  exact ⟨integral_mono (massAt_int ..) hi (fun u => Nat.cast_le.mpr (rank_low M f d hq hs u)),
    integral_mono hi (massAt_int ..) (fun u => Nat.cast_le.mpr (rank_high M f d hq hs hd u))⟩

end
end Secretary.General.Forecast.Rings
