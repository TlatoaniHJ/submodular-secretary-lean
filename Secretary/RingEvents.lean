import Secretary.RingFees

/-! Measurable charges specified by the purchased state, visible sets
and future options. At a point, these are precisely the data on either
side of the decision, with the ringing label released from the options. -/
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

theorem quiet_joint (t : ℝ) :
    MeasurableSet {p : Seed × ℝ | p.1 ∈ quiet p.2 t} := by
  change MeasurableSet {p : Seed × ℝ |
    ∀ j, j < p.1.2.1 → p.1.2.2 j ∉ active p.1.1 p.2 t}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j =>
    (measurableSet_lt measurable_const measurable_fst.snd.fst).imp ?_
  have hm : Measurable (fun p : Seed × ℝ => p.1.2.2 j) := measurable_fst.snd.snd.eval
  exact ((measurableSet_le measurable_fst.fst (horizon_meas.comp hm)).inter
    ((measurableSet_lt measurable_snd hm).inter (measurableSet_le hm measurable_const))).compl

variable (O : Items n)

theorem options_joint (t : ℝ) :
    Measurable (fun p : Seeds n × ℝ => options O p.2 t p.1) := by
  rw [measurable_finset_iff]
  intro i
  simp only [options,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : i ∈ O
  · simp [h]
  simp only [h,false_or]
  have hm : Measurable (fun p : Seeds n × ℝ => (p.1 i,p.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact measurableSet_setOfPred.mp ((quiet_joint t).compl.preimage hm)

abbrev Assessment (n : ℕ) := Fin n → State n → Items n → Items n → Items n → ℝ

variable (A : Assessment n)

def assess (t : ℝ) : Fee n :=
  fun c z y => A c (stateAt M f z y) (shown z y) (shown z t) (options O y t z)

theorem assess_bounded (ha : ∀ c q S T U, 0 ≤ A c q S T U) (t : ℝ) :
    BoundedFee (assess M f O A t) := by
  let value (p : Fin n × State n × Items n × Items n × Items n) :=
    A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  obtain ⟨B,hB⟩ := (Set.finite_range value).bddAbove
  refine ⟨?_,fun _ _ _ => ha _ _ _ _ _,B,fun c z y =>
    hB ⟨(c,stateAt M f z y,shown z y,shown z t,options O y t z),rfl⟩⟩
  intro c
  exact (measurable_of_countable value).comp
    (measurable_const.prodMk ((stateAt_meas M f).prodMk
      (shown_joint.prodMk (((shown_meas (t:=fun _ => t) measurable_const).comp
        measurable_fst).prodMk (options_joint O t)))))

variable {z : Seeds n} {a : Slot n} {t : ℝ}

theorem posted_eq (χ : ℝ → ℝ) (hz : Fresh z) (ht : t ≤ 1)
    {l r : List (Slot n)} (hl : schedule t z = l ++ a :: r) :
    posted (weightedFees (assess M f O A t) χ t) z a =
      χ (time z a) * A a.1 (l.foldl (step M f z) (∅,∅))
        (shown z (time z a)) (shown z t) (options O (time z a) t z) := by
  have ha : a ∈ schedule t z := by rw [hl]; simp
  have hv : validSlot z a := (mem_schedule.mp ha).1
  have hs : time z a ∈ Ioc start t := (mem_schedule.mp ha).2.2
  have he (y : ℝ) : shown (remove a.1 a.2 z) y = shown z y := by
    ext i
    rw [shown_mem,shown_mem,remove_birth]
  rw [posted,weightedFees,ite_eq_left hs,assess,stateAt_eq M f _ (hs.2.trans ht),
    replay_remove M f hz hl,he,he,options_remove O t hv le_rfl]

def allSlots (z : Seeds n) : Finset (Slot n) :=
  Finset.univ.biUnion fun i => (Finset.range (z i).2.1).image (Prod.mk i)

theorem mem_allSlots : a ∈ allSlots z ↔ validSlot z a := by
  rcases a with ⟨i,j⟩
  simp [allSlots,validSlot]

theorem fees_slots (F : Fee n) (z : Seeds n) :
    fees F z = ∑ a ∈ allSlots z, posted F z a := by
  let T := fun i : Fin n => (Finset.range (z i).2.1).image (Prod.mk i)
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hb
    exact hij (Prod.mk.inj he).1.symm
  rw [allSlots,Finset.sum_biUnion hd]
  exact (Finset.sum_congr rfl fun i _ =>
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)).symm

theorem fees_schedule (χ : ℝ → ℝ) (ht : t ≤ 1) (z : Seeds n)
    (ha : ∀ c q S T U, Valid M q → q.1 ⊆ S → c ∉ S → A c q S T U = 0) :
    fees (weightedFees (assess M f O A t) χ t) z =
      ∑ a ∈ (schedule t z).toFinset, posted (weightedFees (assess M f O A t) χ t) z a := by
  rw [fees_slots]
  symm
  refine Finset.sum_subset (fun a h => mem_allSlots.mpr
    (mem_schedule.mp (List.mem_toFinset.mp h)).1) ?_
  intro a hv hm
  rw [posted,weightedFees]
  split
  next hy =>
    let r := remove a.1 a.2 z
    have hn : a.1 ∉ shown r (time z a) := by
      intro h
      rw [shown_mem,show (r a.1).1 = _ from remove_birth z a a.1] at h
      exact hm (List.mem_toFinset.mpr (mem_schedule.mpr ⟨mem_allSlots.mp hv,h,hy⟩))
    have hq := replay_valid M f (time z a) r
    rw [assess,stateAt_eq M f _ (hy.2.trans ht),ha _ _ _ _ _ hq.1 hq.2 hn,mul_zero]
  rfl


end
end Secretary.General.Forecast.Rings
