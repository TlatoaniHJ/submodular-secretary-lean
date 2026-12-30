import Secretary.RingPathIntegral

/-! Express a loss before the switch by a fee evaluated on the clock
with the current mark removed. Birth times are unchanged. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t r : ℝ)

def earlyFee : Fee n := fun c z s =>
  if s ∈ Ioc start u then
    earlyJump M f O d u r z (stateAt M f z s) (shown z t) (options O s t z) s c
  else 0

def earlyPath (z : Seeds n) : PathValue n :=
  fun q U => earlyWorth M f O d u r z q (shown z t) U

def driftPath (z : Seeds n) : PathValue n :=
  fun q U => earlyDrift M f O d u r z q (shown z t) U

variable {u t r} {s : ℝ} {z : Seeds n} {a : Slot n}

theorem replay_at_mark (hz : Fresh z) (ha : a ∈ schedule u z) :
    replay M f (time z a) z =
      step M f z (replay M f (time z a) (remove a.1 a.2 z)) a := by
  obtain ⟨hv,hvis,hx,_⟩ := mem_schedule.mp ha
  have h : a ∈ schedule (time z a) z := mem_schedule.mpr ⟨hv,hvis,hx,le_rfl⟩
  obtain ⟨l,k,hl⟩ := List.append_of_mem h
  have hn := schedule_nodup (time z a) z
  have hp := chronological (time z a) z
  rw [hl,List.nodup_append] at hn
  rw [hl,List.pairwise_append] at hp
  have he : k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    have he : b ∈ schedule (time z a) z := by rw [hl]; simp [hb]
    have hne : b ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp hn.2.1).1 hb
    exact hz.distinct hv (mem_schedule.mp he).1 hne
      (le_antisymm (mem_schedule.mp he).2.2.2 ((List.pairwise_cons.mp hp.2.1).1 _ hb))
  rw [replay_remove M f hz hl,replay,hl,he]
  simp

theorem earlyWorth_remove (q : State n) (U : Items n) :
    earlyWorth M f O d u r (remove a.1 a.2 z) q (shown (remove a.1 a.2 z) t) U s =
      earlyWorth M f O d u r z q (shown z t) U s := by
  have he : shown (remove a.1 a.2 z) t = shown z t := by
    ext i
    simp only [shown_mem,remove_birth]
  simp only [earlyWorth,he,Function.comp_def,thinProb,remove_birth]

theorem earlyFee_post (hz : Fresh z) (hu : u ≤ 1) (ha : a ∈ schedule u z) (hs : s < time z a) :
    posted (weightedFees (earlyFee M f O d u t r) (afterDate s) u) z a =
      max 0 (pathDrop M f O t z (earlyPath M f O d u t r z) a) := by
  obtain ⟨hv,_,hl,hr⟩ := mem_schedule.mp ha
  have hm : time z a ∈ Ioc start u := ⟨hl,hr⟩
  have he : shown (remove a.1 a.2 z) (time z a) = shown z (time z a) := by
    ext i
    simp only [shown_mem,remove_birth]
  rw [posted,weightedFees,ite_eq_left hm,afterDate,ite_eq_left hs,one_mul,earlyFee,ite_eq_left hm,
    stateAt_eq M f _ (hr.trans hu),options_remove O t hv le_rfl,earlyJump,he,
    earlyWorth_remove,earlyWorth_remove,pathDrop,alongPath,replay_at_mark M f hz ha]
  rfl

theorem earlyFee_nonneg (u t r : ℝ) (c : Fin n) (z : Seeds n) (s : ℝ) :
    0 ≤ earlyFee M f O d u t r c z s := by
  unfold earlyFee
  split
  · exact le_max_left _ _
  exact le_rfl

variable {f O d}

theorem early_path (hf : Submodular f) (hd : Caps f O d) (hz : Fresh z)
    (hs : start ≤ s) (h : s ≤ u) (hu : u ≤ 1) (ht : u ≤ t) (hr : r ∈ Icc (0:ℝ) 1) :
    thinValue M f O d u s t r z +
      (∫ x in s..u, alongPath M f O t z (driftPath M f O d u t r z) x) ≤
      thinValue M f O d u u t r z +
        fees (weightedFees (earlyFee M f O d u t r) (afterDate s) u) z := by
  have he : SegmentLaw M (earlyPath M f O d u t r z) (driftPath M f O d u t r z) u :=
    fun _ hq U _ _ ha hab hb => earlyDrift_integral M z (shown z t) U hf hd hq
      ⟨hs.trans h,hu⟩ hr ha hab hb
  obtain ⟨l,hl⟩ := schedule_prefix z h
  refine (path_integral M f O he hz hs h ht hl.symm).2.le.trans (add_le_add le_rfl ?_)
  rw [fees_slots]
  have hl' (a) (ha : a ∈ l.toFinset) := (schedule_suffix hl.symm a).mp (List.mem_toFinset.mp ha)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show l.toFinset ⊆ allSlots z from fun a ha =>
      mem_allSlots.mpr (mem_schedule.mp (hl' a ha).1).1) ?_)
  · refine Finset.sum_le_sum fun a ha => ?_
    rw [earlyFee_post M f O d hz hu (hl' a ha).1 (hl' a ha).2]
    exact le_max_right _ _
  intro a _ _
  unfold posted weightedFees
  split
  next hv => exact mul_nonneg ((afterDate_weight s u).nonneg _ hv) (earlyFee_nonneg ..)
  exact le_rfl

end
end Secretary.General.Forecast.Rings
