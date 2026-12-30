import Secretary.RingLogFee

/-! Telescoping on the chronological slots for fixed births. The fee
at a deleted point uses exactly the purchase log preceding that point. -/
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

variable (b : RaceRow n) (φ : Calendar.Log n → ℝ) {t : ℝ} {z : Seeds n}

def logCharges (t : ℝ) := weightedFees (logFee M f b φ) (fun _ => 1) t

theorem logCharges_schedule (ht : t ≤ 1) (z : Seeds n) :
    fees (logCharges M f b φ t) z =
      ∑ a ∈ (schedule t (pinned b z)).toFinset, posted (logCharges M f b φ t) z a := by
  rw [fees_slots]
  symm
  refine Finset.sum_subset (fun a ha => mem_allSlots.mpr
    (mem_schedule.mp (List.mem_toFinset.mp ha)).1) ?_
  intro a ha hn
  rw [posted,logCharges,weightedFees]
  split
  next hy =>
    rw [one_mul,logFee,min_eq_left (hy.2.trans ht),logJump,proposes,replayLog_state]
    split
    next hc =>
      have hv := replay_valid M f (time z a) (pinned b (remove a.1 a.2 z))
      have hh := shown_mem.mp (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 hc)).1
      exact (hn (List.mem_toFinset.mpr (mem_schedule.mpr ⟨mem_allSlots.mp ha,hh,hy⟩))).elim
    rfl
  rfl

theorem logCharges_post (hz : Fresh z) (ht : t ≤ 1) {a : Slot n} {l r : List (Slot n)}
    (hl : schedule t (pinned b z) = l ++ a :: r) :
    posted (logCharges M f b φ t) z a =
      φ (recordSlots M f (pinned b z) (∅,∅) (l ++ [a])) -
        φ (recordSlots M f (pinned b z) (∅,∅) l) := by
  have ha : a ∈ schedule t (pinned b z) := by rw [hl]; simp
  have hy : time z a ∈ Ioc start t := (mem_schedule.mp ha).2.2
  have hh := replayLog_remove M f (pinned_fresh b z hz) hl
  rw [pinned_time] at hh
  rw [posted,logCharges,weightedFees,ite_eq_left hy,one_mul,logFee,min_eq_left (hy.2.trans ht),
    pinned_remove,hh,logJump,proposes,recordSlots_state,recordSlots_snoc]
  simp only [pinned_time,pinned_shown]
  split <;> simp_all

theorem logCharges_path (hz : Fresh z) (ht : t ≤ 1) :
    fees (logCharges M f b φ t) z = φ (replayLog M f (pinned b z) t) - φ [] := by
  have he (l r : List (Slot n)) (hl : schedule t (pinned b z) = l ++ r) :
      (∑ a ∈ l.toFinset, posted (logCharges M f b φ t) z a) =
        φ (recordSlots M f (pinned b z) (∅,∅) l) - φ [] := by
    induction l using List.reverseRecOn generalizing r with
    | nil => simp [recordSlots]
    | append_singleton l i ih =>
      have hn := schedule_nodup t (pinned b z)
      rw [hl] at hn
      have hi : i ∉ l.toFinset := fun h =>
        (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 i
          (List.mem_toFinset.mp h) i (by simp) rfl
      rw [List.append_assoc,List.singleton_append] at hl
      rw [show (l ++ [i]).toFinset = insert i l.toFinset by simp,Finset.sum_insert hi,
        logCharges_post M f b φ hz ht hl,ih _ hl,sub_add_sub_cancel]
  rw [logCharges_schedule M f b φ ht]
  exact he _ [] (List.append_nil _).symm

end
end Secretary.General.Forecast.Rings
