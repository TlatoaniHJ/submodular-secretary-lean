import Secretary.RingFresh
import Secretary.RingReplay

/-! Removing the current ring recovers the state immediately before it. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} {z : Seeds n} {a b : Slot n} {s : ℝ}

theorem schedule_nodup (s : ℝ) (z : Seeds n) : (schedule s z).Nodup := by
  apply (List.perm_insertionSort (earlier z) (raw s z)).nodup_iff.mpr
  unfold raw
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range.filter _)
  · apply (List.nodup_finRange n).imp
    intro i j h x hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    exact h (Prod.mk.inj hb).1.symm

def liftSlot (a b : Slot n) : Slot n :=
  (b.1,if b.1 = a.1 ∧ a.2 ≤ b.2 then b.2+1 else b.2)

theorem lift_inj (a : Slot n) : Function.Injective (liftSlot a) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  simp only [liftSlot,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  congr 1
  split_ifs at h <;> omega

theorem lift_ne (a b : Slot n) : liftSlot a b ≠ a := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  simp only [liftSlot,ne_eq,Prod.mk.injEq]
  rintro ⟨rfl,he⟩
  split_ifs at he <;> omega

theorem lift_preimage (h : b ≠ a) : ∃ c, liftSlot a c = b := by
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  by_cases hk : k = i
  · subst k
    have hn : l ≠ j := fun he => h (by rw [he])
    rcases lt_or_gt_of_ne hn with hh|hh
    · exact ⟨(i,l),by simp [liftSlot,hh.not_ge]⟩
    · exact ⟨(i,l-1),by simp [liftSlot,show j ≤ l-1 by omega,Nat.sub_add_cancel (show 1 ≤ l by omega)]⟩
  exact ⟨(k,l),by simp [liftSlot,hk]⟩

theorem lift_valid (ha : validSlot z a) :
    validSlot (remove a.1 a.2 z) b ↔ validSlot z (liftSlot a b) := by
  by_cases h : b.1 = a.1
  · simp only [validSlot,liftSlot,h,remove,Function.update_self,removePoint,pack] at *
    simp only [true_and]
    split <;> omega
  simp [validSlot,liftSlot,remove,h]

theorem lift_time (hb : validSlot (remove a.1 a.2 z) b) :
    time (remove a.1 a.2 z) b = time z (liftSlot a b) := by
  by_cases h : b.1 = a.1
  · simp only [validSlot,h,remove,Function.update_self,removePoint,pack] at hb
    simp only [time,liftSlot,h,remove,Function.update_self,removePoint,pack,dite_eq_left hb]
    by_cases he : b.2 < a.2
    · simp [he,he.not_ge]
    · simp [he,le_of_not_gt he]
  simp [time,liftSlot,remove,h]

theorem remove_birth (z : Seeds n) (a : Slot n) (i : Fin n) :
    (remove a.1 a.2 z i).1 = (z i).1 := by
  by_cases h : i = a.1 <;> simp [remove,h]

theorem lift_mem (ha : validSlot z a) :
    b ∈ schedule s (remove a.1 a.2 z) ↔ liftSlot a b ∈ schedule s z := by
  rw [mem_schedule,mem_schedule]
  have he := lift_valid (b:=b) ha
  unfold validSlot at he
  rw [← he]
  apply and_congr_right_iff.mpr
  · intro hb
    rw [lift_time (a:=a) (b:=b) hb,remove_birth]
    rfl

theorem prefix_remove (hf : Fresh z) {l r : List (Slot n)}
    (hl : schedule s z = l ++ a :: r) :
    (schedule (time z a) (remove a.1 a.2 z)).map (liftSlot a) = l := by
  have ha : a ∈ schedule s z := by rw [hl]; simp
  have hv : validSlot z a := (mem_schedule.mp ha).1
  have hu := (mem_schedule.mp ha).2.2.2
  have ho := chronological s z
  have hn := schedule_nodup s z
  rw [hl,List.pairwise_append] at ho
  rw [hl,List.nodup_append] at hn
  have hp : ∀ b ∈ l, b ∈ schedule s z :=
    fun b hb => by rw [hl]; exact List.mem_append_left _ hb
  have hm (b : Slot n) : b ∈ l ↔ b ∈ schedule (time z a) z ∧ b ≠ a := by
    constructor
    · intro hb
      obtain ⟨hj,hb',hx,_⟩ := mem_schedule.mp (hp b hb)
      have ht := ho.2.2 b hb a (by simp)
      exact ⟨mem_schedule.mpr ⟨hj,hb',hx,ht⟩,fun h => hn.2.2 b hb a (by simp) h⟩
    rintro ⟨hb,hba⟩
    obtain ⟨hj,hb',hx,ht⟩ := mem_schedule.mp hb
    have hg : b ∈ schedule s z := mem_schedule.mpr ⟨hj,hb',hx,ht.trans hu⟩
    rw [hl,List.mem_append,List.mem_cons] at hg
    rcases hg with h|h|h
    · exact h
    · contradiction
    · exact (hf.distinct hv hj hba (le_antisymm ht
        ((List.pairwise_cons.mp ho.2.1).1 b h))).elim
  have he := (List.perm_ext_iff_of_nodup
      ((schedule_nodup (time z a) (remove a.1 a.2 z)).map (lift_inj a)) hn.1).mpr (by
    intro b
    rw [List.mem_map,hm]
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨(lift_mem hv).mp hc,lift_ne _ _⟩
    rintro ⟨hb,hba⟩
    obtain ⟨c,rfl⟩ := lift_preimage hba
    exact ⟨c,(lift_mem hv).mpr hb,rfl⟩)
  refine he.eq_of_pairwise ?_ (List.pairwise_map.mpr ?_) ho.1
  · intro b c hb hc hbc hcb
    by_contra hne
    exact hf.distinct (a:=c) (b:=b) (mem_schedule.mp (hp c hc)).1
      (mem_schedule.mp (hp b (he.mem_iff.mp hb))).1 hne (le_antisymm hbc hcb)
  · apply (chronological _ _).imp_of_mem
    intro b c hb hc h
    unfold earlier at *
    rwa [lift_time (a:=a) (b:=b) (mem_schedule.mp hb).1,
      lift_time (a:=a) (b:=c) (mem_schedule.mp hc).1] at h

theorem replay_remove (M : Constraint n) (f : Objective n) (hf : Fresh z)
    {l r : List (Slot n)} (hl : schedule s z = l ++ a :: r) :
    replay M f (time z a) (remove a.1 a.2 z) = l.foldl (step M f z) (∅,∅) := by
  rw [← prefix_remove hf hl,replay,List.foldl_map]
  let z' := remove a.1 a.2 z
  have hh (y : ℝ) : shown z' y = shown z y := by
    ext i
    simp only [shown_mem,z',remove_birth]
  have he (m : List (Slot n)) (q : State n) (hm : ∀ b ∈ m, validSlot z' b) :
      m.foldl (step M f z') q = m.foldl (fun p b => step M f z p (liftSlot a b)) q := by
    induction m generalizing q with
    | nil => rfl
    | cons b m ih =>
      have ht : time z' b = time z (liftSlot a b) := lift_time (hm b (by simp))
      rw [List.foldl_cons,List.foldl_cons,step,ht,hh]
      exact ih _ (fun c hc => hm c (List.mem_cons_of_mem _ hc))
  exact he _ _ fun b hb => (mem_schedule.mp hb).1

end
end Secretary.General.Forecast.Rings
