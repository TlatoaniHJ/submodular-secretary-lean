import Secretary.RingToll

/-! Pathwise comparison on any subinterval. Removing the point being
charged recovers exactly the prefix before its decision, including
all the marks whose labels have not appeared yet. -/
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

variable (H G : Items n → Items n)
variable {x u t : ℝ} {z : Seeds n} {a : Slot n}

theorem eventToll_eq (hz : Fresh z) (hu : u ≤ 1)
    {l r : List (Slot n)} (hl : plan u z = l ++ a :: r)
    (hx : x < time z a) (t : ℝ) :
    eventToll M f H G t x u z a =
      toll M f H G (runList M f (marks z l)) (shown z (time z a)) (shown z t) a.1 := by
  have ha : a ∈ plan u z := by rw [hl]; simp
  have ht : time z a ∈ Ioc x u := ⟨hx,(mem_plan.mp ha).2.2⟩
  have he (y : ℝ) : shown (remove a.1 a.2 z) y = shown z y := by
    ext i
    rw [shown_mem,shown_mem,remove_birth]
  have hm : record (time z a) (remove a.1 a.2 z) = marks z l := by
    rw [record,← plan_remove hz hl,marks,marks,List.map_map]
    apply List.map_congr_left
    intro b hb
    simp only [Function.comp_apply,lift_time (a:=a) (b:=b) (mem_plan.mp hb).1,he]
    rfl
  rw [eventToll,tollCut,ite_eq_left ht,tollAt,min_eq_left (ht.2.trans hu),hm,he,he]

theorem potential_suffix (hb : BandConditions M f H G) (hz : Fresh z) (hu : u ≤ 1)
    (ht : u ≤ t) (b : Bool) (l r : List (Slot n)) (hl : plan u z = l ++ r)
    (hx : ∀ a ∈ r, x < time z a) :
    potential M f H G b (marks z l) (shown z t) ≤
      potential M f H G b (record u z) (shown z t) +
        ∑ a ∈ r.toFinset, eventToll M f H G t x u z a := by
  induction r generalizing l with
  | nil => simp [record,hl]
  | cons a r ih =>
    have hn := plan_nodup u z
    rw [hl] at hn
    have hne : a ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn.of_append_right).1
    have hpre : plan u z = (l ++ [a]) ++ r := by simpa using hl
    have hp := plan_order u z
    rw [hpre,List.pairwise_append] at hp
    have hg := growing_marks z _ hp.1
    have hm : marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] := by
      simp [marks]
    rw [hm] at hg
    have ha : a ∈ plan u z := by rw [hl]; simp
    have hk := potential_step M f H G hb.exterior hb.owner hb.indep hg
      (shown_mono z ((mem_plan.mp ha).2.2.trans ht)) (hb.spent_owner _) b
    have he := ih (l ++ [a]) hpre (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    rw [hm] at he
    rw [List.toFinset_cons,Finset.sum_insert hne,eventToll_eq M f H G hz hu hl (hx a (by simp))]
    exact hk.trans ((add_le_add_left he _).trans_eq (by rw [add_assoc,add_comm _ (toll _ _ _ _ _ _ _ _)]))

theorem toll_subset (t x u : ℝ) (z : Seeds n) (r : List (Slot n))
    (hr : ∀ a ∈ r, validSlot z a) :
    ∑ a ∈ r.toFinset, eventToll M f H G t x u z a ≤ ∑ i, clockToll M f H G i t x u z := by
  let T := fun i : Fin n => (Finset.range (z i).2.1).image (Prod.mk i)
  have hm (a : Slot n) : a ∈ Finset.univ.biUnion T ↔ validSlot z a := by
    rcases a with ⟨i,j⟩
    simp [T,validSlot]
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hb
    exact hij (Prod.mk.inj he).1.symm
  trans ∑ a ∈ Finset.univ.biUnion T, eventToll M f H G t x u z a
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro a ha
      exact (hm a).mpr (hr a (List.mem_toFinset.mp ha))
    exact fun a _ _ => (tollCut_bounds M f H G a.1 t x u _ _).1
  rw [Finset.sum_biUnion hd]
  exact le_of_eq (Finset.sum_congr rfl fun i _ =>
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2))

theorem potential_path (hb : BandConditions M f H G) (hz : Fresh z)
    (h : x ≤ u) (hu : u ≤ 1) (ht : u ≤ t) (b : Bool) :
    potential M f H G b (record x z) (shown z t) ≤
      potential M f H G b (record u z) (shown z t) + ∑ i, clockToll M f H G i t x u z := by
  obtain ⟨r,hr⟩ := plan_prefix z h
  have he := hr.symm
  have hn := plan_nodup u z
  rw [he,List.nodup_append] at hn
  have hm (a) (ha : a ∈ r) : validSlot z a ∧ time z a ∈ Ioc start u :=
    mem_plan.mp (by rw [he]; exact List.mem_append.mpr (Or.inr ha))
  refine (potential_suffix M f H G hb hz hu ht b (plan x z) r he ?_).trans
    (add_le_add_right (toll_subset M f H G t x u z r (fun a ha => (hm a ha).1)) _)
  intro a ha
  by_contra! hl
  exact hn.2.2 a (mem_plan.mpr ⟨(hm a ha).1,(hm a ha).2.1,hl⟩) a ha rfl

end
end Secretary.General.Forecast.Rings
