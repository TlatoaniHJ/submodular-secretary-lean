import Secretary.RingPivot

/-! Pivots of labels purchased by the observation time are covered by
their excess at the time of purchase. -/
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

theorem reassign_sets (x : Fin n) (l : Record n) :
    (reassign M f x l).map Prod.fst = l.map Prod.fst := by
  induction l using List.reverseRecOn with
  | nil => simp [reassign]
  | append_singleton l a ih =>
    obtain ⟨S,i⟩ := a
    simp only [reassign_snoc,List.map_append,List.map_singleton,ih]

theorem shadow_valid (x : Fin n) {l : Record n} (hl : Growing l) :
    Valid M (shadow M f x l) := by
  have hg : Growing (reassign M f x l) := by
    change (reassign M f x l).Pairwise (fun a b => a.1 ⊆ b.1)
    have he : (l.map Prod.fst).Pairwise (fun a b => a ⊆ b) := List.pairwise_map.mpr hl
    rw [← reassign_sets M f x l] at he
    exact List.pairwise_map.mp he
  apply (run_valid M f (l:=omitLabel x (reassign M f x l))
    (T:=Finset.univ) _ (fun _ _ => subset_univ _)).1
  exact List.pairwise_map.mpr (List.Pairwise.imp (fun h => Finset.erase_subset_erase _ h) hg)

variable (d : Fin n → ℝ)

def reserve (l : Record n) (i : Fin n) :=
  max 0 (gain f (shadow M f i l).2 i - d i)

def charged (l : Record n) := ∑ i ∈ (runList M f l).1, reserve M f d l i

variable {f d}

theorem charged_step (hf : Submodular f) {l : Record n} (hl : Growing l)
    (S : Items n) (i : Fin n) :
    let q := runList M f l
    let r := runList M f (l ++ [(S,i)])
    charged M f d (l ++ [(S,i)]) ≤ charged M f d l + extra f d q r i := by
  let r := l ++ [(S,i)]
  have hp : ∑ x ∈ (runList M f l).1, reserve M f d r x ≤ charged M f d l := by
    apply Finset.sum_le_sum
    intro x _
    unfold reserve r
    rw [shadow_snoc]
    exact max_le_max le_rfl (sub_le_sub (gain_mono hf (serve_grows M f _ _).2 x) le_rfl)
  by_cases he : (runList M f r).1 = (runList M f l).1
  · change charged M f d r ≤ _
    rw [charged,he]
    exact hp.trans (le_add_of_nonneg_right (le_max_left _ _))
  have ht : (runList M f r).1 = insert i (runList M f l).1 := by
    simp only [r,run_snoc,serve,purchase] at he ⊢
    split_ifs at * <;> first | rfl | contradiction
  have hn : i ∉ (runList M f l).1 := fun h => he (ht.trans (Finset.insert_eq_of_mem h))
  have hi : i ∈ (runList M f r).1 := ht.symm ▸ mem_insert_self _ _
  have hu : reserve M f d r i ≤ extra f d (runList M f l) (runList M f r) i := by
    have hh := hi
    rw [show r = l ++ [(S,i)] from rfl,run_snoc] at hh
    rw [reserve,extra,show r = l ++ [(S,i)] from rfl,shadow_snoc,run_snoc,
      (new_buyer M hn hh).2,sync M f hl i hn]
    exact max_le_max le_rfl (sub_le_sub (gain_mono hf (serve_grows M f _ _).2 _) le_rfl)
  change charged M f d r ≤ _
  rw [charged,ht,Finset.sum_insert hn,add_comm]
  exact add_le_add hp hu

theorem charged_bound (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (z : Seeds n) (l : List (Slot n)) (hl : l.Pairwise (earlier z)) :
    charged M f d (marks z l) ≤ accumulated M f d z (∅,∅) (l.filter (keep z z)) := by
  induction l using List.reverseRecOn with
  | nil => simp [charged,runList,marks,accumulated]
  | append_singleton l a ih =>
    have h := (List.pairwise_append.mp hl).1
    have hc := charged_step M (d:=d) hf (growing_marks z l h) (shown z (time z a)) a.1
    have hr : (l.filter (keep z z)).foldl (step M f z) (∅,∅) = runList M f (marks z l) :=
      (run_view M f (agrees_self z) l).symm
    have he : marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] :=
      List.map_append
    rw [he,List.filter_append,split_extra,hr]
    apply hc.trans
    apply add_le_add (ih h)
    by_cases ha : keep z z a = true
    · have hm : a.1 ∈ shown z (time z a) := of_decide_eq_true ha
      simp only [run_snoc,serve,hm,↓reduceIte,List.filter_cons,ha,List.filter_nil,
        accumulated,step,add_zero,le_refl]
    have hn : a.1 ∉ shown z (time z a) := fun h => ha (decide_eq_true h)
    simp only [run_snoc,serve,hn,Bool.false_eq_true,↓reduceIte,List.filter_cons,ha,
      List.filter_nil,accumulated,extra,sub_self,max_eq_left (sub_nonpos.mpr (hd a.1)),le_refl]

variable (f d)

def testPivot (s : ℝ) (z : Seeds n) (x : Fin n) :=
  pivot M f d (shown z s) (shadow M f x (record s z)) x

def totalPivot (s t : ℝ) (z : Seeds n) := ∑ x ∈ shown z t, testPivot M f d s z x

variable {f d} {s t : ℝ} {z : Seeds n}

theorem pivot_unbought (hz : Fresh z) {i : Fin n} (hi : i ∉ (replay M f s z).1) :
    testPivot M f d s z i = pivot M f d (shown z s) (replay M f s z) i := by
  rw [← replay_record M f hz] at hi ⊢
  rw [testPivot,sync M f (l:=record s z) (growing_marks z _ (plan_order s z)) i hi]

theorem totalPivot_bound (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) (hz : Fresh z) (s : ℝ) :
    totalPivot M f d s s z ≤ excess M f d s z + area M f d (shown z s) (replay M f s z) := by
  obtain ⟨hv,hs⟩ := replay_valid M f s z
  rw [totalPivot,← Finset.sum_sdiff hs,add_comm]
  apply add_le_add
  · have hc := charged_bound M hf hd z _ (plan_order s z)
    rw [schedule_filter hz (agrees_self z)] at hc
    apply le_trans _ hc
    rw [← replay_record M f hz]
    exact Finset.sum_le_sum fun i _ =>
      pivot_bound M f d (shadow_valid M f i (growing_marks z _ (plan_order s z))) hd _ i
  · refine le_trans ?_ ((pivots_born M f d (T:=shown z s \ (replay M f s z).1) hv hd sdiff_subset).trans
      (area_mono M f d hv hd sdiff_subset))
    exact Finset.sum_le_sum fun i hi => (pivot_unbought M hz (mem_sdiff.mp hi).2).le

theorem totalPivot_growth (hd : ∀ i, 0 ≤ d i) (hz : Fresh z) (hst : s ≤ t) :
    area M f d (shown z t) (replay M f s z) ≤ area M f d (shown z s) (replay M f s z) +
      (totalPivot M f d s t z - totalPivot M f d s s z) := by
  obtain ⟨hv,hs⟩ := replay_valid M f s z
  have hm := shown_mono z hst
  have hu := pivots_late M f d hv hd (shown z s) (shown z t \ shown z s)
  rw [Finset.union_sdiff_of_subset hm] at hu
  rw [totalPivot,totalPivot,← Finset.sum_sdiff_eq_sub hm]
  apply hu.trans
  gcongr with i hi
  exact (pivot_unbought M hz (fun h => (mem_sdiff.mp hi).2 (hs h))).ge

end
end Secretary.General.Forecast.Rings
