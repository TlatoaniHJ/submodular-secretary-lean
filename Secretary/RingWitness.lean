import Secretary.RingRetained

/-! The independent exterior set used for the diagonal comparison. -/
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

def witness (q : Snapshot n) (S : Items n) :=
  let U := q.1.1 ∪ eligible H q.1 S
  (Test.run M U (Arrival.nominees q.1.1 U (fun _ => 0))).1

def combined (q : Snapshot n) (S : Items n) := buyers H q ∪ witness M H q S

theorem witness_basis (q : Snapshot n) (S : Items n) (hi : M.indep q.1.1 = true) :
    witness M H q S ⊆ eligible H q.1 S ∧
      M.indep (q.1.1 ∪ witness M H q S) = true ∧
      (witness M H q S).card = (scanned M H q.1 S).card := by
  let U := q.1.1 ∪ eligible H q.1 S
  obtain ⟨hw,hb,hc⟩ := Arrival.nominee_basis M U q.1.1 U (fun _ => 0)
    Finset.subset_union_left Finset.Subset.rfl hi
  refine ⟨fun i h => ?_,hb.2.1,?_⟩
  · obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp (hw h)
    exact (Finset.mem_union.mp hu).resolve_left hn
  have he := scanned_size M H q.1 S
  rw [Payments.independent_rank M _ hi] at he
  exact hc.trans (by unfold U; omega)

theorem combined_stable (hh : Antitone H) (hd : Disjoint (G ∅) (H ∅)) :
    Stable (retained M G) (combined M H) := by
  intro q S x hx
  have hn : x ∉ H q.1.2 := fun h => Finset.disjoint_left.mp hd
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1 (hh (Finset.empty_subset _) h)
  have he : eligible H q.1 (S.erase x) = eligible H q.1 S := by
    ext i
    by_cases he : i = x
    · simp [he,eligible,hn]
    simp [eligible,he]
  simp only [combined,witness,he]

theorem combined_barred (hh : Antitone H) (l : Record n) (S : Items n)
    (hi : M.indep (runList M f l).1 = true) :
    combined M H (trace M f l) S ⊆ barred M H (trace M f l) S := by
  refine Finset.union_subset_union Finset.Subset.rfl
    ((witness_basis M H (trace M f l) S hi).1.trans ?_)
  exact Finset.inter_subset_inter
    (Finset.sdiff_subset_sdiff (retained_high M f H hh l) Finset.Subset.rfl) Finset.Subset.rfl

theorem combined_size (l : Record n) (S : Items n) (hi : M.indep (runList M f l).1 = true) :
    ((combined M H (trace M f l) S).card : ℝ) = observed M f H l S := by
  obtain ⟨hw,_,hc⟩ := witness_basis M H (trace M f l) S hi
  have hd : Disjoint (peaks M f H l) (witness M H (trace M f l) S) :=
    Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hw h')).1).2 (peaks_bought M f H l h)
  rw [combined,buyers_eq,Finset.card_union_of_disjoint hd,hc,Nat.cast_add]
  rfl

theorem atTime_indep (s : ℝ) (z : Seeds n) : M.indep (atTime M f s z).1.1 = true :=
  (run_valid M f (l:=record s z) (growing_marks z _ (plan_order s z))
    (T:=univ) (fun _ _ => Finset.subset_univ _)).1.2

theorem combined_admissible (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (s : ℝ) :
    Admissible M f (retained M G) (combined M H) s := by
  filter_upwards [buyers_admissible M f H G hh hg hd s] with z hz
  let q := atTime M f s z
  have hv := atTime_indep M f s z
  obtain ⟨hw,hi,_⟩ := witness_basis M H q (shown z s) hv
  have hb : buyers H q ⊆ q.1.1 := by
    rw [show buyers H q = _ from buyers_eq M f H (record s z)]
    exact peaks_bought M f H _
  refine ⟨hz.1,M.hereditary ?_ hi,Finset.disjoint_union_right.mpr ⟨hz.2.2,?_⟩⟩
  · exact Finset.union_subset (Finset.inter_subset_right.trans Finset.subset_union_left)
      (Finset.union_subset_union hb Finset.Subset.rfl)
  exact Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hw h')).1).2 (Finset.mem_inter.mp h).2

theorem combined_mean (s : ℝ) :
    (∫ z, width M f (combined M H) s z ∂joint n) = level M f H s s := by
  apply integral_congr_ae
  filter_upwards with z
  exact combined_size M f H (record s z) (shown z s) (atTime_indep M f s z)

def deficit (s t : ℝ) := xi M f (retained M G) (combined M H) s t

theorem deficit_le (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    deficit M f H G s t ≤ horizon t * level M f H s s := by
  have ha := combined_admissible M f H G hh hg hd s
  have he := late_owners M f _ _ (combined_stable M H G hh hd) ha hs hst
  have hr := residualRank_eq M f _ _ ha hst
  rw [combined_mean] at he hr
  unfold deficit
  linarith only [hr,he]

end
end Secretary.General.Forecast.Rings
