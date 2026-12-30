import Secretary.RingStorage

/-! The two scans agree on nonloops after contraction by the purchased
set. For comparing successive states the same identity is needed after
contracting one additional element. -/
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

def pool (q : State n) (T : Items n) := (H q.2 ∪ G q.2) ∩ T

def arena (l : Record n) (T : Items n) :=
  stored M f G l T ∪ barred M H (trace M f l) T

def stage (l : Record n) (T : Items n) :=
  unbought M f H l T ∪ stored M f G l T

variable {l : Record n} {T C : Items n}

theorem stored_iff (hh : Antitone H) {i : Fin n} (hn : i ∉ (runList M f l).1)
    (hi : M.indep (insert i (runList M f l).1) = true) :
    i ∈ stored M f H l T ↔ i ∈ live M f H l T := by
  refine ⟨fun h => ?_,fun h => stored_live M f H hh l T h⟩
  obtain ⟨hr,ht⟩ := Finset.mem_inter.mp h
  exact Finset.mem_inter.mpr ⟨retained_live M f H l hr hn hi,ht⟩

theorem pool_ranks (hh : Antitone H) (hg : Antitone G)
    (hc : M.indep C = true) (ha : (runList M f l).1 ⊆ C) (T : Items n) :
    M.rank (C ∪ pool H G (runList M f l) T) = M.rank (C ∪ arena M f H G l T) ∧
    M.rank (C ∪ pool H G (runList M f l) T) = M.rank (C ∪ stage M f H G l T) := by
  constructor <;> apply M.loop_rank _ _ _ hc <;> intro i hn hi
  all_goals
    have hn' : i ∉ (runList M f l).1 := fun h => hn (ha h)
    have hi' := M.hereditary (Finset.insert_subset_insert i ha) hi
    have hb : i ∉ peaks M f H l := fun h => hn' (peaks_bought M f H l h)
    simp only [arena,stage,barred_eq,unbought,Finset.mem_union,Finset.mem_sdiff,
      hb,hn',stored_iff M f H hh hn' hi',stored_iff M f G hg hn' hi',
      pool,live,Finset.mem_inter,Finset.mem_union]
    tauto

theorem scan_unbought (hh : Antitone H) (hi : M.indep (runList M f l).1 = true) (T : Items n) :
    (scanned M H (runList M f l) T).card + (runList M f l).1.card =
      M.rank ((runList M f l).1 ∪ unbought M f H l T) := by
  rw [← Payments.independent_rank M _ hi,scanned_size]
  apply M.loop_rank _ _ _ hi
  intro i hn he
  simp only [unbought,Finset.mem_sdiff,stored_iff M f H hh hn he,live,
    eligible,Finset.mem_inter,hn,Finset.mem_sdiff]
  tauto

theorem stored_rank (hi : M.indep (G ∅) = true) (l : Record n) (T : Items n) :
    M.rank (stored M f G l T) = (stored M f G l T).card :=
  Payments.independent_rank M _ (M.hereditary
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) hi)

theorem stored_count (hg : Antitone G) (l : Record n) (T : Items n) :
    (retired M f G l T).card + (live M f G l T).card = (stored M f G l T).card := by
  have h := stored_live M f G hg l T
  rw [retired,Finset.card_sdiff_of_subset h,Nat.sub_add_cancel (Finset.card_le_card h)]

/-- The increase of the exterior base rank when contracting new
purchases is at most the number of purchases outside the high band. -/
theorem base_growth (hh : Antitone H) {a : Items n × Fin n}
    (hi : M.indep (runList M f (l ++ [a])).1 = true)
    (ht : (runList M f (l ++ [a])).1 ⊆ T) :
    M.rank ((runList M f (l ++ [a])).1 ∪ unbought M f H l T) +
        (runList M f l).1.card + (newPeaks M f H l a).card ≤
      M.rank ((runList M f l).1 ∪ unbought M f H l T) + (runList M f (l ++ [a])).1.card := by
  have hn : newPeaks M f H l a ⊆ (runList M f (l ++ [a])).1 :=
    Finset.inter_subset_left.trans Finset.sdiff_subset
  have hd : Disjoint (runList M f l).1 (newPeaks M f H l a) :=
    Finset.disjoint_left.mpr fun _ h hx => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).1).2 h
  have hs := Finset.union_subset (run_grows M f l a).1 hn
  have h := M.rank_increment hs (unbought M f H l T)
  rw [Payments.independent_rank M _ (M.hereditary hs hi),Payments.independent_rank M _ hi,
    Finset.card_union_of_disjoint hd,Finset.union_assoc,
    Finset.union_eq_right.mpr (newPeaks_unbought M f H hh ht)] at h
  rwa [add_assoc]

theorem stage_shrink (hg : M.indep (G ∅) = true) (l : Record n) (a : Items n × Fin n)
    (C T : Items n) :
    M.rank (C ∪ stage M f H G l T) + M.rank (C ∪ unbought M f H (l ++ [a]) T) +
        (stored M f G (l ++ [a]) T).card ≤
      M.rank (C ∪ stage M f H G (l ++ [a]) T) + M.rank (C ∪ unbought M f H l T) +
        (stored M f G l T).card := by
  have h := M.rank_increment (stored_mono M f G l a T) (C ∪ unbought M f H l T)
  rw [stored_rank M f G hg,stored_rank M f G hg,
    Finset.union_comm _ (C ∪ _),Finset.union_comm (stored _ _ _ _ _) (C ∪ _)] at h
  have he := M.rank_increment (Finset.union_subset_union (Finset.Subset.refl C)
    (unbought_mono M f H l a T)) (stored M f G (l ++ [a]) T)
  simp only [stage,← Finset.union_assoc]
  omega

theorem arena_shrink (hh : Antitone H) {a : Items n × Fin n}
    (ht : (runList M f (l ++ [a])).1 ⊆ T) (C : Items n) :
    M.rank (C ∪ arena M f H G l T) + M.rank (arena M f H G (l ++ [a]) T) ≤
      M.rank (C ∪ arena M f H G (l ++ [a]) T) + M.rank (arena M f H G l T) := by
  rw [Finset.union_comm C,Finset.union_comm C]
  exact M.rank_increment (Finset.union_subset_union
    (stored_mono M f G l a T) (barred_mono M f H hh ht)) C

end
end Secretary.General.Forecast.Rings
