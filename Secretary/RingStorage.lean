import Secretary.RingWeights

/-! At a fixed horizon, a retained label which is already low can
never be removed again. A newly purchased high owner enters precisely
this class. The exterior buyers and the remaining retained exteriors
together form a decreasing set. -/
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

variable (H : Items n → Items n)

def stored (l : Record n) (T : Items n) := retained M H (trace M f l) ∩ T

def live (l : Record n) (T : Items n) := H (runList M f l).2 ∩ T

def retired (l : Record n) (T : Items n) := stored M f H l T \ live M f H l T

variable {l : Record n} {a : Items n × Fin n} {T : Items n}

theorem run_grows (l : Record n) (a : Items n × Fin n) :
    (runList M f l).1 ⊆ (runList M f (l ++ [a])).1 ∧
    (runList M f l).2 ⊆ (runList M f (l ++ [a])).2 := by
  rw [run_snoc]
  exact serve_grows M f _ _

theorem stored_mono (l : Record n) (a : Items n × Fin n) (T : Items n) :
    stored M f H (l ++ [a]) T ⊆ stored M f H l T :=
  Finset.inter_subset_inter (retained_mono M f H l a) Finset.Subset.rfl

theorem stored_live (hh : Antitone H) (l : Record n) (T : Items n) :
    live M f H l T ⊆ stored M f H l T :=
  Finset.inter_subset_inter (retained_high M f H hh l) Finset.Subset.rfl

theorem stored_next {i : Fin n} (hi : i ∈ stored M f H l T)
    (h : i ∈ (runList M f (l ++ [a])).1 ∨ i ∉ live M f H l T) :
    i ∈ stored M f H (l ++ [a]) T := by
  obtain ⟨hr,ht⟩ := Finset.mem_inter.mp hi
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hm,fun p hx hn he => ?_⟩,ht⟩
  simp only [trace,history_snoc,List.mem_append] at hx
  rcases hx with hx|hx
  · exact hp p hx hn he
  unfold entry at hx
  split at hx
  · simp at hx
  rw [List.mem_singleton] at hx
  subst p
  have hs := (run_grows M f l a).1
  exact ((h.resolve_left hn) (Finset.mem_inter.mpr
    ⟨retained_live M f H l hr (fun h => hn (hs h))
      (M.hereditary (Finset.insert_subset_insert i hs) he),ht⟩)).elim

theorem retired_mono (hh : Antitone H) (l : Record n) (a : Items n × Fin n) (T : Items n) :
    retired M f H l T ⊆ retired M f H (l ++ [a]) T := by
  intro i hi
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨stored_next M f H hs (Or.inr hn),fun he =>
    hn (Finset.inter_subset_inter (hh (run_grows M f l a).2) Finset.Subset.rfl he)⟩

def newPeaks (l : Record n) (a : Items n × Fin n) :=
  ((runList M f (l ++ [a])).1 \ (runList M f l).1) ∩ H (runList M f l).2

theorem newPeaks_count (l : Record n) (a : Items n × Fin n) :
    (peaks M f H (l ++ [a])).card = (peaks M f H l).card + (newPeaks M f H l a).card := by
  rw [peaks_snoc]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hj).1).2 (peaks_bought M f H l hi))

theorem retired_count (hh : Antitone H) (ht : (runList M f (l ++ [a])).1 ⊆ T)
    (hs : Disjoint (runList M f (l ++ [a])).1 (H (runList M f (l ++ [a])).2)) :
    (retired M f H l T).card + (newPeaks M f H l a).card ≤
      (retired M f H (l ++ [a]) T).card := by
  have hl : newPeaks M f H l a ⊆ live M f H l T := by
    intro i hi
    obtain ⟨hp,h⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨h,ht (Finset.mem_sdiff.mp hp).1⟩
  have hd : Disjoint (retired M f H l T) (newPeaks M f H l a) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hi).2 (hl hj)
  rw [← Finset.card_union_of_disjoint hd]
  refine Finset.card_le_card (Finset.union_subset (retired_mono M f H hh l a T) ?_)
  intro i hi
  have hb := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1).1
  exact Finset.mem_sdiff.mpr ⟨stored_next M f H (stored_live M f H hh l T (hl hi)) (Or.inl hb),
    fun he => Finset.disjoint_left.mp hs hb (Finset.mem_inter.mp he).1⟩

def unbought (l : Record n) (T : Items n) := stored M f H l T \ (runList M f l).1

theorem unbought_mono (l : Record n) (a : Items n × Fin n) (T : Items n) :
    unbought M f H (l ++ [a]) T ⊆ unbought M f H l T :=
  Finset.sdiff_subset_sdiff (stored_mono M f H l a T) (run_grows M f l a).1

theorem newPeaks_unbought (hh : Antitone H) (ht : (runList M f (l ++ [a])).1 ⊆ T) :
    newPeaks M f H l a ⊆ unbought M f H l T := by
  intro i hi
  obtain ⟨hp,h⟩ := Finset.mem_inter.mp hi
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hp
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
    ⟨retained_high M f H hh l h,ht hb⟩,hn⟩

theorem barred_eq (l : Record n) (T : Items n) :
    barred M H (trace M f l) T = peaks M f H l ∪ unbought M f H l T := by
  rw [barred,buyers_eq]
  ext i
  simp only [unbought,stored,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter,trace]
  tauto

theorem barred_mono (hh : Antitone H) (ht : (runList M f (l ++ [a])).1 ⊆ T) :
    barred M H (trace M f (l ++ [a])) T ⊆ barred M H (trace M f l) T := by
  rw [barred_eq,barred_eq,peaks_snoc]
  exact Finset.union_subset
    (Finset.union_subset_union Finset.Subset.rfl (newPeaks_unbought M f H hh ht))
    ((unbought_mono M f H l a T).trans Finset.subset_union_right)

end
end Secretary.General.Forecast.Rings
