import Secretary.RingLate
import Secretary.RingDebit

/-! Tracking at a fixed height. A purchased owner is retained. A label
that becomes low is erased only if it can still extend the purchased set. -/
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

def retained (q : Snapshot n) := (H ∅).filter fun x =>
  ∀ p ∈ q.2, x ∉ p.2.1 → M.indep (insert x p.2.1) = true → x ∈ H p.2.2

def buyers (q : Snapshot n) := q.2.toFinset.biUnion fun p =>
  (p.2.1 \ p.1.1) ∩ H p.1.2

def tracking (G : Items n → Items n) (q : Snapshot n) : Payments.Track n :=
  ⟨q.1.1,retained M G q,retained M H q \ q.1.1,buyers H q⟩

theorem buyers_eq (l : Record n) :
    buyers H (trace M f l) = peaks M f H l := by
  induction l using List.reverseRecOn with
  | nil => simp [buyers,trace,peaks,history]
  | append_singleton l a ih =>
    rw [peaks_snoc,← ih]
    unfold buyers trace
    rw [history_snoc,List.toFinset_append,Finset.union_biUnion]
    unfold entry
    split
    next h => simp [h]
    simp

theorem retained_mono (l : Record n) (a : Items n × Fin n) :
    retained M H (trace M f (l ++ [a])) ⊆ retained M H (trace M f l) := by
  intro x hx
  obtain ⟨hh,hr⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hh,fun p hp => hr p ?_⟩
  simp only [trace,history_snoc,List.mem_append]
  exact Or.inl hp

theorem retained_live (l : Record n) {x : Fin n}
    (hx : x ∈ retained M H (trace M f l)) (hn : x ∉ (runList M f l).1)
    (hi : M.indep (insert x (runList M f l).1) = true) :
    x ∈ H (runList M f l).2 := by
  induction l using List.reverseRecOn with
  | nil => exact (Finset.mem_filter.mp hx).1
  | append_singleton l a ih =>
    by_cases he : runList M f l = runList M f (l ++ [a])
    · rw [← he] at hn hi ⊢
      exact ih (retained_mono M f H l a hx) hn hi
    exact (Finset.mem_filter.mp hx).2 (runList M f l,runList M f (l ++ [a]))
      (by simp [trace,history_snoc,entry,he]) hn hi

theorem retained_high (hh : Antitone H) (l : Record n) :
    H (runList M f l).2 ⊆ retained M H (trace M f l) := by
  induction l using List.reverseRecOn with
  | nil => simp [retained,trace,history,runList]
  | append_singleton l a ih =>
    intro x hx
    have hs : (runList M f l).2 ⊆ (runList M f (l ++ [a])).2 := by
      rw [run_snoc]
      exact (serve_grows M f _ _).2
    obtain ⟨hi,hr⟩ := Finset.mem_filter.mp (ih (hh hs hx))
    refine Finset.mem_filter.mpr ⟨hi,fun p hp hn he => ?_⟩
    simp only [trace,history_snoc,List.mem_append] at hp
    rcases hp with hm|hm
    · exact hr p hm hn he
    unfold entry at hm
    split at hm
    · simp at hm
    rw [List.mem_singleton] at hm
    subst p
    exact hx

theorem peaks_high (hh : Antitone H) (l : Record n) : peaks M f H l ⊆ H ∅ := by
  induction l using List.reverseRecOn with
  | nil => simp [peaks]
  | append_singleton l a ih =>
    rw [peaks_snoc]
    exact Finset.union_subset ih (Finset.inter_subset_right.trans (hh (Finset.empty_subset _)))

theorem trace_sync {l : Record n} (hl : Growing l) (x : Fin n) (hn : x ∉ (runList M f l).1) :
    trace M f (altered M f x l) = trace M f l :=
  Prod.ext (sync M f hl x hn) (sync_history M f hl x hn)

theorem retained_charge {l : Record n} (hl : Growing l) {x : Fin n}
    (hx : x ∈ (runList M f l).1)
    (hr : x ∈ retained M H (trace M f (altered M f x l))) : x ∈ peaks M f H l := by
  induction l using List.reverseRecOn with
  | nil => exact (notMem_empty x hx).elim
  | append_singleton l a ih =>
    obtain ⟨S,i⟩ := a
    have he : altered M f x (l ++ [(S,i)]) = altered M f x l ++
        [(S.erase x,perm M f x (runList M f l) S i)] := by
      simp only [altered,reassign_snoc,omitLabel,List.map_append,List.map_singleton]
    rw [he] at hr
    have ht := retained_mono M f H _ _ hr
    rw [peaks_snoc,Finset.mem_union]
    by_cases ho : x ∈ (runList M f l).1
    · exact Or.inl (ih hl.snoc.1 ho ht)
    rw [trace_sync M f hl.snoc.1 x ho] at ht
    have hv := (run_valid M f hl (T:=univ) (fun _ _ => Finset.subset_univ _)).1.2
    have hi : M.indep (insert x (runList M f l).1) = true := by
      refine M.hereditary (Finset.insert_subset hx ?_) hv
      rw [run_snoc]
      exact (serve_grows M f _ _).1
    exact Or.inr (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,ho⟩,
      retained_live M f H l ht ho hi⟩)

end
end Secretary.General.Forecast.Rings
