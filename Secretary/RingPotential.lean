import Secretary.RingArena

/-! A one-purchase inequality at a fixed future horizon. The residual
rank pays the scan and the live and purchased owners. We keep both
scans separate so the switching time can be chosen later. -/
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

def due (b : Bool) (l : Record n) (T : Items n) : ℝ :=
  (if b then jointRank M H G (trace M f l) T T else observed M f H l T) +
    (live M f G l T).card + (peaks M f G l).card

def potential (b : Bool) (l : Record n) (T : Items n) : ℝ :=
  (M.rank ((runList M f l).1 ∪ pool H G (runList M f l) T) : ℝ) -
    (runList M f l).1.card - due M f H G b l T

theorem joint_arena (hg : M.indep (G ∅) = true) (l : Record n) (T : Items n) :
    jointRank M H G (trace M f l) T T =
      (M.rank (arena M f H G l T) : ℝ) - (stored M f G l T).card := by
  rw [← stored_rank M f G hg]
  rfl

variable {l : Record n} {a : Items n × Fin n} {T : Items n}

theorem due_step (hh : Antitone H) (hg : Antitone G) (hi : M.indep (G ∅) = true)
    (hc : M.indep (runList M f (l ++ [a])).1 = true)
    (ht : (runList M f (l ++ [a])).1 ⊆ T)
    (hs : Disjoint (runList M f (l ++ [a])).1 (G (runList M f (l ++ [a])).2))
    (b : Bool) :
    (M.rank ((runList M f (l ++ [a])).1 ∪ pool H G (runList M f l) T) : ℝ) -
        (runList M f (l ++ [a])).1.card - due M f H G b l T ≤
      potential M f H G b (l ++ [a]) T := by
  have ho := (run_grows M f l a).1
  have e := pool_ranks M f H G hh hg hc ho T
  have e' := pool_ranks M f H G hh hg hc (l:=l ++ [a]) Finset.Subset.rfl T
  have h₁ := retired_count M f G hg ht hs
  have h₂ := stored_count M f G hg l T
  have h₃ := stored_count M f G hg (l ++ [a]) T
  have h₄ := newPeaks_count M f G l a
  rify at h₁ h₂ h₃ h₄
  cases b
  · have h₅ := stage_shrink M f H G hi l a (runList M f (l ++ [a])).1 T
    have h₆ := base_growth M f H hh hc ht
    have h₇ := scan_unbought M f H hh (l:=l) (M.hereditary ho hc) T
    have h₈ := scan_unbought M f H hh (l:=l ++ [a]) hc T
    have h₉ := newPeaks_count M f H l a
    rify at h₅ h₆ h₇ h₈ h₉
    simp only [potential,due,Bool.false_eq_true,↓reduceIte,e.2,e'.2,observed]
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉]
  have h₅ := arena_shrink M f H G hh ht (runList M f (l ++ [a])).1
  rify at h₅
  simp only [potential,due,↓reduceIte,e.1,e'.1,joint_arena M f H G hi]
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem potential_initial (hi : M.indep (G ∅) = true) (T : Items n) :
    potential M f H G true [] T = 0 := by
  rw [potential,due,ite_eq_left rfl,joint_arena M f H G hi,arena,barred_eq]
  simp only [live,pool,stored,unbought,trace,history,runList,List.foldl_nil,retained,peaks,
    List.reverseRec_nil,Finset.empty_union,Finset.sdiff_empty,
    Finset.card_empty,Nat.cast_zero,sub_zero,add_zero]
  simp [Finset.union_inter_distrib_right,Finset.union_comm]

/-- Loss when contracting a single nominee that is already spanned
by the current high set at the future horizon. -/
def spanned (q : State n) (T : Items n) (i : Fin n) :=
  M.rank (insert i (q.1 ∪ pool H G q T)) = M.rank (q.1 ∪ pool H G q T)

def toll (q : State n) (S T : Items n) (i : Fin n) : ℝ :=
  if i ∈ choices M f S q ∧ spanned M H G q T i then 1 else 0

theorem potential_step (hh : Antitone H) (hg : Antitone G) (hi : M.indep (G ∅) = true)
    (hl : Growing (l ++ [a])) (ht : a.1 ⊆ T)
    (hs : Disjoint (runList M f (l ++ [a])).1 (G (runList M f (l ++ [a])).2))
    (b : Bool) :
    potential M f H G b l T ≤ potential M f H G b (l ++ [a]) T +
      toll M f H G (runList M f l) a.1 T a.2 := by
  obtain ⟨hv,hv'⟩ := run_valid M f hl (T:=T) (by
    simp only [List.mem_append,List.mem_singleton]
    rintro p (hp|rfl)
    · exact (hl.snoc.2 p hp).trans ht
    exact ht)
  apply le_trans _ (add_le_add_left (due_step M f H G hh hg hi hv.2 hv' hs b) _)
  simp only [potential,toll,run_snoc,serve,purchase]
  by_cases h : a.2 ∈ choices M f a.1 (runList M f l)
  · obtain ⟨hq,ha⟩ := run_valid M f hl.snoc.1 hl.snoc.2
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ((Arrival.nominee_basis M a.1 (runList M f l).1 a.1
      (fun j => f (insert j (runList M f l).2)) ha Finset.Subset.rfl hq.2).1 h)
    simp only [hm,h,true_and,↓reduceIte,Finset.card_insert_of_notMem hn,Finset.insert_union,
      Nat.cast_add,Nat.cast_one,spanned]
    split
    next he => rw [he]; linarith
    next he =>
      have hx := M.rank_mono (Finset.subset_insert a.2
        ((runList M f l).1 ∪ pool H G (runList M f l) T))
      have hx' := Nat.succ_le_of_lt (lt_of_le_of_ne hx (Ne.symm he))
      rify at hx'
      linarith only [hx']
  simp [h]

end
end Secretary.General.Forecast.Rings
