import Secretary.RingAugHeld

/-! The two exterior corrections at a fixed height. Between successive
decisions their increases are paid by the owner drops and the change of
the rank of the union after contraction. -/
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

def correction (b : Bool) (l : Record n) (T Q : Items n) :=
  if b then
    (M.rank (held M f G l T Q ∪ barred M H (trace M f l) T) : ℝ) -
      (held M f G l T Q).card
  else observed M f H l T

variable {l : Record n} {a : Items n × Fin n} {T Q Q' : Items n}

theorem held_indep (hi : M.indep (G ∅) = true) (hq : Q ⊆ stored M f G l T) :
    M.indep (held M f G l T Q) = true :=
  M.hereditary ((held_sub M f G hq).trans
    (Finset.inter_subset_left.trans (Finset.filter_subset _ _))) hi

theorem correction_lower (hi : M.indep (G ∅) = true) (hq : Q ⊆ stored M f G l T) :
    jointRank M H G (trace M f l) T T ≤ correction M f H G true l T Q := by
  rw [joint_arena M f H G hi,arena,correction,ite_eq_left rfl]
  have h := M.rank_increment (held_sub M f G hq) (barred M H (trace M f l) T)
  rw [Payments.independent_rank M _ (held_indep M f G hi hq),stored_rank M f G hi] at h
  rify at h
  linarith only [h]

theorem correction_step (hh : Antitone H) (hi : M.indep (G ∅) = true)
    (hc : M.indep (runList M f (l ++ [a])).1 = true)
    (ht : (runList M f (l ++ [a])).1 ⊆ T)
    (hq : Q ⊆ stored M f G l T) (hq' : Q' ⊆ stored M f G (l ++ [a]) T)
    (hp : a.2 ∈ (runList M f (l ++ [a])).1 ∨ Q ⊆ Q') (b : Bool) :
    (M.rank ((runList M f (l ++ [a])).1 ∪ (Q ∪ live M f H l T)) : ℝ) -
      correction M f H G b l T Q ≤
      (M.rank ((runList M f (l ++ [a])).1 ∪ (Q' ∪ live M f H (l ++ [a]) T)) : ℝ) -
      correction M f H G b (l ++ [a]) T Q' + ((Q \ Q').erase a.2).card := by
  have ho := (run_grows M f l a).1
  have e := held_ranks M f G H hh hc ho Q T
  have e' := held_ranks M f G H hh hc (l:=l ++ [a]) Finset.Subset.rfl Q' T
  have h₁ := Finset.card_le_card (held_loss M f G hq hp)
  rify at h₁
  cases b
  · have h₂ := actual_change M (K:=held M f G (l ++ [a]) T Q')
      (runList M f (l ++ [a])).1 (held_indep M f G hi hq) (unbought_mono M f H l a T)
    have h₃ := base_growth M f H hh hc ht
    have h₄ := scan_unbought M f H hh (l:=l) (M.hereditary ho hc) T
    have h₅ := scan_unbought M f H hh (l:=l ++ [a]) hc T
    have h₆ := newPeaks_count M f H l a
    rify at h₂ h₃ h₄ h₅ h₆
    simp only [correction,Bool.false_eq_true,↓reduceIte,e.2,e'.2,observed]
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆]
  have h₂ := retained_change M (L:=held M f G l T Q)
    (runList M f (l ++ [a])).1 (held_indep M f G hi hq') (barred_mono M f H hh ht)
  rify at h₂
  simp only [correction,↓reduceIte,e.1,e'.1]
  linarith only [h₁,h₂]


theorem held_nil (hi : M.indep (G ∅) = true) (T Q : Items n) :
    held M f G [] T Q = Q := by
  have e : locked M f G [] T = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i h
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp h
    have h' := (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).1
    have hs : insert i (runList M f []).1 ⊆ G ∅ := by
      simp [runList,h']
    exact (hx.resolve_left (by simp [runList])) (M.hereditary hs hi)
  simp [held,e]

theorem correction_initial (hi : M.indep (G ∅) = true) (T Q : Items n) :
    (M.rank (Q ∪ (H ∅ ∩ T)) : ℝ) - correction M f H G true [] T Q = Q.card := by
  rw [correction,ite_eq_left rfl,held_nil M f G hi,barred_eq]
  simp [unbought,peaks,stored,trace,history,runList,retained]

end
end Secretary.General.Forecast.Rings
