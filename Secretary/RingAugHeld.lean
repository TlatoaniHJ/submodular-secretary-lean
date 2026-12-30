import Secretary.RingOrderedBase

/-! Fixed-height rank inequalities for the augmented ordered forecast.
The owner set can grow when an option is released. Intersecting its old
and new values lets us charge only the owners that actually disappeared. -/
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

variable {L K Z W : Items n}

theorem retained_change (C : Items n) (hk : M.indep K = true) (hw : W ⊆ Z) :
    M.rank (C ∪ (L ∪ Z)) + M.rank (K ∪ W) + L.card ≤
      M.rank (C ∪ (K ∪ W)) + M.rank (L ∪ Z) + K.card + (L \ K).card := by
  have h := M.rank_increment
    (Finset.union_subset_union (Finset.inter_subset_left (s₁:=L) (s₂:=K)) hw) C
  rw [Finset.union_comm _ C,Finset.union_comm _ C] at h
  have h' := M.rank_increment (Finset.inter_subset_right (s₁:=L) (s₂:=K)) W
  rw [Payments.independent_rank M K hk,Payments.independent_rank M _
    (M.hereditary Finset.inter_subset_right hk)] at h'
  have he := M.rank_mono (Finset.union_subset_union (Finset.Subset.refl C)
    (Finset.union_subset_union (Finset.inter_subset_right (s₁:=L) (s₂:=K)) (Finset.Subset.refl W)))
  have hc := Finset.card_sdiff_add_card_inter L K
  omega

theorem actual_change (C : Items n) (hl : M.indep L = true) (hw : W ⊆ Z) :
    M.rank (C ∪ (L ∪ Z)) + M.rank (C ∪ W) ≤
      M.rank (C ∪ (K ∪ W)) + M.rank (C ∪ Z) + (L \ K).card := by
  have h := M.rank_increment (Finset.inter_subset_left (s₁:=L) (s₂:=K)) (C ∪ Z)
  rw [Payments.independent_rank M L hl,Payments.independent_rank M _
    (M.hereditary Finset.inter_subset_left hl)] at h
  have h' := M.rank_increment (Finset.union_subset_union (Finset.Subset.refl C) hw) (L ∩ K)
  have he := M.rank_mono (Finset.union_subset_union (Finset.Subset.refl (C ∪ W))
    (Finset.inter_subset_right (s₁:=L) (s₂:=K)))
  rw [Finset.union_comm L,Finset.union_comm (L ∩ K)] at h
  rw [Finset.union_comm L Z,Finset.union_comm K W,← Finset.union_assoc,← Finset.union_assoc]
  have hc := Finset.card_sdiff_add_card_inter L K
  omega

variable (G : Items n → Items n)

def locked (l : Record n) (T : Items n) :=
  (stored M f G l T).filter fun i =>
    i ∈ (runList M f l).1 ∨ M.indep (insert i (runList M f l).1) ≠ true

def held (l : Record n) (T Q : Items n) := Q ∪ locked M f G l T

variable {l : Record n} {a : Items n × Fin n} {T Q Q' : Items n}

theorem locked_next {i : Fin n} (hi : i ∈ stored M f G l T)
    (h : i ∈ (runList M f (l ++ [a])).1 ∨
      M.indep (insert i (runList M f (l ++ [a])).1) ≠ true) :
    i ∈ locked M f G (l ++ [a]) T := by
  obtain ⟨hr,ht⟩ := Finset.mem_inter.mp hi
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
    ⟨hm,fun p hx hn he => ?_⟩,ht⟩,h⟩
  simp only [trace,history_snoc,List.mem_append] at hx
  rcases hx with hx|hx
  · exact hp p hx hn he
  unfold entry at hx
  split at hx
  · simp at hx
  rw [List.mem_singleton] at hx
  subst p
  exact ((h.resolve_left hn) he).elim

theorem held_sub (h : Q ⊆ stored M f G l T) :
    held M f G l T Q ⊆ stored M f G l T :=
  Finset.union_subset h (Finset.filter_subset _ _)

theorem held_loss (hq : Q ⊆ stored M f G l T)
    (hc : a.2 ∈ (runList M f (l ++ [a])).1 ∨ Q ⊆ Q') :
    held M f G l T Q \ held M f G (l ++ [a]) T Q' ⊆ (Q \ Q').erase a.2 := by
  intro i hi
  obtain ⟨hh,hn⟩ := Finset.mem_sdiff.mp hi
  have h := held_sub M f G hq hh
  have hno : ¬ (i ∈ (runList M f (l ++ [a])).1 ∨
      M.indep (insert i (runList M f (l ++ [a])).1) ≠ true) :=
    fun he => hn (Finset.mem_union_right _ (locked_next M f G h he))
  push Not at hno
  have hs := (run_grows M f l a).1
  have he : i ∈ Q := (Finset.mem_union.mp hh).resolve_right fun hh' =>
    ((Finset.mem_filter.mp hh').2.resolve_left fun hm => hno.1 (hs hm))
      (M.hereditary (Finset.insert_subset_insert i hs) hno.2)
  have hn' : i ∉ Q' := fun h => hn (Finset.mem_union_left _ h)
  exact Finset.mem_erase.mpr ⟨fun e => hno.1 (e.symm ▸ hc.resolve_right fun h => hn' (h he)),
    Finset.mem_sdiff.mpr ⟨he,hn'⟩⟩

variable (H : Items n → Items n)

theorem held_ranks (hh : Antitone H) {C : Items n}
    (hc : M.indep C = true) (ha : (runList M f l).1 ⊆ C) (Q T : Items n) :
    M.rank (C ∪ (Q ∪ live M f H l T)) =
      M.rank (C ∪ (held M f G l T Q ∪ barred M H (trace M f l) T)) ∧
    M.rank (C ∪ (Q ∪ live M f H l T)) =
      M.rank (C ∪ (held M f G l T Q ∪ unbought M f H l T)) := by
  constructor <;> apply M.loop_rank _ _ _ hc <;> intro i hn hi
  all_goals
    have hn' : i ∉ (runList M f l).1 := fun h => hn (ha h)
    have hi' := M.hereditary (Finset.insert_subset_insert i ha) hi
    have hb : i ∉ peaks M f H l := fun h => hn' (peaks_bought M f H l h)
    simp only [held,locked,barred_eq,unbought,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter,
      hb,hn',hi',ne_eq,stored_iff M f H hh hn' hi']
    tauto


end
end Secretary.General.Forecast.Rings
