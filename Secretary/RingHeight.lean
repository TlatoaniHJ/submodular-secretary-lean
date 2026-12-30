import Secretary.RingCorrection
import Secretary.FixedScan

/-! The deletion estimate at a single height. Eligibility H is any
antitone function of the positive purchases, so the proof covers both
the exterior and the capped-owner height tests. -/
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
open Payments.Track
variable (H : Items n → Items n)

/-- Buyers whose score test held just before their purchase. -/
def peaks (l : Record n) : Items n :=
  List.reverseRec (motive:=fun _ : Record n => Items n) ∅
    (fun r a B => B ∪ ((runList M f (r ++ [a])).1 \ (runList M f r).1) ∩
      H (runList M f r).2) l

theorem peaks_snoc (l : Record n) (a : Items n × Fin n) :
    peaks M f H (l ++ [a]) =
      peaks M f H l ∪ (((runList M f (l ++ [a])).1 \ (runList M f l).1) ∩
        H (runList M f l).2) := by
  rw [peaks,List.reverseRec_concat]
  rfl

theorem peaks_bought (l : Record n) : peaks M f H l ⊆ (runList M f l).1 := by
  induction l using List.reverseRecOn with
  | nil => simp [peaks]
  | append_singleton l a ih =>
    rw [peaks_snoc,run_snoc]
    exact Finset.union_subset (ih.trans (serve_grows M f _ _).1)
      (Finset.inter_subset_left.trans sdiff_subset)

variable {H}

theorem in_peaks (hh : Antitone H) {l : Record n} (h : Growing l) {x : Fin n}
    (hx : x ∈ (runList M f l).1) (he : x ∈ H (shadow M f x l).2) : x ∈ peaks M f H l := by
  induction l using List.reverseRecOn with
  | nil => exact (notMem_empty x hx).elim
  | append_singleton l a ih =>
    obtain ⟨S,i⟩ := a
    rw [shadow_snoc] at he
    have hp := hh (serve_grows M f _ _).2 he
    rw [peaks_snoc,Finset.mem_union]
    by_cases ho : x ∈ (runList M f l).1
    · exact Or.inl (ih h.snoc.1 ho hp)
    rw [sync M f h.snoc.1 x ho] at hp
    exact Or.inr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hx,ho⟩,hp⟩)

variable (H)

def eligible (q : State n) (T : Items n) := (H q.2 \ q.1) ∩ T

def scanned (q : State n) (T : Items n) := counted M q.1 (eligible H q T)

theorem scanned_size (q : State n) (T : Items n) :
    (scanned M H q T).card + M.rank q.1 = M.rank (q.1 ∪ eligible H q T) :=
  scan_size M _ _

theorem scanned_subset (q : State n) (T : Items n) :
    scanned M H q T ⊆ eligible H q T := Finset.filter_subset _ _

theorem scanned_restrict (q : State n) {S T : Items n} (hst : S ⊆ T) :
    scanned M H q T ∩ S ⊆ scanned M H q S := by
  apply Finset.Subset.trans _ (scan_restrict M _ _ _ (Finset.inter_subset_inter
    (Finset.Subset.refl (H q.2 \ q.1)) hst))
  intro i hi
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hi
  exact Finset.mem_inter.mpr ⟨ha,Finset.mem_inter.mpr ⟨
    (Finset.mem_inter.mp (scanned_subset M H q T ha)).1,hb⟩⟩

def tested (l : Record n) (T : Items n) := Finset.univ.filter fun x =>
  x ∈ scanned M H (shadow M f x l) (insert x T)

theorem tested_mem {l : Record n} {T : Items n} {x : Fin n} :
    x ∈ tested M f H l T ↔ x ∈ scanned M H (shadow M f x l) (insert x T) := by
  simp [tested]

variable {H} {l : Record n} {S T : Items n}

theorem tested_early (hh : Antitone H) (hl : Growing l) (hst : S ⊆ T) :
    tested M f H l T ∩ S ⊆ peaks M f H l ∪ scanned M H (runList M f l) S := by
  intro x hx
  obtain ⟨ht,hs⟩ := Finset.mem_inter.mp hx
  rw [tested_mem,Finset.insert_eq_of_mem (hst hs)] at ht
  by_cases ho : x ∈ (runList M f l).1
  · have he := (Finset.mem_inter.mp (scanned_subset M H _ _ ht)).1
    exact Finset.mem_union_left _ (in_peaks M f hh hl ho (mem_sdiff.mp he).1)
  rw [sync M f hl x ho] at ht
  exact Finset.mem_union_right _ (scanned_restrict M H _ hst (Finset.mem_inter.mpr ⟨ht,hs⟩))

theorem tested_late (H : Items n → Items n) (hl : Growing l) (hb : (runList M f l).1 ⊆ S) :
    scanned M H (runList M f l) T \ S ⊆
      (tested M f H l T ∩ T) \ (tested M f H l T ∩ S) := by
  intro x hx
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hx
  have hm := (Finset.mem_inter.mp (scanned_subset M H _ _ ht)).2
  refine mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_,hm⟩,fun h => hs (Finset.mem_inter.mp h).2⟩
  rw [tested_mem,Finset.insert_eq_of_mem hm,sync M f hl x (fun h => hs (hb h))]
  exact ht

def observed (M : Constraint n) (f : Objective n) (H : Items n → Items n)
    (l : Record n) (S : Items n) : ℝ :=
  (peaks M f H l).card + (scanned M H (runList M f l) S).card

theorem early_size (hh : Antitone H) (hl : Growing l) (hst : S ⊆ T) :
    ((tested M f H l T ∩ S).card : ℝ) ≤ observed M f H l S := by
  unfold observed
  exact_mod_cast (Finset.card_le_card (tested_early M f hh hl hst)).trans
    (Finset.card_union_le _ _)

theorem observed_growth (H : Items n → Items n) (hl : Growing l) (hst : S ⊆ T)
    (hb : (runList M f l).1 ⊆ S) :
    observed M f H l T + (tested M f H l T ∩ S).card ≤
      observed M f H l S + (tested M f H l T ∩ T).card := by
  have ha := Finset.card_le_card (tested_late M f H (T:=T) hl hb)
  have hb' := Finset.card_le_card (scanned_restrict M H (runList M f l) hst)
  have hc := Finset.card_sdiff_add_card_inter (scanned M H (runList M f l) T) S
  have hs := Finset.inter_subset_inter (Finset.Subset.refl (tested M f H l T)) hst
  have hd := Finset.card_sdiff_of_subset hs
  have hm := Finset.card_le_card hs
  unfold observed
  exact_mod_cast (show (peaks M f H l).card + (scanned M H (runList M f l) T).card +
      (tested M f H l T ∩ S).card ≤ (peaks M f H l).card + (scanned M H (runList M f l) S).card +
        (tested M f H l T ∩ T).card by omega)

end
end Secretary.General.Forecast.Rings
