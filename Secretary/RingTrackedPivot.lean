import Secretary.RingTrack

/-! The retained exterior scan. Tests on the deleted record are
charged either to early pivots or to high exterior purchases. -/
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
variable (H G : Items n → Items n)

def pivots (q : Snapshot n) (T : Items n) := picked M (tracking M H G q) T

def probed (l : Record n) (T : Items n) :=
  Finset.univ.filter fun x => x ∈ pivots M H G (trace M f (altered M f x l)) (insert x T)

theorem probed_mem {l : Record n} {x : Fin n} {T : Items n} :
    x ∈ probed M f H G l T ↔
      x ∈ pivots M H G (trace M f (altered M f x l)) (insert x T) := by
  simp [probed]

variable {l : Record n} {S T : Items n}

theorem pivots_subset (q : Snapshot n) :
    pivots M H G q T ⊆ (retained M H q \ q.1.1) ∩ T := Finset.filter_subset _ _

theorem probed_early (hl : Growing l) (hst : S ⊆ T) :
    probed M f H G l T ∩ S ⊆ peaks M f H l ∪ (pivots M H G (trace M f l) T ∩ S) := by
  intro x hx
  obtain ⟨hp,hs⟩ := Finset.mem_inter.mp hx
  rw [probed_mem,Finset.insert_eq_of_mem (hst hs)] at hp
  by_cases ho : x ∈ (runList M f l).1
  · have hh := (Finset.mem_inter.mp (pivots_subset M H G _ hp)).1
    exact Finset.mem_union_left _ (retained_charge M f H hl ho (Finset.mem_sdiff.mp hh).1)
  rw [trace_sync M f hl x ho] at hp
  exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp,hs⟩)

theorem probed_late (hl : Growing l) (hb : (runList M f l).1 ⊆ S) :
    pivots M H G (trace M f l) T \ S ⊆
      (probed M f H G l T ∩ T) \ (probed M f H G l T ∩ S) := by
  intro x hx
  obtain ⟨hp,hs⟩ := Finset.mem_sdiff.mp hx
  have ht := (Finset.mem_inter.mp (pivots_subset M H G _ hp)).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_,ht⟩,fun h => hs (Finset.mem_inter.mp h).2⟩
  rw [probed_mem,Finset.insert_eq_of_mem ht,trace_sync M f hl x (fun h => hs (hb h))]
  exact hp

def barred (q : Snapshot n) (S : Items n) :=
  buyers H q ∪ ((retained M H q \ q.1.1) ∩ S)

def jointRank (q : Snapshot n) (S T : Items n) :=
  contracted M (retained M G q) (barred M H q S) T

def buyerRank (q : Snapshot n) (T : Items n) :=
  contracted M (retained M G q) (buyers H q) T

theorem pivots_bound (q : Snapshot n) (hst : S ⊆ T) :
    ((pivots M H G q T ∩ S).card : ℝ) + buyerRank M H G q T ≤ jointRank M H G q S T := by
  have hh := early_bound M (tracking M H G q) S T hst
  unfold pivots
  refine (add_le_add_left hh _).trans_eq ?_
  unfold visibleRank middle base tracking buyerRank jointRank contracted barred
  simp only [Finset.union_assoc]
  ring

theorem pivots_eq (q : Snapshot n) (T : Items n) :
    ((pivots M H G q T).card : ℝ) + buyerRank M H G q T = jointRank M H G q T T := by
  rw [pivots,picked_size]
  unfold Payments.Track.q whole middle base tracking buyerRank jointRank contracted barred
  simp only [Finset.union_assoc]
  ring

theorem probed_bound (hl : Growing l) (hst : S ⊆ T) :
    ((probed M f H G l T ∩ S).card : ℝ) + buyerRank M H G (trace M f l) T ≤
      jointRank M H G (trace M f l) S T + (buyers H (trace M f l)).card := by
  have h := (Finset.card_le_card (probed_early M f H G hl hst)).trans (Finset.card_union_le _ _)
  rw [buyers_eq]
  have hh : ((probed M f H G l T ∩ S).card : ℝ) ≤
      (peaks M f H l).card + ((pivots M H G (trace M f l) T ∩ S).card : ℝ) := by
    exact_mod_cast h
  linarith only [hh,pivots_bound M H G (trace M f l) hst]

theorem probed_growth (hl : Growing l) (hst : S ⊆ T) (hb : (runList M f l).1 ⊆ S) :
    jointRank M H G (trace M f l) T T + (probed M f H G l T ∩ S).card ≤
      jointRank M H G (trace M f l) S T + (probed M f H G l T ∩ T).card := by
  have ha := Finset.card_le_card (probed_late M f H G (T:=T) hl hb)
  have hc := Finset.card_sdiff_add_card_inter (pivots M H G (trace M f l) T) S
  have hs := Finset.inter_subset_inter (Finset.Subset.refl (probed M f H G l T)) hst
  have hd := Finset.card_sdiff_add_card_eq_card hs
  have hh : ((pivots M H G (trace M f l) T).card : ℝ) + (probed M f H G l T ∩ S).card ≤
      ((pivots M H G (trace M f l) T ∩ S).card : ℝ) + (probed M f H G l T ∩ T).card := by
    exact_mod_cast (show (pivots M H G (trace M f l) T).card + (probed M f H G l T ∩ S).card ≤
      (pivots M H G (trace M f l) T ∩ S).card + (probed M f H G l T ∩ T).card by omega)
  linarith only [hh,pivots_bound M H G (trace M f l) hst,pivots_eq M H G (trace M f l) T]

end
end Secretary.General.Forecast.Rings
