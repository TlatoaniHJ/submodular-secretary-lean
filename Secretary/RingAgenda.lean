import Secretary.RingScheduled
import Secretary.ClockOrder

/-! Assign independent clocks directly to labels. Sorting the calendar
and reindexing the finite permutation sum are exact for distinct clocks. -/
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

open Master.History (Observes StateTest)
open Master.History.Online (label_order sorted_clocks)
open Arrival (ordered_nodup ordered_mem ordered_pairwise)
variable (b : RaceRow n) (X : StateTest n)

def agenda := Arrival.ordered Finset.univ (-b)

def byCalendar := scheduleMean M f b (agenda b) X

def byOrder (π : Equiv.Perm (Fin n)) :=
  fixedMean M f b ((List.finRange n).map π) X

theorem agenda_perm : (agenda b).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup (ordered_nodup _ _) (List.nodup_finRange n)).mpr
  intro i
  simp [ordered_mem]

theorem agenda_sorted : ((agenda b).map b).Pairwise (· ≤ ·) := by
  apply List.pairwise_map.mpr
  apply (ordered_pairwise _ _).imp
  intro i j h
  rcases h with h|h
  · exact le_of_lt (neg_lt_neg_iff.mp h)
  · exact (neg_inj.mp h.1).le

theorem agenda_clocks : (agenda b).map b = orderedTimes b :=
  List.Perm.eq_of_pairwise' (agenda_sorted b) (sorted_clocks b)
    (((agenda_perm b).map b).trans (List.mergeSort_perm _ _).symm)

theorem agenda_comp (ρ : Equiv.Perm (Fin n)) :
    (agenda (b ∘ ρ)).map (b ∘ ρ) = orderedTimes b := by
  have hp : ((List.finRange n).map ρ).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map ρ.injective)
      (List.nodup_finRange n)).mpr
    intro i
    exact iff_of_true (List.mem_map.mpr ⟨ρ.symm i,by simp,ρ.apply_symm_apply _⟩) (by simp)
  apply List.Perm.eq_of_pairwise' (agenda_sorted _) (sorted_clocks b)
  rw [← List.map_map]
  exact ((((agenda_perm _).map ρ).trans hp).map b).trans (List.mergeSort_perm _ _).symm

variable {M f b X} {B : ℝ}

theorem byCalendar_eq (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (h : Observes B X) :
    byCalendar M (zeroed f) b X = fixedMean M f b (agenda b) X :=
  (fixed_scheduled hn hf hc hd (ordered_nodup _ _)
    (show (agenda b).map b <+: orderedTimes b by rw [agenda_clocks]) h).symm

theorem calendar_sum (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b) (h : Observes B X) :
    (∑ π, byOrder M f b X π) =
      ∑ ρ : Equiv.Perm (Fin n), byCalendar M (zeroed f) (b ∘ ρ) X := by
  obtain ⟨σ,hσ⟩ := label_order b
  let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun π => π.symm.trans σ,fun ρ => σ.trans ρ.symm,
      fun π => by ext i; simp,fun ρ => by ext i; simp⟩
  refine Eq.trans ?_ (Equiv.sum_comp E (fun ρ => byCalendar M (zeroed f) (b ∘ ρ) X))
  apply Finset.sum_congr rfl
  intro π _
  let ρ := E π
  have ht : ((List.finRange n).map π).map (b ∘ ρ) = orderedTimes b := by
    change _ = Master.History.Online.clocks b
    rw [← hσ]
    simp [ρ,E,List.map_map,Function.comp_def]
  have hl : (List.finRange n).map π = agenda (b ∘ ρ) :=
    List.map_injective_iff.mpr (hd.comp ρ.injective) (ht.trans (agenda_comp b ρ).symm)
  rw [byOrder,fixed_scheduled hn hf hc hd ((List.nodup_finRange n).map π.injective)
    (show ((List.finRange n).map π).map (b ∘ ρ) <+: orderedTimes b from
      ⟨[],by simpa using ht⟩) h,hl]
  rfl

end
end Secretary.General.Forecast.Rings
