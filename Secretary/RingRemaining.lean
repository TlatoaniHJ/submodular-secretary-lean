import Secretary.RingOrderedEdges

/-! The remaining labels of the visible schedule determine the
future options exactly, including multiple rings of the same label. -/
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

variable (O : Items n) {s t : ℝ} {z : Seeds n} {a : Slot n}

def suffixOptions (r : List (Slot n)) := O ∪ r.toFinset.image Prod.fst

theorem suffixOptions_cons (r : List (Slot n)) :
    suffixOptions O (a :: r) = insert a.1 (suffixOptions O r) := by
  rw [suffixOptions,suffixOptions,List.toFinset_cons,Finset.image_insert,Finset.union_insert]

theorem suffixOptions_eq (hs : start ≤ s) {r : List (Slot n)}
    (hr : ∀ b, b ∈ r ↔ b ∈ schedule t z ∧ s < time z b) :
    suffixOptions O r = options O s t z := by
  ext i
  simp only [suffixOptions,options,Finset.mem_union,Finset.mem_image,List.mem_toFinset,
    Finset.mem_filter,Finset.mem_univ,true_and]
  apply or_congr_right
  constructor
  · rintro ⟨b,hb,rfl⟩ h
    obtain ⟨hv,ht⟩ := (hr b).mp hb
    obtain ⟨hj,hvis,_,hu⟩ := mem_schedule.mp hv
    exact (quiet_slots _).mp h b hj rfl ⟨hvis,ht,hu⟩
  intro h
  rw [quiet_slots] at h
  push Not at h
  obtain ⟨b,hv,hi,hb,hl,hu⟩ := h
  subst i
  exact ⟨b,(hr b).mpr ⟨mem_schedule.mpr ⟨hv,hb,hs.trans_lt hl,hu⟩,hl⟩,rfl⟩

theorem schedule_suffix {r : List (Slot n)} (hl : schedule t z = schedule s z ++ r) (b : Slot n) :
    b ∈ r ↔ b ∈ schedule t z ∧ s < time z b := by
  have hn := schedule_nodup t z
  rw [hl,List.nodup_append] at hn
  constructor
  · intro h
    have he : b ∈ schedule t z := by rw [hl]; exact List.mem_append_right _ h
    refine ⟨he,lt_of_not_ge fun hu => ?_⟩
    obtain ⟨hv,hb,hb',_⟩ := mem_schedule.mp he
    exact hn.2.2 b (mem_schedule.mpr ⟨hv,hb,hb',hu⟩) b h rfl
  rintro ⟨hb,h⟩
  rw [hl,List.mem_append] at hb
  exact hb.resolve_left fun h' => h.not_ge (mem_schedule.mp h').2.2.2

theorem after_mark (hz : Fresh z) {l r : List (Slot n)} (hl : schedule t z = l ++ a :: r) :
    suffixOptions O r = options O (time z a) t z := by
  have ha : a ∈ schedule t z := by rw [hl]; simp
  have hp := chronological t z
  have hn := schedule_nodup t z
  rw [hl,List.pairwise_append] at hp
  rw [hl,List.nodup_append] at hn
  refine suffixOptions_eq O (mem_schedule.mp ha).2.2.1.le fun b => ?_
  constructor
  · intro h
    have he : b ∈ schedule t z := by rw [hl]; simp [h]
    have hne : b ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp hn.2.1).1 h
    have hu := hz.distinct (a:=a) (b:=b) (mem_schedule.mp ha).1 (mem_schedule.mp he).1 hne
    exact ⟨he,lt_of_le_of_ne ((List.pairwise_cons.mp hp.2.1).1 _ h) (Ne.symm hu)⟩
  rintro ⟨hb,h⟩
  rw [hl,List.mem_append,List.mem_cons] at hb
  rcases hb with h₁|rfl|h₁
  · exact (h.not_ge (hp.2.2 b h₁ a (by simp))).elim
  · exact (lt_irrefl _ h).elim
  exact h₁


end
end Secretary.General.Forecast.Rings
