import Secretary.RingEarlyJump

/-! A time interval with no marks has constant replay state and
constant future options. The right endpoint may itself be a mark. -/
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

variable {s u t : ℝ} {z : Seeds n} {a : Slot n} {l r : List (Slot n)}

theorem schedule_cut (h : s ≤ u) (hl : schedule u z = l ++ r)
    (h₁ : ∀ b ∈ l, time z b ≤ s) (h₂ : ∀ b ∈ r, s < time z b) :
    schedule s z = l := by
  have hp := schedule_prefix z h
  have hp' : l <+: schedule u z := ⟨r,hl.symm⟩
  have he : l ⊆ schedule s z := by
    intro b hb
    obtain ⟨hx,hy,hw,_⟩ := mem_schedule.mp (hp'.subset hb)
    exact mem_schedule.mpr ⟨hx,hy,hw,h₁ b hb⟩
  have hf : schedule s z ⊆ l := by
    intro b hb
    have hm := hp.subset hb
    rw [hl,List.mem_append] at hm
    exact hm.resolve_right fun hh => (h₂ b hh).not_ge (mem_schedule.mp hb).2.2.2
  rcases List.prefix_or_prefix_of_prefix hp hp' with h'|h'
  · exact h'.eq_of_length_le ((schedule_nodup u z).sublist hp'.sublist |>.length_le_of_subset he)
  exact (h'.eq_of_length_le ((schedule_nodup s z).length_le_of_subset hf)).symm

theorem schedule_next (hz : Fresh z) (hl : schedule u z = schedule s z ++ a :: r) :
    s < time z a ∧ time z a ≤ u ∧ schedule (time z a) z = schedule s z ++ [a] ∧
    ∀ x ∈ Ico s (time z a), schedule x z = schedule s z := by
  obtain ⟨ha,hs⟩ := (schedule_suffix hl a).mp (by simp)
  have ht := (mem_schedule.mp ha).2.2.2
  have hp := chronological u z
  have hn := schedule_nodup u z
  rw [hl,List.pairwise_append] at hp
  rw [hl,List.nodup_append] at hn
  have hr (b) (hb : b ∈ r) : time z a < time z b := by
    have he : b ∈ schedule u z := by rw [hl]; simp [hb]
    have hne : b ≠ a := by
      rintro rfl
      exact (List.nodup_cons.mp hn.2.1).1 hb
    exact lt_of_le_of_ne ((List.pairwise_cons.mp hp.2.1).1 _ hb)
      (Ne.symm (hz.distinct (mem_schedule.mp ha).1 (mem_schedule.mp he).1 hne))
  refine ⟨hs,ht,schedule_cut ht (r:=r) (by simpa using hl) ?_ hr,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h|h
    · exact (mem_schedule.mp h).2.2.2.trans hs.le
    simpa using List.mem_singleton.mp h ▸ (le_refl (time z a))
  intro x hx
  refine schedule_cut (hx.2.le.trans ht) hl (fun _ h => (mem_schedule.mp h).2.2.2.trans hx.1) ?_
  intro b hb
  rcases List.mem_cons.mp hb with rfl|h
  · exact hx.2
  exact hx.2.trans (hr b h)

theorem options_same (O : Items n) (hs : start ≤ s) (hu : start ≤ u) (ht : u ≤ t)
    (he : schedule s z = schedule u z) : options O s t z = options O u t z := by
  obtain ⟨r,hr⟩ := schedule_prefix z ht
  rw [← suffixOptions_eq O hu (schedule_suffix hr.symm)]
  rw [← he] at hr
  exact (suffixOptions_eq O hs (schedule_suffix hr.symm)).symm

theorem options_next (O : Items n) (hs : start ≤ s) (hz : Fresh z) (ht : u ≤ t)
    (hl : schedule u z = schedule s z ++ a :: r) :
    options O s t z = insert a.1 (options O (time z a) t z) := by
  obtain ⟨k,hk⟩ := schedule_prefix z ht
  have he : schedule t z = schedule s z ++ a :: (r ++ k) := by rw [← hk,hl]; simp
  rw [← suffixOptions_eq O hs (schedule_suffix he),suffixOptions_cons,after_mark O hz he]

theorem replay_next (hz : Fresh z) (hl : schedule u z = schedule s z ++ a :: r) :
    replay M f (time z a) z = step M f z (replay M f s z) a := by
  simp [replay,(schedule_next hz hl).2.2.1]

theorem options_segment (O : Items n) (hs : start ≤ s) (h : s ≤ u) (ht : u ≤ t)
    (he : ∀ x ∈ Ico s u, schedule x z = schedule s z) :
    ∀ x ∈ Ioo s u, replay M f x z = replay M f s z ∧ options O x t z = options O s t z := by
  intro x hx
  have hx' := he x ⟨hx.1.le,hx.2⟩
  exact ⟨by rw [replay,replay,hx'],options_same O (hs.trans hx.1.le) hs (h.trans ht) hx'⟩

end
end Secretary.General.Forecast.Rings
