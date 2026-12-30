import Secretary.SampleWeight
import Secretary.StopOrder

/-! Global ranks and the local threshold test. The sample comparison
needs only scores of the current element and the earlier sample. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

open scoped Classical
variable (s : Fin n → ℝ)

theorem ahead_total (i r : Fin n) (h : i ≠ r) :
    i ∈ ahead s univ r ∨ r ∈ ahead s univ i := by
  by_contra! h'
  simp only [ahead,mem_filter,mem_univ,true_and,not_not] at h'
  exact h (Arrival.before_antisymm h'.2 h'.1)

theorem ahead_self (U : Items n) (i : Fin n) : i ∉ ahead s U i :=
  fun h => (mem_filter.mp h).2 (Or.inr ⟨rfl,le_rfl⟩)

theorem ahead_restrict (U : Items n) (i : Fin n) :
    ahead s univ i ∩ U = ahead s U i := by
  ext a
  simp only [mem_inter,ahead,mem_filter,mem_univ,true_and,and_comm]

theorem ahead_inclusion {i r : Fin n} (hi : i ∈ ahead s univ r) (U : Items n) :
    ahead s U i ⊆ ahead s U r := by
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,fun h => he ?_⟩
  have hr := (mem_filter.mp hi).2
  unfold Arrival.before at hr h ⊢
  grind

theorem ahead_strict {i r : Fin n} (hi : i ∈ ahead s univ r) {U : Items n} (hu : i ∈ U) :
    (ahead s U i).card < (ahead s U r).card :=
  card_lt_card ⟨ahead_inclusion s hi U,fun h => ahead_self s U i
    (h (mem_filter.mpr ⟨hu,(mem_filter.mp hi).2⟩))⟩

def priorityIndex (i : Fin n) : Fin n :=
  ⟨(ahead s univ i).card,by
    have h : ahead s univ i ⊂ univ :=
      ⟨subset_univ _,fun e => ahead_self s _ i (e (mem_univ _))⟩
    simpa using card_lt_card h⟩

theorem priority_injective : Function.Injective (priorityIndex s) := by
  intro i r h
  have he := congrArg Fin.val h
  by_contra hne
  rcases ahead_total s i r hne with ha | ha
  · exact (ahead_strict s ha (mem_univ _)).ne he
  · exact (ahead_strict s ha (mem_univ _)).ne he.symm

def priorityLabel := (Equiv.ofBijective (priorityIndex s)
  (Finite.injective_iff_bijective.mp (priority_injective s))).symm

theorem priority_size (i : Fin n) :
    (ahead s univ (priorityLabel s i)).card = i.val :=
  congrArg Fin.val ((priorityLabel s).symm_apply_apply i)

def qualifies (b : ℕ) (U : Items n) : Items n :=
  (univ \ U).filter fun i => (ahead s U i).card ≤ b

theorem qualifies_eq {b : ℕ} {U : Items n} {x : Fin n}
    (h : thresholdEvent (ahead s univ x) x b U) :
    qualifies s b U = ahead s univ x \ U := by
  obtain ⟨hx,hb⟩ := h
  rw [ahead_restrict] at hb
  ext i
  simp only [qualifies,mem_filter,mem_sdiff,mem_univ,true_and]
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨?_,hi⟩
    rcases ahead_total s i x (fun e => hi (e ▸ hx)) with h|h
    · exact h
    · exact False.elim ((ahead_strict s h hx).not_ge (he.trans_eq hb.symm))
  · rintro ⟨hi,he⟩
    exact ⟨he,(card_le_card (ahead_inclusion s hi U)).trans_eq hb⟩

theorem threshold_unique {b : ℕ} {U : Items n} {x y : Fin n}
    (hx : thresholdEvent (ahead s univ x) x b U)
    (hy : thresholdEvent (ahead s univ y) y b U) : x = y := by
  obtain ⟨hx,ha⟩ := hx
  obtain ⟨hy,hc⟩ := hy
  rw [ahead_restrict] at ha hc
  by_contra h
  rcases ahead_total s x y h with he|he
  · exact (ahead_strict s he hx).ne (ha.trans hc.symm)
  · exact (ahead_strict s he hy).ne (hc.trans ha.symm)


end
end Secretary.RankStop
