import Secretary.SampleRestrict

/-! A padded label has score at most the empty-set value, so it
cannot compete with a passing real label. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open Profiles
variable (m : ℕ)

variable (s : Fin n → ℝ) (t : Fin (n+m) → ℝ) (base : ℝ)
open scoped Classical

structure ExtendsScore : Prop where
  real : ∀ i, t (Fin.castAdd m i) = s i
  low : ∀ i, n ≤ i.val → t i ≤ base

theorem only_real (h : ExtendsScore m s t base) (i : Fin (n+m)) (hi : base < t i) :
    ∃ a : Fin n, i = Fin.castAdd m a := by
  have ha : i.val < n := lt_of_not_ge fun hn => hi.not_ge (h.low i hn)
  exact ⟨⟨i.val,ha⟩,rfl⟩

theorem sample_ahead (h : ExtendsScore m s t base) (U : Items (n+m)) (i : Fin n)
    (hi : base < s i) :
    ahead t U (Fin.castAdd m i) = (ahead s (Profiles.realPart m U) i).map (Fin.castAddEmb m) := by
  ext x
  by_cases hx : x.val < n
  · obtain ⟨a,rfl⟩ : ∃ a : Fin n, x = Fin.castAdd m a := ⟨⟨x.val,hx⟩,rfl⟩
    rw [show Fin.castAdd m a ∈ (ahead s (Profiles.realPart m U) i).map (Fin.castAddEmb m) ↔
        a ∈ ahead s (Profiles.realPart m U) i from mem_map' _]
    unfold ahead
    rw [mem_filter,mem_filter]
    simp [Profiles.realPart,Arrival.before,h.real]
    intro _ _; rfl
  · have ha : x ∉ ahead t U (Fin.castAdd m i) := by
      intro hh
      exact (mem_filter.mp hh).2 (Or.inl ((h.low x (le_of_not_gt hx)).trans_lt
        ((h.real i).symm ▸ hi)))
    have hb : x ∉ (ahead s (Profiles.realPart m U) i).map (Fin.castAddEmb m) := by
      intro hh
      obtain ⟨a,_,rfl⟩ := mem_map.mp hh
      exact hx a.isLt
    simp only [ha,hb]

theorem positive_pad (h : ExtendsScore m s t base) (b : ℕ) (U : Items (n+m)) :
    positives b base t U = (positives b base s (Profiles.realPart m U)).map (Fin.castAddEmb m) := by
  ext x
  by_cases hx : x.val < n
  · obtain ⟨a,rfl⟩ : ∃ a : Fin n, x = Fin.castAdd m a := ⟨⟨x.val,hx⟩,rfl⟩
    rw [show Fin.castAdd m a ∈ (positives b base s (Profiles.realPart m U)).map
        (Fin.castAddEmb m) ↔ a ∈ positives b base s (Profiles.realPart m U) from mem_map' _]
    by_cases hv : base < s a
    · simp only [positives,qualifies,mem_filter,mem_sdiff,mem_univ,true_and,
        h.real,sample_ahead m s t base h U a hv,card_map]
      simp [Profiles.realPart]
    · simp [positives,h.real,hv]
  · have ha : x ∉ positives b base t U :=
      fun hh => (mem_filter.mp hh).2.not_ge (h.low x (le_of_not_gt hx))
    have hb : x ∉ (positives b base s (Profiles.realPart m U)).map (Fin.castAddEmb m) := by
      intro hh
      obtain ⟨a,_,rfl⟩ := mem_map.mp hh
      exact hx a.isLt
    simp only [ha,hb]


end
end Secretary.RankStop
