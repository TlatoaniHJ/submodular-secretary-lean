import Secretary.HistoryPayoff

/-! Split a continuous drift at the finitely many jumps of a calendar. The birth at the right endpoint belongs to the current interval. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

def events (a t : ℝ) := univ.filter (fun e => a < b e ∧ b e ≤ t)

@[simp] theorem mem_events (a t : ℝ) (e : Fin n) :
    e ∈ events b a t ↔ a < b e ∧ b e ≤ t := by simp [events]

theorem calendar_sum (F G : ℝ → ℝ) (J : Fin n → ℝ)
    {p t : ℝ} (hpt : p ≤ t) (hb : Function.Injective b)
    (hi : IntervalIntegrable G volume p t)
    (h₀ : ∀ a, p ≤ a → a ≤ t → (∀ i, ¬ (a < b i ∧ b i ≤ t)) →
      F t - F a = ∫ s in a..t, G s)
    (h₁ : ∀ a, p ≤ a → ∀ e, a < b e → b e ≤ t → (∀ i, ¬ (a < b i ∧ b i < b e)) →
      F (b e) - F a = J e + ∫ s in a..b e, G s) :
    F t - F p = (∑ e ∈ events b p t, J e) + ∫ s in p..t, G s := by
  suffices H : ∀ (k : ℕ) (a : ℝ), p ≤ a → a ≤ t → (events b a t).card ≤ k →
      F t - F a = (∑ e ∈ events b a t, J e) + ∫ s in a..t, G s from
    H _ _ le_rfl hpt le_rfl
  have empty (a : ℝ) (ha : p ≤ a) (hat : a ≤ t) (hz : events b a t = ∅) :
      F t - F a = (∑ e ∈ events b a t, J e) + ∫ s in a..t, G s := by
    rw [hz,sum_empty,zero_add]
    apply h₀ a ha hat
    intro i h
    exact notMem_empty i (hz ▸ (mem_events b a t i).mpr h)
  intro k
  induction k with
  | zero =>
    intro a ha hat hc
    exact empty a ha hat (card_eq_zero.mp (Nat.eq_zero_of_le_zero hc))
  | succ k ih =>
    intro a ha hat hc
    by_cases hz : events b a t = ∅
    · exact empty a ha hat hz
    obtain ⟨e,he,hmin⟩ := exists_min_image (events b a t) b (nonempty_iff_ne_empty.mpr hz)
    obtain ⟨hae,het⟩ := (mem_events _ _ _ _).mp he
    have eq : events b (b e) t = (events b a t).erase e := by
      ext i
      rw [mem_erase,mem_events]
      exact ⟨fun h => ⟨fun h' => h.1.ne (congrArg b h'.symm),
        (mem_events _ _ _ _).mpr ⟨hae.trans h.1,h.2⟩⟩,
        fun h => ⟨lt_of_le_of_ne (hmin i h.2) (fun hh => h.1 (hb hh.symm)),
          ((mem_events _ _ _ _).mp h.2).2⟩⟩
    have hcard : (events b (b e) t).card ≤ k := by
      rw [eq,card_erase_of_mem he]; omega
    have hR := ih (b e) (ha.trans hae.le) het hcard
    have hL := h₁ a ha e hae het fun i h =>
      h.2.not_ge (hmin i ((mem_events _ _ _ _).mpr ⟨h.1,h.2.le.trans het⟩))
    have sub {u v : ℝ} (hu : p ≤ u) (hv : v ≤ t) (h : u ≤ v) :
        IntervalIntegrable G volume u v := by
      apply hi.mono_set
      rw [Set.uIcc_of_le h,Set.uIcc_of_le hpt]
      exact Set.Icc_subset_Icc hu hv
    rw [← add_sum_erase _ J he,← eq,← intervalIntegral.integral_add_adjacent_intervals
      (sub ha het hae.le) (sub (ha.trans hae.le) le_rfl het)]
    linarith only [hR,hL]

end
end Secretary.Master.History
