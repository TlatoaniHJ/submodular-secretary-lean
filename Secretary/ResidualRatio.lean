import Secretary.RingBound

/-! Residual monotonicity for any exogenous finite clock schedule.
The interval argument uses only the deleted run, the rank inequalities,
and the independent uniform laws of births and marks. -/
open MeasureTheory SubmodularSecretary
namespace Secretary.Residual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)
variable (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)

include hn hm hf in
theorem compare_prefix (l q : List ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hord : (l ++ q).Pairwise (· ≤ ·)) (hl : ∀ a ∈ l, a ≤ s)
    (hq : ∀ a ∈ q, s ≤ a ∧ a ≤ t) :
    potential M f X V z t (l ++ q) / t ≤ potential M f X V z s l / s := by
  induction q using List.reverseRecOn generalizing t with
  | nil =>
    rw [List.append_nil] at hord ⊢
    exact between_rings M f X V z l hord hl hst hm hf hs ht
  | append_singleton q a ih =>
    rw [← List.append_assoc] at hord ⊢
    obtain ⟨hprev,_,hcross⟩ := List.pairwise_append.mp hord
    have htime : ∀ b ∈ l ++ q, b ≤ a := fun b hb => hcross b hb a (by simp)
    obtain ⟨hsa,hat⟩ := hq a (by simp)
    have ha : 0 < a := hs.trans_le hsa
    have hlast : ∀ b ∈ (l ++ q) ++ [a], b ≤ a := by
      intro b hb
      rcases List.mem_append.mp hb with h|h
      · exact htime b h
      · simp only [List.mem_singleton] at h
        exact h.le
    have h0 := between_rings M f X V z _ hord hlast hat hm hf ha ht
    apply h0.trans
    apply (div_le_div_of_nonneg_right (ring_mean M f X V z hm hf _ hprev a htime hn) ha.le).trans
    exact ih hsa (hat.trans ht) hprev fun b hb =>
      ⟨(hq b (by simp [hb])).1,htime b (List.mem_append_right _ hb)⟩

def rings (l : List ℝ) (s : ℝ) := l.filter fun t => decide (t ≤ s)

theorem rings_split (l : List ℝ) (ho : l.Pairwise (· ≤ ·)) {s t : ℝ} (hst : s ≤ t) :
    ∃ q, rings l t = rings l s ++ q ∧ ∀ a ∈ q, s ≤ a ∧ a ≤ t := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,ho⟩ := List.pairwise_cons.mp ho
    by_cases h : a ≤ s
    · obtain ⟨q,he,hq⟩ := ih ho
      refine ⟨q,?_,hq⟩
      simp [rings,h,h.trans hst] at he ⊢
      exact he
    have he : rings (a :: l) s = [] := by
      rw [rings,List.filter_eq_nil_iff]
      intro b hb
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb with rfl|hb
        · rfl
        · exact ha b hb
      simp [show ¬b ≤ s from fun hbs => h (hab.trans hbs)]
    refine ⟨rings (a :: l) t,by simp [he],?_⟩
    intro b hb
    obtain ⟨hb,hbt⟩ := List.mem_filter.mp hb
    refine ⟨?_,of_decide_eq_true hbt⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (not_le.mp h).le
    · exact (not_le.mp h).le.trans (ha b hb)

include hn hm hf in
theorem fixed_schedule (l : List ℝ) (ho : l.Pairwise (· ≤ ·)) :
    AntitoneOn (fun s => potential M f X V z s (rings l s) / s) (Set.Ioc 0 1) := by
  intro s hs t ht hst
  dsimp only
  obtain ⟨q,he,hq⟩ := rings_split l ho hst
  have hl : ∀ a ∈ rings l s, a ≤ s := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have h' : (rings l s ++ q).Pairwise (· ≤ ·) := by
    rw [← he]
    exact ho.sublist List.filter_sublist
  rw [he]
  exact compare_prefix M f X V z hn hm hf _ q hs.1 hst ht.2 h' hl hq

include hn hm hf in
theorem random_schedule {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (L : Ω → List ℝ)
    (ho : ∀ᵐ ω ∂μ, (L ω).Pairwise (· ≤ ·))
    {p : ℝ} (hp : 0 < p)
    (hi : ∀ s ∈ Set.Icc p 1, Integrable (fun ω => potential M f X V z s (rings (L ω) s)) μ) :
    AntitoneOn (fun s => (∫ ω, potential M f X V z s (rings (L ω) s) ∂μ) / s)
      (Set.Icc p 1) := by
  intro s hs t ht hst
  dsimp only
  rw [← integral_div,← integral_div]
  exact integral_mono_ae ((hi t ht).div_const _) ((hi s hs).div_const _)
    (ho.mono fun ω hω => fixed_schedule M f X V z hn hm hf (L ω) hω
      ⟨hp.trans_le hs.1,hs.2⟩ ⟨hp.trans_le ht.1,ht.2⟩ hst)

end
end Secretary.Residual
