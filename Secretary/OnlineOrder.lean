import Secretary.OnlineTrack

/-! Sort the post-sample arrivals. Every processed prefix carries precisely the visible labels of the external calendar. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (r : Rows n)

def sequence (t : ℝ) := ordered (events b cutoff t) (-b)

def played (t : ℝ) := runList M f b r (sequence b t) (initial b)

theorem sequence_mem (t : ℝ) (e : Fin n) :
    e ∈ sequence b t ↔ cutoff < b e ∧ b e ≤ t := by
  rw [sequence,ordered_mem,mem_events]

theorem sequence_lt (hb : Function.Injective b) (t : ℝ) :
    (sequence b t).Pairwise (fun i j => b i < b j) := by
  unfold sequence
  apply ((ordered_pairwise _ _).and (ordered_nodup _ _)).imp
  intro i j h
  rcases h with ⟨h|h,hne⟩
  · simpa using h
  · exact False.elim (hne (hb (neg_inj.mp h.1)))

theorem list_valid (hr : ∀ i, Good (r i)) {t : ℝ} (ht : t ≤ 1)
    (l : List (Fin n)) (ho : l.Pairwise (fun i j => b i < b j))
    {z : Snapshot n} (hz : Valid M z) (hs : z.last ≤ t)
    (hl : ∀ i ∈ l, z.last < b i ∧ b i ≤ t ∧ i ∉ visible z.birth z.last) :
    let y := runList M f b r l z
    Valid M y ∧ y.last ≤ t ∧ visible y.birth y.last = visible z.birth z.last ∪ l.toFinset := by
  induction l generalizing z with
  | nil => simpa [runList] using And.intro hz hs
  | cons i l ih =>
    obtain ⟨hi,hit,hiv⟩ := hl i (by simp)
    obtain ⟨ho,hl'⟩ := List.pairwise_cons.mp ho
    obtain ⟨ha,hb,hc⟩ := advance_valid M f hz ⟨hi.le,hit.trans ht⟩ hiv (hr i)
    have hd := ih hl' ha (hb.trans_le hit) (by
      intro j hj
      rw [hb,hc]
      have hne : j ≠ i := fun h => (ho j hj).ne (congrArg b h.symm)
      obtain ⟨_,hj',hjv⟩ := hl j (List.mem_cons_of_mem _ hj)
      exact ⟨ho j hj,hj',by simp [hne,hjv]⟩)
    refine ⟨hd.1,hd.2.1,hd.2.2.trans ?_⟩
    rw [hb,hc]
    ext j
    simp only [List.toFinset_cons,mem_union,mem_insert]
    tauto

theorem prefix_valid (hb : Function.Injective b) (hr : ∀ i, Good (r i))
    {t : ℝ} (ht : t ∈ Set.Icc cutoff 1) :
    let z := played M f b r t
    Valid M z ∧ z.last ≤ t ∧ visible z.birth z.last = visible b t := by
  have hx : visible (initial b).birth (initial b).last = visible b cutoff :=
    visible_stored b (Payments.Weight.pb.trans Payments.Weight.b1) le_rfl
  have hh := list_valid M f b r hr ht.2 _ (sequence_lt b hb t)
    (initial_valid M b) ht.1 (by
      intro i hi
      obtain ⟨h₁,h₂⟩ := (sequence_mem b t i).mp hi
      exact ⟨h₁,h₂,by rw [hx,mem_visible]; exact h₁.not_ge⟩)
  refine ⟨hh.1,hh.2.1,hh.2.2.trans ?_⟩
  rw [hx]
  ext i
  simp only [mem_union,mem_visible,List.mem_toFinset,sequence_mem]
  grind

end
end Secretary.Master.History.Online
