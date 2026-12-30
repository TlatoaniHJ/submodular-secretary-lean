import Secretary.ClockOrder
import Secretary.AlignedMemory

/-! Before the cutoff, the actual oracle calls only populate the sample. The initial replay is obtained by hiding all other labels. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (p : Inputs n) (b : Fin n → ℝ)

def execute (l : List (Fin n)) : RunState n :=
  (algorithm n).run M f (pack p) l

theorem execute_more (l : List (Fin n)) (e : Fin n) :
    execute M f p (l ++ [e]) = counted M f (execute M f p l) e :=
  Rule.snoc _ _ _ _ _ _

theorem sample_run (l : List (Fin n)) (h : ∀ i ∈ l, b i ≤ cutoff) (u : List ℝ)
    (hu : clocks p.1 = l.map b ++ u) :
    let s := execute M f p l
    (mem s).tape = pack p ∧ (mem s).clocks = u ∧ (mem s).lastTime = cutoff ∧
      s.accepted = ∅ ∧ s.seen = l.toFinset ∧ ∀ i ∈ s.seen, (mem s).birth i = b i := by
  induction l using List.reverseRecOn generalizing u with
  | nil =>
    rw [List.map_nil,List.nil_append] at hu
    exact ⟨rfl,hu,rfl,rfl,rfl,fun _ hi => by cases hi⟩
  | append_singleton l e ih =>
    let s := execute M f p l
    have hp := h e (by simp)
    simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,
      List.nil_append] at hu
    obtain ⟨ht,hc,hl,ha,hs,hb⟩ := ih (fun i hi => h i (by simp [hi])) (b e :: u) hu
    have he : (mem s).clocks.headD 1 = b e := by rw [hc]; rfl
    have hh := out_sample M f (mem s) s.seen s.accepted e _ he hp
    have hm := counted_mem M f e s
    rw [hh] at hm
    have hy := counted_accept M f e s (by rw [ha]; exact empty_subset _)
    rw [hh] at hy
    rw [execute_more]
    dsimp only
    change (mem (counted M f s e)).tape = _ ∧ _
    rw [hm,counted_seen]
    refine ⟨ht,?_,max_eq_left hp,hy.trans ha,?_,?_⟩
    · change (mem s).clocks.tail = _
      rw [hc]; rfl
    · simp [hs]
    · intro i hi
      change Function.update (mem s).birth e (b e) i = b i
      by_cases hj : i = e
      · simp [hj]
      rw [Function.update_of_ne hj]
      exact hb _ ((mem_insert.mp hi).resolve_left hj)

theorem sample_link (l : List (Fin n)) (hl : l.toFinset = visible b cutoff)
    (u : List ℝ) (hu : clocks p.1 = l.map b ++ u) :
    Linked f p (execute M f p l) (initial b) u := by
  have h (i : Fin n) (hi : i ∈ l) : b i ≤ cutoff :=
    (mem_visible _ _ _).mp (hl ▸ (List.mem_toFinset.mpr hi))
  obtain ⟨ht,hc,hw,ha,hs,hb⟩ := sample_run M f p b l h u hu
  refine ⟨ht,hc,hw,?_,ha.symm,?_,?_,by trivial⟩
  · rw [hs,hl]
    exact visible_stored b (Payments.Weight.pb.trans Payments.Weight.b1) le_rfl
  · intro i hi
    rw [hb _ hi]
    rw [hs] at hi
    exact (ite_eq_left (h i (List.mem_toFinset.mp hi))).symm
  · rw [ha]
    exact fun _ hi => by cases hi

end
end Secretary.Master.History.Online
