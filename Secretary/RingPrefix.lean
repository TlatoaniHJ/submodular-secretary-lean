import Secretary.BornScores

/-! Consistency of the replay at different observation times. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
open scoped Classical
variable {n : ℕ} {s t : ℝ} (z : Seeds n)

def through (s : ℝ) (a : Slot n) := decide (time z a ≤ s)

theorem raw_filter (h : s ≤ t) : (raw t z).filter (through z s) = raw s z := by
  unfold raw
  rw [List.filter_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [points,List.filter_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,through,active,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_Ioc,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨fun hh => ⟨hh.2.1,hh.2.2.1,hh.1⟩,
    fun hh => ⟨hh.2.2,hh.1,hh.2.1,hh.2.2.trans h⟩⟩

theorem filter_insert (s : ℝ) (a : Slot n) (l : List (Slot n)) (hl : l.Pairwise (earlier z)) :
    (l.orderedInsert (earlier z) a).filter (through z s) =
    if time z a ≤ s then (l.filter (through z s)).orderedInsert (earlier z) a
    else l.filter (through z s) := by
  induction l with
  | nil => by_cases ha : time z a ≤ s <;> simp [through,ha]
  | cons b l ih =>
    obtain ⟨hbl,hl'⟩ := List.pairwise_cons.mp hl
    rw [List.orderedInsert_cons]
    by_cases h : earlier z a b
    · rw [ite_eq_left h,List.filter_cons]
      by_cases ha : time z a ≤ s
      · by_cases hb : time z b ≤ s
        · simp [through,ha,hb,List.orderedInsert_cons,h]
        · have hn : l.filter (through z s) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro c hc
            exact fun hh => hb (le_trans (hbl c hc) (of_decide_eq_true hh))
          simp only [List.filter_cons,through,ha,hb,decide_true,decide_false,ite_false,
            ite_true,Bool.false_eq_true]
          rw [hn]
          rfl
      · simp [through,ha]
    · have he : ¬ earlier z a b := h
      rw [ite_eq_right h,List.filter_cons,ih hl']
      by_cases ha : time z a ≤ s
      · have hb := (lt_of_not_ge (show ¬ time z a ≤ time z b from h)).le.trans ha
        simp [through,ha,hb,List.orderedInsert_cons,he]
      · simp [through,ha,List.filter_cons]

theorem filter_sort (s : ℝ) (l : List (Slot n)) :
    (l.insertionSort (earlier z)).filter (through z s) =
      (l.filter (through z s)).insertionSort (earlier z) := by
  have : Std.Total (earlier z) := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Slot n) (earlier z) := ⟨fun _ _ _ h h' => le_trans h h'⟩
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((l.insertionSort (earlier z)).orderedInsert (earlier z) a).filter _ = _
    rw [filter_insert z s a _ (List.pairwise_insertionSort ..),ih,List.filter_cons]
    by_cases h : time z a ≤ s <;> simp only [through,h,decide_true,decide_false,
      Bool.false_eq_true,ite_false,ite_true]
    rfl

theorem filter_prefix (s : ℝ) (l : List (Slot n)) (hl : l.Pairwise (earlier z)) :
    l.filter (through z s) <+: l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a l ih =>
    obtain ⟨h,hl⟩ := List.pairwise_cons.mp hl
    rw [List.filter_cons]
    by_cases ht : time z a ≤ s
    · rw [ite_eq_left (show through z s a = true from decide_eq_true ht)]
      obtain ⟨r,hr⟩ := ih hl
      exact ⟨r,by rw [List.cons_append,hr]⟩
    · have he : l.filter (through z s) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb h' => ht (le_trans (h b hb) (of_decide_eq_true h'))
      rw [ite_eq_right (show ¬ through z s a = true from fun h' => ht (of_decide_eq_true h')),he]
      exact ⟨_,rfl⟩

theorem schedule_prefix (h : s ≤ t) : schedule s z <+: schedule t z := by
  have hh := filter_prefix z s _ (chronological t z)
  rwa [schedule,filter_sort,raw_filter z h] at hh

variable (M : Constraint n) (f : Objective n)

theorem step_grows (a : Slot n) (q : State n) :
    q.2 ⊆ (step M f z q a).2 ∧ f q.2 ≤ f (step M f z q a).2 := by
  unfold step purchase
  split
  · dsimp
    split
    next h => exact ⟨subset_insert _ _,h.le⟩
    exact ⟨Finset.Subset.rfl,le_rfl⟩
  exact ⟨Finset.Subset.rfl,le_rfl⟩

theorem fold_grows (l : List (Slot n)) (q : State n) :
    q.2 ⊆ (l.foldl (step M f z) q).2 ∧ f q.2 ≤ f (l.foldl (step M f z) q).2 := by
  induction l generalizing q with
  | nil => exact ⟨Finset.Subset.rfl,le_rfl⟩
  | cons a l ih =>
    have h := step_grows z M f a q
    have h' := ih (step M f z q a)
    exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem replay_grows (h : s ≤ t) :
    (replay M f s z).2 ⊆ (replay M f t z).2 ∧ reward M f s z ≤ reward M f t z := by
  obtain ⟨l,hl⟩ := schedule_prefix z h
  unfold reward replay
  rw [← hl,List.foldl_append]
  exact fold_grows z M f l _

theorem G_mono : Monotone (G M f) :=
  fun _ _ h => integral_mono (reward_int M f _) (reward_int M f _)
    (fun z => (replay_grows z M f h).2)

variable {f} (d : Fin n → ℝ)

theorem score_le (hf : Submodular f) (i : Fin n) (h : s ≤ t) :
    score M f d t i z ≤ score M f d s i z :=
  min_le_min le_rfl (max_le (le_max_left _ _) (gain_le hf (replay_grows z M f h).1 i))

theorem deleted_anti (hf : Submodular f) : Antitone (deleted M f d) := by
  intro s t h
  exact Finset.sum_le_sum fun i _ => integral_mono (deleted_int M f d t i)
    (deleted_int M f d s i) fun z => score_le _ M d hf i h

theorem V_int (hf : Submodular f) : FiniteInt (V M f d) := by
  have hh : Antitone (fun t => ∑ i, ∫ z, score M f d t i z ∂joint n) := by
    intro s t h
    exact Finset.sum_le_sum fun i _ => integral_mono (score_int M f d t i)
      (score_int M f d s i) fun z => score_le z M d hf i h
  exact (G_mono M f).intervalIntegrable.add hh.intervalIntegrable

theorem offset_int (hf : Submodular f) : FiniteInt (offset M f d) :=
  (V_int M d hf).sub (deleted_anti M d hf).intervalIntegrable

theorem initial_offset (hn : Normalized f) : offset M f d start = 0 := by
  have h (z : Seeds n) : schedule start z = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨_,_,hl,hu⟩ := mem_schedule.mp ha
    exact hl.not_ge hu
  simp [offset,V,deleted,G,score,reward,replay,h]
  exact hn

end
end Secretary.General.Forecast.Rings
