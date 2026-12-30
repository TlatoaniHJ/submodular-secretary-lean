import Secretary.RingSchedule

/-! Auxiliary purchases at visible clock points. A zero-gain nominee is still
contracted. Scores are evaluated at the set of positive purchases. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
open scoped Classical
variable {n : ℕ}

abbrev State (n : ℕ) := Items n × Items n

def shown (z : Seeds n) (t : ℝ) : Items n :=
  Finset.univ.filter (fun i => (z i).1 ≤ horizon t)

theorem shown_mem {i : Fin n} {z : Seeds n} {t : ℝ} :
    i ∈ shown z t ↔ (z i).1 ≤ horizon t := by
  simp only [shown,Finset.mem_filter,Finset.mem_univ,true_and]

theorem shown_mono (z : Seeds n) : Monotone (shown z) :=
  fun _ _ h _ hx => shown_mem.mpr ((shown_mem.mp hx).trans (horizon_mono h))

theorem shown_meas {t : Seeds n → ℝ} (ht : Measurable t) :
    Measurable (fun z => shown z (t z)) := by
  rw [measurable_finset_iff]
  intro i
  simp only [shown_mem]
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply i
  exact measurableSet_setOfPred.mp (measurableSet_le hm.fst (horizon_meas.comp ht))

variable (M : Constraint n) (f : Objective n)

def choices (S : Items n) (q : State n) :=
  ((Arrival.nominees q.1 S (fun i => f (insert i q.2))).run M S).1

def purchase (S : Items n) (i : Fin n) (q : State n) : State n :=
  if i ∈ choices M f S q then
    (insert i q.1, if f q.2 < f (insert i q.2) then insert i q.2 else q.2)
  else q

def step (z : Seeds n) (q : State n) (a : Slot n) :=
  purchase M f (shown z (time z a)) a.1 q

def replay (s : ℝ) (z : Seeds n) :=
  (schedule s z).foldl (step M f z) (∅,∅)

theorem fold_meas (q : State n) (l : List (Slot n)) :
    Measurable (fun z : Seeds n => l.foldl (step M f z) q) := by
  induction l generalizing q with
  | nil => exact measurable_const
  | cons a l ih =>
    have hp : Measurable (fun z : Seeds n => step M f z q a) :=
      (measurable_of_countable fun S => purchase M f S a.1 q).comp (shown_meas (time_meas a))
    exact along (f:=fun z q => l.foldl (step M f z) q) hp ih

theorem replay_meas (s : ℝ) : Measurable (replay M f s) :=
  along (f:=fun z l => l.foldl (step M f z) (∅,∅)) (schedule_meas s) (fold_meas M f _)

theorem replay_hide {i : Fin n} {s : ℝ} {z : Seeds n} (hi : horizon s < (z i).1) :
    replay M f s (hide i z) = replay M f s z := by
  rw [replay,replay,schedule_hide hi]
  have he (a : Slot n) (ha : a ∈ schedule s z) (q : State n) :
      step M f (hide i z) q a = step M f z q a := by
    have ht : time (hide i z) a = time z a := by simp [time,hide,slot_ne hi ha]
    have hu := horizon_mono (mem_schedule.mp ha).2.2.2
    have hv : horizon (time z a) < 2 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num [freeze])
    have hs : shown (hide i z) (time z a) = shown z (time z a) := by
      ext j
      rw [shown_mem,shown_mem]
      by_cases h : j = i
      · simp [hide,h,hv.not_ge,(hu.trans_lt hi).not_ge]
      · simp [hide,h]
    rw [step,step,ht,hs]
  generalize hl : schedule s z = l
  rw [hl] at he
  clear hl
  generalize ((∅,∅) : State n) = q
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,List.foldl_cons,he a (by simp)]
    apply ih
    exact fun b hb => he b (List.mem_cons_of_mem _ hb)

def Valid (q : State n) : Prop := q.2 ⊆ q.1 ∧ M.indep q.1 = true

theorem purchase_valid {q : State n} {S : Items n} (h : Valid M q) (hs : q.1 ⊆ S) (i : Fin n) :
    Valid M (purchase M f S i q) ∧ (purchase M f S i q).1 ⊆ insert i q.1 := by
  unfold purchase
  split
  next hi =>
    have ho := (Arrival.nominee_basis M S q.1 S (fun j => f (insert j q.2))
      hs Finset.Subset.rfl h.2).2.1.2.1
    have hn : M.indep (insert i q.1) = true :=
      M.hereditary (insert_subset (mem_union_right _ hi) subset_union_left) ho
    refine ⟨⟨?_,hn⟩,Finset.Subset.rfl⟩
    dsimp
    split
    · exact insert_subset_insert i h.1
    · exact h.1.trans (subset_insert _ _)
  exact ⟨h,subset_insert _ _⟩

theorem fold_valid {z : Seeds n} {l : List (Slot n)} {q : State n} {K : Items n}
    (ho : l.Pairwise (earlier z)) (hq : Valid M q) (hk : q.1 ⊆ K)
    (h : ∀ a ∈ l, q.1 ⊆ shown z (time z a) ∧ a.1 ∈ shown z (time z a) ∧ a.1 ∈ K) :
    Valid M (l.foldl (step M f z) q) ∧ (l.foldl (step M f z) q).1 ⊆ K := by
  induction l generalizing q with
  | nil => exact ⟨hq,hk⟩
  | cons a l ih =>
    obtain ⟨hh,hl⟩ := List.pairwise_cons.mp ho
    obtain ⟨hs,ha,hk'⟩ := h a (by simp)
    obtain ⟨hp,hu⟩ := purchase_valid M f hq hs a.1
    apply ih hl hp (hu.trans (insert_subset hk' hk))
    intro b hb
    obtain ⟨hb',ht⟩ := h b (List.mem_cons_of_mem _ hb)
    exact ⟨hu.trans (insert_subset (shown_mono z (hh b hb) ha) hb'),ht⟩

theorem replay_valid (s : ℝ) (z : Seeds n) :
    Valid M (replay M f s z) ∧ (replay M f s z).1 ⊆ shown z s := by
  apply fold_valid M f (chronological s z) ⟨Finset.Subset.rfl,M.empty⟩ (Finset.empty_subset _)
  intro a ha
  obtain ⟨_,hb,_,ht⟩ := mem_schedule.mp ha
  exact ⟨Finset.empty_subset _,shown_mem.mpr hb,shown_mem.mpr (hb.trans (horizon_mono ht))⟩

theorem replay_draw {s y : ℝ} (hy : horizon s ≤ y) (z : Seeds n) (O : Items n) :
    (replay M f s z).2 ⊆ draw O y s z := by
  apply (replay_valid M f s z).1.1.trans
  refine (fold_valid M f (K:=draw O y s z) (q:=(∅,∅)) (chronological s z)
    ⟨Finset.Subset.rfl,M.empty⟩ (Finset.empty_subset _) ?_).2
  intro a ha
  obtain ⟨hj,hb,hc⟩ := mem_schedule.mp ha
  refine ⟨Finset.empty_subset _,shown_mem.mpr hb,mem_draw.mpr ?_⟩
  by_cases h : a.1 ∈ O
  · exact Or.inl ⟨h,hb.trans ((horizon_mono hc.2).trans hy)⟩
  exact Or.inr ⟨h,fun he => he a.2 hj ⟨hb,hc⟩⟩

end
end Secretary.General.Forecast.Rings
