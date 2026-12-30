import Secretary.Arrival

open Finset SubmodularSecretary
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ} (f : Objective n)

/-- For each buyer, the cached row contains the scores at the prefix
immediately before that purchase, for all arrivals to date outside the prefix. -/
def Accurate (S A : Items n) (m : Memory n) : Prop :=
  ∀ i ∈ A, (m.rows i).base ⊆ A ∧ i ∉ (m.rows i).base ∧
    ∀ x ∈ S \ (m.rows i).base, (m.rows i).scores x = f (insert x (m.rows i).base)

variable {S A : Items n} {e : Fin n} {m : Memory n}

def answers (m : Memory n) (S A : Items n) (e : Fin n) :=
  (step m S A e).answers S f

theorem current (hs : A ⊆ S) (x : Fin n) (hx : x ∈ S \ A) :
    answers f m S A e x = f (insert x A) := by
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  simp [answers, step, Batch.answers, hx, request, hn, inter_eq_left.mpr (insert_subset hx hs)]

theorem historical (hs : A ⊆ S) (h : Accurate f S A m) {i : Fin n} (hi : i ∈ A) :
    let r := extend m e (answers f m (insert e S) A e) i
    r.base ⊆ A ∧ i ∉ r.base ∧
      ∀ x ∈ (insert e S) \ r.base, r.scores x = f (insert x r.base) := by
  obtain ⟨hb, hn, hv⟩ := h i hi
  refine ⟨hb, hn, ?_⟩
  intro x hx
  obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
  by_cases he : x = e
  · subst x
    have hsub := insert_subset_insert e (hb.trans hs)
    have hi' : i ∈ insert e S := mem_insert_of_mem (hs hi)
    simp [extend, answers, step, Batch.answers, hi', request, hi, inter_eq_left.mpr hsub]
  · have hxs := (mem_insert.mp hx).resolve_left he
    simpa only [extend, Function.update_of_ne he] using hv x (mem_sdiff.mpr ⟨hxs, hnot⟩)

theorem step_record (M : Constraint n) (S A : Items n) (e : Fin n)
    (m : Memory n) (ans : Fin n → ℝ) :
    ∃ t b y, (((step m S A e).next ans).run M S).1 = record m A e t ans b y := by
  simp only [step]
  split
  · exact ⟨_, _, _, rfl⟩
  · rw [Test.run_bind]
    simp only [afterRefresh, Test.run_bind]
    split
    · rw [Test.run_bind]
      dsimp only
      split
      · rw [Test.run_bind]
        dsimp only
        split <;> exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · exact ⟨_, _, _, rfl⟩

theorem accurate_record (hs : A ⊆ S) (h : Accurate f S A m) (he : e ∉ S)
    (t : ℝ) (b : Fin n → ℝ) (y guard : Bool) :
    Accurate f (insert e S) (if y && guard then insert e A else A)
      (record m A e t (answers f m (insert e S) A e) b y).1 := by
  intro i hi
  by_cases hei : i = e
  · subst i
    have hne : e ∉ A := fun h => he (hs h)
    have hy : y = true := by
      split at hi
      next h => exact (Bool.and_eq_true _ _ |>.mp h).1
      next => exact (hne hi).elim
    simp only [record, hy, ite_true, Function.update_self]
    refine ⟨by split <;> simp, hne, fun x hx => current f (hs.trans (subset_insert _ _)) x hx⟩
  · have hiA : i ∈ A := by
      split at hi
      · exact (mem_insert.mp hi).resolve_left hei
      · exact hi
    have hr := historical f (e := e) hs h hiA
    have hsub : A ⊆ (if y && guard then insert e A else A) := by split <;> simp
    have hrow : (record m A e t (answers f m (insert e S) A e) b y).1.rows i =
        extend m e (answers f m (insert e S) A e) i := by
      cases y <;> simp [record, hei]
    rw [hrow]
    exact ⟨hr.1.trans hsub, hr.2⟩

theorem cache (M : Constraint n) (u : (algorithm n).Seed) (l : List (Fin n)) (hl : l.Nodup) :
    let s := (algorithm n).run M f u l
    s.seen = l.toFinset ∧ Accurate f s.seen s.accepted s.memory := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl, fun _ hi => by cases hi⟩
  | append_singleton l e ih =>
    obtain ⟨hl, _, hd⟩ := List.nodup_append.mp hl
    obtain ⟨hseen, hacc⟩ := ih hl
    let s := (algorithm n).run M f u l
    have hsub := ((algorithm n).invariant M f u l).1
    have he : e ∉ s.seen := by
      rw [show s.seen = _ from hseen, List.mem_toFinset]
      exact fun h => hd e h e (by simp) rfl
    dsimp only
    rw [Rule.snoc]
    constructor
    · change insert e s.seen = _
      rw [show s.seen = _ from hseen]
      simp
    · let a := answers f s.memory (insert e s.seen) s.accepted e
      let out := (((step s.memory (insert e s.seen) s.accepted e).next a).run M (insert e s.seen)).1
      change Accurate f (insert e s.seen)
        (if out.2 && M.indep (insert e s.accepted ∩ insert e s.seen)
          then insert e s.accepted else s.accepted) out.1
      obtain ⟨t, b, y, hy⟩ := step_record M (insert e s.seen) s.accepted e s.memory a
      rw [show out = _ from hy]
      exact accurate_record f hsub hacc he t b y _
end
end Secretary.Arrival
