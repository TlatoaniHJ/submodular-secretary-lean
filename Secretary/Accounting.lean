import Secretary.MatroidModel

namespace Secretary.Rule
open Finset SubmodularSecretary
variable {n : ℕ} (R : Rule n) (M : Constraint n) (f : Objective n) (ω : R.Seed)

theorem snoc (l : List (Fin n)) (e : Fin n) :
    R.run M f ω (l ++ [e]) = R.advance M f (R.run M f ω l) e := by
  simp [run]

theorem invariant (l : List (Fin n)) :
    (R.run M f ω l).accepted ⊆ (R.run M f ω l).seen ∧
    M.indep (R.run M f ω l).accepted = true ∧
    (R.run M f ω l).seen.card ≤ l.length := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨Subset.rfl, M.empty, le_rfl⟩
  | append_singleton l e ih =>
    rw [snoc, List.length_append, List.length_singleton]
    obtain ⟨hs, hi, hc⟩ := ih
    have h := insert_subset_insert e hs
    simp only [advance, inter_eq_left.mpr h, Bool.and_eq_true]
    split
    next yes => exact ⟨h, yes.2, (card_insert_le _ _).trans (Nat.succ_le_succ hc)⟩
    next => exact ⟨hs.trans (subset_insert _ _), hi,
      (card_insert_le _ _).trans (Nat.succ_le_succ hc)⟩

theorem online : R.OnlineFeasible := by
  intro M f ω l
  refine ⟨(R.invariant M f ω l).2.1, ?_⟩
  intro e
  rw [snoc]
  simp only [advance]
  split <;> simp

/-- An induction on actual executions. The batch size is at most the
prefix length, so even repeated requests are charged. -/
theorem costs (B : ℕ) (hB : ∀ (s : R.Memory) seen A e ans,
    (((R.step s seen A e).next ans).run M seen).2 ≤ B) (l : List (Fin n)) :
    2 * (R.run M f ω l).values ≤ 2 + l.length * (l.length + 1) ∧
    (R.run M f ω l).tests ≤ l.length * (B + 1) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨by simp [run], by simp [run]⟩
  | append_singleton l e ih =>
    rw [snoc, List.length_append, List.length_singleton]
    let s := R.run M f ω l
    let seen := insert e s.seen
    let b := R.step s.memory seen s.accepted e
    have hv : (b.indices ∩ seen).card ≤ l.length + 1 :=
      (card_le_card inter_subset_right).trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ (R.invariant M f ω l).2.2))
    have hi := hB s.memory seen s.accepted e (b.answers seen f)
    constructor
    · change 2 * (s.values + (b.indices ∩ seen).card) ≤ _
      nlinarith [show 2 * s.values ≤ _ from ih.1]
    · change s.tests + ((b.next (b.answers seen f)).run M seen).2 + 1 ≤ _
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.add_le_add ih.2 hi) 1 |>.trans
        (by omega)

theorem bounds (hB : ∀ M (s : R.Memory) seen A e ans,
    (((R.step s seen A e).next ans).run M seen).2 ≤ n*n + 4*n) :
    R.QueryBounds (1 + n * (n+1) / 2) (6 * n^3) := by
  intro M f ω π
  unfold finish
  have h := R.costs M f ω _ (hB M) ((List.finRange n).map π)
  rw [List.length_map, List.length_finRange] at h
  refine ⟨by omega, h.2.trans ?_⟩
  have hn : n ≤ n*n := Nat.le_mul_self n
  nlinarith [Nat.mul_le_mul_left n hn]

end Secretary.Rule
