import Secretary.MatroidModel
open Finset
namespace Secretary
namespace Test
variable {n : ℕ} {α β : Type}

def bind (p : Test n α) (k : α → Test n β) : Test n β :=
  match p with
  | .done a => k a
  | .ask S next => .ask S (fun b => bind (next b) k)

theorem run_bind (M : Constraint n) (S : Items n) (p : Test n α) (k : α → Test n β) :
    (p.bind k).run M S =
      let u := p.run M S
      let v := (k u.1).run M S
      (v.1, u.2 + v.2) := by
  induction p with
  | done => simp [bind, run]
  | ask _ _ ih => simp [bind, run, ih, Nat.add_right_comm]

theorem cost (M : Constraint n) (S : Items n) {p : Test n α} {k : α → Test n β}
    {a b : ℕ} (hp : (p.run M S).2 ≤ a) (hk : ∀ x, ((k x).run M S).2 ≤ b) :
    ((p.bind k).run M S).2 ≤ a + b := by
  rw [run_bind]
  exact Nat.add_le_add hp (hk _)
end Test

namespace Arrival
noncomputable section
variable {n : ℕ}

/-- Accumulate a greedy extension of A, including zero scores. -/
def scan (A : Items n) : List (Fin n) → Items n → Test n (Items n)
  | [], G => .done G
  | x::xs, G => .ask (insert x (A ∪ G)) fun yes =>
    scan A xs (if yes then insert x G else G)

/-- Ties must use the *same* order in every reconstructed prefix.
Subtracting f(A) from all scores would not affect this order. -/
def ordered (S : Items n) (v : Fin n → ℝ) : List (Fin n) :=
  S.toList.mergeSort fun i j => decide (v j < v i ∨ (v i = v j ∧ i ≤ j))

def nominees (A S : Items n) (v : Fin n → ℝ) :=
  scan A (ordered (S \ A) v) ∅

/-- Scan in birth order, maintaining a basis B. The first failed extension
by e determines the spanning time, with fallback t. The caller has already
tested e for nomination, so e is a nonloop. -/
def spanTime (e : Fin n) (birth : Fin n → ℝ) (t : ℝ) :
    List (Fin n) → Items n → Test n ℝ
  | [], _ => .done t
  | x::xs, B => .ask (insert x B) fun add =>
    let B' := if add then insert x B else B
    .ask (insert e B') fun free =>
      if free then spanTime e birth t xs B' else .done (birth x)

variable (M : Constraint n) (seen : Items n)

theorem scan_cost (A : Items n) (l : List (Fin n)) (G : Items n) :
    ((scan A l G).run M seen).2 = l.length := by
  induction l generalizing G with
  | nil => rfl
  | cons _ _ ih => simp only [scan, Test.run, ih, List.length_cons]

theorem ordered_length (S : Items n) (v : Fin n → ℝ) :
    (ordered S v).length = S.card := by simp [ordered]

theorem nominees_cost (A S : Items n) (v : Fin n → ℝ) :
    ((nominees A S v).run M seen).2 ≤ n := by
  rw [nominees, scan_cost, ordered_length]
  exact (card_le_univ _).trans (by simp)

theorem span_cost (e : Fin n) (birth : Fin n → ℝ) (t : ℝ)
    (l : List (Fin n)) (B : Items n) :
    ((spanTime e birth t l B).run M seen).2 ≤ 2 * l.length := by
  induction l generalizing B with
  | nil => simp [spanTime, Test.run]
  | cons x xs ih =>
    simp only [spanTime, Test.run, List.length_cons]
    have bound (C : Items n) :
        ((if M.indep (insert e C ∩ seen) then spanTime e birth t xs C
          else Test.done (birth x)).run M seen).2 + 1 + 1 ≤ 2 * (xs.length + 1) := by
      split
      · have := ih C
        omega
      · simp [Test.run]
    exact bound _

theorem scan_indep (A : Items n) (l : List (Fin n)) (G : Items n)
    (hA : M.indep (A ∪ G) = true) (hs : A ∪ G ⊆ seen)
    (hl : ∀ x ∈ l, x ∈ seen) :
    M.indep (A ∪ ((scan A l G).run M seen).1) = true := by
  induction l generalizing G with
  | nil => exact hA
  | cons x xs ih =>
    have hx := hl x (by simp)
    have ht : ∀ y ∈ xs, y ∈ seen := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hi := insert_subset hx hs
    simp only [scan, Test.run, inter_eq_left.mpr hi]
    split
    next yes => exact ih _ (by rw [union_insert]; exact yes) (by rw [union_insert]; exact hi) ht
    next => exact ih G hA hs ht
end
end Arrival
end Secretary
