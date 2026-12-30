import Secretary.Scan
import Secretary.Accounting

/-! The stored-birth arrival rule of §3. A row is indexed by its buyer.
The accepted set itself identifies the rows in use. -/
open Finset MeasureTheory
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ}

/-- The first component indexes the arriving label (or private clock number).
For each label there are n refresh uniforms, a clock, a proposal and a coin. -/
abbrev Tape (n : ℕ) := Fin n × (Fin n ⊕ Fin 3) → ℝ

def law (n : ℕ) : Measure (Tape n) :=
  Measure.pi (fun _ => volume.restrict (Set.Icc (0 : ℝ) 1))

theorem law_probability (n : ℕ) : IsProbabilityMeasure (law n) := by
  let : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  unfold law
  infer_instance

def cutoff : ℝ := 1 / Real.exp 1

structure Row (n : ℕ) where
  time : ℝ
  base : Items n
  scores : Fin n → ℝ

structure Memory (n : ℕ) where
  tape : Tape n
  clocks : List ℝ
  lastTime : ℝ
  birth : Fin n → ℝ
  rows : Fin n → Row n

def init (u : Tape n) (_ : ℝ) : Memory n :=
  ⟨u, ((List.finRange n).map fun x => u (x, .inr 0)).mergeSort (· ≤ ·),
    cutoff, fun _ => 0, fun _ => ⟨0, ∅, fun _ => 0⟩⟩

/-- One new value per old buyer and one per unaccepted arrival. At the
instant of acceptance the new row can be saved directly from this batch. -/
def request (m : Memory n) (A : Items n) (e i : Fin n) : Items n :=
  if i ∈ A then insert e (m.rows i).base else insert i A

def extend (m : Memory n) (e : Fin n) (ans : Fin n → ℝ) (i : Fin n) : Row n :=
  { m.rows i with scores := Function.update (m.rows i).scores e (ans i) }

def checkRows (rows : Fin n → Row n) (S : Items n) (birth : Fin n → ℝ) :
    List (Fin n) → Test n Bool
  | [] => .done true
  | i::is =>
    let r := rows i
    let visible := S.filter fun x => birth x ≤ r.time
    (nominees r.base visible r.scores).bind fun G =>
      if i ∈ G then checkRows rows S birth is else .done false

def refresh (m : Memory n) (e : Fin n) (t : ℝ) (G : Items n) (x : Fin n) : ℝ :=
  let w := t * m.tape (e, .inl x)
  if x ∈ G ∧ m.lastTime < w then w else m.birth x

def record (m : Memory n) (A : Items n) (e : Fin n) (t : ℝ)
    (ans birth : Fin n → ℝ) (yes : Bool) : Memory n × Bool :=
  (⟨m.tape, m.clocks.tail, max cutoff t, birth,
    if yes then Function.update (extend m e ans) e ⟨t, A, ans⟩
    else extend m e ans⟩, yes)

/-- Test the new nominee and every old buyer on the proposed calendar.
The last scan finds the first spanning time by two tests per old item. -/
def afterRefresh (m : Memory n) (S A : Items n) (e : Fin n) (t : ℝ)
    (ans birth : Fin n → ℝ) : Test n (Memory n × Bool) :=
  let rejected := record m A e t ans (Function.update birth e t) false
  let β := t * m.tape (e, .inr 1)
  let proposed := Function.update birth e β
  (nominees A S ans).bind fun G =>
    if e ∈ G then
      (checkRows (extend m e ans) S proposed A.toList).bind fun ok =>
        if ok then
          (spanTime e birth t (ordered (S.erase e) (-birth)) ∅).bind fun σ =>
            if m.tape (e, .inr 2) ≤ max cutoff β / max (max cutoff β) σ
            then .done (record m A e t ans proposed true) else .done rejected
        else .done rejected
    else .done rejected

def step (m : Memory n) (S A : Items n) (e : Fin n) : Batch n (Memory n × Bool) :=
  ⟨S, request m A e, fun ans =>
    let t := m.clocks.headD 1
    if t ≤ cutoff then
      .done (record m A e t ans (Function.update m.birth e t) false)
    else
      (nominees A (S.erase e) ans).bind fun G =>
        afterRefresh m S A e t ans (refresh m e t G)⟩

def algorithm (n : ℕ) : Rule n where
  Seed := Tape n
  ms := inferInstance
  law := law n
  probability := law_probability n
  Memory := Memory n
  initial := init
  step := step

variable (M : Constraint n) (S : Items n)

theorem rows_cost (rows : Fin n → Row n) (birth : Fin n → ℝ) (l : List (Fin n)) :
    ((checkRows rows S birth l).run M S).2 ≤ n * l.length := by
  induction l with
  | nil => simp [checkRows, Test.run]
  | cons i is ih =>
    rw [checkRows, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    apply Test.cost M S (nominees_cost M S _ _ _)
    intro G
    split
    · exact ih
    · simp [Test.run]

theorem after_cost (m : Memory n) (A : Items n) (e : Fin n) (t : ℝ)
    (ans birth : Fin n → ℝ) :
    ((afterRefresh m S A e t ans birth).run M S).2 ≤ n + (n*n + 2*n) := by
  unfold afterRefresh
  apply Test.cost M S (nominees_cost M S _ _ _)
  intro G
  split
  · apply Test.cost
    · refine (rows_cost M S _ _ _).trans (Nat.mul_le_mul_left _ ?_)
      rw [length_toList]
      exact (card_le_univ _).trans (by simp)
    intro ok
    split
    · rw [Test.run_bind]
      dsimp only
      split <;> simp only [Test.run, Nat.add_zero] <;>
        exact (span_cost M S _ _ _ _ _).trans (Nat.mul_le_mul_left 2
          (by rw [ordered_length]; exact (card_le_univ _).trans (by simp)))
    · simp [Test.run]
  · simp [Test.run]

theorem step_cost (m : Memory n) (A : Items n) (e : Fin n) (ans : Fin n → ℝ) :
    (((step m S A e).next ans).run M S).2 ≤ n*n + 4*n := by
  simp only [step]
  split
  · simp [Test.run]
  · exact (Test.cost M S (nominees_cost M S _ _ _)
      (fun G => after_cost M S m A e _ ans (refresh m e _ G))).trans (by omega)

theorem resources (n : ℕ) :
    (algorithm n).OnlineFeasible ∧
      (algorithm n).QueryBounds (1 + n * (n+1) / 2) (6 * n^3) :=
  ⟨Rule.online _, Rule.bounds _ fun M m S A e ans => step_cost M S m A e ans⟩

end
end Secretary.Arrival
