import Secretary.Arrival
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The frozen-calendar variant for general submodular objectives.
The algorithm keeps the contracted set of buyers, its positive purchases,
and the externally accepted set separate. Only the interpreter changes the
last of these three sets. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.General
open Arrival
noncomputable section
variable {n : ℕ}

def start : ℝ := 81/200
def freeze : ℝ := 13/20
def horizon (t : ℝ) := min t freeze
def factor (t : ℝ) :=
  if t ≤ freeze then t / start else (freeze / start) * Real.exp ((t - freeze) / freeze)

abbrev Draws (n : ℕ) := Tape n × Tape n × Tape n

def draws (n : ℕ) : Measure (Draws n) := (law n).prod ((law n).prod (law n))

theorem draws_probability (n : ℕ) : IsProbabilityMeasure (draws n) := by
  let := law_probability n
  unfold draws
  infer_instance

structure Data (n : ℕ) where
  coins : Draws n
  clocks : List ℝ
  previous : ℝ
  birth : Fin n → ℝ
  purchases : Items n
  positive : Items n
  first : Option (Fin n)
  emptyValue : ℝ
  positiveValue : ℝ
  rows : Fin n → Row n
  scoreBase : Fin n → Items n

def initial (u : Draws n) (a : ℝ) : Data n :=
  ⟨u,(init u.1 a).clocks,start,fun _ => 0,∅,∅,none,a,0,
    fun _ => ⟨0,∅,fun _ => 0⟩,fun _ => ∅⟩

def request (m : Data n) (e i : Fin n) :=
  if i ∈ m.purchases then insert e (m.scoreBase i) else insert i m.positive

def updated (m : Data n) (e : Fin n) (ans : Fin n → ℝ) (i : Fin n) : Row n :=
  {m.rows i with scores := Function.update (m.rows i).scores e (ans i)}

/-- Before freezing, each current nominee has a single batched refresh. -/
def early (m : Data n) (e : Fin n) (t : ℝ) (G : Items n) (i : Fin n) :=
  let w := horizon t * m.coins.1 (e, .inl i)
  if m.previous < freeze ∧ i ∈ G ∧ m.previous < w then w else m.birth i

def visible (S : Items n) (b : Fin n → ℝ) (t : ℝ) :=
  S.filter (fun i => b i ≤ horizon t)

/-- One exponential race per remaining ring. The winning nominee becomes
invisible, so at most n races can cause an update in a single gap. -/
def late (m : Data n) (S : Items n) (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) :
    List (Fin n) → ℝ → (Fin n → ℝ) → Test n (Fin n → ℝ)
  | [], _, b => .done b
  | j::js, w, b =>
    (nominees m.purchases (visible S b freeze) ans).bind fun G =>
      let u := m.coins.2.1 (e, .inl j)
      let v := m.coins.2.2 (e, .inl j)
      let r := w - Real.log (1-u) * freeze / G.card
      if G.Nonempty ∧ w < r ∧ r < t then
        let x := G.toList.getD (min ⌊v * G.card⌋₊ (G.card - 1)) e
        late m S e t ans js r (Function.update b x r)
      else .done b

def refreshed (m : Data n) (S : Items n) (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) :=
  (nominees m.purchases S ans).bind fun G =>
    let b := early m e t G
    if freeze < t then late m S e t ans (List.finRange n) (max m.previous freeze) b
    else .done b

/-- If the output is still empty the first buyer's historical query gives
f({e}). Once the output is nonempty, submodularity makes every positive
purchase improve the output. This avoids an additional oracle request. -/
def save (m : Data n) (out : Items n) (e : Fin n) (t : ℝ)
    (ans b : Fin n → ℝ) (purchase : Bool) : Data n × Bool :=
  let pos := purchase && decide (m.positiveValue < ans e)
  let yes := pos && decide (out.Nonempty ∨ m.emptyValue < ans (m.first.getD e))
  let r : Row n := ⟨horizon t,m.purchases,ans⟩
  (⟨m.coins,m.clocks.tail,max start t,b,
      if purchase then insert e m.purchases else m.purchases,
      if pos then insert e m.positive else m.positive,
      if purchase then some (m.first.getD e) else m.first,
      m.emptyValue,if pos then ans e else m.positiveValue,
      if purchase then Function.update (updated m e ans) e r else updated m e ans,
      if purchase then Function.update m.scoreBase e m.positive else m.scoreBase⟩,yes)

def tests (m : Data n) (S out : Items n) (e : Fin n) (t : ℝ)
    (ans b : Fin n → ℝ) : Test n (Data n × Bool) :=
  let reject := save m out e t ans (Function.update b e t) false
  let β := horizon t * m.coins.1 (e,.inr 1)
  let proposal := Function.update b e β
  let V := visible (S.erase e) b t
  (nominees m.purchases (insert e V) ans).bind fun G =>
    if e ∈ G then
      (checkRows (updated m e ans) S proposal m.purchases.toList).bind fun ok =>
        if ok then
          (spanTime e b t (ordered V (-b)) ∅).bind fun σ =>
            if m.coins.1 (e,.inr 2) ≤ factor (max start β) / factor (max (max start β) σ)
            then .done (save m out e t ans proposal true) else .done reject
        else .done reject
    else .done reject

def step (m : Data n) (S out : Items n) (e : Fin n) : Batch n (Data n × Bool) :=
  ⟨S,request m e,fun ans =>
    let t := m.clocks.headD 1
    if t ≤ start then .done (save m out e t ans (Function.update m.birth e t) false)
    else (refreshed m (S.erase e) e t ans).bind (tests m S out e t ans)⟩

def algorithm (n : ℕ) : Rule n where
  Seed := Draws n
  ms := inferInstance
  law := draws n
  probability := draws_probability n
  Memory := Data n
  initial := initial
  step := step

variable (M : Constraint n) (seen : Items n)

theorem late_cost (m : Data n) (S : Items n) (e : Fin n) (t : ℝ) (ans : Fin n → ℝ)
    (l : List (Fin n)) (w : ℝ) (b : Fin n → ℝ) :
    ((late m S e t ans l w b).run M seen).2 ≤ n * l.length := by
  induction l generalizing w b with
  | nil => simp [late,Test.run]
  | cons j js ih =>
    rw [late,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm]
    apply Test.cost M seen (nominees_cost M seen _ _ _)
    intro G
    dsimp only
    split
    · exact ih _ _
    · simp [Test.run]

theorem refresh_cost (m : Data n) (S : Items n) (e : Fin n) (t : ℝ) (ans : Fin n → ℝ) :
    ((refreshed m S e t ans).run M seen).2 ≤ n + n*n := by
  unfold refreshed
  apply Test.cost M seen (nominees_cost M seen _ _ _)
  intro G
  split
  · simpa using late_cost M seen m S e t ans (List.finRange n) (max m.previous freeze)
      (early m e t G)
  · simp [Test.run]

theorem tests_cost (m : Data n) (out : Items n) (e : Fin n) (t : ℝ) (ans b : Fin n → ℝ) :
    ((tests m seen out e t ans b).run M seen).2 ≤ n + (n*n + 2*n) := by
  unfold tests
  apply Test.cost M seen (nominees_cost M seen _ _ _)
  intro G
  split
  · apply Test.cost
    · refine (rows_cost M seen _ _ _).trans (Nat.mul_le_mul_left _ ?_)
      rw [length_toList]
      exact (card_le_univ _).trans (by simp)
    intro ok
    split
    · rw [Test.run_bind]
      dsimp only
      split <;> simp only [Test.run,Nat.add_zero] <;>
        exact (span_cost M seen _ _ _ _ _).trans (Nat.mul_le_mul_left 2
          (by rw [ordered_length]; exact (card_le_univ _).trans (by simp)))
    · simp [Test.run]
  · simp [Test.run]

theorem step_cost (m : Data n) (out : Items n) (e : Fin n) (ans : Fin n → ℝ) :
    (((step m seen out e).next ans).run M seen).2 ≤ 2*(n*n)+4*n := by
  simp only [step]
  split
  · simp [Test.run]
  · exact (Test.cost M seen (refresh_cost M seen m (seen.erase e) e _ ans)
      (tests_cost M seen m out e _ ans)).trans (by omega)

theorem resources (n : ℕ) : (algorithm n).OnlineFeasible ∧
    (algorithm n).QueryBounds ((n+1)*(n+2)/2) (7*n^3) := by
  refine ⟨Rule.online _, ?_⟩
  intro N f u π
  unfold Rule.finish
  have h := (algorithm n).costs N f u (2*(n*n)+4*n)
    (fun m s out e a => step_cost N s m out e a) ((List.finRange n).map π)
  rw [List.length_map,List.length_finRange] at h
  refine ⟨?_,h.2.trans ?_⟩
  · have h₁ := h.1
    rw [show (n+1)*(n+2) = 2+n*(n+1)+2*n by ring]
    omega
  · have hn : n ≤ n*n := Nat.le_mul_self n
    nlinarith [Nat.mul_le_mul_left n hn]

end
end Secretary.General
