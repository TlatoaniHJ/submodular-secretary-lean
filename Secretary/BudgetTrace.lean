import SubmodularSecretary.Record
import SubmodularSecretary.Cardinality

/-! Convert an adaptive query tree to the prefix-restricted interpreter.
The length of the actual call trace agrees with the tree counter,
including the initial empty-set query. -/
open SubmodularSecretary Finset MeasureTheory
namespace Secretary.Budget
noncomputable section
open GeneralEveryK
variable {n : ℕ} {Ω α : Type}

def traceTree (S : Finset (Fin n)) (g : α → ℕ → Ω) :
    QueryTree n α → Beyond.OracleProgram n S Ω
  | .pure a => .done (g a 0)
  | .ask T next => .query ⟨T ∩ S,inter_subset_right⟩
      (fun x => traceTree S (fun a j => g a (j+1)) (next x))

theorem traceTree_eval (o : Observation n) (g : α → ℕ → Ω) (t : QueryTree n α) :
    (traceTree o.seen g t).eval o.oracle = g (t.eval o).1 (t.eval o).2 := by
  induction t generalizing g with
  | pure => rfl
  | ask T next ih =>
    simp only [traceTree,Beyond.OracleProgram.eval,QueryTree.eval,Observation.value,ih]

theorem traceTree_length (S A : Finset (Fin n)) (e : Fin n) (f : Objective n) (g : α → ℕ → Ω)
    (t : QueryTree n α) :
    ((traceTree S g t).run f).2.length = (t.eval ⟨S,A,e,fun U => f U.val⟩).2 := by
  induction t generalizing g with
  | pure => rfl
  | ask T next ih =>
    simp only [traceTree,Beyond.OracleProgram.run,List.length_cons,QueryTree.eval,
      Observation.value,ih]

def traced (P : QueryPolicy Ω n) : Beyond.QueryPolicy Ω n where
  State := P.State × ℕ
  initial := fun seed b => (P.initial seed b,1)
  step := fun s S A e => traceTree S (fun r j => ((r.1,s.2+j),r.2)) (P.step s.1 S A e)

theorem traced_policy (P : QueryPolicy Ω n) : (traced P).toPolicy = P.compile := by
  unfold Beyond.QueryPolicy.toPolicy traced QueryPolicy.compile
  congr 1
  funext s o
  exact traceTree_eval o _ _

theorem trace_count (P : QueryPolicy Ω n) (k : ℕ) (f : Objective n)
    (seed : Ω) (π : Equiv.Perm (Fin n)) :
    Beyond.queryCount (traced P) k f seed π = P.queries k f seed π := by
  have hc (l : List (Fin n)) (s : Beyond.QueryState (traced P))
      (hs : s.calls.length = s.core.memory.2) :
      (l.foldl (Beyond.queryAdvance (traced P) k f) s).calls.length =
        (l.foldl (Beyond.queryAdvance (traced P) k f) s).core.memory.2 := by
    induction l generalizing s with
    | nil => exact hs
    | cons e l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Beyond.queryAdvance,traced,List.length_append,hs,
        traceTree_length _ s.core.accepted e]
      rw [Beyond.OracleProgram.run_value]
      exact congrArg Prod.snd (congrArg Prod.fst (traceTree_eval
        ⟨insert e s.core.seen,s.core.accepted,e,fun T => f T.val⟩
        (fun (r : P.State × Bool) j => ((r.1,s.core.memory.2+j),r.2))
        (P.step s.core.memory.1 (insert e s.core.seen) s.core.accepted e))).symm
  unfold Beyond.queryCount QueryPolicy.queries
  refine (hc _ _ rfl).trans ?_
  rw [Beyond.queryFold_core]
  have he : (traced P).toPolicy.step = P.compile.step := by
    funext s o
    exact traceTree_eval o _ _
  let result := fun step : P.State × ℕ → Observation n → (P.State × ℕ) × Bool =>
    (runList (Ω:=Ω) ⟨P.State × ℕ,fun z b => (P.initial z b,1),step⟩ k f seed
      ((List.finRange n).map π)).memory.2
  exact congrArg result he

end
end Secretary.Budget
