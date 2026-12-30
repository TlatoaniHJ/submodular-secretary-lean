import Secretary.StopKnows

/-! One counted policy. It uses an independent uniform draw indexed by
each arriving label. The entire decision tree sees a table of previous
answers and the queries made at the current step. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


structure Register (n : ℕ) where
  seed : Fin n → ℝ
  log : Purchases n
  table : Objective n

def takeNow (z : Fin n → ℝ) : Prop :=
  r.length < k ∧ z x ≤ acceptProb p f S r x

instance (z : Fin n → ℝ) : Decidable (takeNow p f S r x z) := by
  unfold takeNow
  infer_instance

def action (m : Register n) : QueryTree n (Register n × Bool) :=
  refill m.table (fun g =>
    if takeNow p g S m.log x m.seed then
      refill g (fun h => .pure (⟨m.seed,x :: m.log,h⟩,true))
        (rowQueries (x :: m.log) (insert x S))
    else .pure (⟨m.seed,m.log,g⟩,false)) (columnQueries m.log x)

def treePolicy (p : Plan k) (n : ℕ) : QueryPolicy (Fin n → ℝ) n where
  State := Register n
  initial z a := ⟨z,[],fun _ => a⟩
  step m T _ i := action p (T.erase i) i m

def extend (z : Fin n → ℝ) :=
  if takeNow p f S r x z then x :: r else r

def nextCache (g : Objective n) (z : Fin n → ℝ) :=
  let g' := filled f g (columnQueries r x)
  if takeNow p f S r x z then filled f g' (rowQueries (x :: r) (insert x S)) else g'

def callsNow (z : Fin n → ℝ) :=
  r.length + 1 + if takeNow p f S r x z then (insert x S).card else 0

variable (z : Fin n → ℝ) {g : Objective n}

theorem action_eval (hr : r.toFinset ⊆ S) (h : Knows f g S r) :
    (action p S x ⟨z,r,g⟩).eval (observe f (insert x S) r.toFinset x) =
      ((⟨z,extend p f S r x z,nextCache p f S r x g z⟩,decide (takeNow p f S r x z)),
        callsNow p f S r x z) := by
  let g' := filled f g (columnQueries r x)
  have he : takeNow p g' S r x z ↔ takeNow p f S r x z := by
    unfold takeNow
    rw [acceptProb_local p f S r x (knows_column f S r x h)]
  have hs : (x :: r).toFinset ⊆ insert x S := by
    rw [List.toFinset_cons]; exact insert_subset_insert _ hr
  rw [action,refill_eval f _ _ _ _ _ _ (column_visible S r x hr)]
  by_cases hd : takeNow p f S r x z
  · have hy := he.mpr hd
    unfold g' at hy
    simp only [hy,hd,ite_true,extend,nextCache,callsNow,decide_true]
    rw [refill_eval f _ _ _ _ _ _ (row_visible _ _ hs)]
    simp [QueryTree.eval,columnQueries,rowQueries]
  · have hy := mt he.mp hd
    unfold g' at hy
    simp only [hy,ite_false]
    simp [hd,extend,nextCache,callsNow,QueryTree.eval,columnQueries]

end
end Secretary.RankStop
