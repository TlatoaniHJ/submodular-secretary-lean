import Secretary.StopTransfer
import Secretary.BudgetWitness

/-! The cache update is a finite sequence of actual prefix oracle
queries. Its evaluation and cost hold for arbitrary continuations. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK


def refill {α : Type} (g : Objective n) (next : Objective n → QueryTree n α) :
    List (Items n) → QueryTree n α
  | [] => next g
  | A :: l => .ask A fun v => refill (Function.update g A v) next l

def filled (f g : Objective n) (l : List (Items n)) : Objective n :=
  fun A => if A ∈ l then f A else g A

theorem filled_cons (g : Objective n) (A : Items n) (l : List (Items n)) :
    filled f (Function.update g A (f A)) l = filled f g (A :: l) := by
  ext T
  by_cases h : T = A
  · subst T; simp [filled]
  · simp [filled,h]

def observe (T A : Items n) (i : Fin n) : SubmodularSecretary.Observation n := ⟨T,A,i,fun U => f U.val⟩

theorem refill_eval {α : Type} (g : Objective n) (next : Objective n → QueryTree n α)
    (l : List (Items n)) (A : Items n) (h : ∀ T ∈ l, T ⊆ S) :
    (refill g next l).eval (observe f S A x) =
      let q := (next (filled f g l)).eval (observe f S A x)
      (q.1,l.length + q.2) := by
  induction l generalizing g with
  | nil =>
    have he : filled f g [] = g := by ext; simp [filled]
    simp [refill,he]
  | cons T l ih =>
    have he : (observe f S A x).value T = f T := by
      change f (T ∩ S) = _
      rw [inter_eq_left.mpr (h T (by simp))]
    simp only [refill,QueryTree.eval,he,ih _ (fun U hu => h U (by simp [hu])),
      filled_cons,List.length_cons]
    congr 1
    omega

def columnQueries (r : Purchases n) (x : Fin n) :=
  r.tails.map (fun v => insert x v.toFinset)

def rowQueries (r : Purchases n) (S : Items n) :=
  S.toList.map (fun i => insert i r.toFinset)

theorem column_visible (hr : r.toFinset ⊆ S) :
    ∀ T ∈ columnQueries r x, T ⊆ insert x S := by
  intro T ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
  apply insert_subset_insert
  intro i hi
  exact hr (List.mem_toFinset.mpr (((List.mem_tails _ _).mp hv).subset
    (List.mem_toFinset.mp hi)))

theorem row_visible (hr : r.toFinset ⊆ S) :
    ∀ T ∈ rowQueries r S, T ⊆ S := by
  intro T ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  exact insert_subset (mem_toList.mp hi) hr

end
end Secretary.RankStop
