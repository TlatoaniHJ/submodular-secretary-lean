import Secretary.LayerGrid
import Secretary.LocalRow

/-! The random cut instance uses independent row laws, independently of the
target tables. In each row only its highest label is a possible target. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Grid
open _root_.Secretary.Partition.Dyadic
noncomputable section
variable {m k n T : ℕ} {ρ B : ℝ} (G : Grid m k n) (D : Row.Hard k ρ B)

abbrev Samples := ∀ i, Fin (G.r i) → D.Ticket

def rows : Prior (G.Samples D) := Prior.product (fun i => D.law.iid (G.r i))
def winner (x : G.Samples D) (i : Fin m) (u : Fin (G.r i)) := D.best (x i u)
def top (x : G.Samples D) (i : Fin m) (u : Fin (G.r i)) := G.item i u (G.winner D x i u)
def target (x : G.Samples D) (z : G.Index) (v : G.Target z) := G.top D x z.2.1 v
def weight (x : G.Samples D) (z : G.Index) (v : G.Target z) := D.peak (x z.2.1 v)
def price (A : Kernel m) (x : G.Samples D) (z : G.Index) :=
  A z.1 z.2.1 * (G.r z.1 : ℝ)⁻¹ * D.pay (x z.1 z.2.2.1) z.2.2.2

def objective (A : Kernel m) (x : G.Samples D) (y : G.Tables T) : Objective n :=
  Table.graph G.source (G.target D x) (G.price D A x) (G.weight D x) y

def bench (x : G.Samples D) (y : G.Tables T) := G.plan (G.winner D x) (G.exposed y)

theorem price_nn {A : Kernel m} (ha : forward A) (x : G.Samples D) (z : G.Index) :
    0 ≤ G.price D A x z :=
  mul_nonneg (mul_nonneg (ha _ _).1 (inv_nonneg.mpr (Nat.cast_nonneg _))) (D.lower _ _)

theorem points_forward {A : Kernel m} (ha : forward A) (x : G.Samples D)
    (z : G.Index) (hz : G.price D A x z ≠ 0) : z.1 < z.2.1 := by
  by_contra! h
  exact hz (by rw [price,(ha _ _).2 h,zero_mul,zero_mul])

theorem objective_cut {A : Kernel m} (ha : forward A) (x : G.Samples D) (y : G.Tables T) :
    CutSum (G.objective D A x y) :=
  Table.graph_cut _ _ _ _ (G.price_nn D ha x) (fun _ _ => (D.positive _).le) y

theorem bench_legal (x : G.Samples D) (y : G.Tables T) : Feasible G.part (G.bench D x y) :=
  G.plan_legal _ _

theorem bench_avoids {A : Kernel m} (ha : forward A) (x : G.Samples D) (y : G.Tables T)
    (z : G.Index) (hz : G.price D A x z ≠ 0) (q : Fin T) :
    G.target D x z (y z q) ∉ G.bench D x y := by
  intro h
  exact ((G.mem_plan _ _ _ _ _).mp h).1 (G.hit y z (G.points_forward D ha x z hz) q)

def replaceRow (x : G.Samples D) (i : Fin m) (u : Fin (G.r i)) (a : D.Ticket) :
    G.Samples D := Function.update x i (Function.update (x i) u a)

theorem replace_self (x : G.Samples D) (i : Fin m) (u : Fin (G.r i)) (a : D.Ticket) :
    G.replaceRow D x i u a i u = a := by simp [replaceRow]

theorem unchanged (x : G.Samples D) (i : Fin m) (u : Fin (G.r i)) (a : D.Ticket)
    (y : G.Tables T) (hu : u ∉ G.exposed y i) (z : G.Index) (hz : z.1 < z.2.1)
    (q : Fin T) : G.replaceRow D x i u a z.2.1 (y z q) = x z.2.1 (y z q) := by
  suffices ∀ j (v : Fin (G.r j)), v ∈ G.exposed y j →
      G.replaceRow D x i u a j v = x j v from this _ _ (G.hit y z hz q)
  intro j v h
  by_cases hj : j = i
  · subst j
    have hn : v ≠ u := by rintro rfl; exact hu h
    simp [replaceRow,hn]
  · simp [replaceRow,hj]

theorem objective_local {A : Kernel m} (ha : forward A)
    (x : G.Samples D) (y : G.Tables T) (i : Fin m) (u : Fin (G.r i)) (hu : u ∉ G.exposed y i)
    (a b : D.Ticket) (S : Items n)
    (h : ∀ j, G.item i u j ∈ S → D.pay a j = D.pay b j) :
    G.objective D A (G.replaceRow D x i u a) y S =
      G.objective D A (G.replaceRow D x i u b) y S := by
  apply sum_congr rfl
  intro z _
  by_cases hm : G.source z ∈ S
  · rw [ite_eq_left hm,ite_eq_left hm]
    by_cases hz : z.1 < z.2.1
    · congr 1
      · obtain ⟨j,l,v,d⟩ := z
        change G.item j v d ∈ S at hm
        by_cases hj : j = i
        · subst j
          by_cases hv : v = u
          · subst v
            simp only [price,replace_self,h d hm]
          · simp [price,replaceRow,hv]
        · simp [price,replaceRow,hj]
      · unfold Prior.empirical
        congr 1
        apply sum_congr rfl
        intro q _
        simp only [target,top,winner,weight,G.unchanged D x i u a y hu z hz q,
          G.unchanged D x i u b y hu z hz q]
    · simp [price,(ha _ _).2 (le_of_not_gt hz)]
  · rw [ite_eq_right hm,ite_eq_right hm]
end
end Secretary.Partition.Grid
