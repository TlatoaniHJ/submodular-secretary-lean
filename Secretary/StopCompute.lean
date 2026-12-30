import Secretary.StopInteger

/-! Compute a cell in linear time in the truncation order. Store
the current term and partial sum, tabulating both after each step. -/
open Finset
namespace Secretary.RankStop

section
variable {I : Type} {S : ℕ}

def tabulate {m : ℕ} (g : Fin m → ℕ) : Fin m → ℕ :=
  let v := Vector.ofFn g
  fun i => v.get i

theorem tabulate_eq {m : ℕ} (g : Fin m → ℕ) : tabulate g = g :=
  funext (Vector.get_ofFn g)

variable (pack F : (I → ℕ) → I → ℕ) (x : I → ℕ) (Q τ : ℕ)

def partialSum : ℕ → (I → ℕ) × (I → ℕ)
  | 0 => (x,x)
  | j+1 =>
    let (u,v) := partialSum j
    let y := F u
    let z := pack (fun i => y i * τ / (Q * (j+1)))
    (z,pack (fun i => v i + z i))

theorem partialSum_eq (hp : ∀ y, pack y = y) (r : ℕ) :
    partialSum pack F x Q τ r = (term F x Q τ r, total F x Q τ r) := by
  induction r with
  | zero =>
    simp [partialSum,term]
    ext i
    simp [term,total]
  | succ r ih =>
    rw [partialSum,ih]
    simp only [hp,Prod.mk.injEq]
    refine ⟨rfl,?_⟩
    ext i
    rw [total,total,sum_range_succ _ (r+1)]
    rfl

def computeCell (A B R r : ℕ) :=
  let v := (partialSum pack F x Q (duration Q A B) r).2
  let d := decay Q A B R
  pack (fun i => v i * d / Q)

theorem computeCell_eq (hp : ∀ y, pack y = y) (A B R r : ℕ) :
    computeCell pack F x Q A B R r = integerCell F x Q A B R r := by
  unfold computeCell
  rw [partialSum_eq pack F x Q _ hp]
  exact hp _


end
end Secretary.RankStop
