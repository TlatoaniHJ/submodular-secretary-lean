import Secretary.StopPredict

/-! A finite expansion of the calendar into purchase sequences. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (f : Objective n) (P : ℝ → Items n)

def sequences (n k : ℕ) : Finset (Purchases n) := (List.finite_length_le (Fin n) k).toFinset

theorem mem_sequences {r : Purchases n} : r ∈ sequences n k ↔ r.length ≤ k :=
  Set.Finite.mem_toFinset _

def weightAt (l : List Stop) (r u : Purchases n) :=
  predict f P l (fun z => if z = u then 1 else 0) r

theorem weightAt_bounds (l : List Stop) (r u : Purchases n) :
    weightAt f P l r u ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← predict_const f P l r 0]
    apply predict_mono
    intros; split <;> simp
  · rw [← predict_const f P l r 1]
    apply predict_mono
    intros; split <;> simp

theorem weightAt_support {l : List Stop} {r u : Purchases n}
    (h : weightAt f P l r u ≠ 0) : r <:+ u ∧ u.length ≤ r.length + l.length := by
  by_contra he
  apply h
  refine le_antisymm ?_ (weightAt_bounds f P l r u).1
  rw [← predict_const f P l r 0]
  apply predict_mono
  intro v hv hl
  have hne : v ≠ u := by rintro rfl; exact he ⟨hv,hl⟩
  simp [hne]

theorem weightAt_cons (e : Stop) (l : List Stop) (r u : Purchases n) :
    weightAt f P (e :: l) r u = idleWeight f P e r * weightAt f P l r u +
      (∑ i ∈ options f P e r, weightAt f P l (i :: r) u) / e.rank := by
  rw [weightAt,predict]
  rfl

theorem predict_weights (l : List Stop) (V : Purchases n → ℝ) (r : Purchases n)
    (hl : r.length + l.length ≤ k) :
    predict f P l V r = ∑ u ∈ sequences n k, weightAt f P l r u * V u := by
  induction l generalizing r with
  | nil =>
    have hr : r ∈ sequences n k := mem_sequences.mpr (by simpa using hl)
    simp [weightAt,predict,ite_mul,hr]
  | cons e l ih =>
    rw [predict,ih r (by simp at hl;omega)]
    simp only [weightAt_cons,add_mul,sum_add_distrib,mul_assoc,mul_sum]
    congr 1
    have hj (i : Fin n) := ih (i :: r) (by simp at hl ⊢;omega)
    simp only [hj,div_mul_eq_mul_div,Finset.sum_div,Finset.sum_mul]
    exact sum_comm

end
end Secretary.RankStop
