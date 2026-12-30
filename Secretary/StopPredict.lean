import Secretary.StopUnpad

/-! Conditional expectation of a test of the purchase sequence.
The list is in reverse order, so each previous state is a suffix. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


abbrev Purchases (n : ℕ) := List (Fin n)

variable (f : Objective n) (P : ℝ → Items n)

def options (e : Stop) (r : Purchases n) := live f r.toFinset (P e.time) e.rank

def idleWeight (e : Stop) (r : Purchases n) :=
  ((e.rank - (options f P e r).card : ℕ) : ℝ) / e.rank

def predict (l : List Stop) (V : Purchases n → ℝ) (r : Purchases n) : ℝ :=
  match l with
  | [] => V r
  | e :: u => idleWeight f P e r * predict u V r +
      (∑ i ∈ options f P e r, predict u V (i :: r)) / e.rank

theorem idleWeight_nonneg (e : Stop) (r : Purchases n) : 0 ≤ idleWeight f P e r := by
  unfold idleWeight
  positivity

theorem predict_step (e : Stop) (l : List Stop) (V : Purchases n → ℝ) (r : Purchases n) :
    predict f P (e :: l) V r = predict f P l V r +
      (∑ i ∈ options f P e r, (predict f P l V (i :: r) - predict f P l V r)) / e.rank := by
  have hp : (0:ℝ) < e.rank := by exact_mod_cast e.pos
  have he : (options f P e r).card ≤ e.rank := live_card _ _ _ _
  rw [predict,idleWeight,Nat.cast_sub he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

theorem predict_value (l : List Stop) (r : Purchases n) :
    predict f P l (fun u => f u.toFinset) r = liveValue f P l r.toFinset := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih =>
    rw [predict_step,liveValue]
    simp only [ih,List.toFinset_cons,options]

theorem predict_append (l u : List Stop) (V : Purchases n → ℝ) (r : Purchases n) :
    predict f P (l ++ u) V r = predict f P l (predict f P u V) r := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append,predict,ih]

theorem predict_mono (l : List Stop) {V W : Purchases n → ℝ} (r : Purchases n)
    (h : ∀ u, r <:+ u → u.length ≤ r.length + l.length → V u ≤ W u) :
    predict f P l V r ≤ predict f P l W r := by
  induction l generalizing r with
  | nil => exact h r (by simp) (by simp)
  | cons e l ih =>
    simp only [predict]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (ih r (fun u hu hl => h u hu (by simp; omega)))
        (idleWeight_nonneg f P e r)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sum_le_sum fun i _ => ih (i :: r) (fun u hu hl =>
      h u ((List.suffix_cons _ _).trans hu) (by simp at hl ⊢; omega))

theorem predict_const (l : List Stop) (r : Purchases n) (c : ℝ) :
    predict f P l (fun _ => c) r = c := by
  induction l generalizing r with
  | nil => rfl
  | cons e l ih => simp [predict_step,ih]

end
end Secretary.RankStop
