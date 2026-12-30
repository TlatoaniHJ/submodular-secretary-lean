import Secretary.StopMixed

/-! Expand the arrival term against the conditional distribution of
the ordered list of earlier purchases. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


variable (b : Fin n → ℝ) (V : Potential n)

def projection (l : List Stop) (A : Items n) := predict f (visible b) l (V A) []

def labelBill (w : Events ℝ) :=
  if (visible b (b x)).erase x = S then
    weightAt f (visible b) (pathAt p (b x) w) [] r else 0

theorem labelBill_bounds (w : Events ℝ) :
    labelBill p f S r x b w ∈ Set.Icc (0:ℝ) 1 := by
  unfold labelBill
  split
  · exact weightAt_bounds _ _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem labelBill_meas {Ω : Type} [MeasurableSpace Ω] {B : Ω → Fin n → ℝ}
    {W : Ω → Events ℝ} (hb : Measurable B) (hw : Measurable W) :
    Measurable (fun ω => labelBill p f S r x (B ω) (W ω)) :=
  Measurable.ite (matches_meas S x (hb.eval (a := x)) hb)
    (weightAt_meas f hb (pathAt_meas p hb.eval hw) [] r) measurable_const

theorem labelDelta_eq (w : Events ℝ) :
    labelDelta p b (projection f b V) (timeSort w) x =
      ∑ A : Items n, ∑ u ∈ sequences n k,
        labelBill p f A u x b w * onArrival A u x V := by
  let T := (visible b (b x)).erase x
  have hi : insert x T = visible b (b x) :=
    insert_erase ((Calendar.mem_visible _ _ _).mpr le_rfl)
  have hl : 0 + (pathAt p (b x) w).length ≤ k := by
    rw [zero_add]
    exact picks_len _ _
  rw [sum_eq_single T]
  · unfold labelDelta birthDelta projection
    change predict f (visible b) (pathAt p (b x) w) _ [] -
      predict f (visible b) (pathAt p (b x) w) _ [] = _
    rw [predict_weights _ _ _ _ _ hl,predict_weights _ _ _ _ _ hl,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    rw [onArrival,hi,mul_sub]
    simp [labelBill,T]
  · intro A _ hn
    simp [labelBill,show (visible b (b x)).erase x ≠ A from Ne.symm hn]
  · simp

end
end Secretary.RankStop
