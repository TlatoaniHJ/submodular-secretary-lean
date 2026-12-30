import Secretary.StopBackward

/-! The normalized rational lower bound on the change in log time.
Its derivative allows comparison on the original time interval. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

open Set
variable {a b : ℝ}

def span (a b : ℝ) := 2 * (b-a) / (b+a)

def phase (a b t : ℝ) := span a t / span a b

def speed (a b t : ℝ) := 4*a / (t+a)^2 / span a b

theorem span_pos (ha : 0 < a) (hb : a < b) : 0 < span a b :=
  div_pos (mul_pos (by norm_num) (sub_pos.mpr hb)) (add_pos (ha.trans hb) ha)

theorem phase_left (a b : ℝ) : phase a b a = 0 := by simp [phase,span]

theorem phase_right (ha : 0 < a) (hb : a < b) : phase a b b = 1 :=
  div_self (span_pos ha hb).ne'

theorem phase_nonneg (ha : 0 < a) (hb : a < b) {t : ℝ} (ht : a ≤ t) :
    0 ≤ phase a b t := by
  apply div_nonneg _ (span_pos ha hb).le
  have h := sub_nonneg.mpr ht
  have := ha.trans_le ht
  unfold span
  positivity

theorem phase_deriv (ha : 0 < a) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phase a b) (speed a b t) t := by
  have h := ((((hasDerivAt_id' t).sub_const a).const_mul 2).fun_div
    ((hasDerivAt_id' t).add_const a) (add_pos ht ha).ne').div_const (span a b)
  unfold phase speed
  convert h using 1
  · rfl
  ring

theorem speed_bound (ha : 0 < a) (hb : a < b) {t : ℝ} (ht : 0 < t) :
    0 ≤ speed a b t ∧ t * speed a b t * span a b ≤ 1 := by
  have h := span_pos ha hb
  unfold speed
  refine ⟨by positivity,?_⟩
  rw [mul_assoc,div_mul_cancel₀ _ h.ne']
  field_simp
  nlinarith [sq_nonneg (t-a)]

end
end Secretary.RankStop
