import Secretary.IncomingObservation

/-! The online generator acts on observed histories. It preserves measurability and has a uniform norm bound on every interval ending before time one. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B T : ℝ} {X : StateTest n}

def enter (X : StateTest n) : StateTest n := fun c L =>
  if t < c e then incoming M f c e t X L - stay t X c L else 0

def reset (X : StateTest n) := change M f e t (move e t X) (stay t X)

def perLabel (X : StateTest n) : StateTest n := fun c L =>
  enter M f e t X c L / (1-t) + reset M f e t X c L / t

def generator (X : StateTest n) : StateTest n := fun c L =>
  ∑ i, perLabel M f i t X c L

def labelBound (T : ℝ) := 4 / (1-T) + 2 / cutoff
def rateBound (n : ℕ) (T : ℝ) := n * labelBound T

theorem enter_obs (h : Observes B X) : Observes (4*B) (enter M f e t X) := by
  have hi := incoming_obs M f e t h
  have hs := stay_obs t h
  constructor
  · intro Ω inst c L hc hl
    exact Measurable.ite (measurableSet_lt measurable_const ((measurable_pi_apply e).comp hc))
      ((hi.1 hc hl).sub (hs.1 hc hl)) measurable_const
  · intro c L
    unfold enter
    split
    · exact (norm_sub_le _ _).trans ((add_le_add (hi.2 c L) (hs.2 c L)).trans_eq (by ring))
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (h.2 c L))

theorem reset_obs (h : Observes B X) : Observes (2*B) (reset M f e t X) := by
  rw [two_mul]
  exact change_obs M f e t (move_obs e t h) (stay_obs t h)

theorem perLabel_obs (h : Observes B X) (ht : t ∈ Set.Icc cutoff T) (hT : T < 1) :
    Observes (labelBound T * B) (perLabel M f e t X) := by
  have ha := enter_obs M f e t h
  have hr := reset_obs M f e t h
  constructor
  · intro Ω inst c L hc hl
    exact ((ha.1 hc hl).div_const _).add ((hr.1 hc hl).div_const _)
  · intro c L
    apply (norm_add_le _ _).trans
    rw [norm_div,norm_div,Real.norm_of_nonneg (sub_nonneg.mpr (ht.2.trans hT.le)),
      Real.norm_of_nonneg (cutoff_bounds.1.le.trans ht.1)]
    have a := ha.2 c L
    have r := hr.2 c L
    refine (add_le_add (div_le_div₀ ((norm_nonneg _).trans a) a (sub_pos.mpr hT)
      (sub_le_sub_left ht.2 1)) (div_le_div₀ ((norm_nonneg _).trans r) r
        cutoff_bounds.1 ht.1)).trans_eq ?_
    unfold labelBound
    ring

theorem generator_obs (h : Observes B X) (ht : t ∈ Set.Icc cutoff T) (hT : T < 1) :
    Observes (rateBound n T * B) (generator M f t X) := by
  have hi (i : Fin n) := perLabel_obs M f i t h ht hT
  constructor
  · intro Ω inst c L hc hl
    exact Finset.measurable_sum _ fun i _ => (hi i).1 hc hl
  · intro c L
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum fun i _ => (hi i).2 c L).trans_eq ?_
    simp [rateBound,mul_assoc]

end
end Secretary.Master.History
