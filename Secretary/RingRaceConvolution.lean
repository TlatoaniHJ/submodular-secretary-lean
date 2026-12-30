import Secretary.RingRaceLoop

/-! Exponential waiting followed by a shorter race. Differentiating
the convolution lets the generator act on the terminal test. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (a z : ℝ) (H K : ℝ → ℝ)

def evolve (t : ℝ) :=
  Real.exp (-(t*a)) * (z + ∫ s in (0:ℝ)..t, Real.exp (s*a) * H s)

theorem evolve_zero : evolve a z H 0 = z := by simp [evolve]

theorem evolve_backward (h : Continuous H) (t : ℝ) :
    HasDerivAt (evolve a z H) (H t - a * evolve a z H t) t := by
  have hc : Continuous (fun s => Real.exp (s*a) * H s) :=
    (continuous_id'.mul continuous_const).rexp.mul h
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hp := (((hasDerivAt_id' t).mul_const a).neg.exp).mul (hi.const_add z)
  have he : Real.exp (-(t*a)) * Real.exp (t*a) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold evolve
  convert hp using 1
  linear_combination -H t * he

theorem evolve_cont (h : Continuous H) : Continuous (evolve a z H) :=
  continuous_iff_continuousAt.mpr fun t => (evolve_backward a z H h t).continuousAt

theorem evolve_forward (h : Continuous H) (hk : Continuous K)
    (hd : ∀ s, HasDerivAt H (K s) s) (t : ℝ) :
    HasDerivAt (evolve a z H) (evolve a (H 0 - a*z) K t) t := by
  let F := fun s => Real.exp (s*a) * H s
  let J := fun s => Real.exp (s*a) * K s
  have hF : Continuous F := (continuous_id'.mul continuous_const).rexp.mul h
  have hJ : Continuous J := (continuous_id'.mul continuous_const).rexp.mul hk
  have hd' (s : ℝ) : HasDerivAt F (a * F s + J s) s := by
    unfold F J
    convert (((hasDerivAt_id' s).mul_const a).exp.mul (hd s)) using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
    (f':=fun s => a * F s + J s) (fun s _ => hd' s)
    ((hF.const_mul a).add hJ |>.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_add ((hF.const_mul a).intervalIntegrable _ _)
    (hJ.intervalIntegrable _ _),intervalIntegral.integral_const_mul] at hi
  suffices evolve a (H 0 - a*z) K t = H t - a * evolve a z H t by
    rw [this]; exact evolve_backward a z H h t
  have he : Real.exp (-(t*a)) * F t = H t := by
    unfold F
    rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have h₀ : F 0 = H 0 := by simp [F]
  rw [h₀] at hi
  change Real.exp (-(t*a)) * (H 0 - a*z + ∫ s in (0:ℝ)..t, J s) =
    H t - a * (Real.exp (-(t*a)) * (z + ∫ s in (0:ℝ)..t, F s))
  linear_combination Real.exp (-(t*a)) * hi + he

theorem evolve_gap (h : Continuous H) (w t : ℝ) :
    evolve a z H (t-w) - z =
      ∫ s in w..t, Real.exp ((w-s)*a) * (H (t-s) - a*z) := by
  have hF : Continuous (fun x => Real.exp (x*a) * H x) :=
    (continuous_id'.mul continuous_const).rexp.mul h
  have hJ : Continuous (fun x : ℝ => Real.exp (x*a) * (a*z)) := by fun_prop
  have hd (s : ℝ) : HasDerivAt (fun x => Real.exp (x*a)*z) (Real.exp (s*a) * (a*z)) s := by
    convert ((hasDerivAt_id' s).mul_const a).exp.mul_const z using 1
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':=fun x => Real.exp (x*a) * (a*z)) (fun s _ => hd s) (hJ.intervalIntegrable 0 (t-w))
  have hr (s : ℝ) : Real.exp ((w-s)*a) * (H (t-s) - a*z) =
      Real.exp (-((t-w)*a)) * (Real.exp ((t-s)*a) * H (t-s) - Real.exp ((t-s)*a) * (a*z)) := by
    rw [← mul_sub,← mul_assoc,← Real.exp_add]
    ring_nf
  have he : Real.exp (-((t-w)*a)) * Real.exp ((t-w)*a) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  simp only [hr]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => Real.exp (x*a) * H x -
      Real.exp (x*a) * (a*z)) t,sub_self,
    intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hJ.intervalIntegrable _ _),hi]
  simp only [zero_mul,Real.exp_zero,one_mul,evolve]
  linear_combination z * he

end
end Secretary.General.Forecast.Rings
