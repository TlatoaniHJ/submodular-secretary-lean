import Secretary.MasterHorizon
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! A weighted integral of nomination statistics is a linear functional
on a finite-dimensional space. Consequently it commutes with integration
over thresholds for every pointwise integrable family of statistics. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Height
open Payments Arrival Calendar Residual Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (C : ℝ → ℝ) (hc : ContinuousOn C (Set.uIcc cutoff 1))

def price (g : Probe n) := ∫ s in cutoff..1, C s * (mean M f g 0 s / s)

def linear (hc : ContinuousOn C (Set.uIcc cutoff 1)) : Probe n →ₗ[ℝ] ℝ where
  toFun := price M f C
  map_add' g h := by
    unfold price
    simp only [mean_add,add_div,mul_add]
    exact intervalIntegral.integral_add ((divided M f g 0).continuousOn_mul hc)
      ((divided M f h 0).continuousOn_mul hc)
  map_smul' c g := by
    simp only [price,mean_smul,smul_eq_mul,RingHom.id_apply,mul_div_assoc]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    ring

include hc in
theorem commute (G : ℝ → Probe n) (D : Probe n)
    (h : ∀ A U S, Mass (fun z => G z A U S) (D A U S)) :
    Mass (fun z => price M f C (G z)) (price M f C D) := by
  let T := (linear M f C hc).toContinuousLinearMap
  have hi : Integrable G volume := Integrable.of_eval fun A =>
    Integrable.of_eval fun U => Integrable.of_eval fun S => (h A U S).1
  have he : (∫ z, G z) = D := by
    funext A U S
    rw [eval_integral (fun A => hi.eval A),eval_integral (fun U => (hi.eval A).eval U),
      eval_integral (fun S => ((hi.eval A).eval U).eval S)]
    exact (h A U S).2
  refine ⟨T.integrable_comp hi,?_⟩
  change (∫ z, T (G z)) = T D
  rw [T.integral_comp_comm hi,he]

end
end Secretary.Master.Height
