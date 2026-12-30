import Secretary.RingCalendarAverage

/-! Linearity of the waiting operator for bounded measurable tests.
After the freeze the winner and time rows are integrated independently. -/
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

open Residual (birthLaw)
open Master.History (Observes StateTest constant_path batch_meas)
variable {B C : ℝ}

theorem rowAverage_add {F G : RaceRow n → RaceRow n → ℝ}
    (hf : Measurable (Function.uncurry F)) (hf' : ∀ x y, ‖F x y‖ ≤ B)
    (hg : Measurable (Function.uncurry G)) (hg' : ∀ x y, ‖G x y‖ ≤ C) :
    rowAverage (fun x y => F x y + G x y) = rowAverage F + rowAverage G := by
  have hi : Integrable (Function.uncurry F) ((birthLaw n).prod (birthLaw n)) :=
    Master.bounded hf (fun p => hf' p.1 p.2)
  have hj : Integrable (Function.uncurry G) ((birthLaw n).prod (birthLaw n)) :=
    Master.bounded hg (fun p => hg' p.1 p.2)
  exact (integral_prod _ (hi.add hj)).symm.trans
    ((integral_add hi hj).trans (congrArg₂ (· + ·) (integral_prod _ hi) (integral_prod _ hj)))

variable (S : Items n) (q : State n) (b : RaceRow n) (s : ℝ) (e : Fin n) (t : ℝ)

theorem gapAverage_add {F G : RaceRow n → ℝ}
    (hf : Measurable F) (hf' : ∀ x, ‖F x‖ ≤ B)
    (hg : Measurable G) (hg' : ∀ x, ‖G x‖ ≤ C) :
    gapAverage M f S q b s e t (fun x => F x + G x) =
      gapAverage M f S q b s e t F + gapAverage M f S q b s e t G := by
  simp only [gapAverage]
  split
  · have hm := (project_meas S).comp (batch_meas (choices M f S q)
      (measurable_const (a:=b)) (measurable_const (a:=s)) (measurable_const (a:=t)) measurable_id)
    exact integral_add (Master.bounded (hf.comp hm) (fun _ => hf' _))
      (Master.bounded (hg.comp hm) (fun _ => hg' _))
  have hh (V : Items n) : rowTest M f S q b s (fun x => F x + G x) V =
      rowTest M f S q b s F V + rowTest M f S q b s G V :=
    integral_add (rowTest_int M f S q b s hf hf' V) (rowTest_int M f S q b s hg hg' V)
  simp only [lateAverage,hh]
  exact rowAverage_add (raceLoop_meas_test M f q e _ _ _ _ _)
    (fun _ _ => Master.mean_norm fun _ => hf' _)
    (raceLoop_meas_test M f q e _ _ _ _ _) (fun _ _ => Master.mean_norm fun _ => hg' _)

theorem finish_add {X Y : StateTest n} (hx : Observes B X) (hy : Observes C Y) :
    finish M f S s t (X + Y) = finish M f S s t X + finish M f S s t Y := by
  simp only [finish]
  split
  · split
    · funext c l
      exact gapAverage_add M f S _ c s _ t (hx.1 measurable_id (constant_path l))
        (fun x => hx.2 x l) (hy.1 measurable_id (constant_path l)) (fun x => hy.2 x l)
    · rfl
  · rfl

theorem finish_smul (a : ℝ) (X : StateTest n) :
    finish M f S s t (a • X) = a • finish M f S s t X := by
  simp only [finish]
  split
  · split
    · funext c l
      simp only [waitTest,gapAverage,earlyAverage,readBirths,lateAverage,rowAverage,rowTest,
        Pi.smul_apply,smul_eq_mul,integral_const_mul]
      split <;> rfl
    · rfl
  · rfl

end
end Secretary.General.Forecast.Rings
