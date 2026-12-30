import Secretary.RingRaceMean
import Secretary.UniformJump

/-! Integrating the next pair of coordinates of the two independent
race rows. Resampling those coordinates leaves the tail unchanged. -/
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

open Residual (birthLaw unitBirth)

abbrev RaceRow (n : ℕ) := Fin n → ℝ

def rowAverage (F : RaceRow n → RaceRow n → ℝ) :=
  ∫ x, ∫ y, F x y ∂birthLaw n ∂birthLaw n

theorem race_resample (j : Fin n) {F : RaceRow n → RaceRow n → ℝ} {B : ℝ}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ x y, ‖F x y‖ ≤ B) :
    rowAverage F = ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      rowAverage (fun x y => F (Function.update x j u) (Function.update y j v)) := by
  have hi : Integrable (Function.uncurry F) ((birthLaw n).prod (birthLaw n)) :=
    Master.bounded hm (fun p => hb p.1 p.2)
  have h₁ (x) : (∫ y, F x y ∂birthLaw n) =
      ∫ v, ∫ y, F x (Function.update y j v) ∂birthLaw n ∂unitBirth :=
    Master.History.resample j _ (Master.bounded
      (hm.comp (measurable_const.prodMk measurable_id)) (hb x))
  have h₂ (u : ℝ) : Integrable (fun p : (RaceRow n × ℝ) × RaceRow n =>
      F (Function.update p.1.1 j u) (Function.update p.2 j p.1.2))
      (((birthLaw n).prod unitBirth).prod (birthLaw n)) := by
    apply Master.bounded _ (fun p => hb _ _)
    exact hm.comp ((Master.History.update_meas measurable_fst.fst j measurable_const).prodMk
      (Master.History.update_meas measurable_snd j measurable_fst.snd))
  have h₃ (u : ℝ) : (∫ x, ∫ y, F (Function.update x j u) y ∂birthLaw n ∂birthLaw n) =
      ∫ v, rowAverage (fun x y => F (Function.update x j u) (Function.update y j v))
        ∂unitBirth := by
    simp only [h₁,rowAverage]
    exact integral_integral_swap (h₂ u).integral_prod_left
  have h₄ (g : ℝ → ℝ) : (∫ v, g v ∂unitBirth) = ∫ v in (0:ℝ)..1, g v := by
    rw [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rfl
  rw [rowAverage,Master.History.resample j (fun x => ∫ y, F x y ∂birthLaw n) hi.integral_prod_left]
  simp only [h₃,h₄]

theorem rowAverage_sub {F : RaceRow n → RaceRow n → ℝ} {B : ℝ}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ x y, ‖F x y‖ ≤ B) (a : ℝ) :
    rowAverage (fun x y => F x y - a) = rowAverage F - a := by
  have hi : Integrable (Function.uncurry F) ((birthLaw n).prod (birthLaw n)) :=
    Master.bounded hm (fun p => hb p.1 p.2)
  have h₁ (x) : Integrable (F x) (birthLaw n) :=
    Master.bounded (hm.comp (measurable_const.prodMk measurable_id)) (hb x)
  have h₂ : Integrable (fun x => ∫ y, F x y ∂birthLaw n) (birthLaw n) := hi.integral_prod_left
  simp only [rowAverage,fun x => integral_sub (h₁ x) (integrable_const a),
    integral_const,probReal_univ,one_smul,integral_sub h₂ (integrable_const a)]

variable (q : State n) (e : Fin n)

theorem raceLoop_meas {Ω : Type} [MeasurableSpace Ω] {u v : Ω → RaceRow n} {t w : Ω → ℝ}
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t) (hw : Measurable w)
    (l : List (Fin n)) (V : Items n) :
    Measurable (fun z => raceLoop M f q e (u z) (v z) (t z) l (w z) V) := by
  induction l generalizing w V with
  | nil => exact measurable_const
  | cons j l ih =>
    let G := choices M f V q
    let r := fun z => raceTime G (w z) (u z j)
    have hr : Measurable r :=
      hw.sub ((((measurable_const.sub ((measurable_pi_apply j).comp hu)).log).mul_const
        freeze).div_const (G.card:ℝ))
    have hx : Measurable (fun z => racePick G e (v z j)) :=
      (measurable_of_countable fun k : ℕ => G.toList.getD (min k (G.card-1)) e).comp
        (((measurable_pi_apply j).comp hv).mul_const (G.card:ℝ)).nat_floor
    simp only [raceLoop]
    by_cases hg : G.Nonempty
    · have hcond : MeasurableSet {z | G.Nonempty ∧ w z < r z ∧ r z < t z} := by
        simp only [hg,true_and]
        exact (measurableSet_lt hw hr).inter (measurableSet_lt hr ht)
      exact Measurable.ite hcond
        (along hx (f:=fun z i => raceLoop M f q e (u z) (v z) (t z) l (r z) (V.erase i))
          (fun i => ih hr _)) measurable_const
    · unfold G at hg
      simp only [hg,false_and,ite_false]
      exact measurable_const

theorem raceLoop_update (x y : RaceRow n) (t w : ℝ) (V : Items n)
    {j : Fin n} {l : List (Fin n)} (hj : j ∉ l) (u v : ℝ) :
    raceLoop M f q e (Function.update x j u) (Function.update y j v) t l w V =
      raceLoop M f q e x y t l w V := by
  induction l generalizing w V with
  | nil => rfl
  | cons k l ih =>
    simp only [List.mem_cons,not_or] at hj
    simp only [raceLoop,Function.update_of_ne (Ne.symm hj.1),ih _ _ hj.2]

end
end Secretary.General.Forecast.Rings
