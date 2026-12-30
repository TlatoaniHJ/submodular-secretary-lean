import Secretary.StopObservable

/-! Joint observability of the finite nominee recursion and
integrability of the calendar payoff under any probability law
on measurable schedules. -/
open Finset SubmodularSecretary
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)

variable {Ω : Type} [MeasurableSpace Ω] {v : Ω → List Stop}
variable {n : ℕ} (f : Objective n)

theorem value_meas (hv : Measurable v) {b : Ω → Fin n → ℝ} (hb : Measurable b)
    (s : State n) (a : Bool) :
    Measurable (fun ω => value f (Calendar.visible (b ω)) (v ω) s a) := by
  refine list_recursion hv (fun ω w => value f (Calendar.visible (b ω)) w s a)
    (fun u => ∀ (s : State n) (a : Bool),
      Measurable (fun ω => value f (Calendar.visible (b ω)) (u ω) s a))
    (fun _ _ => measurable_const) ?_ (fun _ h => h s a)
  intro e u he _ ih y c
  let G := fun ω => nominees f (e ω) (Calendar.visible (b ω) (e ω).time) y c
  have hg : Measurable G := (measurable_of_countable (fun z : ℕ × Items n =>
    winners z.1 (z.2 \ y.seen) (score f y.bought c))).comp
      ((stop_rank_meas he).prodMk (visible_meas hb (stop_time_meas he)))
  simp only [value]
  apply Finset.measurable_fun_sum
  intro j _
  have hd := (measurable_of_countable (fun z : ℕ × Items n => draw z.1 z.2 j)).comp
    ((stop_rank_meas he).prodMk hg)
  apply hd.mul
  let g := fun p : Ω × Items n =>
    value f (Calendar.visible (b p.1)) (u p.1) (advance f y p.2 j) false
  have hm : Measurable g := measurable_from_prod_countable_left (fun z => ih (advance f y z j) false)
  exact hm.comp (measurable_id.prodMk hg)

theorem scheduleValue_meas (hv : Measurable v) :
    Measurable (fun ω => scheduleValue f (v ω)) :=
  ((value_meas f (hv.comp measurable_fst) measurable_snd (initial n) true).stronglyMeasurable
    |>.integral_prod_right' (ν := Residual.birthLaw n)).measurable

theorem value_bounded {C : ℝ} (h : ∀ S, ‖f S‖ ≤ C)
    (P : ℝ → Items n) (l : List Stop) (s : State n) (a : Bool) :
    ‖value f P l s a‖ ≤ C := by
  induction l generalizing s a with
  | nil => exact h _
  | cons e l ih =>
    let G := nominees f e (P e.time) s a
    rw [value]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ u, draw e.rank G u * C := by
        apply sum_le_sum
        intro u _
        rw [norm_mul,Real.norm_of_nonneg (draw_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (ih _ _) (draw_nonneg _ _ _)
      _ = C := by rw [← sum_mul, draw_total G _ e.pos (by unfold G nominees; apply winners_card),one_mul]

theorem scheduleValue_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hv : Measurable v) : Integrable (fun ω => scheduleValue f (v ω)) μ := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun S => ‖f S‖).bddAbove
  apply Integrable.of_bound (scheduleValue_meas f hv).aestronglyMeasurable C
  apply Filter.Eventually.of_forall
  intro ω
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall (fun b =>
    value_bounded f (C := C) (fun S => hC ⟨S,rfl⟩) (Calendar.visible b) (v ω) (initial n) true))
    |>.trans (by simp)


end
end Secretary.RankStop
