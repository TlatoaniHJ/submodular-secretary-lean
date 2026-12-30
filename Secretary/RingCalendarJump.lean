import Secretary.RingCalendarPath

/-! Integrability of a calendar jump, both at a chosen time and at
the realized time of the label. The delayed coordinate stays in [0,1]. -/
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

open Master.History (unit_draws update_meas)
open Residual (birthLaw unitBirth)
variable (e : Fin n) {t B : ℝ} {X : FullTest n}

theorem delayed_good :
    ∀ᵐ b ∂birthLaw n, (∀ i, Function.update b e 1 i ∈ Icc (0:ℝ) 1) ∧
      Function.Injective (Function.update b e 1) := by
  have ha : ∀ᵐ b ∂birthLaw n, ∀ i, b i ≠ 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => unitBirth) i).quasiMeasurePreserving.ae
      (ae_restrict_of_ae (volume.ae_ne _))
  filter_upwards [unit_draws n,Master.no_ties n,ha] with b hb hd ha
  constructor
  · intro i
    by_cases hi : i = e
    · simp [hi]
    · rw [Function.update_of_ne hi]
      exact hb i
  intro i j he
  by_cases hi : i = e
  · by_cases hj : j = e
    · exact hi.trans hj.symm
    · exact False.elim (ha j (by simpa [hi,Function.update_of_ne hj] using he.symm))
  by_cases hj : j = e
  · exact False.elim (ha i (by simpa [hj,Function.update_of_ne hi] using he))
  exact hd (by simpa [Function.update_of_ne hi,Function.update_of_ne hj] using he)

theorem calendarJump_meas {Ω : Type} [MeasurableSpace Ω] {b : Ω → RaceRow n} {s : Ω → ℝ}
    (hb : Measurable b) (hs : Measurable s) (h : Reads B X) :
    Measurable (fun w => calendarJump M f e (s w) X (b w)) := by
  have hu := update_meas hb e (measurable_const (a:=(1:ℝ)))
  refine (calendarView_meas M f (Y:=fun w => offer M f e (s w) X) hu hs ?_).sub
    (calendarView_meas M f (Y:=fun _ => X) hu hs (fun S => fixedFamily (h S)))
  intro S W _ p c l hp hc hl
  by_cases he : e ∈ S
  · simp only [offer,ite_eq_left he]
    exact (h S).1 hc hl
  simp only [offer,ite_eq_right he]
  exact enter_meas M f S e hc (hs.comp hp) hl (h _)

theorem calendarJump_update (s : ℝ) (b : RaceRow n) (u : ℝ) (X : FullTest n) :
    calendarJump M f e s X (Function.update b e u) = calendarJump M f e s X b := by
  simp only [calendarJump,Function.update_idem]

variable {f}

theorem calendarJump_bound (hn : Nonnegative f) (hf : Submodular f) (h : Reads B X) :
    ∀ᵐ b ∂birthLaw n, ∀ s ≤ 1, ‖calendarJump M (zeroed f) e s X b‖ ≤ B+(B+B)+B := by
  filter_upwards [delayed_good e] with b hb
  intro s hs
  exact (norm_sub_le _ _).trans (add_le_add
    (calendarView_bound M hn hf hb.1 hb.2 s (offer_reads M _ e hs h))
    (calendarView_bound M hn hf hb.1 hb.2 s h))

theorem calendarJump_int (hn : Nonnegative f) (hf : Submodular f) (ht : t ≤ 1) (h : Reads B X) :
    Integrable (calendarJump M (zeroed f) e t X) (birthLaw n) := by
  refine (integrable_const (B+(B+B)+B)).mono'
    (calendarJump_meas M (zeroed f) e measurable_id measurable_const h).aestronglyMeasurable ?_
  filter_upwards [calendarJump_bound M e hn hf h] with b hb
  exact hb t ht

theorem calendarJump_realized (hn : Nonnegative f) (hf : Submodular f) (t : ℝ) (h : Reads B X) :
    Integrable (fun b => if start < b e ∧ b e ≤ t then calendarJump M (zeroed f) e (b e) X b
      else 0) (birthLaw n) := by
  have hi : Integrable (fun b => calendarJump M (zeroed f) e (b e) X b) (birthLaw n) := by
    refine (integrable_const (B+(B+B)+B)).mono'
      (calendarJump_meas M (zeroed f) e measurable_id (measurable_pi_apply e) h).aestronglyMeasurable ?_
    filter_upwards [unit_draws n,calendarJump_bound M e hn hf h] with b hb hh
    exact hh _ (hb e).2
  apply (hi.indicator ((measurable_pi_apply e) (measurableSet_Ioc (a:=start) (b:=t)))).congr
  filter_upwards with b
  simp [Set.indicator]

end
end Secretary.General.Forecast.Rings
