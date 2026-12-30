import Secretary.HistoryPayoff

/-! Measurability of conditional expectations when birth calendars, clocks and observations vary together. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {s : Ω → ℝ}

theorem joint (hc : Measurable c) (hs : Measurable s) {g : Ω → Log n → ℝ}
    (hg : ∀ {Y : Type} [MeasurableSpace Y] {a : Y → Ω} {L : Y → Log n},
      Measurable a → Path L → Measurable (fun w => g (a w) (L w))) :
    Measurable (fun w => mean M f (c w) (g w) (s w)) := by
  have hm : Measurable (fun p : Ω × ℕ => given M f (c p.1) (g p.1) (s p.1) p.2) := by
    apply measurable_from_prod_countable_left
    intro m
    have hh : Measurable (fun p : Ω × (Fin m → ℝ) =>
        avg M f (c p.1) (g p.1) (rings (schedule p.2) (s p.1))) :=
      avg_meas M f (hc.comp measurable_fst) measurable_snd
        (fun hl => hg measurable_fst hl) (hs.comp measurable_fst)
    exact (hh.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := poissonMeasure n)).measurable

variable {B : ℝ} {X : StateTest n}

theorem readout (h : Observes B X) (hc : Measurable c) (hs : Measurable s)
    {d : Ω → Fin n → ℝ} (hd : Measurable d) :
    Measurable (fun w => mean M f (c w) (X (d w)) (s w)) :=
  joint M f hc hs (g := fun w => X (d w)) fun ha hl => h.1 (hd.comp ha) hl

def clockRate (X : StateTest n) (s : ℝ) :=
  mean M f b (drift M f b (stay s X b) s) s / s

theorem clock_meas (h : Observes B X) (hc : Measurable c) (hs : Measurable s) :
    Measurable (fun w => clockRate M f (c w) X (s w)) := by
  apply Measurable.div _ hs
  apply joint M f hc hs (g := fun w => drift M f (c w) (stay (s w) X (c w)) (s w))
  intro Y inst a L ha hl
  obtain ⟨A,hA⟩ := hl.fixed
  have hd := stored_meas (hs.comp ha) (hc.comp ha)
  simp only [drift,hA,stay]
  apply select_real (fun w => visible (c (a w)) (s (a w)))
    (visible_meas (hc.comp ha) (hs.comp ha))
    (fun S w => ∑ i ∈ roster M f A S, (X (stored (s (a w)) (c (a w)))
      (L w ++ [(s (a w),i)]) - X (stored (s (a w)) (c (a w))) (L w)))
  intro S
  exact Finset.measurable_sum _ fun i _ =>
    (h.1 hd (hl.append i (hs.comp ha))).sub (h.1 hd hl)

theorem clock_bound (h : Observes B X) {v : ℝ} (hv : cutoff ≤ v) :
    ‖clockRate M f b X v‖ ≤ n*(B+B)/cutoff := by
  rw [clockRate,norm_div,Real.norm_of_nonneg (cutoff_bounds.1.le.trans hv)]
  have hB := (norm_nonneg _).trans (h.2 b [])
  exact div_le_div₀ (by positivity)
    (mean_bound M f b (drift_test M f b (h.test _) _) _) cutoff_bounds.1 hv

theorem clock_int (h : Observes B X) {t : ℝ} (ht : cutoff ≤ t) :
    IntervalIntegrable (clockRate M f b X) volume cutoff t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  apply (integrable_const (n*(B+B)/cutoff)).mono'
    (clock_meas M f h measurable_const measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  exact clock_bound M f b h hv.1

end
end Secretary.Master.History
