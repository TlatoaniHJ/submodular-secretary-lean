import Secretary.Probe

/-! Joint measurability and integrability of expected two-time statistics.
The sample spaces of times and marks depend on the number of rings. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable {α : Type} [Recorder n α] (g : Measurement n α) (t s : ℝ)

def given (m : ℕ) :=
  ∫ u, read M f g t s (rings (schedule u) s) ∂birthLaw m

def mean := ∫ m, given M f g t s m ∂poissonMeasure n

theorem measurable_read (m : ℕ) :
    Measurable (fun p : (ℝ × ℝ) × (Fin m → ℝ) =>
      read M f g p.1.1 p.1.2 (rings (schedule p.2) p.1.2)) := by
  let Ω := ((ℝ × ℝ) × (Fin m → ℝ)) × (Fin n → ℝ)
  have hm : Measurable (fun p : Ω => avg M f g p.1.1.1 p.1.1.2
      (rings (schedule p.1.2) p.1.1.2) p.2) :=
    measurable_avg M f g (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := birthLaw n)).measurable

theorem measurable_mean :
    Measurable (fun p : ℝ × ℝ => mean M f g p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℕ => given M f g p.1.1 p.1.2 p.2) :=
    measurable_from_prod_countable_left fun m =>
      ((measurable_read M f g m).stronglyMeasurable.integral_prod_right'
        (ν := birthLaw m)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := poissonMeasure n)).measurable

theorem given_bound {B : ℝ} (h : ∀ A U S, ‖g A U S‖ ≤ B) (m : ℕ) :
    ‖given M f g t s m‖ ≤ B :=
  mean_norm fun _ => read_bound M f g t s _ h

theorem mean_bound {B : ℝ} (h : ∀ A U S, ‖g A U S‖ ≤ B) :
    ‖mean M f g t s‖ ≤ B :=
  mean_norm (given_bound M f g t s h)

set_option maxHeartbeats 800000 in
theorem integrable_read (m : ℕ) :
    Integrable (fun u => read M f g t s (rings (schedule u) s)) (birthLaw m) := by
  obtain ⟨B,hB⟩ := bounded_probe g
  have hx : Measurable (fun u : Fin m → ℝ => ((t,s),u)) :=
    measurable_const.prodMk measurable_id
  exact bounded ((measurable_read M f g m).comp hx) (B := B)
    (fun u => read_bound M f g t s (rings (schedule u) s) hB)

theorem integrable_given : Integrable (given M f g t s) (poissonMeasure n) := by
  obtain ⟨B,hB⟩ := bounded_probe g
  exact bounded (measurable_of_countable _) (given_bound M f g t s hB)

theorem interval {a b : ℝ} {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q) :
    IntervalIntegrable (fun x => mean M f g (p x) (q x)) volume a b := by
  obtain ⟨B,hB⟩ := bounded_probe g
  rw [intervalIntegrable_iff]
  rw [Set.uIoc]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (min a b) (max a b))) :=
    ⟨by simp [Measure.restrict_apply,Real.volume_Ioc]⟩
  exact bounded ((measurable_mean M f g).comp (hp.prodMk hq)) (B := B)
    (fun x => mean_bound M f g (p x) (q x) hB)

theorem divided :
    IntervalIntegrable (fun v => mean M f g t v / v) volume cutoff 1 := by
  have hc : ContinuousOn (fun v : ℝ => v⁻¹) (Set.uIcc cutoff 1) := by
    rw [Set.uIcc_of_le cutoff_bounds.2]
    exact continuousOn_id.inv₀ (fun _ h => (cutoff_bounds.1.trans_le h.1).ne')
  simp only [div_eq_mul_inv]
  exact (interval M f g (measurable_const (a := t)) measurable_id).mul_continuousOn hc

end
end Secretary.Master.Probe
