import Secretary.LogBranch

/-! The observed state records all stored births by the observation time and the dated purchase log. Birth times beyond the horizon are hidden by a common value of 2. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

abbrev StateTest (n : ℕ) := (Fin n → ℝ) → Log n → ℝ

def Observes (B : ℝ) (X : StateTest n) : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {L : Ω → Log n},
    Measurable c → Path L → Measurable (fun w => X (c w) (L w))) ∧
  ∀ b L, ‖X b L‖ ≤ B

def stored (t : ℝ) (b : Fin n → ℝ) (i : Fin n) := if b i ≤ t then b i else 2

theorem stored_meas {Ω : Type} [MeasurableSpace Ω] {t : Ω → ℝ} {c : Ω → Fin n → ℝ}
    (ht : Measurable t) (hc : Measurable c) :
    Measurable (fun w => stored (t w) (c w)) := by
  apply Measurable.of_eval
  intro i
  have hi := (measurable_pi_apply i).comp hc
  exact Measurable.ite (measurableSet_le hi ht) hi measurable_const

theorem update_meas {Ω : Type} [MeasurableSpace Ω] {t : Ω → ℝ} {c : Ω → Fin n → ℝ}
    (hc : Measurable c) (e : Fin n) (ht : Measurable t) :
    Measurable (fun w => Function.update (c w) e (t w)) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i = e
  · simpa [h] using ht
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp hc

variable {X : StateTest n} {B : ℝ}

theorem Observes.test (h : Observes B X) (b : Fin n → ℝ) : Test B (X b) :=
  ⟨fun hl => h.1 measurable_const hl,h.2 b⟩

theorem mean_measurable (h : Observes B X) (t : ℝ) :
    Measurable (fun b => mean M f b (X b) t) := by
  have hm : Measurable (fun p : (Fin n → ℝ) × ℕ => given M f p.1 (X p.1) t p.2) := by
    apply measurable_from_prod_countable_left
    intro m
    have hg : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
        avg M f p.1 (X p.1) (rings (schedule p.2) t)) :=
      avg_meas M f measurable_fst measurable_snd (fun hl => h.1 measurable_fst hl) measurable_const
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := poissonMeasure n)).measurable

theorem mean_integrable (h : Observes B X) (t : ℝ) :
    Integrable (fun b => mean M f b (X b) t) (birthLaw n) :=
  bounded (mean_measurable M f h t) (B := B) fun b => mean_bound M f b (h.test b) t

theorem stored_update (t : ℝ) (e : Fin n) (β : ℝ) (h : β ≤ t) :
    stored t (Function.update b e β) = Function.update (stored t b) e β := by
  ext i
  by_cases hi : i = e <;> simp [stored,hi,h]

end
end Secretary.Master.History
