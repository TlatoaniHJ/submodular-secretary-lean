import Secretary.LogInsertion

/-! A real parameter can be integrated before or after the entire marked clock. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (t : ℝ) {B : ℝ} {g : ℝ → Log n → ℝ}

def Joint (g : ℝ → Log n → ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℝ} {L : Ω → Log n},
    Measurable u → Path L → Measurable (fun w => g (u w) (L w))

def Family (B : ℝ) (g : ℝ → Log n → ℝ) : Prop :=
  Joint g ∧ ∀ u L, ‖g u L‖ ≤ B

theorem Family.test (h : Family B g) (u : ℝ) : Test B (g u) :=
  ⟨fun hl => h.1 measurable_const hl,h.2 u⟩

theorem constant_path (L : Log n) {Ω : Type} [MeasurableSpace Ω] :
    Path (fun _ : Ω => L) := by
  induction L with
  | nil => exact .nil
  | cons p L ih => exact .cons _ measurable_const ih

theorem avg_exchange (h : Family B g) (l : List ℝ) :
    avg M f b (fun L => ∫ u, g u L ∂unitBirth) l =
      ∫ u, avg M f b (g u) l ∂unitBirth := by
  have hi (L : Log n) : Integrable (fun u => g u L) unitBirth :=
    bounded (h.1 measurable_id (constant_path L)) (B := B) (fun _ => h.2 _ _)
  unfold avg total
  rw [integral_div,integral_finsetSum _ (fun i _ => hi _)]

theorem param_meas (h : Family B g) (m : ℕ) :
    Measurable (fun p : ℝ × (Fin m → ℝ) =>
      avg M f b (g p.1) (rings (schedule p.2) t)) :=
  avg_meas M f measurable_const measurable_snd (fun hl => h.1 measurable_fst hl) measurable_const

theorem given_exchange (h : Family B g) (m : ℕ) :
    given M f b (fun L => ∫ u, g u L ∂unitBirth) t m =
      ∫ u, given M f b (g u) t m ∂unitBirth := by
  let G := fun p : ℝ × (Fin m → ℝ) => avg M f b (g p.1) (rings (schedule p.2) t)
  have hi : Integrable G (unitBirth.prod (birthLaw m)) :=
    bounded (param_meas M f b t h m) (B := B) (fun p => avg_bound M f b (h.test p.1) _)
  simp only [given,avg_exchange M f b h]
  exact (integral_prod_symm G hi).symm.trans (integral_prod G hi)

theorem exchange (h : Family B g) :
    mean M f b (fun L => ∫ u, g u L ∂unitBirth) t =
      ∫ u, mean M f b (g u) t ∂unitBirth := by
  let G := fun p : ℝ × ℕ => given M f b (g p.1) t p.2
  have hm : Measurable G := measurable_from_prod_countable_left fun m =>
    ((param_meas M f b t h m).stronglyMeasurable.integral_prod_right'
      (ν := birthLaw m)).measurable
  have hi : Integrable G (unitBirth.prod (poissonMeasure n)) :=
    bounded hm (B := B) (fun p => given_bound M f b (h.test p.1) _ _)
  simp only [mean,given_exchange M f b t h]
  exact (integral_prod_symm G hi).symm.trans (integral_prod G hi)

theorem unit_interval (F : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, F u) = ∫ u, F u ∂unitBirth := by
  rw [intervalIntegral.integral_of_le zero_le_one,unitBirth,integral_Icc_eq_integral_Ioc]

theorem exchange_unit (h : Family B g) :
    mean M f b (fun L => ∫ u in (0:ℝ)..1, g u L) t =
      ∫ u in (0:ℝ)..1, mean M f b (g u) t := by
  simp only [unit_interval,exchange M f b t h]

end
end Secretary.Master.History
