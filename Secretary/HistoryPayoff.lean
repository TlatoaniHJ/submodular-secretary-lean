import Secretary.HistoryGenerator
import Secretary.MasterLimit

/-! The history law in the averaged generator has the same value as the master clock of the 1/e proof. The birth law is integrated last here and first in the payment analysis. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (t : ℝ) (g : Objective n)

def expectation (X : StateTest n) :=
  ∫ c, mean M f c (stay t X c) t ∂birthLaw n

def payoff : StateTest n := fun _ L => g (bought L)

theorem payoff_obs {B : ℝ} (h : ∀ A, ‖g A‖ ≤ B) : Observes B (payoff g) := by
  refine ⟨?_,fun _ _ => h _⟩
  intro Ω inst c L _ hl
  obtain ⟨A,hA⟩ := hl.fixed
  simp only [payoff,hA]
  exact measurable_const

theorem given_value (m : ℕ) :
    (∫ c, given M f c (payoff g c) t m ∂birthLaw n) =
      Probe.given M f (fun A _ _ => g A : Probe n) 0 t m := by
  let F := fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
    avg M f p.1 (payoff g p.1) (rings (schedule p.2) t)
  obtain ⟨B,hB⟩ := Probe.bounded_probe (fun A _ _ => g A : Probe n)
  have h := payoff_obs g (B := B) (fun A => hB A ∅ ∅)
  have hm : Measurable F := avg_meas M f measurable_fst measurable_snd
    (fun hl => h.1 measurable_fst hl) measurable_const
  have hi : Integrable F ((birthLaw n).prod (birthLaw m)) :=
    bounded hm (B := B) fun p => avg_bound M f p.1 (h.test p.1) _
  exact (integral_prod F hi).symm.trans (integral_prod_symm F hi)

theorem value : expectation M f t (payoff g) = observed M f g t := by
  let G := fun p : (Fin n → ℝ) × ℕ => given M f p.1 (payoff g p.1) t p.2
  obtain ⟨B,hB⟩ := Probe.bounded_probe (fun A _ _ => g A : Probe n)
  have h := payoff_obs g (B := B) (fun A => hB A ∅ ∅)
  have hm : Measurable G := by
    apply measurable_from_prod_countable_left
    intro m
    have hg : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
        avg M f p.1 (payoff g p.1) (rings (schedule p.2) t)) :=
      avg_meas M f measurable_fst measurable_snd (fun hl => h.1 measurable_fst hl) measurable_const
    exact (hg.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable
  have hi : Integrable G ((birthLaw n).prod (poissonMeasure n)) :=
    bounded hm (B := B) fun p => given_bound M f p.1 (h.test p.1) _ _
  refine Eq.trans ((integral_prod G hi).symm.trans (integral_prod_symm G hi)) ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (given_value M f t g))

theorem start (hn : 0 < n) {B : ℝ} {X : StateTest n} (h : Observes B X) :
    expectation M f cutoff X = ∫ c, X (stored cutoff c) [] ∂birthLaw n := by
  apply integral_congr_ae
  filter_upwards with c
  rw [equation M f c hn ((stay_obs cutoff h).test c) cutoff ⟨le_rfl,cutoff_bounds.2⟩]
  simp [stay]

theorem final_value (hn : 0 < n) (hf : Nonnegative f) (hs : Submodular f)
    (hm : MonotoneObjective f) (A : Items n) (hi : M.indep A = true) :
    cutoff * f A ≤ expectation M f 1 (payoff f) := by
  rw [value]
  exact master_value M f hn hf hs hm A hi

end
end Secretary.Master.History
