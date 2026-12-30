import Secretary.BirthLaw
import Secretary.Charge

/-! For fixed clock marks and times, the auxiliary purchase log and
the pivotal events depend only on a finite array of comparisons. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary
open Calendar Payments Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem Coupling.run_eq {P Q : ℝ → Items n} (l : List ℝ)
    (he : ∀ t ∈ l, P t = Q t) (A : Items n) (u : Marks n l) :
    run M f P l A u = run M f Q l A u := by
  induction l generalizing A with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨i,u⟩ := u
    rw [run,run,he t (List.mem_cons_self ..)]
    simp only [ih (fun b hb => he b (List.mem_cons_of_mem _ hb))]

namespace Residual
open scoped Classical
variable (X : Items n) (V z s : ℝ) (l : List ℝ)

theorem observable (g : (Fin n → ℝ) → ℝ)
    (h : ∀ b c, visible b s = visible c s →
      (∀ t ∈ l, visible b t = visible c t) → g b = g c) :
    Integrable g (birthLaw n) := by
  let T := insert s l.toFinset
  let q := fun (b : Fin n → ℝ) (j : T × Fin n) => decide (b j.2 ≤ j.1.val)
  have hq : Measurable q := by
    apply Measurable.of_eval
    intro j
    exact measurable_decision (measurableSet_le (measurable_pi_apply _) measurable_const)
  have hf : g.FactorsThrough q := by
    intro b c he
    have hh (t : ℝ) (ht : t ∈ T) : visible b t = visible c t := by
      ext i
      simpa [q] using congrFun he (⟨t,ht⟩,i)
    exact h b c (hh s (mem_insert_self ..)) (fun t ht =>
      hh t (mem_insert_of_mem (List.mem_toFinset.mpr ht)))
  let G := Function.extend q g (fun _ => 0)
  have hG : Measurable (fun b => G (q b)) := (measurable_of_countable G).comp hq
  have he : (fun b => G (q b)) = g := funext (hf.extend_apply _)
  obtain ⟨j,_,hm⟩ := univ.exists_max_image (fun i => ‖G i‖) univ_nonempty
  rw [← he]
  exact (integrable_const ‖G j‖).mono' hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun b => hm (q b) (mem_univ _))

theorem total_integrable (u : Marks n l) :
    Integrable (fun b => total M f X V z b s l u) (birthLaw n) := by
  apply observable s l
  intro b c he ht
  simp only [total,he,run_eq M f l ht]

def indicator (x : Fin n) (u : Marks n l) (b : Fin n → ℝ) :=
  if pivotal M f X V z b s l x u then (1:ℝ) else 0

theorem indicator_integrable (x : Fin n) (u : Marks n l) :
    Integrable (indicator M f X V z s l x u) (birthLaw n) := by
  apply observable s l
  intro b c he ht
  have hd : ∀ t ∈ l, eraseAt x (visible b) t = eraseAt x (visible c) t := by
    intro t h
    rw [eraseAt,eraseAt,ht t h]
  have he' : pivotal M f X V z b s l x u ↔ pivotal M f X V z c s l x u := by
    rw [pivotal,pivotal,he,run_eq M f l hd]
  simp only [indicator,he']

end Residual
end
end Secretary
