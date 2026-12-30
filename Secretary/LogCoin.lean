import Secretary.LogInsertion
import Secretary.Kernel

/-! Interpret the post-refresh branch of the oracle program on any accurate cache. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open scoped Classical
variable (e : Fin n) (t : ℝ)

def success (g : ℝ → Log n → ℝ) (u : ℝ) (L : Log n) :=
  chance M b e t (t*u) * replayed M f b e t (t*u) (g (t*u)) L

theorem chance_bounds (β : ℝ) : chance M b e t β ∈ Set.Icc (0:ℝ) 1 := by
  have h₁ : 0 < max cutoff β := lt_max_of_lt_left cutoff_bounds.1
  have h₂ : 0 < max (max cutoff β) (Calendar.span M b e t) := lt_max_of_lt_left h₁
  exact ⟨div_nonneg h₁.le h₂.le,(div_le_one h₂).mpr (le_max_left _ _)⟩

theorem oracle_coin {m : Memory n} {L : Log n} {c : Fin n → ℝ}
    (ha : bought L ⊆ visible b t) (hc : Accurate f (visible b t) (bought L) m)
    (hd : Describes m.rows ∅ L) (ht : ∀ p ∈ L, p.1 ≤ t) (he : t < b e)
    (h : ∀ x ∈ visible b t, c x = b x) (g : ℝ → Log n → ℝ) (u : ℝ) :
    (∫ v in (0:ℝ)..1, successful M m (visible b t) (bought L) e t c f
      (fun β => g β L) u v) = success M f b e t g u L := by
  have he' : e ∉ visible b t := by simp [he.not_ge]
  have hdec (v : ℝ) : decision M (redraw m e u v) (visible b t) (bought L) e t c f = true ↔
      currentNominee M (visible b t) (bought L) e f ∧
      compatible M f (Function.update b e (t*u)) ∅ L ∧ v ≤ chance M b e t (t*u) := by
    simpa [redraw,proposedTime,chance] using
      decision_iff M (m := redraw m e u v) ha hc rfl hd ht rfl he' h
  have hb := chance_bounds M b e t (t*u)
  by_cases h₁ : currentNominee M (visible b t) (bought L) e f <;>
    by_cases h₂ : compatible M f (Function.update b e (t*u)) ∅ L <;>
    simp [successful,hdec,success,replayed,nominee,h₁,h₂,coin_mass _ _ hb.1 hb.2]

end
end Secretary.Master.History
