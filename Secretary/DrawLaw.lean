import Secretary.Draw

/-! Enlarge a finite law of past histories by the next rank choice.
The nominees can depend on the entire history. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω]
variable (f : Objective n) (s : Ω → State n)
variable (w : Ω → ℝ) (G : Ω → Items n) (ℓ : ℕ)
variable (hl : 0 < ℓ) (hc : ∀ ω, (G ω).card ≤ ℓ)

def joint (z : Ω × Option (Fin n)) := w z.1 * draw ℓ (G z.1) z.2

def nextState (z : Ω × Option (Fin n)) := advance f (s z.1) (G z.1) z.2

omit [Fintype Ω] in
theorem joint_nonneg (hw : ∀ ω, 0 ≤ w ω) (z : Ω × Option (Fin n)) :
    0 ≤ joint w G ℓ z := mul_nonneg (hw z.1) (draw_nonneg _ _ _)

theorem joint_sum (g : Ω × Option (Fin n) → ℝ) :
    ∑ z, joint w G ℓ z * g z =
      ∑ ω, w ω * ∑ u, draw ℓ (G ω) u * g (ω,u) := by
  simp only [Fintype.sum_prod_type,joint,mul_assoc,mul_sum]

include hl hc in
theorem joint_mass (hw : ∑ ω, w ω = 1) : ∑ z, joint w G ℓ z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [joint,← mul_sum,fun ω => draw_total _ ℓ hl (hc ω),mul_one,hw]

include hl hc in
theorem marginal (p : Ω → Prop) [DecidablePred p] :
    (∑ z, if p z.1 then joint w G ℓ z else 0) =
      ∑ ω, if p ω then w ω else 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ω _
  by_cases h : p ω
  · simp only [h,ite_true,joint,← mul_sum,draw_total _ ℓ hl (hc ω),mul_one]
  · simp [h]

theorem joint_value :
    ∑ z, joint w G ℓ z * f (nextState f s G z).bought =
      ∑ ω, w ω * mean f (s ω).bought ℓ (G ω) := by
  rw [joint_sum]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (draw_value f (s ω) (G ω) ℓ)

include hl hc in
theorem joint_seen (x : Fin n) :
    (∑ z, if x ∈ (nextState f s G z).seen then joint w G ℓ z else 0) =
      ∑ ω, w ω * proposed ℓ (s ω).seen (G ω) x := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ω _
  rw [← draw_seen f (s ω) _ _ hl (hc ω) x]
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : x ∈ (advance f (s ω) (G ω) u).seen <;> simp [joint,nextState,hu]

end
end Secretary.RankStop
