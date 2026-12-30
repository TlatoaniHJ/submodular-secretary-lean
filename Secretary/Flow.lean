import Secretary.Observe

/-! The birth contribution to residual rank for fixed ring times,
averaged over independent uniform births and all master-clock marks. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Residual
open Coupling
open scoped Classical
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z s : ℝ)
variable (l : List ℝ)

def pressure :=
  (∑ x, ∑ u, ∫ b, indicator M f X V z s l x u b ∂birthLaw n) /
    (Fintype.card (Marks n l) : ℝ)

def potential :=
  (∑ u, ∫ b, total M f X V z b s l u ∂birthLaw n) / (Fintype.card (Marks n l) : ℝ)

theorem flow (hm : MonotoneObjective f) (hs : Submodular f)
    (ht : l.Pairwise (· ≤ ·)) (horizon : s ∈ Set.Icc (0:ℝ) 1) :
    s * pressure M f X V z s l ≤ potential M f X V z s l := by
  let g := indicator M f X V z s l
  let a := fun x u (b : Fin n → ℝ) => if b x ≤ s then g x u b else 0
  let d := fun u b => total M f X V z b s l u
  have ha (x : Fin n) (u : Marks n l) : Integrable (a x u) (birthLaw n) :=
    (indicator_integrable M f X V z s l x u).indicator
      (measurableSet_le (measurable_pi_apply x) measurable_const)
  have hd (u : Marks n l) : Integrable (d u) (birthLaw n) :=
    total_integrable M f X V z s l u
  have he (x : Fin n) (u : Marks n l) :
      (∫ b, a x u b ∂birthLaw n) = s * ∫ b, g x u b ∂birthLaw n := by
    apply separate x (g x u) s horizon
    intro b r
    simp only [g,indicator,pivotal_update]
  have hle (b : Fin n → ℝ) : ∑ x, ∑ u, a x u b ≤ ∑ u, d u b := by
    simpa only [a,g,indicator,d,ite_and] using mark_bound M f X V z b s l hm hs ht
  have hi (x : Fin n) := integrable_finsetSum univ (fun u _ => ha x u)
  have h := integral_mono (integrable_finsetSum univ (fun x _ => hi x))
    (integrable_finsetSum univ (fun u _ => hd u)) hle
  rw [integral_finsetSum _ (fun x _ => hi x),integral_finsetSum _ (fun u _ => hd u)] at h
  simp only [fun x => integral_finsetSum univ (fun u _ => ha x u),he,← mul_sum] at h
  unfold pressure potential
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

end
end Secretary.Residual
