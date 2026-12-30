import Secretary.ReplayValue
import Secretary.ProgramReplay

/-! Reindex the finite permutation average. Fixing the private clock sample first avoids requiring a measurable choice of a sorting permutation. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)


def actual (p : Inputs n) (π : Equiv.Perm (Fin n)) :=
  (algorithm n).payoff M f π (pack p)

def reassigned (p : Inputs n) (ρ : Equiv.Perm (Fin n)) :=
  reward M f f (p.1 ∘ ρ) p.2

theorem ordered_payoff (p : Inputs n) (hc : Function.Injective p.1)
    (ht : ∀ i, p.1 i ≤ 1) (hr : ∀ i, Good (p.2 i))
    (σ : Equiv.Perm (Fin n)) (hσ : (List.finRange n).map (p.1 ∘ σ) = clocks p.1)
    (π : Equiv.Perm (Fin n)) :
    actual M f p π = reassigned M f p (π.symm.trans σ) := by
  let ρ := π.symm.trans σ
  let b := p.1 ∘ ρ
  let l := (List.finRange n).map π
  have hb : Function.Injective b := hc.comp ρ.injective
  have hu : ∀ i, i ∈ l := fun i => List.mem_map.mpr ⟨π.symm i,by simp,π.apply_symm_apply _⟩
  have hm : clocks p.1 = l.map b := by
    rw [← hσ]
    simp [l,b,ρ,List.map_map,Function.comp_def]
  have h := sorted_clocks p.1
  rw [hm] at h
  have hle : l.Pairwise (fun i j => b i ≤ b j) := List.pairwise_map.mp h
  have hd : l.Nodup := (List.nodup_finRange n).map π.injective
  have ho : l.Pairwise (fun i j => b i < b j) :=
    (hle.and hd).imp (fun h => lt_of_le_of_ne h.1 (fun he => h.2 (hb he)))
  exact congrArg f (program_eq M f p b hr hb (fun i => ht _) l ho hu hm)

theorem payoff_sum (p : Inputs n) (hc : Function.Injective p.1)
    (ht : ∀ i, p.1 i ≤ 1) (hr : ∀ i, Good (p.2 i)) :
    (∑ π, actual M f p π) = ∑ ρ, reassigned M f p ρ := by
  obtain ⟨σ,hσ⟩ := label_order p.1
  let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun π => π.symm.trans σ,fun ρ => σ.trans ρ.symm,
      fun π => by ext i; simp,fun ρ => by ext i; simp⟩
  exact (sum_congr rfl (fun π _ => ordered_payoff M f p hc ht hr σ hσ π)).trans
    (Equiv.sum_comp E (reassigned M f p))

end
end Secretary.Master.History.Online
