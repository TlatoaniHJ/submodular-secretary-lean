import Secretary.LogRestriction

/-! The excess exit rate on common histories depends only on the two visible ranks. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {φ ψ : Log n → ℝ} {B C : ℝ}

theorem mean_affine (h : Test B φ) (k : Test C ψ) (r s : ℝ)
    (g : Log n → ℝ) (he : ∀ L, bought L ⊆ visible b s → M.indep (bought L) = true →
        g L = φ L + r * ψ L) :
    mean M f b g s = mean M f b φ s + r * mean M f b ψ s := by
  unfold mean
  rw [← integral_const_mul,← integral_add (int_given M f b h s)
    ((int_given M f b k s).const_mul r)]
  apply integral_congr_ae
  filter_upwards with m
  unfold given
  rw [← integral_const_mul,← integral_add (int_avg M f b h s m)
    ((int_avg M f b k s m).const_mul r)]
  apply integral_congr_ae
  filter_upwards with u
  let l := rings (schedule u) s
  have ho : l.Pairwise (· ≤ ·) := (sorted u).sublist List.filter_sublist
  have hl : ∀ a ∈ l, a ≤ s := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  unfold avg total
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro w _
  obtain ⟨ha,hi⟩ := state M f l s b w ho hl
  exact he _ ha hi

variable (d : Fin n → ℝ) (e : Fin n)

def rate (M : Constraint n) (b d : Fin n → ℝ) (s : ℝ) := gap M b d s / s

theorem rate_eq (s : ℝ) :
    rate M b d s = hazard M [] d s - hazard M [] b s := by
  simp only [rate,gap,hazard,div_eq_mul_inv]
  ring

theorem rate_integrable :
    IntervalIntegrable (rate M b d) volume cutoff 1 := by
  simp only [funext (rate_eq M b d)]
  exact (hazard_integrable M [] d cutoff_bounds.2).sub
    (hazard_integrable M [] b cutoff_bounds.2)

theorem loss (h : Test B φ) (hc : Common M f d e φ) (s : ℝ)
    (hub : visible b s ⊆ visible d s) (hdu : visible d s ⊆ insert e (visible b s)) :
    mean M f b (drift M f b φ s) s / s - rate M b d s * mean M f b φ s =
      mean M f b (drift M f d φ s) s / s := by
  rw [mean_affine M f b (drift_test M f d h s) h (gap M b d s) s _
    (drift_restrict M f b d e hc s hub hdu),rate,add_div,mul_div_right_comm,add_sub_cancel_right]

end
end Secretary.Master.History
