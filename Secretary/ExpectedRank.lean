import Secretary.PurchaseRate

/-! The nomination bound holds after averaging over the identical
births, ring schedule and mark sequence used for the purchase count. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Master
open Coupling Residual Calendar Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

theorem Statistic.sum_le (F G H : Statistic n) (s : ℝ)
    (h : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → (∀ t ∈ l, t ≤ s) →
      F.read s l + G.read s l ≤ H.read s l) :
    F.mean s + G.mean s ≤ H.mean s := by
  unfold Statistic.mean
  rw [← integral_add (F.given_integrable s) (G.given_integrable s)]
  apply integral_mono ((F.given_integrable s).add (G.given_integrable s)) (H.given_integrable s)
  intro m
  dsimp only [Pi.add_apply,Statistic.given]
  rw [← integral_add (F.integrable s m) (G.integrable s m)]
  apply integral_mono ((F.integrable s m).add (G.integrable s m)) (H.integrable s m)
  intro u
  exact h _ ((sorted u).sublist List.filter_sublist) fun _ ha =>
    of_decide_eq_true (List.mem_filter.mp ha).2

theorem expected_bound (s : ℝ) :
    (buy M f X V z).mean s + (nominate M f X V z).mean s ≤
      (combined M f X V z).mean s := by
  apply Statistic.sum_le
  intro l ho hl
  let P := purchases f X V z
  let C := candidates M f X V z
  change P.read M f s l + C.read M f s l ≤ potential M f X V z s l
  unfold Tally.read
  rw [← score_mean,← integral_add (P.avg_integrable M f s l) (C.avg_integrable M f s l)]
  apply integral_mono ((P.avg_integrable M f s l).add (C.avg_integrable M f s l))
    (score_integrable ..)
  intro b
  dsimp only [Pi.add_apply,Tally.avg,score]
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  obtain ⟨ha,hi⟩ := state M f l s b u ho hl
  exact add_le_add le_rfl (Nat.cast_le.mpr
    (candidate_bound M f X V z _ _ ha hi))

/-- N is the primitive of the rate. On [cutoff,1] it equals the actual
mean count by purchase_identity. -/
def N := primitive (nominate M f X V z)
def K := (nominate M f X V z).mean
def R (s : ℝ) := (combined M f X V z).mean s - N M f X V z s

theorem total_eq (s : ℝ) :
    N M f X V z s + R M f X V z s = (combined M f X V z).mean s :=
  by unfold R; ring

theorem rate (hn : 0 < n) :
    ∀ᵐ s ∂volume.restrict (Set.Icc cutoff 1),
      0 ≤ K M f X V z s ∧ K M f X V z s ≤ R M f X V z s ∧
      deriv (N M f X V z) s = K M f X V z s / s := by
  filter_upwards [primitive_rate (nominate M f X V z) ((candidates M f X V z).observable_stat M f),
    ae_restrict_mem measurableSet_Icc] with s hd hs
  refine ⟨((nominate M f X V z).mean_bounds' s).1,?_,hd⟩
  unfold R N
  rw [← purchase_identity M f X V z hn s hs]
  exact le_sub_iff_add_le'.mpr (expected_bound M f X V z s)

end
end Secretary.Master
