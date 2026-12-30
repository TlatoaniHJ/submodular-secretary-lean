import Secretary.BatchState

/-! The actual batched refresh draws solve the refresh part of the history equation on every gap between consecutive arrivals. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {s t v B : ℝ} {X : StateTest n} {L : Log n}

theorem reset_normal (hs : 0 < s) (hv : v ∈ Set.Ioc s 1)
    (hc : stored s b = b) (ha : bought L ⊆ visible b s) (hi : M.indep (bought L) = true)
    (X : StateTest n) :
    Cube.normal (fun w => X (replaceAfter b (roster M f (bought L) (visible b s)) s w) L) v =
      refreshed M f s v (refreshPart M f v X) b L := by
  let G := roster M f (bought L) (visible b s)
  have hg : G ⊆ visible b s := by
    have h := nominee_basis M univ (bought L) (visible b s)
      (fun i => f (insert i (bought L))) ha (subset_univ _) hi
    exact fun i h' => (mem_sdiff.mp (h.1 h')).1
  apply integral_congr_ae
  filter_upwards [unit_draws n] with u hu
  obtain ⟨h1,h2⟩ := batch_valid b hs ⟨hv.1.le,hv.2⟩ hc hg hu
  refine sum_congr rfl fun i _ => ?_
  change (X (replaceAfter b G s (Function.update (Cube.stretch univ v u) i v)) L -
      X (batch b G s v u) L) / v = reset M f i v X (batch b G s v u) L / v
  rw [replace_one b G s v u i hv.1,reset,change,h1]
  unfold move stay
  rw [h2]
  by_cases hh : i ∈ G
  · rw [ite_eq_left hh,ite_eq_left hh]
  · rw [ite_eq_right hh,ite_eq_right hh,sub_self]

theorem refresh_equation (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hc : stored s b = b) (ha : bought L ⊆ visible b s) (hi : M.indep (bought L) = true)
    (h : Observes B X) :
    IntervalIntegrable (fun v => refreshed M f s v (refreshPart M f v X) b L) volume s t ∧
    refreshed M f s t X b L - X b L =
      ∫ v in s..t, refreshed M f s v (refreshPart M f v X) b L := by
  let G := roster M f (bought L) (visible b s)
  let F := fun w => X (replaceAfter b G s w) L
  have hm : Measurable F := h.1 (replace_meas G measurable_const measurable_const measurable_id)
    (constant_path L)
  obtain ⟨hj,he⟩ := Cube.equation hs hst ht hm (B := B) (fun _ => h.2 _ _)
  have hq : Cube.normal F =ᵐ[volume.restrict (Set.uIoc s t)]
      fun v => refreshed M f s v (refreshPart M f v X) b L := by
    rw [Set.uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact reset_normal M f b hs ⟨hv.1,hv.2.trans ht⟩ hc ha hi X
  change refreshed M f s t X b L - refreshed M f s s X b L = _ at he
  rw [refreshed_start M f b hs X L] at he
  exact ⟨hj.congr_ae hq, he.trans (intervalIntegral.integral_congr_ae_restrict hq)⟩

theorem refresh_payoff (s t : ℝ) (L : Log n) (g : Objective n) :
    refreshed M f s t (payoff g) b L = g (bought L) := by
  simp [refreshed,payoff]

end
end Secretary.Master.History
