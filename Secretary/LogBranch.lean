import Secretary.LogTransfer

/-! One arrival after refresh, with both rejection and purchase payoffs. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (e : Fin n) (t : ℝ) {B C : ℝ} {g : ℝ → Log n → ℝ} {r : Log n → ℝ}

theorem Path.comp {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {L : Ω → Log n} (hl : Path L) {a : X → Ω} (ha : Measurable a) :
    Path (fun w => L (a w)) := by
  induction hl with
  | nil => exact .nil
  | cons i ht _ ih => exact .cons i (ht.comp ha) ih

theorem Family.integrable (h : Family B g) (L : Log n) :
    IntervalIntegrable (fun u => g u L) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact bounded (h.1 measurable_id (constant_path L)) (B := B) fun u => h.2 u L

theorem Family.average (h : Family B g) :
    Test B (fun L => ∫ u in (0:ℝ)..1, g u L) := by
  simp only [unit_interval]
  constructor
  · intro Ω inst L hl
    have hm : Measurable (fun p : Ω × ℝ => g p.2 (L p.1)) :=
      h.1 measurable_snd (hl.comp measurable_fst)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := unitBirth)).measurable
  · exact fun L => mean_norm fun u => h.2 u L

def delta (g : ℝ → Log n → ℝ) (r : Log n → ℝ) (β : ℝ) (L : Log n) := g β L - r L

theorem delta_family (hg : Family B g) (hr : Test C r) : Family (B+C) (delta g r) :=
  ⟨fun hu hl => (hg.1 hu hl).sub (hr.1 hl),
    fun u L => (norm_sub_le _ _).trans (add_le_add (hg.2 u L) (hr.2 L))⟩

def transition (g : ℝ → Log n → ℝ) (r : Log n → ℝ) (L : Log n) :=
  r L + ∫ u in (0:ℝ)..1, success M f b e t (delta g r) u L

theorem oracle_transition {m : Memory n} {L : Log n} {c : Fin n → ℝ}
    (ha : bought L ⊆ visible b t) (hc : Accurate f (visible b t) (bought L) m)
    (hd : Describes m.rows ∅ L) (ht : ∀ p ∈ L, p.1 ≤ t) (he : t < b e)
    (h : ∀ x ∈ visible b t, c x = b x) (hg : Family B g) (hr : Test C r) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        branchPayoff M m (visible b t) (bought L) e t c f (fun β => g β L) (r L) u v) =
      transition M f b e t g r L := by
  have eq (u : ℝ) :
      (∫ v in (0:ℝ)..1, branchPayoff M m (visible b t) (bought L) e t c f
        (fun β => g β L) (r L) u v) = r L + success M f b e t (delta g r) u L := by
    rw [split_branch M ha hc rfl hd ht rfl he h]
    exact congrArg (r L + ·) (oracle_coin M f b e t ha hc hd ht he h (delta g r) u)
  simp only [eq]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((success_family M f b e t (delta_family hg hr)).integrable L)]
  simp [transition]

/-- The conditional Poisson history, averaged through the actual two-branch
kernel, equals rejection by default plus the nominee correction on the
augmented clock. No likelihood or equality of history laws is assumed. -/
theorem transition_transfer (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1)
    (he : t < b e) (hg : Family B g) (hr : Test C r) :
    mean M f b (transition M f b e t g r) t =
      mean M f b r t + t⁻¹ * ∫ β in (0:ℝ)..t,
        mean M f (Function.update b e β) (nominee M f b e t (delta g r β)) t := by
  have h := delta_family hg hr
  rw [mean_affine M f b hr (success_family M f b e t h).average 1 t _
    (fun L _ _ => by simp [transition]),one_mul,proposal_transfer M f b e t hn ht he h]

end
end Secretary.Master.History
