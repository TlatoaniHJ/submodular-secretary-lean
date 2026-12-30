import Secretary.BatchDraw

/-! Between consecutive arrivals a refresh preserves the visible set, the purchase log and the unseen marker. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {s v B : ℝ} {G : Items n} {X : StateTest n} {L : Log n}

theorem batch_valid (hs : 0 < s) (hv : v ∈ Set.Icc s 1)
    (hc : stored s b = b) (hg : G ⊆ visible b s)
    {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    let d := batch b G s v u
    visible d v = visible b s ∧ stored v d = d := by
  have h1 (i : Fin n) (hi : b i ≤ s) : batch b G s v u i ≤ v := by
    rw [batch_apply]
    split
    · exact mul_le_of_le_one_right (hs.le.trans hv.1) (hu i).2
    · exact hi.trans hv.1
  have h2 (i : Fin n) (hi : ¬ b i ≤ s) : batch b G s v u i = 2 := by
    have hj : i ∉ G := fun h => hi ((mem_visible _ _ _).mp (hg h))
    have he := congrFun hc i
    simpa [batch_apply,hj] using (show b i = 2 by simpa [stored,hi] using he.symm)
  have ht : ¬ (2:ℝ) ≤ v := by linarith [hv.2]
  constructor
  · ext i
    rw [mem_visible,mem_visible]
    by_cases hi : b i ≤ s
    · exact iff_of_true (h1 i hi) hi
    · simp [h2 i hi,hi,ht]
  · ext i
    by_cases hi : b i ≤ s
    · exact ite_eq_left (h1 i hi)
    · simp [stored,h2 i hi]

def refreshed (s v : ℝ) (X : StateTest n) : StateTest n := fun c K =>
  ∫ u, X (batch c (roster M f (bought K) (visible c s)) s v u) K ∂birthLaw n

def refreshPart (v : ℝ) (X : StateTest n) : StateTest n := fun c K =>
  ∑ i, reset M f i v X c K / v

theorem refreshed_joint (h : Observes B X)
    {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {K : Ω → Log n}
    {p t : Ω → ℝ} (hc : Measurable c) (hl : Path K) (hp : Measurable p) (ht : Measurable t) :
    Measurable (fun w => refreshed M f (p w) (t w) X (c w) (K w)) := by
  obtain ⟨A,hA⟩ := hl.fixed
  simp only [refreshed,hA]
  apply select_real _ (visible_meas hc hp) (fun S w => ∫ u,
    X (batch (c w) (roster M f A S) (p w) (t w) u) (K w) ∂birthLaw n)
  intro S
  have hi := h.1 (batch_meas (roster M f A S)
    (hc.comp (measurable_fst (β := Fin n → ℝ))) (hp.comp measurable_fst)
    (ht.comp measurable_fst) measurable_snd) (hl.comp measurable_fst)
  exact (hi.stronglyMeasurable.integral_prod_right' (ν := birthLaw n)).measurable

theorem refreshed_obs (s v : ℝ) (h : Observes B X) : Observes B (refreshed M f s v X) :=
  ⟨fun hc hl => refreshed_joint M f h hc hl measurable_const measurable_const,
    fun _ _ => mean_norm fun _ => h.2 _ _⟩

theorem refreshed_start (hs : 0 < s) (X : StateTest n) (L : Log n) :
    refreshed M f s s X b L = X b L := by
  have he : (fun u => X (batch b (roster M f (bought L) (visible b s)) s s u) L) =ᵐ[birthLaw n]
      fun _ => X b L := by
    filter_upwards [unit_draws n] with u hu
    rw [batch_start b _ s hs hu]
  unfold refreshed
  rw [integral_congr_ae he]
  simp

end
end Secretary.Master.History
