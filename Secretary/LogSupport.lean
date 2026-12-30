import Secretary.LogAgreement

/-! All purchases pass replay on their own calendar. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open scoped Classical
variable (e : Fin n)

theorem run_compatible (l : List ℝ) (A : Items n) (w : Marks n l) :
    compatible M f b A (run M f (visible b) l A w) := by
  induction l generalizing A with
  | nil => trivial
  | cons t l ih =>
    obtain ⟨i,u⟩ := w
    by_cases hi : i ∈ roster M f A (visible b t)
    · simp only [run,ring,hi,ite_true,compatible]
      exact ⟨hi,ih _ u⟩
    · simp only [run,ring,hi,ite_false]
      exact ih A u

theorem mean_congr {φ ψ : Log n → ℝ} (s : ℝ)
    (he : ∀ L, compatible M f b ∅ L → bought L ⊆ visible b s → M.indep (bought L) = true → φ L = ψ L) :
    mean M f b φ s = mean M f b ψ s := by
  apply integral_congr_ae
  filter_upwards with m
  apply integral_congr_ae
  filter_upwards with u
  let l := rings (schedule u) s
  have ho : l.Pairwise (· ≤ ·) := (sorted u).sublist List.filter_sublist
  have hl : ∀ a ∈ l, a ≤ s := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  unfold avg total
  congr 1
  apply sum_congr rfl
  intro w _
  exact he _ (run_compatible M f b l ∅ w) (state M f l s b w ho hl).1 (state M f l s b w ho hl).2

def retained (φ : Log n → ℝ) (L : Log n) :=
  if compatible M f b ∅ L ∧ e ∉ bought L then φ L else 0

theorem retained_test {φ : Log n → ℝ} {B : ℝ} (h : Test B φ) :
    Test B (retained M f b e φ) := by
  constructor
  · intro Ω inst L hl
    obtain ⟨A,hA⟩ := hl.fixed
    simp only [retained,hA]
    apply Measurable.ite _ (h.1 hl) measurable_const
    rw [Set.ofPred_and]
    exact (compatible_meas M f hl measurable_const ∅).inter (by simp)
  · intro L
    unfold retained
    split
    · exact h.2 _
    · simpa using (norm_nonneg _).trans (h.2 L)

theorem retained_common (φ : Log n → ℝ) : Common M f b e (retained M f b e φ) := by
  intro L hn
  by_contra h
  exact hn (ite_eq_right h)

/-- Inserted and original laws, restricted to their common support.
The right-hand test is just replay, the left-hand test excludes the new buyer. -/
theorem supported (d : Fin n → ℝ) (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Icc cutoff 1)
    (ha : Adjacent b d e s) (he : s < b e) {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) :
    mean M f d (fun L => if e ∉ bought L then φ L else 0) s =
      discount cutoff (rate M b d) s *
        mean M f b (fun L => if compatible M f d ∅ L then φ L else 0) s := by
  have H := agreement M f b d e hn hs ha (retained_test M f d e h) (retained_common M f d e φ)
  refine Eq.trans (mean_congr M f d s ?_) (H.trans (congrArg
    (discount cutoff (rate M b d) s * ·) (mean_congr M f b s ?_)))
  · intro L hl _ _
    simp [retained,hl]
  · intro L _ hl _
    have hi : e ∉ bought L := fun h => he.not_ge ((mem_visible _ _ _).mp (hl h))
    simp [retained,hi]

end
end Secretary.Master.History
