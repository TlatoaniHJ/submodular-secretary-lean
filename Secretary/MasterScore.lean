import Secretary.ResidualRatio
import Secretary.Master

/-! Mark averages for the clock process. Bounds hold for all schedules,
including zero marks, and no order assumption is needed to compare two
observations with the same ring list. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Coupling Residual Calendar
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z s : ℝ)
variable (l : List ℝ) (b : Fin n → ℝ)

def score := (∑ u, total M f X V z b s l u) / (Fintype.card (Marks n l) : ℝ)

theorem score_integrable : Integrable (score M f X V z s l) (birthLaw n) :=
  (integrable_finsetSum _ fun u _ => total_integrable M f X V z s l u).div_const _

theorem score_mean :
    (∫ b, score M f X V z s l b ∂birthLaw n) = potential M f X V z s l := by
  unfold score potential
  rw [integral_div,integral_finsetSum _ (fun u _ => total_integrable M f X V z s l u)]

theorem total_bounds (u : Marks n l) :
    total M f X V z b s l u ∈ Set.Icc (0:ℝ) (2*n) := by
  have hc (S : Items n) : S.card ≤ n := by simpa using card_le_univ S
  have hr (A S : Items n) : Residual.rank M A S X f V z ≤ n := by
    apply (Nat.sub_le _ _).trans
    exact Finset.sup_le fun i _ => hc i
  unfold total
  dsimp only
  constructor
  · positivity
  · rw [two_mul]
    exact add_le_add (by exact_mod_cast hc _) (by exact_mod_cast hr _ _)

theorem score_bounds : score M f X V z s l b ∈ Set.Icc (0:ℝ) (2*n) := by
  unfold score
  have ht := total_bounds M f X V z s l b
  refine ⟨div_nonneg (sum_nonneg fun u _ => (ht u).1) (by positivity),?_⟩
  by_cases h : Fintype.card (Marks n l) = 0
  · simp [h]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
  apply (sum_le_sum (s := univ) fun u _ => (ht u).2).trans
  simp [mul_comm]

theorem mean_bounds {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {g : α → ℝ} {B : ℝ} (hi : Integrable g μ) (h : ∀ a, g a ∈ Set.Icc 0 B) :
    (∫ a, g a ∂μ) ∈ Set.Icc 0 B := by
  refine ⟨integral_nonneg (fun a => (h a).1),?_⟩
  simpa using integral_mono hi (integrable_const B) fun a => (h a).2

theorem potential_bounds : potential M f X V z s l ∈ Set.Icc (0:ℝ) (2*n) := by
  rw [← score_mean]
  exact mean_bounds (score_integrable ..) (score_bounds M f X V z s l)

theorem potential_mono {t : ℝ} (hst : s ≤ t) :
    potential M f X V z s l ≤ potential M f X V z t l := by
  rw [← score_mean,← score_mean]
  apply integral_mono (score_integrable ..) (score_integrable ..)
  intro b
  unfold score
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u _
  apply add_le_add le_rfl
  apply Nat.cast_le.mpr
  apply Nat.sub_le_sub_right
  apply M.rank_mono
  apply union_subset_union (Subset.refl _)
  exact filter_subset_filter _ (sdiff_subset_sdiff (visible_mono b hst) (Subset.refl _))

end
end Secretary.Master
