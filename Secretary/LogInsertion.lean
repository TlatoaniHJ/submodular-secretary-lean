import Secretary.LogSupport
import Secretary.Proposal

/-! Insertion identity for the actual Poisson purchase log, without assuming a density of histories. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

open scoped Classical
variable (e : Fin n) (t β : ℝ)

def chance : ℝ := max cutoff β / max (max cutoff β) (Calendar.span M b e t)

theorem adjacent_update (he : t < b e) :
    Adjacent b (Function.update b e β) e t := by
  intro v hv
  rw [visible_update b e β v (hv.trans_lt he)]
  split
  · exact ⟨subset_insert _ _,Subset.rfl⟩
  · exact ⟨Subset.rfl,subset_insert _ _⟩

theorem discount_eq (ht : cutoff ≤ t) (hb : β ≤ t) (he : t < b e)
    (hi : M.indep {e} = true) :
    discount cutoff (rate M b (Function.update b e β)) t = chance M b e t β := by
  have hp : 0 < max cutoff β := lt_max_of_lt_left cutoff_bounds.1
  have hq : 0 < max (max cutoff β) (Calendar.span M b e t) := lt_max_of_lt_left hp
  unfold discount
  rw [funext (rate_eq M b (Function.update b e β)),intervalIntegral.integral_sub
    (hazard_integrable M [] _ ht) (hazard_integrable M [] b ht),
    extra_hazard M b e t [] β ht hb he hi,Real.exp_neg,Real.exp_log (div_pos hq hp),
    inv_div,chance]

theorem inserted (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1) (hb : β ≤ t) (he : t < b e)
    (hi : M.indep {e} = true) {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) :
    mean M f (Function.update b e β) (fun L => if e ∉ bought L then φ L else 0) t =
      chance M b e t β *
        mean M f b (fun L => if compatible M f (Function.update b e β) ∅ L
          then φ L else 0) t := by
  rw [supported M f b e _ hn ht (adjacent_update b e t β he) he h,
    discount_eq M b e t β ht.1 hb he hi]

def nominee (φ : Log n → ℝ) (L : Log n) :=
  if currentNominee M (visible b t) (bought L) e f then φ L else 0

theorem nominee_test {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) :
    Test B (nominee M f b e t φ) := by
  constructor
  · intro Ω inst L hl
    obtain ⟨A,hA⟩ := hl.fixed
    simp only [nominee,hA]
    split
    · exact h.1 hl
    · exact measurable_const
  · intro L
    unfold nominee
    split
    · exact h.2 _
    · simpa using (norm_nonneg _).trans (h.2 L)

def replayed (φ : Log n → ℝ) (L : Log n) :=
  if compatible M f (Function.update b e β) ∅ L then nominee M f b e t φ L else 0

theorem nominee_insertion (hn : 0 < n) (ht : t ∈ Set.Icc cutoff 1) (hb : β ≤ t)
    (he : t < b e) {B : ℝ} {φ : Log n → ℝ} (h : Test B φ) :
    mean M f (Function.update b e β) (nominee M f b e t φ) t =
      chance M b e t β * mean M f b (replayed M f b e t β φ) t := by
  have hd : visible (Function.update b e β) t = insert e (visible b t) := by
    rw [visible_update b e β t he,ite_eq_left hb]
  by_cases hi : M.indep {e} = true
  · refine Eq.trans (mean_congr M f _ t ?_) (inserted M f b e t β hn ht hb he hi
      (nominee_test M f b e t h))
    intro L _ ha hI
    rw [hd] at ha
    by_cases hj : currentNominee M (visible b t) (bought L) e f
    · have hx := nominee_basis M univ (bought L) (insert e (visible b t))
        (fun i => f (insert i (bought L))) ha (subset_univ _) hI
      exact (ite_eq_left (mem_sdiff.mp (hx.1 hj)).2).symm
    · simp [nominee,hj]
  have hz (L : Log n) (ha : bought L ⊆ insert e (visible b t)) (hI : M.indep (bought L) = true) :
      nominee M f b e t φ L = 0 := by
    unfold nominee
    split
    next hj =>
      have hx := nominee_basis M univ (bought L) (insert e (visible b t))
        (fun i => f (insert i (bought L))) ha (subset_univ _) hI
      exact (hi (M.hereditary (singleton_subset_iff.mpr (mem_union_right _ hj))
        hx.2.1.2.1)).elim
    · rfl
  rw [mean_congr M f (Function.update b e β) (φ := nominee M f b e t φ) (ψ := fun _ => 0) t
    (fun L _ ha hI => hz L (hd ▸ ha) hI),
    mean_congr M f b (φ := replayed M f b e t β φ) (ψ := fun _ => 0) t
      (fun L _ ha hI => by simp [replayed,hz L (ha.trans (subset_insert _ _)) hI])]
  simp [mean,given,avg,total]

end
end Secretary.Master.History
