import Secretary.Spanning
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Pointwise density ratio for the proposal in an arrival transition.
Births later than the transition time represent absent elements. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Calendar
open Arrival Payments
noncomputable section
variable {n : ℕ} (M : Constraint n) (τ : Fin n → ℝ) (e : Fin n) (t : ℝ)

def span := sigma M (insert e (visible τ t)) e τ t (visible τ t)

theorem span_le : span M τ e t ≤ t :=
  sigma_le M _ e τ t _ fun _ hx => (mem_visible _ _ _).mp hx

theorem visible_update (β w : ℝ) (h : w < τ e) :
    visible (Function.update τ e β) w =
      if β ≤ w then insert e (visible τ w) else visible τ w := by
  ext i
  by_cases hi : i = e
  · subst i
    split <;> simp_all [h.not_ge]
  · split <;> simp [hi]

theorem rank_before (he : t < τ e) (hi : M.indep {e} = true) {w : ℝ} (hw : w < t) :
    M.rank (insert e (visible τ w)) = M.rank (visible τ w) +
      if w < span M τ e t then 1 else 0 := by
  have eq : (visible τ t).filter (fun x => τ x ≤ w) = visible τ w := by
    ext x
    simp only [mem_filter, mem_visible]
    exact and_iff_right_of_imp fun h => h.trans hw.le
  have he' : e ∉ visible τ t := by simp [he.not_ge]
  have h := sigma_rank M (insert e (visible τ t)) e τ t (visible τ t) w hw
    he' (subset_insert _ _) (mem_insert_self _ _) hi
  dsimp only at h
  rw [eq] at h
  exact h

theorem extra_rate (l : Log n) (β : ℝ) (he : t < τ e) (hi : M.indep {e} = true)
    {w : ℝ} (hw : w < t) :
    hazard M l (Function.update τ e β) w - hazard M l τ w =
      if β ≤ w ∧ w < span M τ e t then w⁻¹ else 0 := by
  unfold hazard
  rw [visible_update τ e β w (hw.trans he)]
  split
  next hb =>
    rw [rank_before M τ e t he hi hw]
    by_cases hf : w < span M τ e t <;> simp [hb,hf]
    ring
  next hb => simp [hb]

private theorem integrate_extra {p a s t β : ℝ} {g : ℝ → ℝ}
    (hp : 0 < p) (hpt : p ≤ t) (hb : β ≤ t) (hs : s ≤ t) (ha : a = max p β)
    (hg : IntervalIntegrable g volume p t)
    (he : ∀ w < t, g w = if β ≤ w ∧ w < s then w⁻¹ else 0) :
    (∫ w in p..t, g w) = Real.log (max a s / a) := by
  have hpa : p ≤ a := ha ▸ le_max_left p β
  have hba : β ≤ a := ha ▸ le_max_right p β
  have hat : a ≤ t := ha ▸ max_le hpt hb
  have hax : a ≤ max a s := le_max_left _ _
  have hxt : max a s ≤ t := max_le hat hs
  have hh {u v : ℝ} (hu : p ≤ u) (hv : v ≤ t) (h : u ≤ v) :
      IntervalIntegrable g volume u v := by
    apply hg.mono_set
    rw [Set.uIcc_of_le h,Set.uIcc_of_le hpt]
    exact Set.Icc_subset_Icc hu hv
  have left : (∫ w in p..a, g w) = 0 := by
    rw [← intervalIntegral.integral_zero (a := p) (b := a) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hpa]
    intro w hw
    have hwβ : ¬β ≤ w := fun h => hw.2.not_ge (ha ▸ max_le hw.1.le h)
    simp [he w (hw.2.trans_le hat),hwβ]
  have right : (∫ w in max a s..t, g w) = 0 := by
    rw [← intervalIntegral.integral_zero (a := max a s) (b := t) (μ := volume) (E := ℝ)]
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hxt]
    intro w hw
    have hws := (le_max_right a s).trans hw.1.le
    simp [he w hw.2,not_lt.mpr hws]
  have mid : (∫ w in a..max a s, g w) = ∫ w in a..max a s, 1 / w := by
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hax]
    intro w hw
    have hws := (lt_max_iff.mp hw.2).resolve_left hw.1.not_gt
    simp [he w (hw.2.trans_le hxt),hba.trans hw.1.le,hws,one_div]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hh le_rfl hat hpa) (hh hpa le_rfl hat),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hh hpa hxt hax) (hh (hpa.trans hax) le_rfl hxt),left,mid,right,zero_add,add_zero,
    integral_one_div_of_pos (hp.trans_le hpa) (hp.trans_le (hpa.trans hax))]

theorem extra_hazard (l : Log n) (β : ℝ) (ht : cutoff ≤ t) (hb : β ≤ t)
    (he : t < τ e) (hi : M.indep {e} = true) :
    (∫ w in cutoff..t, hazard M l (Function.update τ e β) w) -
      (∫ w in cutoff..t, hazard M l τ w) =
      Real.log (max (max cutoff β) (span M τ e t) / max cutoff β) := by
  have h₁ := hazard_integrable M l (Function.update τ e β) ht
  have h₂ := hazard_integrable M l τ ht
  rw [← intervalIntegral.integral_sub h₁ h₂]
  exact integrate_extra cutoff_bounds.1 ht hb (span_le M τ e t) rfl
    (h₁.sub h₂) (fun _ h => extra_rate M τ e t l β he hi h)

open scoped Classical in
/-- On a compatible proposal the multiplicative factor is exactly the
acceptance probability used by the online rule. Incompatible histories
get weight zero. No division by a history density is required. -/
theorem insertion (f : Objective n) (l : Log n) (β : ℝ) (ht : cutoff ≤ t)
    (hb : β ≤ t) (he : t < τ e) (hi : M.indep {e} = true)
    (hu : e ∉ bought l) (ho : l.Pairwise (fun p q => p.1 < q.1)) :
    weight M f l t (Function.update τ e β) =
      if compatible M f (Function.update τ e β) ∅ l then
        weight M f l t τ * (max cutoff β / max (max cutoff β) (span M τ e t))
      else 0 := by
  split
  next hc =>
    have hle : Function.update τ e β ≤ τ := by
      intro x
      by_cases h : x = e
      · simpa [h] using hb.trans he.le
      · simp [h]
    have same : ∀ i ∈ bought l, τ i = Function.update τ e β i := by
      intro i hi
      exact (Function.update_of_ne (show i ≠ e from fun h => hu (h ▸ hi)) _ _).symm
    have hold := compatible_later M f hle same (fun _ _ _ => empty_subset _) ho
      (fun _ h => by cases h) M.empty hc
    simp only [weight,hc,hold,ite_true]
    have ha : 0 < max cutoff β := lt_max_of_lt_left cutoff_bounds.1
    have hx : 0 < max (max cutoff β) (span M τ e t) := lt_max_of_lt_left ha
    have H := extra_hazard M τ e t l β ht hb he hi
    rw [sub_eq_iff_eq_add.mp H,neg_add,Real.exp_add,Real.exp_neg,
      Real.exp_log (div_pos hx ha),inv_div]
    ring
  next h => simp [weight,h]
end
end Secretary.Calendar
