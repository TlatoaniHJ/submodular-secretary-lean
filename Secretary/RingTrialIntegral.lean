import Secretary.RingTrial
import Secretary.RingTail

/-! Successful proposals of the counted program, integrated over both
private coordinates. The previous history enters through the row checks
and the visible rank integral. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (m : Data n) (S out : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)

def trialGain (g : ℝ → ℝ) (u v : ℝ) : ℝ :=
  if e ∈ (trial M f m S out e t b u v).purchases then g (horizon t * u) else 0

def insertedGain (g : ℝ → ℝ) (β : ℝ) : ℝ :=
  if checksBirth M f m S out e b β then
    Real.exp (-rankIntegral M (insert e S) (Function.update b e β) t) * g β
  else 0

theorem frozenChance_range (β : ℝ) : frozenChance M S b e t β ∈ Icc (0:ℝ) 1 := by
  have h₁ := factor_gt (le_max_left start β)
  have h₂ := h₁.trans_le (factor_increasing
    (le_max_left (max start β) (frozenSpan M S b e t)))
  exact ⟨div_nonneg h₁.le h₂.le,(div_le_one h₂).mpr (factor_increasing (le_max_left _ _))⟩

variable {M f m S out e t}

theorem candidate_nonloop (h : Sound M f m S out) (hv : m.purchases ⊆ General.visible S b t)
    (hc : candidate M f m S e t b) : M.indep {e} = true := by
  let T := insert e (General.visible S b t)
  have hn := Arrival.nominee_basis M T m.purchases T
    (fun i => zeroed f (insert i m.positive)) (hv.trans (Finset.subset_insert _ _))
    Finset.Subset.rfl h.independent
  exact M.hereditary (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hc)) hn.2.1.2.1

theorem trial_coin (h : Sound M f m S out) (hv : m.purchases ⊆ General.visible S b t)
    (he : e ∉ S) (ht : t ∈ Icc start 1) (g : ℝ → ℝ) {u : ℝ} (hu : u ≤ 1) :
    Real.exp (-rankIntegral M S b t) *
      (∫ v in (0:ℝ)..1, trialGain M f m S out e t b g u v) =
      if candidate M f m S e t b then insertedGain M f m S out e t b g (horizon t * u) else 0 := by
  have hb := mul_le_of_le_one_right (hor_mem ht.1).1 hu
  simp only [trialGain,trial_bought t b h hv he]
  by_cases hc : candidate M f m S e t b
  · by_cases hy : checksBirth M f m S out e b (horizon t * u)
    · have hr := frozenChance_range M S e t b (horizon t * u)
      simp only [hc,hy,true_and,ite_true,insertedGain,Arrival.coin_mass _ _ hr.1 hr.2,
        frozenChance_eq M b he (candidate_nonloop b h hv hc) ht hb,mul_assoc]
    simp [hc,hy,insertedGain]
  simp [hc]

theorem trial_integral (h : Sound M f m S out) (hv : m.purchases ⊆ General.visible S b t)
    (he : e ∉ S) (ht : t ∈ Icc start 1) (g : ℝ → ℝ) :
    Real.exp (-rankIntegral M S b t) *
      (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, trialGain M f m S out e t b g u v) =
      if candidate M f m S e t b then
        speed t * (∫ β in (0:ℝ)..horizon t, insertedGain M f m S out e t b g β)
      else 0 := by
  rw [← intervalIntegral.integral_const_mul]
  have hh : (∫ u in (0:ℝ)..1, Real.exp (-rankIntegral M S b t) *
      ∫ v in (0:ℝ)..1, trialGain M f m S out e t b g u v) =
      ∫ u in (0:ℝ)..1, if candidate M f m S e t b then
        insertedGain M f m S out e t b g (horizon t * u) else 0 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    exact fun _ hu => trial_coin b h hv he ht g hu.2
  rw [hh]
  split
  next =>
    have h₀ := start_lt.1.trans_le (hor_range ht.1).1
    simp only [intervalIntegral.integral_comp_mul_left
      (insertedGain M f m S out e t b g) h₀.ne',mul_zero,mul_one,smul_eq_mul,speed]
  next => simp

end
end Secretary.General.Forecast.Rings
