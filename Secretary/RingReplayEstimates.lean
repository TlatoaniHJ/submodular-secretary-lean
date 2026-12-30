import Secretary.RingPreloadBalance

/-! The weighted derivative integrates to the reward at the switch.
Reversing the price integral avoids differentiating the expected
reward a second time. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s u : ℝ}

theorem preloadCredit_integral (hn : Normalized f) (hp : Nonnegative f)
    (ho : Best M f O) (hu : u ∈ Icc start 1) :
    IntervalIntegrable (preloadCredit M f u) volume start u ∧
      (∫ y in start..u, preloadCredit M f u y) = G M f u := by
  have hr := subregion le_rfl hu.2 hu.1
  have hg := (G_ac M hp ho).intervalIntegrable_deriv.mono_set hr
  obtain ⟨hi,he⟩ := transfer_zero hu.1 (slope_int.mono_set hr) hg
  have h : Set.EqOn (fun s => deriv (G M f) s +
      transfer start u slopeFactor (deriv (G M f)) s / factor u)
      (preloadCredit M f u) (Set.uIcc start u) := by
    rw [Set.uIcc_of_le hu.1]
    intro s hs
    dsimp only [transfer,preloadCredit]
    rw [slope_tail hs.1 hs.2 hu.2,G_eq M hn hp ho ⟨hs.1,hs.2.trans hu.2⟩,slopeFactor]
    have h₀ := (factor_gt hu.1).ne'
    field_simp
    ring
  refine ⟨(hg.add (hi.div_const _)).congr (h.mono uIoc_subset_uIcc),?_⟩
  rw [← intervalIntegral.integral_congr h,intervalIntegral.integral_add hg (hi.div_const _),
    intervalIntegral.integral_div,he,zero_div,add_zero]
  exact G_eq M hn hp ho hu

theorem preloadBudget_int (hn : Normalized f) (hp : Nonnegative f)
    (hf : Submodular f) (hd : Caps f O d) (ho : Best M f O) (u : ℝ) :
    FiniteInt (preloadBudget M f d u) := by
  have hi := (offset_int M d hf).continuousOn_mul (speed_cont.sub (continuousOn_const (c:=1)))
  have hj := ((V_int M d hf).add hi).add (N_ac M hn hp hf hd ho).intervalIntegrable_deriv
  exact hj.continuousOn_mul (factor_cont.continuousOn.div_const (factor u))

theorem sample_preload (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hu : u ∈ Icc start 1) {t : ℝ} (ht : u ≤ t) :
    preload (profile M f O d) (f O) u (sampleMean M f O d u t start) (pinRate M f O d u t) := by
  obtain ⟨hi,he⟩ := preloadCredit_integral M hn hp ho hu
  have hr := subregion le_rfl hu.2 hu.1
  have hj := decayMean_int M hf hd hu.1 t
  have hk := (riseRate_int M hf hd u t).mono_set hr
  have hl := (pinRate_int M hf hd hu.2 t).mono_set hr
  have h := intervalIntegral.integral_mono_ae_restrict hu.1 ((hj.sub (hk.sub hl)).add hi)
    ((preloadBudget_int M hn hp hf hd ho u).mono_set hr) (preload_balance M t hn hf hd hu.2)
  rw [intervalIntegral.integral_add (hj.sub (hk.sub hl)) hi,
    intervalIntegral.integral_sub hj (hk.sub hl),intervalIntegral.integral_sub hk hl,he] at h
  have h₀ := sample_comparison M hf hd hu ht
  unfold preload
  refine (le_trans ?_ h).trans_eq (intervalIntegral.integral_congr ?_)
  · linarith only [h₀]
  rw [Set.uIcc_of_le hu.1]
  intro s hs
  simp only [preloadBudget,profile,Enclosure.Program.potential,
    N_eq M hn hp hf hd ho ⟨hs.1,hs.2.trans hu.2⟩,J]
  ring

theorem preload_at (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hu : u ∈ Icc start 1) :
    PreloadAt M f O d u :=
  Filter.Eventually.of_forall fun _ ht => sample_preload M hn hp hf hd ho hu ht

/-- All four forecast rows of the same replay process. -/
theorem replay_estimates (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) : Estimates M f O d :=
  estimates_of_preload M hn hp hf hd ho
    (preload_at M hn hp hf hd ho (by norm_num [Set.mem_Icc,start,freeze]))
    (preload_at M hn hp hf hd ho (by norm_num [Set.mem_Icc,start]))

end
end Secretary.General.Forecast.Rings
