import Secretary.RingEarlyDrift

/-! Between successive marks, changes in the optimum are exactly the
integrals of the visible pairwise losses. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {u r a b : ℝ}
  (z : Seeds n) {q : State n} (T U : Items n)

theorem earlyDrift_integral (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hu : u ∈ Icc start 1) (hr : r ∈ Icc (0:ℝ) 1) (ha : start ≤ a) (h : a ≤ b) (hb : b ≤ u) :
    IntervalIntegrable (earlyDrift M f O d u r z q T U) volume a b ∧
    (∫ s in a..b, earlyDrift M f O d u r z q T U s) =
      earlyWorth M f O d u r z q T U b - earlyWorth M f O d u r z q T U a := by
  have hsub : Set.uIcc a b ⊆ Set.uIcc start u := by
    rw [Set.uIcc_of_le h,Set.uIcc_of_le hu.1]
    exact Set.Icc_subset_Icc ha hb
  have hi := (earlyWorth_ac M z T U hf hd hq hu hr).mono hsub
  have he : deriv (earlyWorth M f O d u r z q T U) =ᵐ[volume.restrict (uIoc a b)]
      earlyDrift M f O d u r z q T U := by
    rw [uIoc_of_le h,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo ha hb)
      (earlyWorth_deriv M z T U hf hd hq hu hr)
  exact ⟨hi.intervalIntegrable_deriv.congr_ae he,
    (intervalIntegral.integral_congr_ae_restrict he.symm).trans hi.integral_deriv_eq_sub⟩

theorem earlyPair_nonneg (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hr : r ∈ Icc (0:ℝ) 1) (q : State n) (ha : start ≤ a) (h : a ≤ u) (c : Fin n) :
    0 ≤ earlyPair M f O d u r z q T U a c :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (survival_range ha h (z c).1).1)
    (Finset.sum_nonneg fun i _ => thinSlope_nonneg U _ hf hd
      (fun j => thinProb_range ha hu hr (z j)) i c)

theorem earlyPair_zero (f : Objective n) (d : Fin n → ℝ) (u r : ℝ) (q : State n)
    (a : ℝ) {c : Fin n} (hc : c ∉ O) :
    earlyPair M f O d u r z q T U a c = 0 := by
  simp [earlyPair,thinSlope,hc]

theorem earlyDrift_nonneg (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hr : r ∈ Icc (0:ℝ) 1) (q : State n) (ha : start ≤ a) (h : a ≤ u) :
    0 ≤ earlyDrift M f O d u r z q T U a :=
  mul_nonneg (speed_positive ha).le (Finset.sum_nonneg fun c _ =>
    earlyPair_nonneg M z T U hf hd hu hr q ha h c)

theorem earlyPair_nominees (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hu : start ≤ u) (hr : r ∈ Icc (0:ℝ) 1) (ha : start ≤ a) (h : a ≤ u)
    (hs : q.1 ⊆ shown z a) :
    speed a * (∑ c ∈ choices M f (shown z a) q, earlyPair M f O d u r z q T U a c) ≤
      earlyDrift M f O d u r z q T U a := by
  refine mul_le_mul_of_nonneg_left ?_ (speed_positive ha).le
  have hc : O ∩ choices M f (shown z a) q ⊆ choices M f (shown z a) q := Finset.inter_subset_right
  rw [← Finset.sum_subset hc (fun c hj hh =>
    earlyPair_zero M z T U f d u r q a (fun he => hh (Finset.mem_inter.mpr ⟨he,hj⟩)))]
  have he : choices M f (shown z a) q ⊆ shown z a :=
    fun _ hx => (Finset.mem_sdiff.mp (choice_mem M f hq hs hx)).1
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_inter (Finset.Subset.refl O) he) ?_
  exact fun c _ _ => earlyPair_nonneg M z T U hf hd hu hr q ha h c

end
end Secretary.General.Forecast.Rings
