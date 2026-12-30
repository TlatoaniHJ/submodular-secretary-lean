import Secretary.RingRaceConvolution

/-! The finite chain of deletions after the freeze. The number
of remaining visible labels bounds the recursion depth. -/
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

variable (q : State n) (X : Items n → ℝ)

def raceField (V : Items n) :=
  (∑ i ∈ choices M f V q, (X (V.erase i) - X V)) / freeze

def raceMean : ℕ → Items n → ℝ → ℝ
  | 0, V => fun _ => X V
  | k+1, V =>
    let G := choices M f V q
    evolve (waitRate G) (X V)
      (fun s => (∑ i ∈ G, raceMean k (V.erase i) s) / freeze)

theorem raceMean_start (k : ℕ) (V : Items n) :
    raceMean M f q X k V 0 = X V := by
  cases k <;> simp [raceMean,evolve_zero]

theorem raceMean_cont (k : ℕ) (V : Items n) : Continuous (raceMean M f q X k V) := by
  induction k generalizing V with
  | zero => exact continuous_const
  | succ k ih =>
    rw [raceMean]
    exact evolve_cont _ _ _ ((continuous_finsetSum _ fun i _ => ih _).div_const _)

theorem raceMean_deriv (k : ℕ) (V : Items n) (hq : q.1 ⊆ V) (hk : V.card ≤ k) (t : ℝ) :
    HasDerivAt (raceMean M f q X k V) (raceMean M f q (raceField M f q X) k V t) t := by
  induction k generalizing V t with
  | zero =>
    have hV := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hG : choices M f V q = ∅ :=
      Finset.Subset.antisymm ((choices_sub M f q V hq).trans (by simp [hV]))
        (Finset.empty_subset _)
    simp only [raceMean,raceField,hG,Finset.sum_empty,zero_div]
    exact hasDerivAt_const _ _
  | succ k ih =>
    let G := choices M f V q
    let F := fun (Y : Items n → ℝ) (s : ℝ) =>
      (∑ i ∈ G, raceMean M f q Y k (V.erase i) s) / freeze
    have hc (Y) : Continuous (F Y) :=
      (continuous_finsetSum G fun i _ => raceMean_cont M f q Y k (V.erase i)).div_const _
    have hd (s) : HasDerivAt (F X) (F (raceField M f q X) s) s := by
      apply HasDerivAt.div_const
      apply HasDerivAt.fun_sum
      intro i hi
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp (choices_sub M f q V hq hi)
      apply ih (V.erase i) (Finset.subset_erase.mpr ⟨hq,hn⟩)
      rw [Finset.card_erase_of_mem hi]
      omega
    have he : raceField M f q X V = F X 0 - waitRate G * X V := by
      simp only [raceField,F,waitRate,raceMean_start,Finset.sum_sub_distrib,Finset.sum_const,
        nsmul_eq_mul,G]
      ring
    rw [raceMean,raceMean]
    rw [he]
    exact evolve_forward _ _ _ _ (hc X) (hc _) hd t

theorem raceMean_forward (k : ℕ) (V : Items n) (hq : q.1 ⊆ V) (hk : V.card ≤ k) (t : ℝ) :
    raceMean M f q X k V t - X V =
      ∫ s in (0:ℝ)..t, raceMean M f q (raceField M f q X) k V s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => raceMean_deriv M f q X k V hq hk s)
    ((raceMean_cont M f q _ k V).intervalIntegrable _ _),raceMean_start]

theorem raceMean_next (k : ℕ) (V : Items n) (e : Fin n) (w t : ℝ) (ht : w ≤ t) :
    let G := choices M f V q
    raceMean M f q X (k+1) V (t-w) - X V =
      ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        if G.Nonempty ∧ w < raceTime G w u ∧ raceTime G w u < t then
          raceMean M f q X k (V.erase (racePick G e v)) (t - raceTime G w u) - X V
        else 0 := by
  let G := choices M f V q
  let H := fun s => (∑ i ∈ G, raceMean M f q X k (V.erase i) s) / freeze
  have hc : Continuous H :=
    (continuous_finsetSum G fun i _ => raceMean_cont M f q X k (V.erase i)).div_const _
  dsimp only
  rw [race_integral G w t ht e
    (fun s i => raceMean M f q X k (V.erase i) (t-s) - X V),raceMean,
    evolve_gap _ _ H hc w t]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [H,waitRate,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

end
end Secretary.General.Forecast.Rings
