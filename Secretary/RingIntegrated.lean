import Secretary.RingMixture

/-! The rank contribution to the truncated comparison. The later
horizon has been integrated out. -/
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

variable (H G : Items n → Items n)
variable {s p r L : ℝ}

theorem deficit_nonneg (s : ℝ) : 0 ≤ deficit M f H G s s :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem deficit_correction (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hs : start ≤ s) (a : ℝ) :
    horizon s * min a 0 * level M f H s s ≤ a * deficit M f H G s s := by
  rw [mul_comm (horizon s),mul_assoc]
  exact (mul_le_mul_of_nonpos_left (deficit_le M f H G hh hg hd hs le_rfl)
    (min_le_right a 0)).trans (mul_le_mul_of_nonneg_right (min_le_left a 0)
      (deficit_nonneg M f H G s))

def alphaRank (s L p r : ℝ) :=
  1 - speed s * gammaL L s + horizon s * min (p * speed s * speed s * momentL L s - r) 0

def nuRank (s L p : ℝ) := p * (speed s * momentL L s - gammaL L s)

theorem integrated_rank (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hp : p ∈ Icc (0:ℝ) 1)
    (hr : p * speed s * gammaL L s ≤ r)
    (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) :
    alphaRank s L p r * level M f H s s - nuRank s L p * paid M f H s ≤
      mixture M f H G s r s - ∫ t in s..L, debit M f H G s p t := by
  refine le_trans ?_ (sub_le_sub le_rfl (debit_integral M f H G hh hg hd hp hs h hL))
  have hdiag := mul_le_mul_of_nonneg_left (diagonal_lower M f H G hh hg hd s) (sub_nonneg.mpr hr)
  have hc := deficit_correction M f H G hh hg hd hs (p * speed s * speed s * momentL L s - r)
  unfold alphaRank nuRank intercept slope mixture
  linarith only [hc,hdiag]

def switchMix (u s : ℝ) := if s < u then (1:ℝ) else 0

def switchWeight (u s : ℝ) := if s < u then (1:ℝ) else factor u * invFactor s

theorem switch_bound {u : ℝ} (hu : start ≤ u) (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 3/4) :
    switchMix u s * speed s * gammaL L s ≤ switchWeight u s := by
  unfold switchMix switchWeight
  split
  · rw [one_mul]
    exact gamma_le hs h hL
  rw [zero_mul,zero_mul]
  exact mul_nonneg (factor_gt hu).le (inv_nonneg.mpr (factor_gt hs).le)

theorem initial_owners {d : Fin n → ℝ} {O : Items n}
    (hd : Caps f O d) (ho : M.indep O = true) (v : ℝ) :
    M.indep (owners f d v ∅) = true := by
  apply M.hereditary _ ho
  intro i hi
  by_contra hn
  obtain ⟨_,hp,hl⟩ := Finset.mem_filter.mp hi
  exact hp.not_ge ((hl.trans (min_le_left _ _)).trans_eq (hd.outside i hn))

def rankContribution (L u s : ℝ) :=
  mixture M f H G s (switchWeight u s) s -
    ∫ t in s..L, debit M f H G s (switchMix u s) t

theorem checkpoint_rank {d : Fin n → ℝ} {O : Items n} {u : ℝ}
    (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hu : start ≤ u) (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 3/4) (v : ℝ) :
    alphaRank s L (switchMix u s) (switchWeight u s) * level M f (exteriors f d v) s s -
      nuRank s L (switchMix u s) * paid M f (exteriors f d v) s ≤
        rankContribution M f (exteriors f d v) (owners f d v) L u s := by
  have hp : switchMix u s ∈ Icc (0:ℝ) 1 := by
    unfold switchMix
    split <;> simp
  refine integrated_rank M f _ _ ?_ (initial_owners M f hd ho v) ?_ hp
    (switch_bound hu hs h hL) hs h (hL.trans (by norm_num))
  · intro A B h i hi
    obtain ⟨hm,hl,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,hl,hv.trans (gain_mono hf h i)⟩
  apply Finset.disjoint_left.mpr
  intro i hi he
  exact (Finset.mem_filter.mp he).2.1.not_ge
    ((Finset.mem_filter.mp hi).2.2.trans (min_le_left _ _))

/-- The rank terms appearing in the exact checkpoint integrand. -/
theorem ordinary_rank (X : Profile) (opt L u s : ℝ) :
    ordinary X opt L u s =
      X.g s + gammaL L s * X.n s - (1 - speed s * gammaL L s) * potential X opt s -
        alphaRank s L (switchMix u s) (switchWeight u s) * X.phi s +
        speed s * nuRank s L (switchMix u s) * cum start X.n s - etaL L s * X.j s := by
  unfold ordinary comparison switchMix switchWeight alphaRank nuRank
  split <;> simp only [one_mul,zero_mul]
  ring

end
end Secretary.General.Forecast.Rings
