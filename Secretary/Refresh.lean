import Mathlib.MeasureTheory.Integral.Pi
import Secretary.Proposal

/-! One-coordinate batched refresh law, composition across intervals
without an arrival, and the infinitesimal rate on continuous tests. -/

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
noncomputable section

/-- The survival factor of the 1/w clock on a positive interval. -/
theorem no_ring {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.exp (-(∫ w in s..t, 1 / w)) = s/t := by
  rw [integral_one_div_of_pos hs ht,Real.exp_neg,Real.exp_log (div_pos ht hs),inv_div]

def refreshLaw (g : ℝ → ℝ) (s x t : ℝ) :=
  (s * g x + ∫ w in s..t, g w) / t

theorem refresh_split (g : ℝ → ℝ) {s t : ℝ} (x : ℝ)
    (hs : 0 < s) (hst : s ≤ t) (hg : IntervalIntegrable g volume s t) :
    (∫ u in (0:ℝ)..1, g (if s < t*u then t*u else x)) = refreshLaw g s x t := by
  let F (w : ℝ) := g (if s < w then w else x)
  have hL : Set.EqOn (fun _ => g x) F (Set.uIoo 0 s) := by
    rw [Set.uIoo_of_le hs.le]
    intro w hw
    simp [F,hw.2.not_gt]
  have hR : Set.EqOn g F (Set.uIoo s t) := by
    rw [Set.uIoo_of_le hst]
    intro w hw
    simp [F,hw.1]
  change (∫ u in (0:ℝ)..1, F (t*u)) = _
  rw [intervalIntegral.integral_comp_mul_left F (hs.trans_le hst).ne',
      mul_zero, mul_one, smul_eq_mul,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_const.congr_uIoo hL) (hg.congr_uIoo hR),
      intervalIntegral.integral_congr_uIoo hL.symm,intervalIntegral.integral_congr_uIoo hR.symm,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,inv_mul_eq_div]
  rfl

variable {n : ℕ} (m : Memory n) (e : Fin n) (G : Items n) (i : Fin n)

def resetDraw (u : ℝ) : Memory n :=
  {m with tape := Function.update m.tape (e,.inl i) u}

/-- Marginal law of the actual update, including nonnominees. -/
theorem refresh_integral (g : ℝ → ℝ) {t : ℝ} (hs : 0 < m.lastTime)
    (hst : m.lastTime ≤ t) (hg : IntervalIntegrable g volume m.lastTime t) :
    (∫ u in (0:ℝ)..1, g (refresh (resetDraw m e i u) e t G i)) =
      if i ∈ G then refreshLaw g m.lastTime (m.birth i) t else g (m.birth i) := by
  by_cases hi : i ∈ G
  · simpa [refresh,resetDraw,hi] using refresh_split g (m.birth i) hs hst hg
  · simp [refresh,resetDraw,hi]

theorem refreshLaw_comp (g : ℝ → ℝ) (x : ℝ) {s u t : ℝ} (hu : 0 < u)
    (h₁ : IntervalIntegrable g volume s u) (h₂ : IntervalIntegrable g volume u t) :
    (u * refreshLaw g s x u + ∫ w in u..t, g w) / t = refreshLaw g s x t := by
  unfold refreshLaw
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    mul_div_cancel₀ _ hu.ne',add_assoc]

/-- The derivative of the expectation is the effect of replacing the
old birth by the endpoint, at rate 1/t. -/
theorem refreshLaw_deriv {g : ℝ → ℝ} (hg : Continuous g) (s x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (refreshLaw g s x) ((g t - refreshLaw g s x t) / t) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  convert (hd.const_add (s*g x)).div (hasDerivAt_id' t) ht.ne' using 1
  · rfl
  unfold refreshLaw
  field_simp


def resetRow (u : Fin n → ℝ) : Memory n :=
  {m with tape := fun k =>
    if k.1 = e then Sum.elim u (fun _ => m.tape k) k.2 else m.tape k}

def factor (g : Fin n → ℝ → ℝ) (i : Fin n) (t : ℝ) :=
  if i ∈ G then refreshLaw (g i) m.lastTime (m.birth i) t else g i (m.birth i)

/-- Integrated product test for all stored births updated simultaneously.
This uses one independent unit draw per label on the next arrival's row. -/
theorem refresh_batch (g : Fin n → ℝ → ℝ) {t : ℝ} (hs : 0 < m.lastTime)
    (hst : m.lastTime ≤ t) (hg : ∀ i, IntervalIntegrable (g i) volume m.lastTime t) :
    (∫ u : Fin n → ℝ, ∏ i, g i (refresh (resetRow m e u) e t G i)
      ∂(Measure.pi fun _ => volume.restrict (Set.Icc (0:ℝ) 1))) =
    ∏ i, factor m G g i t := by
  let F (i : Fin n) (x : ℝ) := g i (refresh (resetDraw m e i x) e t G i)
  have h (u : Fin n → ℝ) : (∏ i, g i (refresh (resetRow m e u) e t G i)) =
      ∏ i, F i (u i) := by
    simp [F,refresh,resetRow,resetDraw]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod F]
  refine prod_congr rfl ?_
  intro i _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact refresh_integral m e G i (g i) hs hst (hg i)

/-- Each nominee contributes a reset to the endpoint at rate 1/t.
The formula also applies when an individual factor vanishes. -/
theorem refresh_batch_deriv {g : Fin n → ℝ → ℝ} (hg : ∀ i, Continuous (g i))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w => ∏ i, factor m G g i w)
      (∑ i ∈ G, ((∏ j ∈ univ.erase i, factor m G g j t) * g i t -
        ∏ j, factor m G g j t) / t) t := by
  let D (i : Fin n) :=
    if i ∈ G then (g i t - factor m G g i t) / t else 0
  have hD : ∀ i ∈ univ, HasDerivAt (factor m G g i) (D i) t := by
    intro i _
    unfold factor
    by_cases hi : i ∈ G
    · simpa [factor,D,hi] using refreshLaw_deriv (hg i) m.lastTime (m.birth i) ht
    · simpa [factor,D,hi] using hasDerivAt_const t (g i (m.birth i))
  convert HasDerivAt.fun_finsetProd hD using 1
  rw [← sum_subset (subset_univ G) (f := fun i =>
      (∏ j ∈ univ.erase i, factor m G g j t) • D i) (by
      intro i _ hi
      simp [D,hi])]
  refine sum_congr rfl ?_
  intro i hi
  rw [smul_eq_mul, show D i = _ from ite_eq_left hi,← prod_erase_mul _ _ (mem_univ i)]
  ring

end
end Secretary.Arrival
