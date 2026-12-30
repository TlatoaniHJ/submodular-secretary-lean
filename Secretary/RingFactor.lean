import Secretary.RingCheckpoint

/-! Derivatives of the integrating factor across the freeze and of the
truncated price gamma. -/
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

variable {s t L : ℝ}

theorem early_factor (hs : start ≤ s) (h : s ≤ freeze) :
    HasDerivWithinAt factor (speed s * factor s) (Iic freeze) s := by
  have hp := start_lt.1.trans_le hs
  have he : speed s * factor s = 1 / start := by
    rw [factor,ite_eq_left h,speed,horizon,min_eq_left h]
    field_simp
  rw [he]
  exact ((hasDerivAt_id' s).div_const start).hasDerivWithinAt.congr
    (fun _ hx => ite_eq_left hx) (ite_eq_left h)

theorem late_factor (h : freeze ≤ s) :
    HasDerivWithinAt factor (speed s * factor s) (Ici freeze) s := by
  have he (x : ℝ) (hx : freeze ≤ x) :
      factor x = freeze / start * Real.exp ((x - freeze) / freeze) := by
    rcases hx.eq_or_lt with h|h
    · subst x; simp [factor]
    exact ite_eq_right h.not_ge
  have hd := ((((hasDerivAt_id' s).sub_const freeze).div_const freeze).exp).const_mul
    (freeze / start)
  have hb : speed s * factor s = freeze / start *
      (Real.exp ((s - freeze) / freeze) * (1 / freeze)) := by
    rw [he s h,speed,horizon,min_eq_right h]
    ring
  rw [hb]
  exact hd.hasDerivWithinAt.congr (fun x hx => he x hx) (he s h)

theorem factor_derivative (hs : start ≤ s) :
    HasDerivAt factor (speed s * factor s) s := by
  rcases lt_trichotomy s freeze with h|h|h
  · exact (early_factor hs h.le).hasDerivAt (Iic_mem_nhds h)
  · subst s
    have he := (early_factor hs le_rfl).union (late_factor le_rfl)
    rwa [Set.Iic_union_Ici,hasDerivWithinAt_univ] at he
  exact (late_factor h.le).hasDerivAt (Ici_mem_nhds h)

theorem gamma_cont (hL : L ∈ region) : ContinuousOn (gammaL L) region :=
  factor_cont.continuousOn.mul (tail_cont inv_cont.intervalIntegrable hL)

theorem gamma_derivative (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) :
    HasDerivAt (gammaL L) (speed s * gammaL L s - 1) s := by
  have hp := factor_gt hs
  have hi : IntervalIntegrable invFactor volume s L :=
    (inv_cont.mono (on_tail hs h hL)).intervalIntegrable
  have hc : ContinuousAt invFactor s := factor_cont.continuousAt.inv₀ hp.ne'
  have hd := intervalIntegral.integral_hasDerivAt_left hi
    inv_meas.stronglyMeasurable.stronglyMeasurableAtFilter hc
  have he : speed s * gammaL L s - 1 =
      speed s * factor s * tail L invFactor s + factor s * -invFactor s := by
    rw [gammaL,invFactor,mul_neg,mul_inv_cancel₀ hp.ne']
    ring
  rw [he]
  exact (factor_derivative hs).mul hd

def discount (L s : ℝ) := 1 - speed s * gammaL L s

theorem discount_cont (hL : L ∈ region) : ContinuousOn (discount L) region :=
  continuousOn_const.sub (speed_cont.mul (gamma_cont hL))

theorem discount_tail (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) :
    tail L (discount L) s = gammaL L s := by
  have hr : L ∈ region := by rw [region,uIcc_of_le span]; exact ⟨hs.trans h,hL⟩
  have hi := ((discount_cont hr).mono (on_tail hs h hL)).intervalIntegrable (μ:=volume)
  have hd (x : ℝ) (hx : x ∈ uIcc s L) : HasDerivAt (fun y => -gammaL L y) (discount L x) x := by
    rw [uIcc_of_le h] at hx
    rw [discount,← neg_sub]
    exact (gamma_derivative (hs.trans hx.1) hx.2 hL).neg
  unfold tail
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [gammaL,tail]

variable {f} {d : Fin n → ℝ} {O : Items n}

theorem discount_N (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (h : start ≤ L) (hL : L ≤ 1) :
    (∫ s in start..L, discount L s * N M f d s) =
      ∫ s in start..L, gammaL L s * deriv (N M f d) s := by
  have hr : L ∈ region := by rw [region,uIcc_of_le span]; exact ⟨h,hL⟩
  have hu := on_tail le_rfl h hL
  have hi := (discount_cont hr).intervalIntegrable.mono_set hu (μ:=volume)
  have hj : IntervalIntegrable (deriv (N M f d)) volume start L :=
    (N_ac M hn hp hf hd ho).intervalIntegrable_deriv.mono_set hu
  refine Eq.trans ?_ ((reverse_price h hi hj).2.2.trans ?_)
  · apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [N_eq M hn hp hf hd ho (member (hu hs))]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le h] at hs
  dsimp only
  rw [discount_tail hs.1 hs.2 hL,mul_comm]

end
end Secretary.General.Forecast.Rings
