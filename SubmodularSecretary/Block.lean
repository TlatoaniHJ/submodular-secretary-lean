import Mathlib

/-! ## FanBound.AnalyticStatements -/
section
/-! Statement layer for the analytic constants in `bh:sec` and `bu3:sec`.
All integrals are actual real interval integrals; no certificate is substituted
for an integral in these definitions. Further target statements are pending. -/
namespace SubmodularSecretary.FanBound
open MeasureTheory Finset

noncomputable def rho (t : ℝ) : ℝ := t / (1-t+t^2)
noncomputable def psi (t : ℝ) : ℝ := ∫ s in t..1, rho s
noncomputable def omega (t : ℝ) : ℝ := 1 - rho t ^ 2 - psi t ^ 2
noncomputable def kappa : ℝ := ∫ t in (0 : ℝ)..1, rho t ^ 2
noncomputable def V (x : ℝ) : ℝ :=
  kappa + ∫ t in (0 : ℝ)..x, omega t - 2*t^2*psi t^2
noncomputable def c1 : ℝ := omega (1/24) - 2*(1/24)^2*psi (1/24)^2
noncomputable def c0 : ℝ := V (1/24) - c1/24
noncomputable def delta : ℝ := 37/600
noncomputable def Cfan : ℝ :=
  (1-delta)/2 + delta*c0 + delta^2*c1^2/(2*(1-delta))

noncomputable def blockV (s : ℝ) : ℝ := s / (1-(1-s)*s^12)
noncomputable def beta : ℝ :=
  11/24 + (∫ s in (0 : ℝ)..1, (1+11*(1-s)*s^12)*blockV s^2)/12
noncomputable def theta (t : ℝ) : ℝ :=
  t^15/15 + ∫ s in t..1, (1-s)*s^13
noncomputable def cb : ℝ := (1-2*theta (1/2))/12
noncomputable def sigma (x : ℝ) : ℝ := 2*x^3/3-x^4/4
noncomputable def tau (i : Fin 41) : ℝ := (50+(i.val : ℝ))/100
noncomputable def nu (i : Fin 41) : ℝ :=
  (theta (tau i) - theta (if i.val = 0 then 1/2 else (49+(i.val : ℝ))/100))/6
noncomputable def alpha (i : Fin 41) : ℝ :=
  (1-tau i)^2 - if i.val < 40 then (1-(51+(i.val : ℝ))/100)^2 else 0
noncomputable def Phi (x : ℝ) (y : Fin 41 → ℝ) : ℝ :=
  (1-x^2)/4 + beta/2 + (cb*x - ∑ i, nu i*(x-y i))/2 - sigma x/24 -
    11/48 * ∑ i, alpha i*y i^2
noncomputable def blockValues : Set ℝ :=
  {z | ∃ (x : ℝ) (y : Fin 41 → ℝ),
    0 ≤ x ∧ x ≤ 1 ∧ (∀ i, 0 ≤ y i ∧ y i ≤ x) ∧ Monotone y ∧ z = Phi x y}
noncomputable def Cblk : ℝ := sSup blockValues

/-- `bh:sec`: “κ = ∫₀¹ ϱ² = 4√3π/27 − 1/3”. -/
def KappaIdentity : Prop := kappa = 4*Real.sqrt 3*Real.pi/27-1/3
/-- `bh:remark`: rigorous rational enclosures (ten decimal places). -/
def FanEnclosures : Prop :=
  4727997174/10^10 < kappa ∧ kappa < 4727997175/10^10 ∧
  6323880534/10^10 < c1 ∧ c1 < 6323880535/10^10 ∧
  4728576461/10^10 < c0 ∧ c0 < 4728576462/10^10 ∧
  4991365873/10^10 < Cfan ∧ Cfan < 4991366/10^7
/-- `bh:scalar`(e): “both margins exceed 0.04”. -/
def ScalarMargins : Prop :=
  1/25 < c1 - omega (1/2) ∧
  1/25 < c0+c1/2-kappa-(∫ t in (0 : ℝ)..(1/2), omega t)
/-- `bu3:remark`: exact boundary credit and upper enclosure of β₁₂. -/
def BlockEnclosures : Prop := cb = 567979/6881280 ∧
  4908221799/10^10 < beta ∧ beta < 2454111/5000000
/-- `bu3:thm`: “C_blk < 0.4970528”. `Cblk` is the supremum of exactly
  the paper's feasible values; attainment is a separate obligation. -/
def BlockConstantBound : Prop := Cblk < 4970528/10^7

noncomputable def rhoPrime (t : ℝ) : ℝ := (1-t^2)/(1-t+t^2)^2
noncomputable def omegaPrime (t : ℝ) : ℝ := -2*rho t*(rhoPrime t-psi t)
noncomputable def psi2 (t : ℝ) : ℝ := t*psi t^2
noncomputable def psi2Prime (t : ℝ) : ℝ := psi t^2-2*t*psi t*rho t
noncomputable def g (t y : ℝ) : ℝ := -omegaPrime t*y+psi2Prime t*y^2
noncomputable def vPrime (t : ℝ) : ℝ := omega t-2*t^2*psi t^2
noncomputable def vSecond (t : ℝ) : ℝ := omegaPrime t-4*t*psi t*(psi t-t*rho t)

/-- `bh:scalar`(a): “ϱ increases from 0 to 1”, its derivative lower bound,
and “(1-t)ϱ ≤ ψ ≤ 1-t”. Derivatives refer to the actual analytic functions. -/
def ScalarA : Prop := MonotoneOn rho (Set.Icc 0 1) ∧ rho 0 = 0 ∧ rho 1 = 1 ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt rho (rhoPrime t) t ∧
    (1-t)*(1+t) ≤ rhoPrime t ∧ (1-t)*rho t ≤ psi t ∧ psi t ≤ 1-t
/-- `bh:scalar`(b): “ω′ = -2ϱ(ϱ′-ψ) ≤ 0, ω(1)=0, and ω≤1”. -/
def ScalarB : Prop := omega 1 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
  HasDerivAt omega (omegaPrime t) t ∧ omegaPrime t ≤ 0 ∧ omega t ≤ 1
/-- `bh:scalar`(c): g is nondecreasing in y on [0,1/2], and |∂y g|≤6. -/
def ScalarC : Prop := ∀ t ∈ Set.Icc (0 : ℝ) 1,
  MonotoneOn (g t) (Set.Icc 0 (1/2)) ∧ ∀ y ∈ Set.Icc (0 : ℝ) (1/2),
    |deriv (g t) y| ≤ 6
/-- `bh:scalar`(d): “V is concave on [0,1/2]”. -/
def ScalarD : Prop := ConcaveOn ℝ (Set.Icc 0 (1/2)) V
/-- `bh:scalar`(e): the tangent line majorizes V on [0,1/2], and
majorizes κ+∫₀ˣω on [1/2,1]. -/
def ScalarE : Prop := (∀ x ∈ Set.Icc (0 : ℝ) (1/2), V x ≤ c0+c1*x) ∧
  (∀ x ∈ Set.Icc (1/2 : ℝ) 1, kappa+(∫ t in (0 : ℝ)..x, omega t) ≤ c0+c1*x)
/-- Complete `bh:scalar`, without any missing derivative or numeric premise. -/
def ScalarLemma : Prop := ScalarA ∧ ScalarB ∧ ScalarC ∧ ScalarD ∧ ScalarE

noncomputable def rhoFinite (L : ℕ) (t : ℝ) : ℝ :=
  t * ∑ m ∈ range L, (t*(1-t))^m
/-- `bh:sec`, one-fan exploration formula: the exact finite geometric
identity and uniform error bound. This statement does not itself identify
these expressions with probabilities in a finite random fan. -/
def FiniteWitnessFormula : Prop := ∀ L (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
  rho t-rhoFinite L t = rho t*(t*(1-t))^L ∧
  0 ≤ rho t-rhoFinite L t ∧ rho t-rhoFinite L t ≤ (1/4 : ℝ)^L

abbrev FanTime := Set.Icc (0 : ℝ) 1
/-- The measure functional Ψ of `bh:fanbound`, with actual double integral
on the unit interval (atoms, including endpoints, are allowed). -/
noncomputable def profileValue (μ : Measure FanTime) : ℝ :=
  kappa + (∫ t, omega t ∂μ) - ∫ u, ∫ v, psi2 (max (u : ℝ) v) ∂μ ∂μ
/-- `bh:profile`: “Let λ be a measure on [0,1] of mass x≤1 with
λ[0,t]≤t+e for all t. Then Ψ(λ)≤c0+c1*x+6e.” The measure domain is
the subtype [0,1], so support is enforced by its type. -/
def ProfileBound : Prop := ∀ (μ : Measure FanTime), IsFiniteMeasure μ →
  ∀ x e : ℝ, μ.real Set.univ = x → x ≤ 1 →
  (∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {u | (u : ℝ) ≤ t} ≤ t+e) →
  profileValue μ ≤ c0+c1*x+6*e

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Integrals -/
section
namespace SubmodularSecretary.FanBound
open MeasureTheory

lemma denom_pos (t : ℝ) : 0 < 1-t+t^2 := by
  nlinarith [sq_nonneg (t-1/2)]
lemma rho_continuous : Continuous rho :=
  continuous_id.div (by fun_prop) (fun t => ne_of_gt (denom_pos t))

private noncomputable def K (t : ℝ) : ℝ :=
  -(t+1)/(3*(1-t+t^2)) + 4/(3*Real.sqrt 3)*Real.arctan ((2*t-1)/Real.sqrt 3)

lemma k_deriv (t : ℝ) : HasDerivAt K (rho t ^ 2) t := by
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq := ne_of_gt (denom_pos t)
  have h := (((hasDerivAt_id t).add_const 1).neg.div
    ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      ((hasDerivAt_id t).pow 2)).const_mul 3) (mul_ne_zero (by norm_num) hq)).add
    (((((hasDerivAt_id t).const_mul 2).sub_const 1).div_const (Real.sqrt 3)).arctan.const_mul
      (4/(3*Real.sqrt 3)))
  convert h using 1
  · rfl
  dsimp [rho]
  have hd : 1 + ((2*t-1)/Real.sqrt 3)^2 = 4*(1-t+t^2)/3 := by
    rw [div_pow, hs2]; ring
  simp only [mul_one, hd, pow_one]
  field_simp [hs, hq]
  ring_nf
  rw [hs2]
  ring

/-- Exact integral identity in `bh:sec`; standard axioms only. -/
theorem kappa_identity : KappaIdentity := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => k_deriv t) ((rho_continuous.pow 2).intervalIntegrable 0 1)
  change kappa = _ at h
  dsimp [K] at h
  simp only [neg_div] at h
  norm_num [Real.arctan_neg, Real.arctan_inv_sqrt_three] at h
  have ha : Real.arctan (-1 / Real.sqrt 3) = -(Real.pi / 6) := by
    rw [neg_div, one_div, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  rw [ha] at h
  unfold KappaIdentity
  rw [h]
  have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  ring_nf
  rw [hs2]
  ring

lemma theta_polynomial (t : ℝ) : theta t = 1/210 - t^14/14 + 2*t^15/15 := by
  unfold theta
  have hp : (fun s : ℝ => (1-s)*s^13) = (fun s => s^13-s^14) := by
    funext s; ring
  rw [hp, intervalIntegral.integral_sub (f := fun s : ℝ => s^13) (g := fun s : ℝ => s^14)
    (by exact (continuous_id.pow 13).intervalIntegrable t 1)
    (by exact (continuous_id.pow 14).intervalIntegrable t 1)]
  rw [integral_pow, integral_pow]
  norm_num
  ring

/-- Exact `bu3:remark` boundary credit. -/
theorem cb_exact : cb = 567979/6881280 := by
  unfold cb
  rw [theta_polynomial]
  norm_num

end SubmodularSecretary.FanBound
end

/-! ## FanBound.Certificates -/
section
/-! Closed finite rational certificates. Each `native_decide` below checks
only an explicit rational arithmetic or rational polynomial proposition. -/
namespace SubmodularSecretary.FanBound
open Finset Polynomial

def thetaQ (t : ℚ) : ℚ := 1/210-t^14/14+2*t^15/15
def tauQ (i : Fin 41) : ℚ := (50+(i.val : ℚ))/100
def nuQ (i : Fin 41) : ℚ :=
  (thetaQ (tauQ i) - thetaQ (if i.val = 0 then 1/2 else (49+(i.val : ℚ))/100))/6
def alphaQ (i : Fin 41) : ℚ :=
  (1-tauQ i)^2 - if i.val < 40 then (1-(51+(i.val : ℚ))/100)^2 else 0
def cbQ : ℚ := 567979/6881280
def sigmaQ (x : ℚ) : ℚ := 2*x^3/3-x^4/4
def slopeQ : ℚ := 2*(2/25)^2-(2/25)^3
def interceptQ : ℚ := (2/25)*slopeQ-sigmaQ (2/25)
def cstarQ : ℚ := cbQ - ∑ i, nuQ i - slopeQ/12
def blockUpperQ : ℚ := 1/4+(2454111/5000000)/2+interceptQ/24+cstarQ^2/4+
  ∑ i, 3*(nuQ i)^2/(11*alphaQ i)

/-- Closed finite check: all 41 staircase weights have the required signs. -/
lemma staircase_certificate : (∀ i, 0 ≤ nuQ i ∧ 0 < alphaQ i) ∧
    (∑ i, alphaQ i) = 1/4 := by native_decide
/-- Closed finite check: the square-completion upper bound in `bu3:remark`. -/
lemma block_upper_certificate : blockUpperQ < 4970528/10^7 := by native_decide

-- Exact integrals of (1-s)^a s^b, via the finite binomial expansion.
def momentQ (a b : ℕ) : ℚ :=
  ∑ j ∈ range (a+1), (-1 : ℚ)^j * (a.choose j) / (b+j+1)
def betaLoQ : ℚ := 11/24 +
  (∑ a ∈ range 9, ((a : ℚ)+1)*(momentQ a (12*a+2)+11*momentQ (a+1) (12*(a+1)+2)))/12
def betaTailQ : ℚ := 20*(1/13)^9/(1-1/13)^2

/-- Closed rational checks of the integrated degree-8 geometric approximation
and its explicit tail bound. -/
lemma beta_numeric_certificate :
    4908221799/10^10 < betaLoQ ∧
    betaLoQ + betaTailQ/12 < 2454111/5000000 := by native_decide

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockIntegral -/
section
set_option maxRecDepth 2000

namespace SubmodularSecretary.FanBound
open Finset MeasureTheory

noncomputable def geom (z : ℝ) : ℝ := ∑ a ∈ range 9, ((a : ℝ)+1)*z^a
noncomputable def betaApprox (s : ℝ) : ℝ := s^2*(1+11*((1-s)*s^12))*geom ((1-s)*s^12)
lemma betaApprox_continuous : Continuous betaApprox := by unfold betaApprox geom; fun_prop

lemma z_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-s)*s^12 ∧ (1-s)*s^12 ≤ 1/13 := by
  have hs0 := hs.1
  have hz := mul_nonneg (sub_nonneg.mpr hs.2) (pow_nonneg hs.1 12)
  refine ⟨hz, ?_⟩
  have hsum : 0 ≤ ∑ i ∈ range 12, ((i : ℝ)+1)*s^i := by positivity
  have hid : (1-s)^2 * (∑ i ∈ range 12, ((i : ℝ)+1)*s^i) + s^13 =
      1-13*((1-s)*s^12) := by norm_num [sum_range_succ]; ring
  nlinarith [mul_nonneg (sq_nonneg (1-s)) hsum, pow_nonneg hs.1 13]

lemma geometric_remainder {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1/13) :
    0 ≤ 1/(1-z)^2 - geom z ∧
    1/(1-z)^2 - geom z ≤ 10*(1/13)^9/(1-1/13)^2 := by
  have hd : 0 < 1-z := by linarith
  have hid : 1/(1-z)^2 - geom z = z^9*(10-9*z)/(1-z)^2 := by
    unfold geom
    norm_num [sum_range_succ]
    field_simp
    ring
  rw [hid]
  constructor
  · exact div_nonneg (mul_nonneg (pow_nonneg hz0 9) (by linarith)) (sq_nonneg _)
  · apply div_le_div₀ (by positivity)
    · calc
        z^9*(10-9*z) ≤ (1/13)^9*10 := mul_le_mul (pow_le_pow_left₀ hz0 hz1 9) (by linarith) (by linarith) (by positivity)
        _ = _ := by ring
    · positivity
    · nlinarith

lemma block_integrand_bounds {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    betaApprox s ≤ (1+11*(1-s)*s^12)*blockV s^2 ∧
    (1+11*(1-s)*s^12)*blockV s^2 ≤ betaApprox s + (betaTailQ : ℝ) := by
  obtain ⟨hz0,hz1⟩ := z_bounds hs
  obtain ⟨hr0,hr1⟩ := geometric_remainder hz0 hz1
  have hs2 : s^2 ≤ 1 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
  have hp0 : 0 ≤ s^2*(1+11*((1-s)*s^12)) := by positivity
  have hp2 : s^2*(1+11*((1-s)*s^12)) ≤ 2 := by
    nlinarith [mul_le_mul hs2 (show 1+11*((1-s)*s^12) ≤ (2 : ℝ) by linarith)
      (by positivity : 0 ≤ 1+11*((1-s)*s^12)) (by norm_num : (0 : ℝ) ≤ 1)]
  have he : (1+11*(1-s)*s^12)*blockV s^2 - betaApprox s =
      s^2*(1+11*((1-s)*s^12))*(1/(1-(1-s)*s^12)^2-geom ((1-s)*s^12)) := by
    unfold betaApprox blockV; simp only [div_eq_mul_inv, mul_pow, inv_pow]; ring
  have hb := mul_le_mul hp2 hr1 hr0 (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · nlinarith [mul_nonneg hp0 hr0]
  · have hc : (betaTailQ : ℝ) = 2*(10*(1/13)^9/(1-1/13)^2) := by
      norm_num [betaTailQ]
    rw [hc]; nlinarith

lemma moment_integral (a b : ℕ) :
    (∫ s in (0 : ℝ)..1, (1-s)^a*s^b) = (momentQ a b : ℝ) := by
  have he (s : ℝ) : (1-s)^a*s^b =
      ∑ j ∈ range (a+1), (-1 : ℝ)^j*(a.choose j)*s^(b+j) := by
    rw [show 1-s = -s+1 by ring, add_pow, sum_mul]
    apply sum_congr rfl
    intro j hj
    simp only [one_pow, mul_one, pow_add]
    rw [neg_pow]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous (fun s : ℝ => (-1 : ℝ)^j*(a.choose j)*s^(b+j))).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [momentQ, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, div_eq_mul_inv]

lemma beta_poly_integral : (∫ s in (0 : ℝ)..1, betaApprox s) =
    12*((betaLoQ : ℝ)-11/24) := by
  have he (s : ℝ) : betaApprox s = ∑ a ∈ range 9, ((a : ℝ)+1)*
      ((1-s)^a*s^(12*a+2)+11*((1-s)^(a+1)*s^(12*(a+1)+2))) := by
    unfold betaApprox geom
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    simp only [mul_pow, pow_add, pow_mul]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun (a : ℕ) _ =>
    (by fun_prop : Continuous (fun s : ℝ => ((a : ℝ)+1)*
      ((1-s)^a*s^(12*a+2)+11*((1-s)^(a+1)*s^(12*(a+1)+2))))).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul]
  have hint (a b : ℕ) : IntervalIntegrable (fun s : ℝ => (1-s)^a*s^b) volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ => (1-s)^a*s^b)).intervalIntegrable 0 1
  simp_rw [intervalIntegral.integral_add (hint _ _) ((hint _ _).const_mul 11),
    intervalIntegral.integral_const_mul, moment_integral]
  push_cast [betaLoQ]
  ring

lemma block_integrand_integrable : IntervalIntegrable
    (fun s : ℝ => (1+11*(1-s)*s^12)*blockV s^2) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  apply ContinuousOn.mul (by fun_prop)
  apply ContinuousOn.pow
  unfold blockV
  exact continuousOn_id.div (by fun_prop) (fun s hs => by
    have := (z_bounds hs).2; linarith)

/-- Actual β₁₂ integral enclosure, with only finite rational certificates
checked using `native_decide`. -/
theorem beta_enclosure : 4908221799/10^10 < beta ∧ beta < 2454111/5000000 := by
  have hlo := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (betaApprox_continuous.intervalIntegrable 0 1) block_integrand_integrable
    (fun s hs => (block_integrand_bounds hs).1)
  have hhi := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    block_integrand_integrable
    ((betaApprox_continuous.add continuous_const).intervalIntegrable 0 1)
    (fun s hs => (block_integrand_bounds hs).2)
  change (∫ s in (0 : ℝ)..1, (1+11*(1-s)*s^12)*blockV s^2) ≤
    (∫ s in (0 : ℝ)..1, betaApprox s + (betaTailQ : ℝ)) at hhi
  rw [intervalIntegral.integral_add (betaApprox_continuous.intervalIntegrable 0 1)
    (intervalIntegrable_const), beta_poly_integral] at hhi
  rw [beta_poly_integral] at hlo
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hhi
  have hnum : (4908221799/10^10 : ℝ) < (betaLoQ : ℝ) ∧
      (betaLoQ : ℝ)+(betaTailQ : ℝ)/12 < 2454111/5000000 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 beta_numeric_certificate.1
    · simpa only [Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ)).2 beta_numeric_certificate.2
  unfold beta
  constructor <;> linarith

end SubmodularSecretary.FanBound
end

/-! ## FanBound.BlockBound -/
section
namespace SubmodularSecretary.FanBound
open Finset

lemma thetaQ_cast (t : ℚ) : (thetaQ t : ℝ) = theta (t : ℝ) := by
  rw [theta_polynomial]; norm_num [thetaQ]
lemma tauQ_cast (i : Fin 41) : (tauQ i : ℝ) = tau i := by
  norm_num [tauQ, tau]
lemma nuQ_cast (i : Fin 41) : (nuQ i : ℝ) = nu i := by
  unfold nuQ nu
  push_cast
  rw [thetaQ_cast, tauQ_cast, thetaQ_cast]
  congr 2
  split_ifs <;> norm_num
lemma alphaQ_cast (i : Fin 41) : (alphaQ i : ℝ) = alpha i := by
  unfold alphaQ alpha
  push_cast
  rw [tauQ_cast]
  split_ifs <;> norm_num
lemma cbQ_cast : (cbQ : ℝ) = cb := by rw [cb_exact]; norm_num [cbQ]

lemma alpha_pos (i : Fin 41) : 0 < alpha i := by
  rw [← alphaQ_cast]
  exact_mod_cast (staircase_certificate.1 i).2

lemma sigma_tangent {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (slopeQ : ℝ)*x-(interceptQ : ℝ) ≤ sigma x := by
  have hq : 0 ≤ -x^2/4+47*x/75+191/1875 := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have he : sigma x - ((slopeQ : ℝ)*x-(interceptQ : ℝ)) =
      (x-2/25)^2*(-x^2/4+47*x/75+191/1875) := by
    norm_num [sigma, slopeQ, interceptQ, sigmaQ]
    ring
  nlinarith [mul_nonneg (sq_nonneg (x-2/25)) hq]

lemma square_credit (a b y : ℝ) (ha : 0 < a) :
    b*y/2-11/48*a*y^2 ≤ 3*b^2/(11*a) := by
  apply (le_div_iff₀ (by positivity : 0 < 11*a)).2
  nlinarith [sq_nonneg (11*a*y-12*b)]

/-- Square completion in `bu3:remark`, for every real y (hence also for
  the monotone feasible profiles). The integral enclosure is proved, not assumed. -/
theorem phi_upper (x : ℝ) (y : Fin 41 → ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Phi x y ≤ (blockUpperQ : ℝ) := by
  have hσ := sigma_tangent hx
  have hβ := beta_enclosure.2.le
  have hy : (∑ i, (nu i*y i/2-11/48*alpha i*y i^2)) ≤
      ∑ i, 3*(nu i)^2/(11*alpha i) :=
    sum_le_sum (fun i _ => square_credit (alpha i) (nu i) (y i) (alpha_pos i))
  have hxq : -(x^2)/4+(cstarQ : ℝ)*x/2 ≤ (cstarQ : ℝ)^2/4 := by
    nlinarith [sq_nonneg (x-(cstarQ : ℝ))]
  have hc : (cstarQ : ℝ) = cb - ∑ i, nu i - (slopeQ : ℝ)/12 := by
    unfold cstarQ; push_cast; simp only [cbQ_cast, nuQ_cast]
  have hu : (blockUpperQ : ℝ) = 1/4+(2454111/5000000)/2+(interceptQ : ℝ)/24+
      (cstarQ : ℝ)^2/4+ ∑ i, 3*(nu i)^2/(11*alpha i) := by
    unfold blockUpperQ; push_cast; simp only [nuQ_cast, alphaQ_cast]
  have he : Phi x y = (1-x^2)/4+beta/2+cb*x/2-(∑ i, nu i)*x/2 -
      sigma x/24 + ∑ i, (nu i*y i/2-11/48*alpha i*y i^2) := by
    unfold Phi
    simp only [mul_sub, sum_sub_distrib, sum_mul, sum_div, mul_sum]
    ring_nf
    simp only [← sum_mul]
    ring
  rw [he, hu]
  have hcx : (cstarQ : ℝ)*x/2 = cb*x/2-(∑ i, nu i)*x/2-(slopeQ : ℝ)*x/24 := by
    rw [hc]; ring
  rw [hcx] at hxq
  linarith

/-- `bu3:thm`: the exact optimization constant is below 0.4970528. -/
theorem block_constant_bound : BlockConstantBound := by
  have hne : blockValues.Nonempty := by
    refine ⟨Phi 0 (fun _ => 0), 0, (fun _ => 0), ?_⟩
    exact ⟨le_rfl, by norm_num, fun _ => ⟨le_rfl, le_rfl⟩, monotone_const, rfl⟩
  have hub : ∀ z ∈ blockValues, z ≤ (blockUpperQ : ℝ) := by
    rintro z ⟨x,y,hx0,hx1,hy,hmono,rfl⟩
    exact phi_upper x y ⟨hx0,hx1⟩
  have hn : (blockUpperQ : ℝ) < 4970528/10^7 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).2 block_upper_certificate
  exact lt_of_le_of_lt (csSup_le hne hub) hn

/-- Both actual grouped-spoke enclosures requested in target 1. -/
theorem block_enclosures : BlockEnclosures := ⟨cb_exact, beta_enclosure⟩

end SubmodularSecretary.FanBound
end
