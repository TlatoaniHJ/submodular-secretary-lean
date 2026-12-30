import SubmodularSecretary.BudgetPrice

/-! ## PoissonPrices.ExponentialCertificates -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- Exact rational Taylor polynomial, with no rounding or transcendental calls. -/
def expLower (x : ℚ) (N : ℕ) : ℚ :=
  ∑ j ∈ range N, x^j / (j.factorial : ℚ)

/-- A rational upper enclosure on the unit interval, including the rigorous
Taylor remainder from Mathlib's exponential bound. -/
def expUpperUnit (x : ℚ) (N : ℕ) : ℚ :=
  expLower x N + x^N*(N+1)/((N.factorial : ℚ)*N)

theorem expLower_cast (x : ℚ) (N : ℕ) :
    (expLower x N : ℝ) = ∑ j ∈ range N, (x : ℝ)^j / (j.factorial : ℝ) := by
  simp [expLower]

theorem expLower_sound (x : ℚ) (hx : 0 ≤ x) (N : ℕ) :
    (expLower x N : ℝ) ≤ Real.exp x := by
  rw [expLower_cast]
  exact Real.sum_le_exp_of_nonneg (by exact_mod_cast hx) N

theorem expLower_pos (x : ℚ) (hx : 0 ≤ x) (N : ℕ) (hN : 1 ≤ N) : 0 < expLower x N := by
  apply sum_pos'
  · intro j _; exact div_nonneg (pow_nonneg hx _) (by positivity)
  · exact ⟨0, mem_range.mpr (by omega), by norm_num⟩

theorem expUpperUnit_sound (x : ℚ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    Real.exp x ≤ (expUpperUnit x N : ℝ) := by
  have h := Real.exp_bound' (by exact_mod_cast hx : (0 : ℝ) ≤ x)
    (by exact_mod_cast hx1 : (x : ℝ) ≤ 1) (n := N) (by omega)
  simpa only [expUpperUnit, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_one, expLower_cast] using h

/-- Reciprocal lower Taylor sums enclose the negative exponential from above,
for every nonnegative rational argument, with no restriction to [0,1]. -/
theorem exp_neg_le_inv_expLower (x : ℚ) (hx : 0 ≤ x) (N : ℕ) (hN : 1 ≤ N) :
    Real.exp (-(x : ℝ)) ≤ ((expLower x N)⁻¹ : ℚ) := by
  rw [Real.exp_neg, Rat.cast_inv]
  exact inv_anti₀ (by exact_mod_cast expLower_pos x hx N hN) (expLower_sound x hx N)

/-- A rational Poisson CDF enclosure based on exact Taylor sums. -/
def poissonCdfUpper (μ : ℚ) (d N : ℕ) : ℚ := expLower μ d / expLower μ N

theorem poissonCdfUpper_sound (μ : ℚ) (hμ : 0 ≤ μ) (d N : ℕ) (hN : 1 ≤ N) :
    Real.exp (-(μ : ℝ)) * (∑ j ∈ range d, (μ : ℝ)^j/(j.factorial : ℝ)) ≤
      (poissonCdfUpper μ d N : ℝ) := by
  rw [← expLower_cast]
  have hn : (0 : ℝ) ≤ expLower μ d := by
    rw [expLower_cast]
    exact sum_nonneg (fun j _ => div_nonneg (pow_nonneg (by exact_mod_cast hμ) _) (by positivity))
  have h := mul_le_mul_of_nonneg_right (exp_neg_le_inv_expLower μ hμ N hN) hn
  convert h using 1 <;> simp only [poissonCdfUpper, Rat.cast_div, Rat.cast_inv] <;> ring

/-- A closed rational inequality certifies an upper release root. Unlike a
numerical approximation alone, this transfers the certificate to the exact
real release used by the policy's crossing recursion. -/
theorem release_le_of_rational_certificate (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d)
    (u : ℚ) (hu : 0 ≤ u) (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hcert : poissonCdfUpper (k*u) d N + (expLower u M)⁻¹ ≤ 1) :
    release k d ≤ (u : ℝ) := by
  apply release_le_of_cdf k d hk hd (u : ℝ) (by exact_mod_cast hu)
  have hcdf := poissonCdfUpper_sound (k*u) (mul_nonneg (Nat.cast_nonneg k) hu) d N hN
  have hexp := exp_neg_le_inv_expLower u hu M hM
  have hrat : (poissonCdfUpper (k*u) d N : ℝ) + ((expLower u M)⁻¹ : ℚ) ≤ 1 := by
    exact_mod_cast hcert
  push_cast at hcdf
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CostCertificates -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- Finite exponential-polynomial expression for the overshoot. It is useful
for exact certificates at moderate budgets; no infinite tail is discarded. -/
theorem overshoot_eq_exp_polynomial (μ : ℝ) (hμ : 0 ≤ μ) (c : ℕ) :
    overshoot μ c = μ-c + Real.exp (-μ) *
      ∑ d ∈ range c, ∑ j ∈ range (d+1), μ^j/(j.factorial : ℝ) := by
  rw [overshoot_eq_finite μ hμ c]
  simp_rw [poissonTail_eq μ hμ]
  rw [sum_sub_distrib, ← mul_sum]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  ring

/-- Rational upper bound for the exact Poisson overshoot. This formula is
computationally intended for moderate c, rather than the million-budget rows. -/
def overshootUpper (μ : ℚ) (c N : ℕ) : ℚ :=
  μ-c + (∑ d ∈ range c, expLower μ (d+1))/expLower μ N

theorem overshootUpper_sound (μ : ℚ) (hμ : 0 ≤ μ) (c N : ℕ) (hN : 1 ≤ N) :
    overshoot (μ : ℝ) c ≤ (overshootUpper μ c N : ℝ) := by
  rw [overshoot_eq_exp_polynomial (μ : ℝ) (by exact_mod_cast hμ) c]
  have hs : (0 : ℝ) ≤ ∑ d ∈ range c, ∑ j ∈ range (d+1), (μ : ℝ)^j/(j.factorial : ℝ) := by
    apply sum_nonneg
    intro d _
    exact sum_nonneg (fun j _ => div_nonneg (pow_nonneg (by exact_mod_cast hμ) _) (by positivity))
  have h := mul_le_mul_of_nonneg_right (exp_neg_le_inv_expLower μ hμ N hN) hs
  have he : (overshootUpper μ c N : ℝ) = (μ : ℝ)-c +
      ((expLower μ N)⁻¹ : ℚ) * ∑ d ∈ range c, ∑ j ∈ range (d+1), (μ : ℝ)^j/(j.factorial : ℝ) := by
    simp only [overshootUpper, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div,
      Rat.cast_sum, Rat.cast_inv, expLower_cast]
    ring
  rw [he]
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformCostCertificates -/
section
/-! Generated exact cost certificates for the uniform row at 100. -/
namespace SubmodularSecretary.PoissonPrices

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- Closed rational certificate for K=100; checked in the kernel. -/
theorem costUpper_check_100 : overshootUpper (697/10) 96 180 ≤ (3606841523/1000000000000) := by
  decide +kernel

theorem costUpper_bound_100 : overshoot ((697/10) : ℝ) 96 ≤ ((3606841523/1000000000000) : ℝ) := by
  have h := overshootUpper_sound (697/10) (by norm_num) 96 180 (by norm_num)
  have hc : (overshootUpper (697/10) 96 180 : ℝ) ≤ (((3606841523/1000000000000) : ℚ) : ℝ) :=
    Rat.cast_le.mpr costUpper_check_100
  push_cast at h hc
  exact h.trans hc

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CertificateConditions -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- When the partial sum stays within the first m factors, it is geometric. -/
theorem costPartialSum_geometric_of_le_reserve (q : Parameters) (K L : ℕ) (hL : L ≤ q.m) :
    costPartialSum q K L = q.T * ∑ l ∈ range L, q.T^l := by
  unfold costPartialSum
  rw [mul_sum]
  apply sum_congr rfl
  intro l hl
  have hprod : (∏ i ∈ range (l+1), costFactor q K (i+1)) = q.T^(l+1) := by
    calc
      _ = ∏ _i ∈ range (l+1), q.T := by
        apply prod_congr rfl
        intro i hi
        rw [costFactor, if_pos (by have := mem_range.mp hl; have := mem_range.mp hi; omega)]
      _ = _ := by simp
  rw [hprod, pow_succ]
  ring

/-- A short exact power check suffices for the paper's logarithmic cost
condition. This stronger sufficient condition uses log(1+x) ≥ 2x/(2+x). -/
theorem costCondition_of_half_power (q : Parameters) (K L : ℕ)
    (hT : 0 < q.T) (hT1 : q.T < 1) (hL : 1 ≤ L) (hLm : L ≤ q.m)
    (hpow : q.T^L ≤ (1/2 : ℝ)) : CostCondition q K := by
  let ξ := 2*(1-q.T)/q.T
  have hξ : 0 < ξ := div_pos (by linarith) hT
  have hsum := geom_sum_mul_neg q.T L
  have hs : 0 < costPartialSum q K L := by
    rw [costPartialSum_geometric_of_le_reserve q K L hLm]
    apply mul_pos hT
    apply sum_pos'
    · intro i _; positivity
    · exact ⟨0, mem_range.mpr (by omega), by simp⟩
  refine ⟨L, ξ, hL, hξ, ?_, ?_⟩
  · apply (div_le_iff₀ hs).mpr
    have he : ξ * costPartialSum q K L = 2*(1-q.T^L) := by
      rw [costPartialSum_geometric_of_le_reserve q K L hLm]
      dsimp only [ξ]
      calc
        _ = 2*((∑ l ∈ range L, q.T^l)*(1-q.T)) := by field_simp <;> ring
        _ = _ := by rw [hsum]
    rw [he]
    linarith
  · apply le_trans _ (Real.le_log_one_add_of_nonneg hξ.le)
    apply (le_div_iff₀ (show 0 < ξ+2 by positivity)).mpr
    have he : q.T*(ξ+2) = 2 := by dsimp only [ξ]; field_simp; ring
    calc
      ξ*q.T*(ξ+2) = ξ*(q.T*(ξ+2)) := by ring
      _ = 2*ξ := by rw [he]; ring
      _ ≤ 2*ξ := le_rfl

/-- The common singleton coefficient used by all published rows is valid. -/
theorem certificate_singleton_coefficient :
    0 < (367/1000 : ℝ) ∧ (367/1000 : ℝ) ≤ Real.exp (-1) := by
  constructor
  · norm_num
  · rw [Real.exp_neg, ← one_div]
    apply (le_div_iff₀ (Real.exp_pos 1)).mpr
    have he := Real.exp_one_lt_d9
    nlinarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RoundedKilledMass -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

theorem storedVector_get_ofFn {α : Type*} {N : ℕ} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

/-- A finite vector dynamic program with exact rational transition entries and
integer downward rounding after every contribution. Vectors store each stage,
so evaluation does not recursively recompute the preceding stages. -/
def roundedKilledVector {N : ℕ} (x₀ : Fin N) (P : ℕ → Fin N → Fin N → ℚ)
    (b : ℕ → Fin N → Bool) (S : ℕ) : ℕ → Vector ℤ N
  | 0 => Vector.ofFn (fun y => if y = x₀ then (S : ℤ) else 0)
  | d+1 =>
    let prev := roundedKilledVector x₀ P b S d
    Vector.ofFn (fun y => if b (d+1) y then
      ∑ x : Fin N, ⌊(prev.get x : ℚ)*P d x y⌋ else 0)

/-- Every rounded state mass is a lower bound for the exact killed recursion,
scaled by S. This proves the soundness of the directed arithmetic itself. -/
theorem roundedKilledVector_le {N : ℕ} (x₀ : Fin N) (P : ℕ → Fin N → Fin N → ℚ)
    (b : ℕ → Fin N → Bool) (S : ℕ) (hP : ∀ d x y, 0 ≤ P d x y) (d : ℕ) (y : Fin N) :
    ((roundedKilledVector x₀ P b S d).get y : ℝ) ≤
      (S : ℝ)*finiteKilledMass x₀ (fun d x y => (P d x y : ℝ)) (fun d y => b d y = true) d y := by
  induction d generalizing y with
  | zero =>
    simp only [roundedKilledVector, storedVector_get_ofFn, finiteKilledMass]
    split_ifs <;> simp
  | succ d ih =>
    simp only [roundedKilledVector, storedVector_get_ofFn, finiteKilledMass]
    by_cases hb : b (d+1) y = true
    · simp only [hb, ite_true, Int.cast_sum, mul_sum]
      apply sum_le_sum
      intro x _
      have hf : (⌊((roundedKilledVector x₀ P b S d).get x : ℚ)*P d x y⌋ : ℝ) ≤
          ((roundedKilledVector x₀ P b S d).get x : ℝ)*(P d x y : ℝ) := by
        exact_mod_cast (Int.floor_le (((roundedKilledVector x₀ P b S d).get x : ℚ)*P d x y))
      calc
        _ ≤ ((roundedKilledVector x₀ P b S d).get x : ℝ)*(P d x y : ℝ) := hf
        _ ≤ ((S : ℝ)*finiteKilledMass x₀ (fun d x y => (P d x y : ℝ))
            (fun d y => b d y = true) d x)*(P d x y : ℝ) :=
          mul_le_mul_of_nonneg_right (ih x) (by exact_mod_cast hP d x y)
        _ = _ := by ring
    · simp [hb]

/-- The total integer mass, divided by its scale, is a rigorous lower survival
bound. Only finite rational arithmetic appears on the left-hand side. -/
def roundedSurvivalLower {N : ℕ} (x₀ : Fin N) (P : ℕ → Fin N → Fin N → ℚ)
    (b : ℕ → Fin N → Bool) (S d : ℕ) : ℚ :=
  let mass := roundedKilledVector x₀ P b S d
  (∑ y : Fin N, (mass.get y : ℚ))/(S : ℚ)

theorem roundedSurvivalLower_sound {N : ℕ} (x₀ : Fin N) (P : ℕ → Fin N → Fin N → ℚ)
    (b : ℕ → Fin N → Bool) (S : ℕ) (hS : 0 < S) (hP : ∀ d x y, 0 ≤ P d x y) (d : ℕ) :
    (roundedSurvivalLower x₀ P b S d : ℝ) ≤
      ∑ y : Fin N, finiteKilledMass x₀ (fun d x y => (P d x y : ℝ)) (fun d y => b d y = true) d y := by
  simp only [roundedSurvivalLower, Rat.cast_div, Rat.cast_sum, Rat.cast_intCast, Rat.cast_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hS : (0 : ℝ) < S)).mpr
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  simpa only [mul_comm] using roundedKilledVector_le x₀ P b S hP d y

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowSurvivalLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Survival of arbitrary finite nested windows under actual uniform timestamps. -/
noncomputable def windowSurvivalProbability (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (b : Fin D → ℕ) (n : ℕ) : ℝ :=
  ∫ times, if ∀ i : Fin D,
    histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) (i.val+1) < b i
    then (1 : ℝ) else 0 ∂uniformClocks n

/-- The finite Cox survival sum with arbitrary windows and barriers, used for
sound comparison with rounded certificate windows. -/
noncomputable def finiteWindowSurvival (D k : ℕ) (p : ℝ) (w : ℕ → ℝ) (b : Fin D → ℕ) : ℝ :=
  ∑ word : Fin D → Fin (k+1),
    (∏ j ∈ range D, coxFiniteRow k (p/(1-p)) (w j) (w (j+1))
      (trajectoryFromWord 0 D word j) (trajectoryFromWord 0 D word (j+1))) *
    (if ∀ i, (word i).val < b i then 1 else 0)

theorem windowSurvivalProbability_sum (D k : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (b : Fin D → ℕ) (hb : ∀ i, b i ≤ k) (n : ℕ) :
    windowSurvivalProbability D w t b n =
      ∑ word : Fin D → Fin (k+1), windowCountProbability D w t (countTrajectory D k word) n *
        (if ∀ i, (word i).val < b i then 1 else 0) := by
  let mark := windowCategory D w t
  have hmark : Measurable mark := windowCategory_measurable _ _ _
  have hpoint (cat : Fin n → Fin (D+1)) :
      (if ∀ i : Fin D, histogramPrefix (wordHistogram n cat) (i.val+1) < b i then (1 : ℝ) else 0) =
        ∑ word : Fin D → Fin (k+1),
          (if ∀ d, d ≤ D → histogramPrefix (wordHistogram n cat) d = countTrajectory D k word d
            then (1 : ℝ) else 0) * (if ∀ i, (word i).val < b i then 1 else 0) := by
    rw [count_word_partition D k _ b (fun i => (hb i).trans (Nat.le_succ k))]
    apply sum_congr rfl
    intro word _
    simp only [histogram_trajectory_iff]
  unfold windowSurvivalProbability
  simp_rw [hpoint]
  rw [uniform_category_average_sum mark hmark n
    (fun word cat => (if ∀ d, d ≤ D → histogramPrefix (wordHistogram n cat) d =
      countTrajectory D k word d then (1 : ℝ) else 0) * (if ∀ i, (word i).val < b i then 1 else 0))]
  apply sum_congr rfl
  intro word _
  rw [integral_mul_const]
  rfl

/-- The geometric mixture law extends to any monotone nested windows and any
bounded barrier vector. It therefore applies to the certificate's rounded windows. -/
theorem windowSurvivalProbability_hasSum (D k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (b : Fin D → ℕ) (hb : ∀ i, b i ≤ k) :
    HasSum (fun n : ℕ => p*(1-p)^n * windowSurvivalProbability D w t b n)
      (finiteWindowSurvival D k p w b) := by
  let B := fun word : Fin D → Fin (k+1) => if ∀ i, (word i).val < b i then (1 : ℝ) else 0
  let P := fun word : Fin D → Fin (k+1) =>
    ∏ j ∈ range D, coxFiniteRow k (p/(1-p)) (w j) (w (j+1))
      (trajectoryFromWord 0 D word j) (trajectoryFromWord 0 D word (j+1))
  have hword (word : Fin D → Fin (k+1)) :
      HasSum (fun n : ℕ => (p*(1-p)^n * windowCountProbability D w t (countTrajectory D k word) n)*B word)
        (P word*B word) := by
    by_cases hs : ∀ i, (word i).val < b i
    · exact (countCylinder_hasSum p hp hp1 D k w hw hw0 t ht1 hwD word
        (fun i => (hs i).trans_le (hb i))).mul_right (B word)
    · simp only [B, hs, ite_false, mul_zero]
      exact hasSum_zero
  have hsum := hasSum_sum (s := (univ : Finset (Fin D → Fin (k+1)))) (fun word _ => hword word)
  apply hsum.congr_fun
  intro n
  rw [windowSurvivalProbability_sum D k w t b hb n, mul_sum]
  apply sum_congr rfl
  intro word _
  dsimp only [B]
  split_ifs <;> ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowSurvivalMonotonicity -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset Filter
open scoped Classical Topology

theorem windowSurvival_integrable (D : ℕ) (w : ℕ → ℝ) (t : ℝ) (b : Fin D → ℕ) (n : ℕ) :
    Integrable (fun times : Fin n → ℝ => if ∀ i : Fin D,
      histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) (i.val+1) < b i
      then (1 : ℝ) else 0) (uniformClocks n) := by
  have hm : Measurable (fun times : Fin n → ℝ => fun j => windowCategory D w t (times j)) :=
    Measurable.of_eval (fun j => (windowCategory_measurable D w t).comp (measurable_pi_apply j))
  have hF : Measurable (fun cat : Fin n → Fin (D+1) =>
      if ∀ i : Fin D, histogramPrefix (wordHistogram n cat) (i.val+1) < b i then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  apply Integrable.of_bound (hF.comp hm).aestronglyMeasurable 1
  filter_upwards with times
  dsimp only [Function.comp_apply]
  split_ifs <;> norm_num

/-- Enlarging any nested window can only decrease actual joint survival. -/
theorem windowSurvivalProbability_antitone (D : ℕ) (w v : ℕ → ℝ)
    (hw : Monotone w) (hv : Monotone v) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    (hwv : ∀ d, d ≤ D → w d ≤ v d) (t : ℝ) (b : Fin D → ℕ) (n : ℕ) :
    windowSurvivalProbability D v t b n ≤ windowSurvivalProbability D w t b n := by
  apply integral_mono (windowSurvival_integrable D v t b n) (windowSurvival_integrable D w t b n)
  intro times
  have hc (d : ℕ) (hd : d ≤ D) :
      histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) d ≤
      histogramPrefix (wordHistogram n (fun j => windowCategory D v t (times j))) d := by
    unfold histogramPrefix
    rw [window_count_eq_histogram D w hw hw0 t n times d hd,
      window_count_eq_histogram D v hv hv0 t n times d hd]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨by have := hwv d hd; linarith [hj.1], hj.2⟩
  by_cases hs : ∀ i : Fin D,
      histogramPrefix (wordHistogram n (fun j => windowCategory D v t (times j))) (i.val+1) < b i
  · have hwSurv : ∀ i : Fin D,
        histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) (i.val+1) < b i :=
      fun i => (hc (i.val+1) (by have := i.isLt; omega)).trans_lt (hs i)
    simp only [hs, hwSurv, ite_true, le_refl]
  · simp only [hs, ite_false]
    split_ifs <;> norm_num

/-- Coordinatewise monotonicity of the full correlated Cox survival sum.
This transfers the pathwise window inclusion through the exact geometric law. -/
theorem finiteWindowSurvival_antitone (D k : ℕ) (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (w v : ℕ → ℝ) (hw : Monotone w) (hv : Monotone v) (hw0 : w 0 = 0) (hv0 : v 0 = 0)
    (hwD : w D ≤ 1) (hvD : v D ≤ 1) (hwv : ∀ d, d ≤ D → w d ≤ v d)
    (b : Fin D → ℕ) (hb : ∀ i, b i ≤ k) :
    finiteWindowSurvival D k p v b ≤ finiteWindowSurvival D k p w b := by
  have hs := windowSurvivalProbability_hasSum D k p hp hp1 w hw hw0 1 le_rfl hwD b hb
  have ht := windowSurvivalProbability_hasSum D k p hp hp1 v hv hv0 1 le_rfl hvD b hb
  apply le_of_tendsto_of_tendsto' ht.tendsto_sum_nat hs.tendsto_sum_nat
  intro n
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (windowSurvivalProbability_antitone D w v hw hv hw0 hv0 hwv 1 b j)
    (mul_nonneg hp.le (pow_nonneg (by linarith) _))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CrossingWindowEnclosure -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- The arbitrary-window survival sum has a finite dynamic-programming
recursion. This is the exact target for a rounded arithmetic lower enclosure. -/
theorem finiteWindowSurvival_eq_killed (D k : ℕ) (p : ℝ) (w : ℕ → ℝ) (b : Fin D → ℕ) :
    finiteWindowSurvival D k p w b =
      ∑ y : Fin (k+1), finiteKilledMass (0 : Fin (k+1))
        (fun j => coxFiniteRow k (p/(1-p)) (w j) (w (j+1)))
        (fun j y => y.val < trajectoryFromWord 0 D b j) D y := by
  let P := fun j => coxFiniteRow k (p/(1-p)) (w j) (w (j+1))
  let B := fun j (y : Fin (k+1)) => y.val < trajectoryFromWord 0 D b j
  have h := finitePathAverage_survival_endpoint (0 : Fin (k+1)) P B D (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [finitePathAverage_survival_enumerate] at h
  convert h using 1
  unfold finiteWindowSurvival
  apply sum_congr rfl
  intro word _
  dsimp only [P, B]
  simp only [trajectoryFromWord_succ]

/-- Sound upper bound for the paper's crossing probability from any certified
coordinatewise enlargement of its nested windows. Dependence between windows
is retained throughout the comparison. -/
theorem crossing_le_of_window_enclosure (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (v : ℕ → ℝ)
    (hv : Monotone v) (hv0 : v 0 = 0) (hvD : v (k-q.m+1) ≤ 1)
    (hwv : ∀ d, d ≤ k-q.m+1 → window q k d t ≤ v d) :
    crossing q k t ≤ 1-finiteWindowSurvival (k-q.m+1) k q.p v
      (fun i => barrier q k (i.val+1)) := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  have hm : q.m ≤ k := hq.2.2.2.2.2.le
  have h := finiteWindowSurvival_antitone (k-q.m+1) k q.p hq.1 hq.2.1
    (fun d => window q k d t) v (window_monotone_threshold q k hk t ht) hv
    (by simp [window]) hv0 ((window_bounds q k (k-q.m+1) t ht).2.trans ht1) hvD hwv
    (fun i => barrier q k (i.val+1)) (fun i => barrier_le_budget q k (i.val+1) hm)
  have he : finiteWindowSurvival (k-q.m+1) k q.p (fun d => window q k d t)
      (fun i => barrier q k (i.val+1)) = 1-crossing q k t :=
    (cox_survival_sum q k hk hm t).symm
  rw [he] at h
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RationalCox -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- Exact rational versions of the Cox kernels used by finite certificates. -/
def rationalCoxIncrement (a s t : ℚ) (x j : ℕ) : ℚ :=
  ((x+j).choose x : ℚ) * ((a+s)/(a+t))^(x+1) * ((t-s)/(a+t))^j

def rationalCoxTransition (a s t : ℚ) (x y : ℕ) : ℚ :=
  if x ≤ y then rationalCoxIncrement a s t x (y-x) else 0

def rationalCoxFiniteRow (k : ℕ) (a s t : ℚ) (x y : Fin (k+1)) : ℚ :=
  if y.val < k then rationalCoxTransition a s t x.val y.val else
    1-∑ z ∈ range k, rationalCoxTransition a s t x.val z

theorem rationalCoxIncrement_cast (a s t : ℚ) (x j : ℕ) :
    (rationalCoxIncrement a s t x j : ℝ) = coxIncrement a s t x j := by
  simp [rationalCoxIncrement, coxIncrement]

theorem rationalCoxTransition_cast (a s t : ℚ) (x y : ℕ) :
    (rationalCoxTransition a s t x y : ℝ) = coxTransition a s t x y := by
  simp only [rationalCoxTransition, coxTransition]
  split_ifs <;> simp [rationalCoxIncrement_cast]

theorem rationalCoxFiniteRow_cast (k : ℕ) (a s t : ℚ) (x y : Fin (k+1)) :
    (rationalCoxFiniteRow k a s t x y : ℝ) = coxFiniteRow k a s t x y := by
  simp only [rationalCoxFiniteRow, coxFiniteRow]
  split_ifs <;> simp [rationalCoxTransition_cast]

theorem rationalCoxFiniteRow_nonnegative (k : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Fin (k+1)) :
    0 ≤ rationalCoxFiniteRow k a s t x y := by
  have h := coxFiniteRow_nonnegative k (a : ℝ) (s : ℝ) (t : ℝ)
    (by exact_mod_cast ha) (by exact_mod_cast hs) (by exact_mod_cast hst) x y
  rw [← rationalCoxFiniteRow_cast] at h
  exact_mod_cast h

/-- Computable extension of a finite barrier vector, including time zero. -/
def finiteBarrier (D : ℕ) (b : Fin D → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if hj : j < D then b ⟨j, hj⟩ else 0

theorem finiteBarrier_eq (D : ℕ) (b : Fin D → ℕ) (j : ℕ) :
    finiteBarrier D b j = trajectoryFromWord 0 D b j := by
  cases j with
  | zero => simp [finiteBarrier]
  | succ j =>
    by_cases hj : j < D
    · rw [finiteBarrier, dif_pos hj, trajectoryFromWord_succ 0 D b (⟨j, hj⟩ : Fin D)]
    · simp only [finiteBarrier, hj, dite_false, trajectoryFromWord]
      rw [dif_neg (by omega)]

/-- Executable lower survival bound using stored integer vectors. -/
def roundedCoxSurvival (D k : ℕ) (p : ℚ) (w : ℕ → ℚ) (b : Fin D → ℕ) (S : ℕ) : ℚ :=
  roundedSurvivalLower (0 : Fin (k+1))
    (fun j => rationalCoxFiniteRow k (p/(1-p)) (w j) (w (j+1)))
    (fun j y => decide (y.val < finiteBarrier D b j)) S D

/-- Soundness of the complete rounded Cox dynamic program. -/
theorem roundedCoxSurvival_sound (D k : ℕ) (p : ℚ) (hp : 0 < p) (hp1 : p < 1)
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : w 0 = 0) (b : Fin D → ℕ)
    (S : ℕ) (hS : 0 < S) :
    (roundedCoxSurvival D k p w b S : ℝ) ≤
      finiteWindowSurvival D k (p : ℝ) (fun j => (w j : ℝ)) b := by
  have hP (j : ℕ) (x y : Fin (k+1)) :
      0 ≤ rationalCoxFiniteRow k (p/(1-p)) (w j) (w (j+1)) x y := by
    apply rationalCoxFiniteRow_nonnegative k _ _ _ (div_pos hp (sub_pos.mpr hp1))
    · simpa only [hw0] using hw (Nat.zero_le j)
    · exact hw (Nat.le_succ j)
  have h := roundedSurvivalLower_sound (0 : Fin (k+1))
    (fun j => rationalCoxFiniteRow k (p/(1-p)) (w j) (w (j+1)))
    (fun j y => decide (y.val < finiteBarrier D b j)) S hS hP D
  rw [finiteWindowSurvival_eq_killed]
  simp only [rationalCoxFiniteRow_cast, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    decide_eq_true_eq, finiteBarrier_eq] at h
  simpa only [roundedCoxSurvival, finiteBarrier_eq] using h

/-- The real crossing probability is bounded by an entirely rational rounded
calculation whenever its rational windows enclose the exact windows. -/
theorem crossing_le_roundedCoxSurvival (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (p : ℚ) (hp : q.p = (p : ℝ))
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : w 0 = 0) (hwD : w (k-q.m+1) ≤ 1)
    (hencl : ∀ d, d ≤ k-q.m+1 → window q k d t ≤ (w d : ℝ)) (S : ℕ) (hS : 0 < S) :
    crossing q k t ≤ (1-roundedCoxSurvival (k-q.m+1) k p w
      (fun i => barrier q k (i.val+1)) S : ℚ) := by
  have hc := crossing_le_of_window_enclosure q k hq t ht ht1 (fun j => (w j : ℝ))
    (fun i j hij => Rat.cast_le.mpr (hw hij)) (by simp [hw0]) (by exact_mod_cast hwD) hencl
  have hp0 : 0 < p := by have := hq.1; rw [hp] at this; exact_mod_cast this
  have hp1 : p < 1 := by have := hq.2.1; rw [hp] at this; exact_mod_cast this
  have hs := roundedCoxSurvival_sound (k-q.m+1) k p hp0 hp1 w hw hw0
    (fun i => barrier q k (i.val+1)) S hS
  rw [hp] at hc
  push_cast
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.IntegerPower -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Multiplication by a rational number with downward integer rounding,
implemented without rational normalization of the large integer state. -/
def integerMulRatio (z : ℤ) (r : ℚ) : ℤ := z*r.num/(r.den : ℤ)

theorem integerMulRatio_eq (z : ℤ) (r : ℚ) : integerMulRatio z r = ⌊(z : ℚ)*r⌋ := by
  have he : (z : ℚ)*r = ((z*r.num : ℤ) : ℚ)/(r.den : ℚ) := by
    calc
      _ = (z : ℚ)*((r.num : ℚ)/r.den) := by rw [Rat.num_div_den]
      _ = _ := by push_cast; ring
  rw [he, Int.floor_div_natCast]
  simp only [Int.floor_intCast]
  rfl

/-- Repeated downward-rounded multiplication, all states stored as integers. -/
def integerPower (S : ℕ) (r : ℚ) : ℕ → ℤ
  | 0 => (S : ℤ)
  | n+1 => integerMulRatio (integerPower S r n) r

theorem integerPower_nonnegative (S : ℕ) (r : ℚ) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ integerPower S r n := by
  induction n with
  | zero => exact Int.natCast_nonneg S
  | succ n ih =>
    rw [integerPower, integerMulRatio_eq]
    exact Int.floor_nonneg.mpr (mul_nonneg (by exact_mod_cast ih) hr)

/-- The integer power recurrence is a rigorous lower enclosure. -/
theorem integerPower_le (S : ℕ) (r : ℚ) (hr : 0 ≤ r) (n : ℕ) :
    (integerPower S r n : ℚ) ≤ (S : ℚ)*r^n := by
  induction n with
  | zero => simp [integerPower]
  | succ n ih =>
    rw [integerPower, integerMulRatio_eq]
    calc
      _ ≤ (integerPower S r n : ℚ)*r := Int.floor_le _
      _ ≤ ((S : ℚ)*r^n)*r := mul_le_mul_of_nonneg_right ih hr
      _ = _ := by rw [pow_succ]; ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.IntegerCoxKernel -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Consecutive negative-binomial masses can be generated without computing
large powers and binomial coefficients afresh at every output count. -/
theorem rationalCoxIncrement_succ (a s t : ℚ) (x j : ℕ) :
    rationalCoxIncrement a s t x (j+1) =
      rationalCoxIncrement a s t x j * ((t-s)/(a+t)) * (x+j+1)/(j+1) := by
  have hn := Nat.add_one_mul_choose_eq (x+j) j
  have he : (x+j+1).choose (j+1) = (x+j+1).choose x := by
    apply Nat.choose_symm_of_eq_add
    omega
  rw [he, ← Nat.choose_symm_add (a := x) (b := j)] at hn
  have hc : ((x+j+1).choose x : ℚ)*(j+1) = ((x+j).choose x : ℚ)*(x+j+1) := by
    exact_mod_cast (show (x+j+1).choose x * (j+1) = (x+j).choose x * (x+j+1) by nlinarith [hn])
  apply (eq_div_iff (by positivity : (j : ℚ)+1 ≠ 0)).mpr
  unfold rationalCoxIncrement
  rw [pow_succ]
  have heq := congrArg (fun z : ℚ => z * ((a+s)/(a+t))^(x+1) * ((t-s)/(a+t))^j * ((t-s)/(a+t))) hc
  simp only [Nat.add_assoc] at heq ⊢
  convert heq using 1 <;> push_cast <;> ring

/-- Integer lower approximation to one Cox increment row. The recurrence uses
only one small rational ratio at each step, as in the source certificate. -/
def integerCoxIncrement (S : ℕ) (a s t : ℚ) (x : ℕ) : ℕ → ℤ
  | 0 => integerPower S ((a+s)/(a+t)) (x+1)
  | j+1 => ⌊(integerCoxIncrement S a s t x j : ℚ)*((t-s)/(a+t))*(x+j+1)/(j+1)⌋

theorem integerCoxIncrement_nonnegative (S : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x j : ℕ) :
    0 ≤ integerCoxIncrement S a s t x j := by
  have hat : 0 < a+t := by linarith
  have hr : 0 ≤ (t-s)/(a+t) := div_nonneg (sub_nonneg.mpr hst) hat.le
  induction j with
  | zero =>
    exact integerPower_nonnegative S ((a+s)/(a+t))
      (div_nonneg (by linarith) hat.le) (x+1)
  | succ j ih =>
    rw [integerCoxIncrement]
    apply Int.floor_nonneg.mpr
    exact div_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast ih) hr) (by positivity)) (by positivity)

/-- Directed integer recurrence is a lower bound for the exact rational kernel. -/
theorem integerCoxIncrement_le (S : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x j : ℕ) :
    (integerCoxIncrement S a s t x j : ℚ) ≤ (S : ℚ)*rationalCoxIncrement a s t x j := by
  have hat : 0 < a+t := by linarith
  have hr : 0 ≤ (t-s)/(a+t) := div_nonneg (sub_nonneg.mpr hst) hat.le
  induction j with
  | zero =>
    simpa only [integerCoxIncrement, rationalCoxIncrement, Nat.add_zero, Nat.choose_self,
      Nat.cast_one, one_mul, pow_zero, mul_one] using
      (integerPower_le S ((a+s)/(a+t)) (div_nonneg (by linarith) hat.le) (x+1))
  | succ j ih =>
    rw [integerCoxIncrement]
    calc
      _ ≤ (integerCoxIncrement S a s t x j : ℚ)*((t-s)/(a+t))*(x+j+1)/(j+1) := Int.floor_le _
      _ ≤ ((S : ℚ)*rationalCoxIncrement a s t x j)*((t-s)/(a+t))*(x+j+1)/(j+1) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ih hr) (by positivity)
      _ = (S : ℚ)*rationalCoxIncrement a s t x (j+1) := by rw [rationalCoxIncrement_succ]; ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.StoredCoxRow -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Integer implementation of one downward kernel update. -/
def integerCoxStep (z : ℤ) (q : ℚ) (x j : ℕ) : ℤ :=
  z*q.num*(x+j+1) / ((q.den*(j+1) : ℕ) : ℤ)

theorem integerCoxStep_eq (z : ℤ) (q : ℚ) (x j : ℕ) :
    integerCoxStep z q x j = ⌊(z : ℚ)*q*(x+j+1)/(j+1)⌋ := by
  have he : (z : ℚ)*q*(x+j+1)/(j+1) =
      ((z*q.num*(x+j+1) : ℤ) : ℚ)/((q.den*(j+1) : ℕ) : ℚ) := by
    calc
      _ = (z : ℚ)*((q.num : ℚ)/q.den)*(x+j+1)/(j+1) := by rw [Rat.num_div_den]
      _ = _ := by push_cast; field_simp <;> ring
  rw [he, Int.floor_div_natCast]
  simp only [Int.floor_intCast]
  rfl

theorem floor_scaled_product (v z : ℤ) (S : ℕ) :
    ⌊(v : ℚ)*(z : ℚ)/S⌋ = v*z/(S : ℤ) := by
  rw [← Int.cast_mul, Int.floor_div_natCast, Int.floor_intCast]

/-- Each row is evaluated once by a scan and stored for constant-time access. -/
def storedCoxRow (B S : ℕ) (a s t : ℚ) (x : ℕ) : Array ℤ :=
  ((List.range B).scanl
    (fun (z : ℤ) (j : ℕ) => integerCoxStep z ((t-s)/(a+t)) x j)
    (integerPower S ((a+s)/(a+t)) (x+1))).toArray

theorem storedCoxRow_size (B S : ℕ) (a s t : ℚ) (x : ℕ) :
    (storedCoxRow B S a s t x).size = B+1 := by simp [storedCoxRow]

theorem storedCoxRow_get (B S : ℕ) (a s t : ℚ) (x j : ℕ) (hj : j ≤ B) :
    (storedCoxRow B S a s t x)[j]! = integerCoxIncrement S a s t x j := by
  have hentry (j : ℕ) (hj : j ≤ B) :
      ((List.range B).scanl
        (fun (z : ℤ) (j : ℕ) => integerCoxStep z ((t-s)/(a+t)) x j)
        (integerPower S ((a+s)/(a+t)) (x+1)))[j]'(by simp; omega) =
        integerCoxIncrement S a s t x j := by
    induction j with
    | zero => simp only [List.getElem_scanl_zero, integerCoxIncrement]
    | succ j ih =>
      rw [List.getElem_succ_scanl]
      simp only [List.getElem_range]
      rw [ih (by omega), integerCoxStep_eq]
      rfl
  rw [getElem!_pos _ _ (by rw [storedCoxRow_size]; omega)]
  simpa only [storedCoxRow, List.getElem_toArray] using hentry j hj

/-- Cached integer lower transition matrix; the absorbing output is zero
because every surviving barrier is at most k. -/
def cachedCoxKernel (k S : ℕ) (a s t : ℚ) : Vector (Vector ℤ (k+1)) (k+1) :=
  Vector.ofFn (fun x =>
    let row := storedCoxRow k S a s t x.val
    Vector.ofFn (fun y => if x.val ≤ y.val ∧ y.val < k then row[y.val-x.val]! else 0))

theorem cachedCoxKernel_nonnegative (k S : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Fin (k+1)) :
    0 ≤ ((cachedCoxKernel k S a s t).get x).get y := by
  simp only [cachedCoxKernel, storedVector_get_ofFn]
  split_ifs
  · rw [storedCoxRow_get k S a s t x.val (y.val-x.val) (by have := y.isLt; omega)]
    exact integerCoxIncrement_nonnegative S a s t ha hs hst _ _
  · exact le_rfl

/-- Every cached integer entry bounds the exact finite Cox transition from below. -/
theorem cachedCoxKernel_le (k S : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Fin (k+1)) :
    (((cachedCoxKernel k S a s t).get x).get y : ℝ) ≤
      (S : ℝ)*coxFiniteRow k (a : ℝ) (s : ℝ) (t : ℝ) x y := by
  simp only [cachedCoxKernel, storedVector_get_ofFn]
  by_cases hxy : x.val ≤ y.val ∧ y.val < k
  · rw [if_pos hxy, storedCoxRow_get k S a s t x.val (y.val-x.val) (by have := y.isLt; omega)]
    have h : (integerCoxIncrement S a s t x.val (y.val-x.val) : ℝ) ≤
        (S : ℝ)*(rationalCoxIncrement a s t x.val (y.val-x.val) : ℝ) := by
      exact_mod_cast integerCoxIncrement_le S a s t ha hs hst x.val (y.val-x.val)
    rw [rationalCoxIncrement_cast] at h
    simpa only [coxFiniteRow, hxy.2, ite_true, coxTransition, hxy.1] using h
  · rw [if_neg hxy, Int.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg S) (coxFiniteRow_nonnegative k _ _ _
      (by exact_mod_cast ha) (by exact_mod_cast hs) (by exact_mod_cast hst) x y)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FiniteKilledComparison -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem finiteKilledMass_nonnegative {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (b : ℕ → ι → Prop) (hP : ∀ d x y, 0 ≤ P d x y)
    (d : ℕ) (y : ι) : 0 ≤ finiteKilledMass x₀ P b d y := by
  induction d generalizing y with
  | zero => simp only [finiteKilledMass]; split_ifs <;> norm_num
  | succ d ih =>
    rw [finiteKilledMass]
    split_ifs
    · exact sum_nonneg (fun x _ => mul_nonneg (ih x) (hP d x y))
    · exact le_rfl

/-- Pointwise lower transition matrices give lower surviving masses. This
allows independently rounded kernel entries in a certified dynamic program. -/
theorem finiteKilledMass_mono_transition {ι : Type*} [Fintype ι] (x₀ : ι)
    (P Q : ℕ → ι → ι → ℝ) (b : ℕ → ι → Prop)
    (hP : ∀ d x y, 0 ≤ P d x y) (hPQ : ∀ d x y, P d x y ≤ Q d x y)
    (d : ℕ) (y : ι) : finiteKilledMass x₀ P b d y ≤ finiteKilledMass x₀ Q b d y := by
  have hQ : ∀ d x y, 0 ≤ Q d x y := fun d x y => (hP d x y).trans (hPQ d x y)
  induction d generalizing y with
  | zero => exact le_rfl
  | succ d ih =>
    rw [finiteKilledMass, finiteKilledMass]
    split_ifs
    · apply sum_le_sum
      intro x _
      exact mul_le_mul (ih x) (hPQ d x y) (hP d x y) (finiteKilledMass_nonnegative x₀ Q b hQ d x)
    · exact le_rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FastCox -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- The lower transition matrix represented by cached scaled integers. -/
def cachedCoxLower (k S : ℕ) (a s t : ℚ) (x y : Fin (k+1)) : ℚ :=
  (((cachedCoxKernel k S a s t).get x).get y : ℚ)/S

theorem cachedCoxLower_nonnegative (k S : ℕ) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Fin (k+1)) :
    0 ≤ cachedCoxLower k S a s t x y := by
  apply div_nonneg _ (Nat.cast_nonneg S)
  exact_mod_cast cachedCoxKernel_nonnegative k S a s t ha hs hst x y

theorem cachedCoxLower_le (k S : ℕ) (hS : 0 < S) (a s t : ℚ)
    (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t) (x y : Fin (k+1)) :
    (cachedCoxLower k S a s t x y : ℝ) ≤ coxFiniteRow k a s t x y := by
  simp only [cachedCoxLower, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hS : (0 : ℝ) < S)).mpr
  simpa only [mul_comm] using cachedCoxKernel_le k S a s t ha hs hst x y

/-- Efficient stored-vector recursion: each integer transition matrix is
constructed once per stage and reused for all surviving output states. -/
def fastCoxVector (k S : ℕ) (a : ℚ) (w : ℕ → ℚ) (b : ℕ → Fin (k+1) → Bool) : ℕ → Vector ℤ (k+1)
  | 0 => Vector.ofFn (fun y => if y = 0 then (S : ℤ) else 0)
  | d+1 =>
    let prev := fastCoxVector k S a w b d
    let matrix := cachedCoxKernel k S a (w d) (w (d+1))
    Vector.ofFn (fun y => if b (d+1) y then
      ∑ x : Fin (k+1), (prev.get x)*((matrix.get x).get y)/(S : ℤ) else 0)

theorem fastCoxVector_eq_rounded (k S : ℕ) (a : ℚ) (w : ℕ → ℚ)
    (b : ℕ → Fin (k+1) → Bool) (d : ℕ) :
    fastCoxVector k S a w b d = roundedKilledVector (0 : Fin (k+1))
      (fun j => cachedCoxLower k S a (w j) (w (j+1))) b S d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [fastCoxVector, roundedKilledVector, ih]
    congr 1
    funext y
    split_ifs
    · apply sum_congr rfl
      intro x _
      rw [← floor_scaled_product]
      congr 1
      unfold cachedCoxLower
      ring
    · rfl

/-- Executable lower survival bound with integer kernel generation. -/
def fastCoxSurvival (D k : ℕ) (p : ℚ) (w : ℕ → ℚ) (b : Fin D → ℕ) (S : ℕ) : ℚ :=
  let mass := fastCoxVector k S (p/(1-p)) w
    (fun j y => decide (y.val < finiteBarrier D b j)) D
  (∑ y : Fin (k+1), (mass.get y : ℚ))/S

/-- Both rounds of downward rounding are sound: transition entries and
subsequent state contributions each remain below the exact joint law. -/
theorem fastCoxSurvival_sound (D k : ℕ) (p : ℚ) (hp : 0 < p) (hp1 : p < 1)
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : w 0 = 0) (b : Fin D → ℕ)
    (S : ℕ) (hS : 0 < S) :
    (fastCoxSurvival D k p w b S : ℝ) ≤
      finiteWindowSurvival D k (p : ℝ) (fun j => (w j : ℝ)) b := by
  let a := p/(1-p)
  have ha : 0 < a := div_pos hp (sub_pos.mpr hp1)
  have hwpos (j : ℕ) : 0 ≤ w j := by simpa only [hw0] using hw (Nat.zero_le j)
  let P := fun j => cachedCoxLower k S a (w j) (w (j+1))
  let B := fun j (y : Fin (k+1)) => decide (y.val < finiteBarrier D b j)
  have hP : ∀ j x y, 0 ≤ P j x y := fun j x y =>
    cachedCoxLower_nonnegative k S a _ _ ha (hwpos j) (hw (Nat.le_succ j)) x y
  have hlow := roundedSurvivalLower_sound (0 : Fin (k+1)) P B S hS hP D
  have he : fastCoxSurvival D k p w b S = roundedSurvivalLower (0 : Fin (k+1)) P B S D := by
    unfold fastCoxSurvival roundedSurvivalLower
    rw [fastCoxVector_eq_rounded]
  rw [he]
  apply hlow.trans
  rw [finiteWindowSurvival_eq_killed]
  apply sum_le_sum
  intro y _
  have hm := finiteKilledMass_mono_transition (0 : Fin (k+1))
    (fun j x y => (P j x y : ℝ))
    (fun j => coxFiniteRow k (a : ℝ) (w j) (w (j+1)))
    (fun j y => y.val < trajectoryFromWord 0 D b j)
    (fun j x y => by exact_mod_cast hP j x y)
    (fun j x y => cachedCoxLower_le k S hS a _ _ ha (hwpos j) (hw (Nat.le_succ j)) x y) D y
  simpa only [B, decide_eq_true_eq, finiteBarrier_eq, a, Rat.cast_div, Rat.cast_sub, Rat.cast_one] using hm

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ReleaseCertificates -/
section
namespace SubmodularSecretary.PoissonPrices

/-- A certified upper root, or the clipped endpoint T, bounds the exact window.
The endpoint alternative is essential: clipping a root at T need not bound the
root itself, but it still bounds the already capped window. -/
theorem window_le_rational_release (q : Parameters) (k d : ℕ)
    (hk : 0 < k) (hd : 1 ≤ d) (hdc : d ≤ k-q.m)
    (T u : ℚ) (hT : q.T = (T : ℝ)) (hu : 0 ≤ u)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hcert : u = T ∨ poissonCdfUpper (k*u) d N + (expLower u M)⁻¹ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    window q k d t ≤ min t (max (t-(T : ℝ)+(u : ℝ)) 0) := by
  rcases hcert with hclip | hcert
  · rw [hclip]
    have he : t-(T : ℝ)+(T : ℝ) = t := by ring
    rw [he, max_eq_left ht, min_self]
    exact (window_bounds q k d t ht).2
  · have hroot := release_le_of_rational_certificate k d hk hd u hu N M hN hM hcert
    rw [window, if_neg (by omega), if_pos hdc, hT]
    exact min_le_min_left t (max_le_max_right 0 (by linarith))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CertificateWindows -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Computable window widths from a finite table of upper release nodes. -/
def certificateWindow (c : ℕ) (T t : ℚ) (u : Fin c → ℚ) (d : ℕ) : ℚ :=
  if h0 : d = 0 then 0 else if hd : d ≤ c then
    min t (max (t-T+u ⟨d-1, by omega⟩) 0) else t

theorem certificateWindow_bounds (c : ℕ) (T t : ℚ) (ht : 0 ≤ t) (u : Fin c → ℚ) (d : ℕ) :
    0 ≤ certificateWindow c T t u d ∧ certificateWindow c T t u d ≤ t := by
  unfold certificateWindow
  split_ifs
  · exact ⟨le_rfl, ht⟩
  · exact ⟨le_min ht (le_max_right _ _), min_le_left _ _⟩
  · exact ⟨ht, le_rfl⟩

@[simp] theorem certificateWindow_zero (c : ℕ) (T t : ℚ) (u : Fin c → ℚ) :
    certificateWindow c T t u 0 = 0 := by simp [certificateWindow]

@[simp] theorem certificateWindow_last (c : ℕ) (T t : ℚ) (u : Fin c → ℚ) :
    certificateWindow c T t u (c+1) = t := by simp [certificateWindow]

theorem certificateWindow_monotone (c : ℕ) (T t : ℚ) (ht : 0 ≤ t)
    (u : Fin c → ℚ) (hu : Monotone u) : Monotone (certificateWindow c T t u) := by
  intro d e hde
  by_cases hd0 : d = 0
  · rw [hd0, certificateWindow_zero]
    exact (certificateWindow_bounds c T t ht u e).1
  have he0 : e ≠ 0 := by omega
  by_cases hec : e ≤ c
  · have hdc : d ≤ c := hde.trans hec
    simp only [certificateWindow, hd0, he0, hdc, hec, dite_false, dite_true]
    apply min_le_min_left
    apply max_le_max_right
    have h := hu (show (⟨d-1, by omega⟩ : Fin c) ≤ ⟨e-1, by omega⟩ by change d-1 ≤ e-1; omega)
    linarith
  · have he : certificateWindow c T t u e = t := by simp [certificateWindow, he0, hec]
    rw [he]
    exact (certificateWindow_bounds c T t ht u d).2

/-- All coordinatewise window-enclosure premises reduce to the finite release
checks, uniformly over every rational observation time. -/
theorem certificateWindow_encloses (q : Parameters) (k : ℕ) (hk : 0 < k)
    (T t : ℚ) (hT : q.T = (T : ℝ)) (ht : 0 ≤ t) (u : Fin (k-q.m) → ℚ)
    (N M : ℕ) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hcert : ∀ i, 0 ≤ u i ∧ (u i = T ∨
      poissonCdfUpper (k*u i) (i.val+1) N + (expLower (u i) M)⁻¹ ≤ 1)) (d : ℕ) :
    window q k d (t : ℝ) ≤ (certificateWindow (k-q.m) T t u d : ℝ) := by
  by_cases hd0 : d = 0
  · subst d
    simp [window]
  by_cases hdc : d ≤ k-q.m
  · let i : Fin (k-q.m) := ⟨d-1, by omega⟩
    have hi : i.val+1 = d := by dsimp only [i]; omega
    have hc := hcert i
    rw [hi] at hc
    have h := window_le_rational_release q k d hk (by omega) hdc T (u i) hT hc.1
      N M hN hM hc.2 (t : ℝ) (by exact_mod_cast ht)
    simpa only [certificateWindow, hd0, hdc, dite_false, dite_true,
      Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_zero, i] using h
  · simp only [window, hd0, hdc, ite_false, certificateWindow, dite_false, le_refl]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CrossingTime -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Every nested-window width is monotone in the observation time. -/
theorem window_monotone_time (q : Parameters) (k d : ℕ) : Monotone (window q k d) := by
  intro t u htu
  unfold window
  split_ifs
  · exact le_rfl
  · exact min_le_min htu (max_le_max_right 0 (by linarith))
  · exact htu

/-- Time monotonicity of the full joint crossing probability, obtained from
coordinatewise monotonicity of the window widths, with dependence preserved. -/
theorem crossing_monotone_time (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1) : crossing q k t ≤ crossing q k u := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  have hm : q.m ≤ k := hq.2.2.2.2.2.le
  have h := crossing_le_of_window_enclosure q k hq t ht (htu.trans hu)
    (fun d => window q k d u) (window_monotone_threshold q k hk u (ht.trans htu))
    (by simp [window]) ((window_bounds q k (k-q.m+1) u (ht.trans htu)).2.trans hu)
    (fun d _ => window_monotone_time q k d htu)
  have he : finiteWindowSurvival (k-q.m+1) k q.p (fun d => window q k d u)
      (fun i => barrier q k (i.val+1)) = 1-crossing q k u := (cox_survival_sum q k hk hm u).symm
  rw [he] at h
  linarith

theorem uniform_integrand_monotone (q : Parameters) (k : ℕ) (hq : q.Valid k) :
    MonotoneOn (fun t => Real.exp (t-q.T)*crossing q k t) (Set.Icc 0 q.T) := by
  intro t ht u hu htu
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  apply mul_le_mul (Real.exp_le_exp.mpr (by linarith))
    (crossing_monotone_time q k hq t u ht.1 htu (hu.2.trans hq.2.2.2.1))
    (crossing_bounds q k hk hq.1 hq.2.1 t ht.1).1 (Real.exp_pos _).le

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RiemannEnclosure -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- A monotone integrable function is bounded by the exact right-endpoint
Riemann sum on a uniform finite grid. -/
theorem integral_le_right_grid (T : ℝ) (hT : 0 ≤ T) (G : ℕ) (hG : 0 < G)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 T) (hm : MonotoneOn f (Set.Icc 0 T)) :
    (∫ t in 0..T, f t) ≤ T/G * ∑ i ∈ range G, f (T*(i+1)/G) := by
  let a : ℕ → ℝ := fun i => T*i/G
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have ha0 : a 0 = 0 := by simp [a]
  have haG : a G = T := by dsimp only [a]; field_simp
  have ha : Monotone a := by
    intro i j hij
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hT) hGpos.le
  have haBounds (i : ℕ) (hi : i ≤ G) : 0 ≤ a i ∧ a i ≤ T := by
    constructor
    · simpa only [ha0] using ha (Nat.zero_le i)
    · simpa only [haG] using ha hi
  have hi (i : ℕ) (hi : i < G) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    apply hf.mono_set
    rw [Set.uIcc_of_le (ha (Nat.le_succ i)), Set.uIcc_of_le hT]
    exact Set.Icc_subset_Icc (haBounds i (by omega)).1 (haBounds (i+1) (by omega)).2
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := G) hi
  rw [ha0, haG] at hsplit
  rw [← hsplit, mul_sum]
  apply sum_le_sum
  intro i hiG
  have hiG' := mem_range.mp hiG
  have hle := intervalIntegral.integral_mono_on (ha (Nat.le_succ i)) (hi i hiG')
    (intervalIntegrable_const : IntervalIntegrable (fun _ => f (a (i+1))) volume (a i) (a (i+1)))
    (fun x hx => hm ⟨(haBounds i (by omega)).1.trans hx.1,
      hx.2.trans (haBounds (i+1) (by omega)).2⟩ (haBounds (i+1) (by omega)) hx.2)
  have hwidth : a (i+1)-a i = T/G := by dsimp only [a]; push_cast; ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hwidth] at hle
  simpa only [a, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using hle

/-- The paper's uniform crossing integral is bounded by its right grid sum.
Each node can now be replaced by a sound rational Cox enclosure. -/
theorem crossingIntegral_le_right_grid (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (hv : q.variant = .uniform) (G : ℕ) (hG : 0 < G) :
    crossingIntegral q k ≤ q.T/G * ∑ i ∈ range G,
      Real.exp (q.T*(i+1)/G-q.T)*crossing q k (q.T*(i+1)/G) := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  unfold crossingIntegral
  simp only [hv, ite_true]
  exact integral_le_right_grid q.T hq.2.2.1.le G hG _
    (uniform_integrand_integrable q k hk hq.1 hq.2.1 hq.2.2.1.le)
    (uniform_integrand_monotone q k hq)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FastGrid -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- The real crossing probability is bounded by an entirely rational rounded
calculation whenever its rational windows enclose the exact windows. -/
theorem crossing_le_fastCoxSurvival (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (p : ℚ) (hp : q.p = (p : ℝ))
    (w : ℕ → ℚ) (hw : Monotone w) (hw0 : w 0 = 0) (hwD : w (k-q.m+1) ≤ 1)
    (hencl : ∀ d, d ≤ k-q.m+1 → window q k d t ≤ (w d : ℝ)) (S : ℕ) (hS : 0 < S) :
    crossing q k t ≤ (1-fastCoxSurvival (k-q.m+1) k p w
      (fun i => barrier q k (i.val+1)) S : ℚ) := by
  have hc := crossing_le_of_window_enclosure q k hq t ht ht1 (fun j => (w j : ℝ))
    (fun i j hij => Rat.cast_le.mpr (hw hij)) (by simp [hw0]) (by exact_mod_cast hwD) hencl
  have hp0 : 0 < p := by have := hq.1; rw [hp] at this; exact_mod_cast this
  have hp1 : p < 1 := by have := hq.2.1; rw [hp] at this; exact_mod_cast this
  have hs := fastCoxSurvival_sound (k-q.m+1) k p hp0 hp1 w hw hw0
    (fun i => barrier q k (i.val+1)) S hS
  rw [hp] at hc
  push_cast
  linarith


/-- Efficient rational grid enclosure: downward-rounded survival at each node,
with reciprocal Taylor bounds for the exponential weights. -/
def fastGridUpper (D k G : ℕ) (p T : ℚ) (w : Fin G → ℕ → ℚ)
    (b : Fin D → ℕ) (S M : ℕ) : ℚ :=
  T/G * ∑ i : Fin G, (expLower (T-T*(i.val+1)/G) M)⁻¹ *
    (1-fastCoxSurvival D k p (w i) b S)

/-- Soundness of a complete finite rational crossing-integral certificate.
The remaining premises concern only validity of its window enclosures. -/
theorem crossingIntegral_le_fastGrid (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (hv : q.variant = .uniform) (G : ℕ) (hG : 0 < G) (p T : ℚ)
    (hp : q.p = (p : ℝ)) (hT : q.T = (T : ℝ)) (w : Fin G → ℕ → ℚ)
    (hw : ∀ i, Monotone (w i)) (hw0 : ∀ i, w i 0 = 0)
    (hwD : ∀ i, w i (k-q.m+1) ≤ 1)
    (hencl : ∀ i d, d ≤ k-q.m+1 →
      window q k d ((T*(i.val+1)/G : ℚ) : ℝ) ≤ (w i d : ℝ))
    (S M : ℕ) (hS : 0 < S) (hM : 1 ≤ M) :
    crossingIntegral q k ≤ (fastGridUpper (k-q.m+1) k G p T w
      (fun i => barrier q k (i.val+1)) S M : ℝ) := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  have hT0 : (0 : ℚ) < T := by have := hq.2.2.1; rw [hT] at this; exact_mod_cast this
  have hG0 : (0 : ℚ) < G := by exact_mod_cast hG
  have hg := crossingIntegral_le_right_grid q k hq hv G hG
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => Real.exp (q.T*(i+1)/G-q.T)*crossing q k (q.T*(i+1)/G)) G] at hg
  apply hg.trans
  simp only [fastGridUpper, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum]
  rw [← hT]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hq.2.2.1.le (Nat.cast_nonneg G))
  apply sum_le_sum
  intro i _
  let t : ℚ := T*(i.val+1)/G
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hT0.le (by positivity)) hG0.le
  have htT : t ≤ T := by
    apply (div_le_iff₀ hG0).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show i.val+1 ≤ G by have := i.isLt; omega)) hT0.le
  have htime : (t : ℝ) = q.T*(i.val+1)/G := by
    dsimp only [t]
    push_cast
    rw [← hT]
  have htR : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have htTR : (t : ℝ) ≤ q.T := by rw [hT]; exact_mod_cast htT
  have hc := crossing_le_fastCoxSurvival q k hq (t : ℝ) htR
    (htTR.trans hq.2.2.2.1) p hp (w i) (hw i) (hw0 i) (hwD i) (hencl i) S hS
  have he : Real.exp ((t : ℝ)-q.T) ≤ ((expLower (T-t) M)⁻¹ : ℚ) := by
    have hh := exp_neg_le_inv_expLower (T-t) (sub_nonneg.mpr htT) M hM
    convert hh using 1
    congr 1
    push_cast
    rw [← hT]
    ring
  have he0 : (0 : ℝ) ≤ ((expLower (T-t) M)⁻¹ : ℚ) := by
    exact_mod_cast (inv_nonneg.mpr (expLower_pos (T-t) (sub_nonneg.mpr htT) M hM).le)
  have hmul := mul_le_mul he hc (crossing_bounds q k hk hq.1 hq.2.1 (t : ℝ) htR).1 he0
  rw [htime] at hmul
  exact hmul

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ReleaseGrid -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- A grid whose windows are built directly from a finite release table. -/
def fastReleaseGridUpper (k m G : ℕ) (p T : ℚ) (u : Fin (k-m) → ℚ) (S M : ℕ) : ℚ :=
  fastGridUpper (k-m+1) k G p T
    (fun i => certificateWindow (k-m) T (T*(i.val+1)/G) u)
    (fun i => if i.val+1 ≤ k-m then m+(i.val+1)-1 else k) S M

/-- The only release-table premises are finite monotonicity and exact rational
CDF checks. All grid-node enclosures follow uniformly from them. -/
theorem crossingIntegral_le_releaseGrid (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (hv : q.variant = .uniform) (G : ℕ) (hG : 0 < G) (p T : ℚ)
    (hp : q.p = (p : ℝ)) (hT : q.T = (T : ℝ))
    (u : Fin (k-q.m) → ℚ) (hu : Monotone u) (N R : ℕ) (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hcert : ∀ i, 0 ≤ u i ∧ (u i = T ∨
      poissonCdfUpper (k*u i) (i.val+1) N + (expLower (u i) R)⁻¹ ≤ 1))
    (S M : ℕ) (hS : 0 < S) (hM : 1 ≤ M) :
    crossingIntegral q k ≤ (fastReleaseGridUpper k q.m G p T u S M : ℝ) := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  have hT0 : (0 : ℚ) < T := by have := hq.2.2.1; rw [hT] at this; exact_mod_cast this
  have hT1 : T ≤ 1 := by have := hq.2.2.2.1; rw [hT] at this; exact_mod_cast this
  have hG0 : (0 : ℚ) < G := by exact_mod_cast hG
  have ht (i : Fin G) : 0 ≤ T*(i.val+1)/G ∧ T*(i.val+1)/G ≤ T := by
    constructor
    · exact div_nonneg (mul_nonneg hT0.le (by positivity)) hG0.le
    · apply (div_le_iff₀ hG0).mpr
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show i.val+1 ≤ G by have := i.isLt; omega)) hT0.le
  apply crossingIntegral_le_fastGrid q k hq hv G hG p T hp hT
    (fun i => certificateWindow (k-q.m) T (T*(i.val+1)/G) u)
  · intro i
    exact certificateWindow_monotone _ _ _ (ht i).1 u hu
  · intro i; exact certificateWindow_zero _ _ _ _
  · intro i
    rw [certificateWindow_last]
    exact (ht i).2.trans hT1
  · intro i d _
    exact certificateWindow_encloses q k hk T _ hT (ht i).1 u N R hN hR hcert d
  · exact hS
  · exact hM

/-- A finite sum rounded upward to one common integer scale. -/
def scaledSumUpper {G : ℕ} (H : ℕ) (f : Fin G → ℚ) : ℚ :=
  ((∑ i : Fin G, ⌈(H : ℚ)*f i⌉ : ℤ) : ℚ)/H

theorem scaledSumUpper_sound {G : ℕ} (H : ℕ) (hH : 0 < H) (f : Fin G → ℚ) :
    (∑ i : Fin G, f i) ≤ scaledSumUpper H f := by
  apply (le_div_iff₀ (by exact_mod_cast hH : (0 : ℚ) < H)).mpr
  rw [sum_mul, Int.cast_sum]
  apply sum_le_sum
  intro i _
  simpa only [mul_comm] using (Int.le_ceil ((H : ℚ)*f i))

/-- Rounded finite-grid value with a common denominator, avoiding enormous
rational denominators when the node contributions are accumulated. -/
def certifiedReleaseGrid (k m G : ℕ) (p T : ℚ) (u : Fin (k-m) → ℚ) (S M H : ℕ) : ℚ :=
  T/G * scaledSumUpper H (fun i : Fin G =>
    (expLower (T-T*(i.val+1)/G) M)⁻¹ *
      (1-fastCoxSurvival (k-m+1) k p (certificateWindow (k-m) T (T*(i.val+1)/G) u)
        (fun i => if i.val+1 ≤ k-m then m+(i.val+1)-1 else k) S))

theorem fastReleaseGridUpper_le_certifiedReleaseGrid (k m G : ℕ) (p T : ℚ) (hT : 0 ≤ T)
    (u : Fin (k-m) → ℚ) (S M H : ℕ) (hH : 0 < H) :
    fastReleaseGridUpper k m G p T u S M ≤ certifiedReleaseGrid k m G p T u S M H := by
  apply mul_le_mul_of_nonneg_left (scaledSumUpper_sound H hH _)
    (div_nonneg hT (Nat.cast_nonneg G))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformReleaseCertificates -/
section
/-! Generated release-window data and closed exact rational checks. -/
namespace SubmodularSecretary.PoissonPrices

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def uniformReleaseData100 : List ℚ :=
  [(8497/250000), (24089/500000), (12141/200000), (18111/250000), (16741/200000), (94637/1000000), (105327/1000000), (11583/100000), (63091/500000), (13641/100000), (29307/200000), (156571/1000000), (166531/1000000), (176423/1000000), (11641/62500), (49009/250000), (25721/125000), (107729/500000), (225109/1000000), (234723/1000000), (122153/500000), (126929/500000), (131691/500000), (272881/1000000), (56471/200000), (291807/1000000), (150619/500000), (310649/1000000), (160021/500000), (164709/500000), (338777/1000000), (8703/25000), (44681/125000), (366763/1000000), (5876/15625), (385353/1000000), (39463/100000), (80779/200000), (413149/1000000), (422393/1000000), (215813/500000), (8817/20000), (90013/200000), (459271/1000000), (117117/250000), (238829/500000), (486839/1000000), (124003/250000), (505179/1000000), (257169/500000), (52349/100000), (133159/250000), (21671/40000), (550909/1000000), (140009/250000), (569157/1000000), (578273/1000000), (73423/125000), (596489/1000000), (605589/1000000), (153671/250000), (311887/500000), (31643/50000), (641941/1000000), (651017/1000000), (660089/1000000), (669157/1000000), (678221/1000000), (687281/1000000), (696337/1000000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000), (697/1000)]

/-- Closed exact check for all 96 release nodes of the K=100 row. -/
theorem uniformRelease_check_100 : ∀ i : Fin 96,
    let u := uniformReleaseData100[i.val]?.getD 0
    0 ≤ u ∧ u ≤ (697/1000) ∧
      (u = (697/1000) ∨ poissonCdfUpper (100*u) (i.val+1) 180 + (expLower u 20)⁻¹ ≤ 1) := by
  decide +kernel

theorem uniformRelease_monotone_100 : Monotone (fun i : Fin 96 =>
    uniformReleaseData100[i.val]?.getD 0) := by
  unfold Monotone
  decide +kernel

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RatioCertificate -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Rational lower bound for the main reward term. -/
def rationalMainLower (p T : ℚ) (M : ℕ) : ℚ := (1-p)*T/expUpperUnit T M

theorem rationalMainLower_sound (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (p T : ℚ) (hp : q.p = (p : ℝ)) (hT : q.T = (T : ℝ)) (M : ℕ) (hM : 1 ≤ M) :
    (rationalMainLower p T M : ℝ) ≤ mainTerm q := by
  have hT0 : (0 : ℚ) ≤ T := by have := hq.2.2.1.le; rw [hT] at this; exact_mod_cast this
  have hT1 : T ≤ 1 := by have := hq.2.2.2.1; rw [hT] at this; exact_mod_cast this
  have he := expUpperUnit_sound T hT0 hT1 M hM
  have hnum : 0 ≤ (1-q.p)*q.T := mul_nonneg (by have := hq.2.1; linarith) hq.2.2.1.le
  have h := div_le_div_of_nonneg_left hnum (Real.exp_pos (T : ℝ)) he
  simpa only [rationalMainLower, mainTerm, hp, hT, Real.exp_neg, Rat.cast_div,
    Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_inv, div_eq_mul_inv] using h

/-- A small common rational probe-error bound avoids evaluating millionth
powers in the final closed row checks. -/
theorem rationalProbeError_le (k : ℕ) (hk : 30 ≤ k) : (2/25 : ℝ)^k ≤ 1/10^30 := by
  have h : (2/25 : ℝ)^k ≤ (2/25 : ℝ)^30 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hsmall : (2/25 : ℝ)^30 ≤ 1/10^30 := by norm_num
  exact h.trans hsmall

/-- Transfer of a closed rational mixed-ratio check to the exact real formula.
Cost and crossing-integral upper bounds are separate certificate obligations. -/
theorem mixedRatio_ge_rational_certificate (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (hk : 30 ≤ k) (p T C J g : ℚ) (hp : q.p = (p : ℝ)) (hT : q.T = (T : ℝ))
    (hC : 0 ≤ C) (M : ℕ) (hM : 1 ≤ M)
    (hcheck : g ≤ (367/1000 : ℚ)/(367/1000+C) *
      (rationalMainLower p T M-J-1/10^30)) :
    (g : ℝ) ≤ mixedRatio q k (367/1000) C J := by
  have hmain := rationalMainLower_sound q k hq p T hp hT M hM
  have hdelta := rationalProbeError_le k hk
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hfactor : 0 ≤ (367/1000 : ℝ)/(367/1000+(C : ℝ)) := by positivity
  have hcheckR : (g : ℝ) ≤ (367/1000 : ℝ)/(367/1000+(C : ℝ)) *
      ((rationalMainLower p T M : ℝ)-(J : ℝ)-1/10^30) := by
    have hcast : (g : ℝ) ≤ (((367/1000 : ℚ)/(367/1000+C) *
      (rationalMainLower p T M-J-1/10^30) : ℚ) : ℝ) := Rat.cast_le.mpr hcheck
    push_cast at hcast
    exact hcast
  apply hcheckR.trans
  apply mul_le_mul_of_nonneg_left _ hfactor
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformGridCheck100 -/
section
/-! The uniform row at 100 on a 16-cell grid. Native evaluation is used
only for the explicitly isolated full-grid checks below. -/
namespace SubmodularSecretary.PoissonPrices

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def gridUpper100 : ℚ := (54/10000)

/-- Closed finite grid check for K=100; the only native-evaluation lemma for this row. -/
theorem uniformGrid_check_100 :
    certifiedReleaseGrid 100 4 16 (1/25) (697/1000)
      (fun i => uniformReleaseData100[i.val]?.getD 0) (10^18) 20 (10^18) ≤ gridUpper100 := by
  native_decide

/-- Closed kernel-checked mixed-ratio arithmetic for K=100. -/
theorem uniformRatio_check_100 : (1623/5000) ≤
    (367/1000 : ℚ)/(367/1000+(3606841523/1000000000000)) *
      (rationalMainLower (1/25) (697/1000) 20-gridUpper100-1/10^30) := by
  decide +kernel

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Certificate100 -/
section
namespace SubmodularSecretary.PoissonPrices

def certificateRow100 : CertificateRow :=
  ⟨100, 1623/5000, 1/25, 697/1000, 4, .uniform⟩

theorem certificateRow100_valid : certificateRow100.parameters.Valid 100 := by
  norm_num [certificateRow100, CertificateRow.parameters, Parameters.Valid]

theorem certificateRow100_cost : cost certificateRow100.parameters 100 ≤ (3606841523/1000000000000 : ℝ) := by
  convert costUpper_bound_100 using 1 <;>
    norm_num [cost, certificateRow100, CertificateRow.parameters]

/-- Numerical integral bound for the published K=100 row. Uses the closed finite check `uniformGrid_check_100`. -/
theorem certificateRow100_crossingIntegral :
    crossingIntegral certificateRow100.parameters 100 ≤ (gridUpper100 : ℝ) := by
  let q := certificateRow100.parameters
  let u : Fin 96 → ℚ := fun i => uniformReleaseData100[i.val]?.getD 0
  have hcert (i : Fin 96) : 0 ≤ u i ∧ (u i = 697/1000 ∨
      poissonCdfUpper (100*u i) (i.val+1) 180 + (expLower (u i) 20)⁻¹ ≤ 1) :=
    ⟨(uniformRelease_check_100 i).1, (uniformRelease_check_100 i).2.2⟩
  have h := crossingIntegral_le_releaseGrid q 100 certificateRow100_valid rfl 16 (by norm_num)
    (1/25) (697/1000) (by norm_num [q, certificateRow100, CertificateRow.parameters])
    (by norm_num [q, certificateRow100, CertificateRow.parameters])
    u uniformRelease_monotone_100 180 20 (by norm_num) (by norm_num) hcert
    (10^18) 20 (by norm_num) (by norm_num)
  have hceil : (fastReleaseGridUpper 100 4 16 (1/25) (697/1000) u (10^18) 20 : ℝ) ≤
      (certifiedReleaseGrid 100 4 16 (1/25) (697/1000) u (10^18) 20 (10^18) : ℝ) :=
    Rat.cast_le.mpr (fastReleaseGridUpper_le_certifiedReleaseGrid 100 4 16
      (1/25) (697/1000) (by norm_num) u (10^18) 20 (10^18) (by norm_num))
  have hfinite : (certifiedReleaseGrid 100 4 16 (1/25) (697/1000) u (10^18) 20 (10^18) : ℝ) ≤
      (gridUpper100 : ℝ) := Rat.cast_le.mpr uniformGrid_check_100
  exact h.trans (hceil.trans hfinite)

theorem certificateRow100_ratio : (1623/5000 : ℝ) ≤
    mixedRatio certificateRow100.parameters 100 (367/1000) (3606841523/1000000000000) gridUpper100 := by
  have h := mixedRatio_ge_rational_certificate certificateRow100.parameters 100 certificateRow100_valid
    (by norm_num) (1/25) (697/1000) (3606841523/1000000000000) gridUpper100 (1623/5000)
    (by norm_num [certificateRow100, CertificateRow.parameters])
    (by norm_num [certificateRow100, CertificateRow.parameters]) (by norm_num) 20 (by norm_num)
    uniformRatio_check_100
  convert h using 1 <;> norm_num

end SubmodularSecretary.PoissonPrices
end
