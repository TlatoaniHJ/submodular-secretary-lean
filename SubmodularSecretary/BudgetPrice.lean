import SubmodularSecretary.BudgetPolicy
import SubmodularSecretary.BudgetProbe
import SubmodularSecretary.Coverage
import SubmodularSecretary.Pricing

/-! ## PoissonPrices.Release -/
section
namespace SubmodularSecretary.PoissonPrices

noncomputable def releaseFunction (k d : ℕ) (u : ℝ) : ℝ :=
  Real.exp u * poissonTail (k*u) d

theorem releaseFunction_continuous (k d : ℕ) : Continuous (releaseFunction k d) := by
  exact Real.continuous_exp.mul ((poissonTail_continuous d).comp
    (continuous_const.mul continuous_id))

theorem releaseFunction_zero (k d : ℕ) (hd : 1 ≤ d) : releaseFunction k d 0 = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simp [releaseFunction, poissonTail_at_zero]

theorem releaseFunction_strictMono (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d) :
    StrictMonoOn (releaseFunction k d) (Set.Ici 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  intro u hu v hv huv
  change 0 ≤ u at hu
  change 0 ≤ v at hv
  rcases eq_or_lt_of_le hu with hu0 | hu0
  · subst u
    rw [releaseFunction_zero k d hd]
    exact mul_pos (Real.exp_pos v) (poissonTail_pos _ (mul_pos hk' huv) d)
  · calc
      releaseFunction k d u < Real.exp v * poissonTail (k*u) d :=
        mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr huv)
          (poissonTail_pos _ (mul_pos hk' hu0) d)
      _ ≤ releaseFunction k d v := mul_le_mul_of_nonneg_left
        (poissonTail_monotone_rate d (mul_le_mul_of_nonneg_left huv.le hk'.le))
        (Real.exp_pos _).le

theorem exists_release_root (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d) :
    ∃ u : ℝ, 0 < u ∧ releaseFunction k d u = 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let a := poissonTail (k : ℝ) d
  have ha : 0 < a := poissonTail_pos _ hk' d
  let R := max 1 (Real.log (1/a))
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 ≤ R := by linarith
  have he : 1/a ≤ Real.exp R := by
    have h := Real.exp_le_exp.mpr (le_max_right 1 (Real.log (1/a)))
    rwa [Real.exp_log (by positivity)] at h
  have ht : a ≤ poissonTail (k*R) d := by
    apply poissonTail_monotone_rate d
    nlinarith
  have hF : 1 ≤ releaseFunction k d R := by
    calc
      1 = (1/a)*a := by field_simp
      _ ≤ Real.exp R*a := mul_le_mul_of_nonneg_right he ha.le
      _ ≤ releaseFunction k d R := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
  have hleft : releaseFunction k d 0 ≤ 1 := by rw [releaseFunction_zero k d hd]; norm_num
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hR0
    (releaseFunction_continuous k d).continuousOn ⟨hleft, hF⟩
  refine ⟨u, ?_, heq⟩
  have hu0 : 0 ≤ u := hu.1
  by_contra h
  have hz : u = 0 := by linarith
  rw [hz, releaseFunction_zero k d hd] at heq
  norm_num at heq

/-- The infimum used in the statement layer is the unique positive root from
`ek:lem-cox`, rather than an arbitrary totalized infimum. -/
theorem release_spec (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d) :
    0 < release k d ∧ releaseFunction k d (release k d) = 1 := by
  obtain ⟨u, hu, heq⟩ := exists_release_root k d hk hd
  have hm := releaseFunction_strictMono k d hk hd
  have hs : {v : ℝ | 0 ≤ v ∧ 1 ≤ Real.exp v * poissonTail (k*v) d} = Set.Ici u := by
    ext v
    constructor
    · rintro ⟨hv, hval⟩
      by_contra h
      have hvu : v < u := lt_of_not_ge h
      have hh := hm hv hu.le hvu
      change releaseFunction k d v < _ at hh
      rw [heq] at hh
      exact (not_lt_of_ge hval) hh
    · intro hv
      exact ⟨hu.le.trans hv, heq ▸ hm.monotoneOn hu.le (hu.le.trans hv) hv⟩
  have hr : release k d = u := by
    rw [release, hs, csInf_Ici]
  simpa only [hr] using And.intro hu heq

theorem release_crossing_iff (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d)
    (u : ℝ) (hu : 0 ≤ u) :
    1 ≤ releaseFunction k d u ↔ release k d ≤ u := by
  have hr := release_spec k d hk hd
  have hm := releaseFunction_strictMono k d hk hd
  constructor
  · intro h
    by_contra hn
    have hl := hm hu hr.1.le (lt_of_not_ge hn)
    rw [hr.2] at hl
    linarith
  · intro h
    rw [← hr.2]
    exact hm.monotoneOn hr.1.le hu h


theorem release_antitone_budget (k K d : ℕ) (hk : 0 < k) (hd : 1 ≤ d)
    (hkK : k ≤ K) : release K d ≤ release k d := by
  have hr := release_spec k d hk hd
  apply (release_crossing_iff K d (by omega) hd _ hr.1.le).mp
  rw [← hr.2]
  exact mul_le_mul_of_nonneg_left
    (poissonTail_monotone_rate d (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hkK) hr.1.le)) (Real.exp_pos _).le

theorem release_monotone_threshold (k d e : ℕ) (hk : 0 < k) (hd : 1 ≤ d)
    (hde : d ≤ e) : release k d ≤ release k e := by
  have hr := release_spec k e hk (by omega)
  apply (release_crossing_iff k d hk hd _ hr.1.le).mp
  rw [← hr.2]
  exact mul_le_mul_of_nonneg_left
    (poissonTail_antitone _ hde) (Real.exp_pos _).le

/-- The exact analytic meaning of the release checks made by the Python
certificate: a Poisson CDF upper bound plus exp(-u) ≤ 1 certifies an upper root. -/
theorem release_le_of_cdf (k d : ℕ) (hk : 0 < k) (hd : 1 ≤ d)
    (u : ℝ) (hu : 0 ≤ u)
    (hcert : Real.exp (-(k*u)) *
      (∑ j ∈ Finset.range d, (k*u)^j / (j.factorial : ℝ)) + Real.exp (-u) ≤ 1) :
    release k d ≤ u := by
  apply (release_crossing_iff k d hk hd u hu).mp
  have htail : Real.exp (-u) ≤ poissonTail (k*u) d := by
    rw [poissonTail_eq _ (mul_nonneg (Nat.cast_nonneg k) hu)]
    linarith
  have h := mul_le_mul_of_nonneg_left htail (Real.exp_pos u).le
  have he : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  exact h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxWindows -/
section
/-! Deterministic crossing-window comparisons in `ek:lem-cox`. These concern
an arbitrary increasing count path; identifying the retained-mass recursion
with the mixed-Poisson probability remains a separate obligation. -/
namespace SubmodularSecretary.PoissonPrices

theorem window_bounds (q : Parameters) (k d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ window q k d t ∧ window q k d t ≤ t := by
  unfold window
  split_ifs
  · exact ⟨le_rfl, ht⟩
  · exact ⟨le_min ht (le_max_right _ _), min_le_left _ _⟩
  · exact ⟨ht, le_rfl⟩

theorem window_monotone_threshold (q : Parameters) (k : ℕ) (hk : 0 < k)
    (t : ℝ) (ht : 0 ≤ t) : Monotone (fun d => window q k d t) := by
  intro d e hde
  by_cases hd : d = 0
  · simpa only [window, hd, ite_true] using (window_bounds q k e t ht).1
  have he : e ≠ 0 := by omega
  by_cases hdc : d ≤ k-q.m
  · by_cases hec : e ≤ k-q.m
    · simp only [window, hd, he, hdc, hec, ite_false, ite_true]
      exact min_le_min le_rfl (max_le_max
        (add_le_add le_rfl (release_monotone_threshold k d e hk (by omega) hde)) le_rfl)
    · simpa only [window, he, hec, ite_false] using (window_bounds q k d t ht).2
  · have hec : ¬ e ≤ k-q.m := by omega
    simp only [window, hd, he, hdc, hec, ite_false, le_refl]

theorem window_antitone_budget (q : Parameters) (k K d : ℕ) (hk : 0 < k)
    (hkK : k ≤ K) (t : ℝ) (ht : 0 ≤ t) : window q K d t ≤ window q k d t := by
  by_cases hd : d = 0
  · simp only [window, hd, ite_true, le_refl]
  by_cases hdc : d ≤ k-q.m
  · have hdC : d ≤ K-q.m := hdc.trans (Nat.sub_le_sub_right hkK _)
    simp only [window, hd, hdc, hdC, ite_false, ite_true]
    exact min_le_min le_rfl (max_le_max
      (add_le_add le_rfl (release_antitone_budget k K d hk (by omega) hkK)) le_rfl)
  · simpa only [window, hd, hdc, ite_false] using (window_bounds q K d t ht).2

/-- A count path crosses at least one of the paper's nested barriers. This is
an event specification, not a definition of its probability. -/
def JointCrossingEvent (q : Parameters) (k : ℕ) (t : ℝ) (Y : ℝ → ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ k-q.m+1 ∧ barrier q k d ≤ Y (window q k d t)

/-- On the same increasing count path, every crossing at a larger budget is
already a crossing at the smaller budget. -/
theorem jointCrossingEvent_antitone_budget (q : Parameters) (k K : ℕ)
    (hk : 0 < k) (hm : q.m ≤ k) (hkK : k ≤ K) (t : ℝ) (ht : 0 ≤ t)
    (Y : ℝ → ℕ) (hY : Monotone Y) :
    JointCrossingEvent q K t Y → JointCrossingEvent q k t Y := by
  rintro ⟨d, hd, hdK, hcross⟩
  by_cases hdc : d ≤ k-q.m
  · refine ⟨d, hd, by omega, ?_⟩
    have hdC : d ≤ K-q.m := hdc.trans (Nat.sub_le_sub_right hkK _)
    have hb : barrier q k d = barrier q K d := by simp only [barrier, hdc, hdC, ite_true]
    rw [hb]
    exact hcross.trans (hY (window_antitone_budget q k K d hk hkK t ht))
  · refine ⟨k-q.m+1, by omega, le_rfl, ?_⟩
    have hb : k ≤ barrier q K d := by
      unfold barrier
      split_ifs <;> omega
    have hcount := (hb.trans hcross).trans (hY (window_bounds q K d t ht).2)
    simpa only [barrier, window, show ¬ k-q.m+1 ≤ k-q.m by omega,
      show k-q.m+1 ≠ 0 by omega, ite_false] using hcount

/-- Enlarging every release window can only enlarge the joint crossing event. -/
theorem jointCrossingEvent_enlarge (q : Parameters) (k : ℕ) (t : ℝ) (Y : ℝ → ℕ)
    (hY : Monotone Y) (w : ℕ → ℝ)
    (hw : ∀ d, 1 ≤ d → d ≤ k-q.m+1 → window q k d t ≤ w d) :
    JointCrossingEvent q k t Y → ∃ d : ℕ, 1 ≤ d ∧ d ≤ k-q.m+1 ∧ barrier q k d ≤ Y (w d) := by
  rintro ⟨d, hd, hdc, hcross⟩
  exact ⟨d, hd, hdc, hcross.trans (hY (hw d hd hdc))⟩

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxKernel -/
section
/-! The negative-binomial transition in the finite Cox recursion is a genuine
probability row. This does not yet identify that recursion with the actual
exceptional-arrival crossing probability. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def coxIncrement (a s t : ℝ) (x j : ℕ) : ℝ :=
  ((x+j).choose x : ℝ) * ((a+s)/(a+t))^(x+1) * ((t-s)/(a+t))^j

theorem coxIncrement_nonnegative (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (x j : ℕ) : 0 ≤ coxIncrement a s t x j := by
  have hd : 0 < a+t := by linarith
  unfold coxIncrement
  positivity

theorem coxIncrement_hasSum (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (x : ℕ) : HasSum (coxIncrement a s t x) 1 := by
  let p := (a+s)/(a+t)
  let r := (t-s)/(a+t)
  have hd : 0 < a+t := by linarith
  have hp : 0 < p := div_pos (by linarith) hd
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hst) hd.le
  have hr1 : r < 1 := (div_lt_one hd).mpr (by linarith)
  have hpr : 1-r = p := by
    dsimp [p,r]
    field_simp
    <;> ring
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one x hnorm).mul_left (p^(x+1))
  have hv : p^(x+1)*(1/(1-r)^(x+1)) = 1 := by rw [hpr]; field_simp
  rw [hv] at h
  apply h.congr_fun
  intro j
  simp only [coxIncrement, p, r, Nat.add_comm]
  ring

theorem coxIncrement_at_count (a s t : ℝ) (x y : ℕ) (hxy : x ≤ y) :
    coxIncrement a s t x (y-x) =
      (y.choose x : ℝ)*((a+s)/(a+t))^(x+1)*((t-s)/(a+t))^(y-x) := by
  simp only [coxIncrement, Nat.add_sub_of_le hxy]

theorem retainedMass_step (q : Parameters) (k d y : ℕ) (t : ℝ) :
    retainedMass q k t (d+1) y = if y < barrier q k (d+1) then
      ∑ x ∈ range (y+1), retainedMass q k t d x *
        coxIncrement (q.p/(1-q.p)) (window q k d t) (window q k (d+1) t) x (y-x)
    else 0 := by
  rw [retainedMass]
  split_ifs
  · apply sum_congr rfl
    intro x hx
    rw [coxIncrement_at_count _ _ _ x y (by simpa only [mem_range, Nat.lt_succ_iff] using hx)]
    ring
  · rfl

theorem retainedMass_nonnegative (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) (ht : 0 ≤ t) (d y : ℕ) :
    0 ≤ retainedMass q k t d y := by
  induction d generalizing y with
  | zero => simp only [retainedMass]; split_ifs <;> norm_num
  | succ d ih =>
    rw [retainedMass_step]
    split_ifs
    · apply sum_nonneg
      intro x hx
      exact mul_nonneg (ih x) (coxIncrement_nonnegative _ _ _
        (div_pos hp (sub_pos.mpr hp1)) (window_bounds q k d t ht).1
        (window_monotone_threshold q k hk t ht (Nat.le_succ d)) x (y-x))
    · exact le_rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxJointMass -/
section
/-! Closed joint mass of an uncapped Cox count trajectory. This is algebra
for the transition kernels; the matching arrival distribution is separate. -/
namespace SubmodularSecretary.PoissonPrices
open Finset

 def incrementTotal (z : ℕ → ℕ) (D : ℕ) : ℕ := ∑ i ∈ range D, z i
 def incrementCoefficient (z : ℕ → ℕ) (D : ℕ) : ℕ :=
  ∏ i ∈ range D, (incrementTotal z i + z i).choose (incrementTotal z i)

theorem incrementTotal_succ (z : ℕ → ℕ) (D : ℕ) :
    incrementTotal z (D+1) = incrementTotal z D + z D := sum_range_succ _ _

theorem incrementCoefficient_succ (z : ℕ → ℕ) (D : ℕ) :
    incrementCoefficient z (D+1) = incrementCoefficient z D *
      (incrementTotal z D + z D).choose (incrementTotal z D) := prod_range_succ _ _

/-- The product of successive binomial coefficients is the multinomial
coefficient, expressed without truncated natural division. -/
theorem incrementCoefficient_factorial (z : ℕ → ℕ) (D : ℕ) :
    incrementCoefficient z D * (∏ i ∈ range D, (z i).factorial) = (incrementTotal z D).factorial := by
  induction D with
  | zero => simp [incrementCoefficient, incrementTotal]
  | succ D ih =>
    rw [incrementCoefficient_succ, prod_range_succ, incrementTotal_succ]
    calc
      _ = (incrementTotal z D + z D).choose (incrementTotal z D) *
          (incrementCoefficient z D * ∏ i ∈ range D, (z i).factorial) * (z D).factorial := by ring
      _ = _ := by
        rw [ih]
        simpa using (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (incrementTotal z D) (z D)))

theorem cox_joint_mass_step (a s t C B : ℝ) (hs : a+s ≠ 0) (ht : a+t ≠ 0) (x j : ℕ) :
    (a*C*B/(a+s)^(x+1)) * coxIncrement a s t x j =
      a*(C*((x+j).choose x : ℝ))*(B*(t-s)^j)/(a+t)^(x+j+1) := by
  unfold coxIncrement
  rw [show x+j+1 = (x+1)+j by omega, pow_add]
  simp only [div_pow]
  field_simp
  <;> ring

/-- The full uncapped trajectory mass telescopes to the negative-multinomial
formula. Counts are increments; all intermediate count correlations remain. -/
theorem cox_joint_product (a : ℝ) (w : ℕ → ℝ) (z : ℕ → ℕ)
    (hw0 : w 0 = 0) (ha : a ≠ 0) (hw : ∀ d, a+w d ≠ 0) (D : ℕ) :
    (∏ d ∈ range D, coxIncrement a (w d) (w (d+1)) (incrementTotal z d) (z d)) =
      a*(incrementCoefficient z D : ℝ)*(∏ d ∈ range D, (w (d+1)-w d)^(z d)) /
        (a+w D)^(incrementTotal z D+1) := by
  induction D with
  | zero => simp [incrementCoefficient, incrementTotal, hw0, ha]
  | succ D ih =>
    rw [prod_range_succ, ih, cox_joint_mass_step a (w D) (w (D+1)) _ _ (hw D) (hw (D+1)),
      incrementCoefficient_succ, incrementTotal_succ, prod_range_succ, Nat.cast_mul]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CategoricalCounts -/
section
/-! Exact finite categorical count probabilities, proved by coefficient
extraction from the multinomial theorem. No asymptotic probability law is used. -/
namespace SubmodularSecretary.PoissonPrices
open Finset MvPolynomial
open scoped Classical

noncomputable def wordHistogram {ι : Type*} (n : ℕ) (word : Fin n → ι) : ι →₀ ℕ :=
  ∑ j : Fin n, Finsupp.single (word j) 1

/-- The finite generating polynomial of all categorical words. -/
theorem categorical_word_polynomial {ι : Type*} [Fintype ι] (p : ι → ℝ) (n : ℕ) :
    (∑ i, p i • (X i : MvPolynomial ι ℝ))^n =
      ∑ word : Fin n → ι, monomial (wordHistogram n word) (∏ j : Fin n, p (word j)) := by
  have hprod (word : Fin n → ι) :
      (∏ j : Fin n, p (word j) • (X (word j) : MvPolynomial ι ℝ)) =
        monomial (wordHistogram n word) (∏ j : Fin n, p (word j)) := by
    simp only [X, smul_monomial, smul_eq_mul, mul_one]
    exact (monomial_sum_prod univ (fun j => Finsupp.single (word j) 1) (fun j => p (word j))).symm
  have h := Fintype.prod_sum (fun (_ : Fin n) i => p i • (X i : MvPolynomial ι ℝ))
  simpa only [prod_const, card_univ, Fintype.card_fin, hprod] using h

/-- Exact multinomial mass for independent categorical coordinates. The left
side is the finite sum of word weights having the specified histogram. -/
theorem categorical_histogram_mass {ι : Type*} [Fintype ι] (p : ι → ℝ) (n : ℕ)
    (counts : ι →₀ ℕ) :
    (∑ word : Fin n → ι, if wordHistogram n word = counts then ∏ j : Fin n, p (word j) else 0) =
      if counts.sum (fun _ m => m) = n then
        (counts.multinomial : ℝ) * counts.prod (fun i m => p i ^ m) else 0 := by
  have h := congrArg (fun P : MvPolynomial ι ℝ => P.coeff counts) (categorical_word_polynomial p n)
  rw [coeff_linearCombination_X_pow_of_fintype] at h
  simp only [coeff_sum, coeff_monomial] at h
  simpa only [eq_comm] using h.symm

/-- A histogram is exactly the coordinate-wise category count. -/
theorem wordHistogram_apply {ι : Type*} (n : ℕ) (word : Fin n → ι) (i : ι) :
    wordHistogram n word i = (univ.filter (fun j : Fin n => word j = i)).card := by
  simp [wordHistogram, Finsupp.finset_sum_apply, Finsupp.single_apply, eq_comm]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CategoricalLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

noncomputable def categoryMass (mark : ℝ → ι) (i : ι) : ℝ :=
  ∫ x, if mark x = i then (1 : ℝ) else 0 ∂unitLaw

theorem category_bit_integrable (mark : ℝ → ι) (hm : Measurable mark) (i : ι) :
    Integrable (fun x => if mark x = i then (1 : ℝ) else 0) unitLaw := by
  apply Integrable.of_bound (Measurable.ite (hm (measurableSet_singleton i))
    measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with x
  split_ifs <;> norm_num

/-- Every function of independently marked timestamps has the finite product
law of its category masses. -/
theorem uniform_category_average (mark : ℝ → ι) (hm : Measurable mark) (n : ℕ)
    (F : (Fin n → ι) → ℝ) :
    (∫ times, F (fun j => mark (times j)) ∂uniformClocks n) =
      ∑ word : Fin n → ι, (∏ j : Fin n, categoryMass mark (word j))*F word := by
  have hpoint (times : Fin n → ℝ) : F (fun j => mark (times j)) =
      ∑ word : Fin n → ι, (∏ j, if mark (times j) = word j then (1 : ℝ) else 0)*F word := by
    simp only [prod_boole, mem_univ, forall_const, ← funext_iff]
    simp
  have hi (word : Fin n → ι) :
      Integrable (fun times : Fin n → ℝ =>
        (∏ j, if mark (times j) = word j then (1 : ℝ) else 0)*F word) (uniformClocks n) :=
    (Integrable.fintype_prod_dep (fun j => category_bit_integrable mark hm (word j))).mul_const _
  simp_rw [hpoint]
  rw [integral_finsetSum univ (fun word _ => hi word)]
  apply sum_congr rfl
  intro word hw
  rw [integral_mul_const]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => unitLaw)
    (fun j (x : ℝ) => if mark x = word j then (1 : ℝ) else 0)

/-- The full multinomial histogram law for measurable categories of the
actual independent uniform timestamps. -/
theorem uniform_category_histogram (mark : ℝ → ι) (hm : Measurable mark) (n : ℕ)
    (counts : ι →₀ ℕ) :
    (∫ times, if wordHistogram n (fun j => mark (times j)) = counts then (1 : ℝ) else 0 ∂uniformClocks n) =
      if counts.sum (fun _ m => m) = n then
        (counts.multinomial : ℝ) * counts.prod (fun i m => categoryMass mark i ^ m) else 0 := by
  rw [uniform_category_average mark hm n (fun word => if wordHistogram n word = counts then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  exact categorical_histogram_mass (categoryMass mark) n counts

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowCategories -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def markedCategory {D : ℕ} (marks : Fin D → Bool) : Fin (D+1) :=
  if h : ∃ i, marks i = true then (Classical.choose h).castSucc else Fin.last D

noncomputable def windowCategory (D : ℕ) (w : ℕ → ℝ) (t x : ℝ) : Fin (D+1) :=
  markedCategory (fun i => decide (t-w (i.val+1) < x ∧ x ≤ t-w i.val))

theorem windowCategory_measurable (D : ℕ) (w : ℕ → ℝ) (t : ℝ) :
    Measurable (windowCategory D w t) := by
  have hm : Measurable (fun x : ℝ => fun i : Fin D => decide (t-w (i.val+1) < x ∧ x ≤ t-w i.val)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
  exact (show Measurable (@markedCategory D) from Measurable.of_discrete).comp hm

theorem window_bins_unique (w : ℕ → ℝ) (hw : Monotone w) (t x : ℝ) (i j : ℕ)
    (hi : t-w (i+1) < x ∧ x ≤ t-w i) (hj : t-w (j+1) < x ∧ x ≤ t-w j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hw (show i+1 ≤ j by omega); linarith
  · have := hw (show j+1 ≤ i by omega); linarith

theorem windowCategory_eq_bin (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (t x : ℝ) (i : Fin D) :
    windowCategory D w t x = i.castSucc ↔ t-w (i.val+1) < x ∧ x ≤ t-w i.val := by
  unfold windowCategory markedCategory
  split_ifs with h
  · have hc := of_decide_eq_true (Classical.choose_spec h)
    constructor
    · intro he
      have hei : Classical.choose h = i := Fin.castSucc_injective D he
      simpa only [hei] using hc
    · intro hi
      have hei : Classical.choose h = i := Fin.ext (window_bins_unique w hw t x _ _ hc hi)
      exact congrArg Fin.castSucc hei
  · constructor
    · intro he
      have hv := congrArg Fin.val he
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      have := i.isLt
      omega
    · intro hi
      exact (h ⟨i, decide_eq_true hi⟩).elim

theorem uniform_interval_mass (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    (∫ x, if l < x ∧ x ≤ u then (1 : ℝ) else 0 ∂unitLaw) = u-l := by
  have heq : (fun x : ℝ => if l < x ∧ x ≤ u then (1 : ℝ) else 0) =
      (fun x => (if x ≤ u then (1 : ℝ) else 0) - (if x ≤ l then (1 : ℝ) else 0)) := by
    funext x
    by_cases hu' : x ≤ u <;> by_cases hl' : x ≤ l <;> simp [hu', hl', not_lt.mpr, lt_of_not_ge] <;> linarith
  rw [heq, integral_sub]
  · rw [uniform_coin_test u (hl.trans hlu) hu, uniform_coin_test l hl (hlu.trans hu)]
  · simpa only [decide_eq_true_eq] using mark_bit_integrable u true
  · simpa only [decide_eq_true_eq] using mark_bit_integrable l true

theorem windowCategory_mass (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : w 0 = 0) (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (i : Fin D) :
    categoryMass (windowCategory D w t) i.castSucc = w (i.val+1)-w i.val := by
  unfold categoryMass
  simp_rw [windowCategory_eq_bin D w hw]
  have hiD : i.val+1 ≤ D := i.isLt
  have hwi0 : 0 ≤ w i.val := by simpa only [hw0] using hw (Nat.zero_le i.val)
  rw [uniform_interval_mass _ _ (by linarith [hw hiD]) (by linarith [hw (Nat.le_succ i.val)]) (by linarith)]
  ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowPartition -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem categoryMass_sum {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (mark : ℝ → ι) (hm : Measurable mark) : ∑ i, categoryMass mark i = 1 := by
  unfold categoryMass
  rw [← integral_finsetSum univ (fun i _ => category_bit_integrable mark hm i)]
  have hpoint : ∀ x : ℝ, (∑ i : ι, if mark x = i then (1 : ℝ) else 0) = 1 := by intro x; simp
  simp_rw [hpoint]
  simp

theorem windowCategory_outside_mass (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : w 0 = 0) (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) :
    categoryMass (windowCategory D w t) (Fin.last D) = 1-w D := by
  have h := categoryMass_sum (windowCategory D w t) (windowCategory_measurable D w t)
  rw [Fin.sum_univ_castSucc] at h
  simp_rw [windowCategory_mass D w hw hw0 t ht1 hwD] at h
  have hsum : (∑ i : Fin D, (w (i.val+1)-w i.val)) = w D := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w (i+1)-w i) D]
    simpa only [hw0, sub_zero] using (sum_range_sub w D)
  rw [hsum] at h
  linarith

/-- Every point of the d-th nested window belongs to exactly one of its
first d disjoint increments, including when some increments are empty. -/
theorem exists_window_bin (w : ℕ → ℝ) (hw0 : w 0 = 0) (t x : ℝ) (d : ℕ)
    (hx : t-w d < x ∧ x ≤ t) :
    ∃ j, j < d ∧ t-w (j+1) < x ∧ x ≤ t-w j := by
  have hd : 0 < d := by
    by_contra h
    have hz : d = 0 := by omega
    subst d
    simp only [hw0, sub_zero] at hx
    linarith [hx.1, hx.2]
  have hex : ∃ j, j < d ∧ t-w (j+1) < x :=
    ⟨d-1, by omega, by simpa only [Nat.sub_add_cancel hd] using hx.1⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  refine ⟨j, hj.1, hj.2, ?_⟩
  by_cases hz : j = 0
  · simpa only [hz, hw0, sub_zero] using hx.2
  · by_contra hupper
    have he : j-1+1 = j := by omega
    have hpred : j-1 < d ∧ t-w (j-1+1) < x := by
      rw [he]
      exact ⟨by omega, lt_of_not_ge hupper⟩
    have hmin := Nat.find_min' hex hpred
    change j ≤ j-1 at hmin
    omega

theorem windowCategory_lt_iff (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : w 0 = 0) (t x : ℝ) (d : ℕ) (hdD : d ≤ D) :
    (windowCategory D w t x).val < d ↔ t-w d < x ∧ x ≤ t := by
  constructor
  · intro hc
    let i : Fin D := ⟨(windowCategory D w t x).val, hc.trans_le hdD⟩
    have he : windowCategory D w t x = i.castSucc := Fin.ext rfl
    have hb := (windowCategory_eq_bin D w hw t x i).mp he
    have hwi : w (i.val+1) ≤ w d := hw (by dsimp [i]; omega)
    have hwzero : 0 ≤ w i.val := by simpa only [hw0] using hw (Nat.zero_le i.val)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · intro hx
    obtain ⟨j, hj, hlo, hhi⟩ := exists_window_bin w hw0 t x d hx
    let i : Fin D := ⟨j, hj.trans_le hdD⟩
    have he := (windowCategory_eq_bin D w hw t x i).mpr ⟨hlo, hhi⟩
    rw [he]
    exact hj

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowHistogram -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def windowHistogram (D : ℕ) (z : ℕ → ℕ) (r : ℕ) : Fin (D+1) →₀ ℕ :=
  Finsupp.onFinset univ (fun i => if i.val < D then z i.val else r) (by intro i hi; simp)

@[simp] theorem windowHistogram_apply (D : ℕ) (z : ℕ → ℕ) (r : ℕ) (i : Fin (D+1)) :
    windowHistogram D z r i = if i.val < D then z i.val else r := by
  simp [windowHistogram]

theorem windowHistogram_total (D : ℕ) (z : ℕ → ℕ) (r : ℕ) :
    (windowHistogram D z r).sum (fun _ m => m) = incrementTotal z D + r := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
  simp only [windowHistogram_apply, Fin.val_castSucc, Fin.isLt, ite_true,
    Fin.val_last, lt_self_iff_false, ite_false]
  rw [Fin.sum_univ_eq_sum_range z D]
  rfl

theorem windowHistogram_factorial_prod (D : ℕ) (z : ℕ → ℕ) (r : ℕ) :
    (∏ i : Fin (D+1), (windowHistogram D z r i).factorial) =
      (∏ d ∈ range D, (z d).factorial)*r.factorial := by
  rw [Fin.prod_univ_castSucc]
  simp only [windowHistogram_apply, Fin.val_castSucc, Fin.isLt, ite_true,
    Fin.val_last, lt_self_iff_false, ite_false]
  rw [Fin.prod_univ_eq_prod_range (fun d => (z d).factorial) D]

/-- Exact multinomial coefficient after adjoining the outside-window count. -/
theorem windowHistogram_multinomial (D : ℕ) (z : ℕ → ℕ) (r : ℕ) :
    (windowHistogram D z r).multinomial =
      (incrementTotal z D+r).choose (incrementTotal z D) * incrementCoefficient z D := by
  have hspec := Nat.multinomial_spec (s := univ) (f := windowHistogram D z r)
  rw [← Finsupp.multinomial_eq_of_support_subset (subset_univ _), windowHistogram_factorial_prod] at hspec
  have hsum : (∑ i : Fin (D+1), windowHistogram D z r i) = incrementTotal z D+r := by
    have htotal := windowHistogram_total D z r
    rw [Finsupp.sum_fintype _ (fun _ (m : ℕ) => m) (fun _ => rfl)] at htotal
    exact htotal
  rw [hsum] at hspec
  have hcoef := incrementCoefficient_factorial z D
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (incrementTotal z D) r)
  simp only [Nat.add_sub_cancel_left] at hchoose
  have hpos : 0 < (∏ d ∈ range D, (z d).factorial)*r.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    _ = (incrementTotal z D+r).factorial := hspec
    _ = (incrementTotal z D+r).choose (incrementTotal z D) *
        (incrementCoefficient z D * ∏ d ∈ range D, (z d).factorial) * r.factorial := by rw [hcoef]; exact hchoose.symm
    _ = _ := by ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ThinnedGeometric -/
section
/-! Finite Bernoulli version of the geometric thinning bound. Sampling stops
the ranked prefix, and the second independent mark retains its members. -/
namespace SubmodularSecretary.PoissonPrices
open Finset

noncomputable def thinnedRankPrefix : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → ℕ
  | 0, _, _ => 0
  | n+1, sampled, retained => if sampled 0 then 0 else
      thinnedRankPrefix n (Fin.tail sampled) (Fin.tail retained) + (if retained 0 then 1 else 0)

noncomputable def thinnedRankTail (p b : ℝ) (n m : ℕ) : ℝ :=
  markAverage p n (fun sampled => markAverage b n (fun retained =>
    if m ≤ thinnedRankPrefix n sampled retained then 1 else 0))

theorem markAverage_add (p : ℝ) (n : ℕ) (F G : (Fin n → Bool) → ℝ) :
    markAverage p n (fun marks => F marks + G marks) = markAverage p n F + markAverage p n G := by
  simp only [markAverage, mul_add, sum_add_distrib]

theorem markAverage_const_mul (p : ℝ) (n : ℕ) (c : ℝ) (F : (Fin n → Bool) → ℝ) :
    markAverage p n (fun marks => c*F marks) = c*markAverage p n F := by
  simp only [markAverage, mul_left_comm, ← mul_sum]

@[simp] theorem thinnedRankTail_zero (p b : ℝ) (n : ℕ) : thinnedRankTail p b n 0 = 1 := by
  simp [thinnedRankTail, markAverage_const]

@[simp] theorem thinnedRankTail_empty (p b : ℝ) (m : ℕ) : thinnedRankTail p b 0 (m+1) = 0 := by
  simp [thinnedRankTail, markAverage_zero, thinnedRankPrefix]

theorem thinnedRankTail_succ (p b : ℝ) (n m : ℕ) :
    thinnedRankTail p b (n+1) (m+1) =
      (1-p)*(b*thinnedRankTail p b n m+(1-b)*thinnedRankTail p b n (m+1)) := by
  unfold thinnedRankTail
  rw [markAverage_succ]
  have htrue : markAverage p n (fun sampled => markAverage b (n+1) (fun retained =>
      if m+1 ≤ thinnedRankPrefix (n+1) (Fin.cons true sampled) retained then (1 : ℝ) else 0)) = 0 := by
    simp [thinnedRankPrefix, markAverage_const]
  rw [htrue, mul_zero, zero_add]
  congr 1
  simp_rw [markAverage_succ b n]
  simp only [thinnedRankPrefix, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false, ite_true,
    Nat.add_zero, Nat.add_le_add_iff_right]
  rw [markAverage_add, markAverage_const_mul, markAverage_const_mul]

/-- A finite ranked list, stopped at its first sampled element and independently
thinned at rate b, has upper tail bounded by the infinite geometric tail. -/
theorem thinnedRankTail_le {p b : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (n m : ℕ) : thinnedRankTail p b n m ≤ ((1-p)*b/(p+(1-p)*b))^m := by
  let r := (1-p)*b/(p+(1-p)*b)
  have hd : 0 < p+(1-p)*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hb]
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hb) hd.le
  have heq : (1-p)*(b+(1-b)*r) = r := by
    dsimp [r]
    field_simp
    <;> ring
  change thinnedRankTail p b n m ≤ r^m
  induction n generalizing m with
  | zero => cases m <;> simp [thinnedRankTail_empty, thinnedRankTail_zero, pow_nonneg hr]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [thinnedRankTail_succ]
      calc
        _ ≤ (1-p)*(b*r^m+(1-b)*r^(m+1)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left (ih m) hb)
              (mul_le_mul_of_nonneg_left (ih (m+1)) (sub_nonneg.mpr hb1))) (sub_nonneg.mpr hp1)
        _ = r^(m+1) := by rw [pow_succ]; nlinarith [congrArg (fun x : ℝ => x*r^m) heq]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RescaledModel -/
section
/-! Independent rescaled post-sample timestamps on a fixed active set and
fixed initial sample scale. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

noncomputable def postRawTime (q : Parameters) (t : ℝ) : ℝ := q.p+(1-q.p)*t

noncomputable def postTimes {n : ℕ} (q : Parameters) (times : Fin n → ℝ) : Fin n → ℝ :=
  fun i => postRawTime q (times i)

theorem postRawTime_rescale (q : Parameters) (hq : q.p < 1) (t : ℝ) :
    (postRawTime q t-q.p)/(1-q.p) = t := by
  have hp := (sub_pos.mpr (hq)).ne'
  unfold postRawTime
  field_simp
  ring

theorem postRawTime_strictMono (q : Parameters) (hq : q.p < 1) : StrictMono (postRawTime q) := by
  intro s t hst
  change q.p+(1-q.p)*s < q.p+(1-q.p)*t
  nlinarith [mul_lt_mul_of_pos_left hst (sub_pos.mpr (hq))]

theorem postRawTime_ge_sample (q : Parameters) (hq : q.p < 1) (t : ℝ) (ht : 0 ≤ t) :
    q.p ≤ postRawTime q t := by
  have hp := sub_nonneg.mpr (hq).le
  unfold postRawTime
  nlinarith

theorem postTimes_injective {n : ℕ} (q : Parameters) (hq : q.p < 1) (times : Fin n → ℝ)
    (ht : Function.Injective times) : Function.Injective (postTimes q times) :=
  (postRawTime_strictMono q hq).injective.comp ht

theorem postTimes_update {n : ℕ} (q : Parameters) (times : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    postTimes q (Function.update times i t) = Function.update (postTimes q times) i (postRawTime q t) := by
  ext j
  by_cases hj : j = i <;> simp [postTimes,hj,Function.update_of_ne]

theorem postTimes_measurable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (q : Parameters)
    (times : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun ω => times ω i)) :
    ∀ i, Measurable (fun ω => postTimes q (times ω) i) := by
  intro i
  exact measurable_const.add ((ht i).const_mul _)

noncomputable def postAnalysisBefore {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) : AnalysisCore n :=
  analysisBefore q k f M (postTimes q seed.1) seed.2 S (postRawTime q u)

noncomputable def postAnalysisRun {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) : AnalysisCore n :=
  analysisActiveRun q k f M (postTimes q seed.1) seed.2 S

theorem measurable_postAnalysisBefore {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) : MeasurableAnalysisCore (postAnalysisBefore q k f M S u) := by
  exact measurable_analysisBefore q k f M (fun seed => postTimes q seed.1) Prod.snd
    (postTimes_measurable q Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S (fun _ => postRawTime q u) measurable_const

theorem postAnalysisRun_deleted_update {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (t c : ℝ) :
    postAnalysisRun q k f M (S.erase i) seed =
      postAnalysisRun q k f M (S.erase i) (Function.update seed.1 i t, Function.update seed.2 i c) := by
  unfold postAnalysisRun
  rw [postTimes_update]
  exact deleted_analysis_independent q k f M (postTimes q seed.1) seed.2 S i (postRawTime q t) c

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.SampleScale -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- Every sampled arrival leaves an empty accepted set and only updates the
initial scale. -/
theorem analysisStep_sample_initial {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (i : Fin n) (hi : times i < q.p) :
    analysisStep q k f times coins (analysisInitial M) i = analysisInitial (max M (f {i})) := by
  simp [analysisStep, stepAt, hi, analysisInitial, hk, analysisObservation, Observation.value]

theorem analysisFold_sample {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (f : Objective n) (times coins : Fin n → ℝ)
    (l : List (Fin n)) (hl : ∀ i ∈ l, times i < q.p) (S : Finset (Fin n)) :
    l.foldl (analysisStep q k f times coins) (analysisInitial (sampleScale f S)) =
      analysisInitial (sampleScale f (S ∪ l.toFinset)) := by
  induction l generalizing S with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, analysisStep_sample_initial q k hk f _ times coins i (hl i (by simp)), ← sampleScale_insert]
    rw [ih (fun j hj => hl j (by simp [hj]))]
    congr 2
    ext j
    simp only [mem_union, List.toFinset_cons, mem_insert]
    tauto

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankPrefix -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem thinnedRankPrefix_eq_sum (n : ℕ) (sampled retained : Fin n → Bool) :
    thinnedRankPrefix n sampled retained = ∑ i : Fin n,
      if retained i = true ∧ (∀ j, j ≤ i → sampled j = false) then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp [thinnedRankPrefix]
  | succ n ih =>
    rw [thinnedRankPrefix, Fin.sum_univ_succ]
    have hp (i : Fin n) :
        (∀ j : Fin (n+1), j ≤ i.succ → sampled j = false) ↔
          sampled 0 = false ∧ ∀ j : Fin n, j ≤ i → sampled j.succ = false := by
      rw [Fin.forall_fin_succ]
      simp only [Fin.zero_le, true_implies, Fin.succ_le_succ_iff]
    have hz : (∀ j : Fin (n+1), j ≤ 0 → sampled j = false) ↔ sampled 0 = false := by
      constructor
      · intro h; exact h 0 le_rfl
      · intro h j hj
        have : j = 0 := le_antisymm hj (Fin.zero_le j)
        simpa [this] using h
    simp_rw [hp, hz]
    cases hs : sampled 0 with
    | true => simp [hs]
    | false =>
      rw [if_neg (by simp [hs]), ih]
      simp only [hs, true_and]
      cases hr : retained 0 <;> simp only [hr, Bool.false_eq_true, ite_false, ite_true,
        Nat.add_zero, Nat.zero_add, Fin.tail, Nat.add_comm, false_and, and_self] <;> rfl

/-- Any retained subset whose every earlier rank is unsampled fits inside the
stopped, thinned prefix. -/
theorem card_le_thinnedRankPrefix {n : ℕ} (sampled retained : Fin n → Bool)
    (B : Finset (Fin n))
    (hB : ∀ i ∈ B, retained i = true ∧ ∀ j, j ≤ i → sampled j = false) :
    B.card ≤ thinnedRankPrefix n sampled retained := by
  rw [thinnedRankPrefix_eq_sum]
  have hsum : B.card = ∑ i : Fin n, if i ∈ B then (1 : ℕ) else 0 := by simp
  rw [hsum]
  apply sum_le_sum
  intro i hi
  by_cases hb : i ∈ B
  · rw [if_pos hb, if_pos (hB i hb)]
  · simp [hb]

/-- Exceptional items precede the first sampled rank, for every fixed ranking
that orders singleton values in decreasing order. -/
theorem exceptional_rank_unsampled {n : ℕ} (f : Objective n) (S : Finset (Fin n))
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, i ≤ j → f {e j} ≤ f {e i})
    (i : Fin n) (hi : sampleScale f S < f {e i}) :
    ∀ j, j ≤ i → e j ∉ S := by
  intro j hj hsample
  have hval := singleton_le_sampleScale f S (e j) hsample
  have horder := he j i hj
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PrefixLength -/
section
/-! Exact finite geometric law of the first sampled rank. This isolates the
sample flags from all correlated window marks. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def rankedPrefixLength (n : ℕ) (sampled : Fin n → Bool) : ℕ :=
  thinnedRankPrefix n sampled (fun _ => true)

theorem rankedPrefixLength_succ (n : ℕ) (sampled : Fin (n+1) → Bool) :
    rankedPrefixLength (n+1) sampled =
      if sampled 0 then 0 else rankedPrefixLength n (Fin.tail sampled) + 1 := by
  simp only [rankedPrefixLength, thinnedRankPrefix, ite_true]
  rfl

theorem rankedPrefixLength_le (n : ℕ) (sampled : Fin n → Bool) :
    rankedPrefixLength n sampled ≤ n := by
  induction n with
  | zero => simp [rankedPrefixLength, thinnedRankPrefix]
  | succ n ih =>
    rw [rankedPrefixLength_succ]
    split_ifs
    · omega
    · exact Nat.add_le_add_right (ih _) 1

theorem before_sample_iff_lt_prefix (n : ℕ) (sampled : Fin n → Bool) (i : Fin n) :
    (∀ j, j ≤ i → sampled j = false) ↔ i.val < rankedPrefixLength n sampled := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [rankedPrefixLength_succ, Fin.forall_fin_succ]
    simp only [Fin.zero_le, true_implies]
    cases hs : sampled 0 with
    | true => simp [hs]
    | false =>
      simp only [Bool.false_eq_true, ite_false, true_and]
      refine Fin.cases ?_ (fun a => ?_) i
      · simp
      · simp only [Fin.succ_le_succ_iff, Fin.val_succ, Nat.add_lt_add_iff_right]
        exact ih (Fin.tail sampled) a

theorem thinnedRankPrefix_eq_length_sum (n : ℕ) (sampled retained : Fin n → Bool) :
    thinnedRankPrefix n sampled retained = ∑ i : Fin n,
      if retained i = true ∧ i.val < rankedPrefixLength n sampled then (1 : ℕ) else 0 := by
  simp only [thinnedRankPrefix_eq_sum, before_sample_iff_lt_prefix]

/-- The first sampled rank has the truncated geometric law, for any real p.
The last term is precisely the event that all n ranks are unsampled. -/
theorem rankedPrefixLength_average (p : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    markAverage p n (fun sampled => F (rankedPrefixLength n sampled)) =
      (∑ j ∈ range n, p*(1-p)^j*F j) + (1-p)^n*F n := by
  induction n generalizing F with
  | zero => simp [markAverage_zero, rankedPrefixLength, thinnedRankPrefix]
  | succ n ih =>
    rw [markAverage_succ]
    simp only [rankedPrefixLength_succ, Fin.cons_zero, Fin.tail_cons,
      Bool.false_eq_true, ite_false, ite_true, markAverage_const]
    rw [ih (fun j => F (j+1)), sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ]
    rw [mul_add, mul_sum]
    have hs : (∑ j ∈ range n, (1-p) * (p*(1-p)^j*F (j+1))) =
        ∑ j ∈ range n, p*((1-p)^j*(1-p))*F (j+1) := by
      apply sum_congr rfl
      intro j hj
      ring
    rw [hs]
    ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.NormalRelease -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- The release-time restriction on every eligible normal item, used in the
uniform cap-crossing proof. This applies to the actual observed-set interface. -/
theorem normal_eligible_release {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f)
    (o : Observation n) (s : Snapshot n) (ho : Consistent o f)
    (hA : s.accepted ⊆ o.seen) (hM : 0 ≤ s.scale)
    (hnormal : f {o.current} ≤ s.scale) (t : ℝ) (ht : t ≤ q.T)
    (hel : eligible q k o s t) :
    s.count < k-q.m ∧ q.T - release k (k-q.m-s.count) < t := by
  have hcount : s.count < k-q.m := by
    by_contra hc
    exact normal_ineligible q k f hn hf o s ho hA hM hnormal t ht (by omega) hel
  refine ⟨hcount, ?_⟩
  have hsingle := ho.2 {o.current} (singleton_subset_iff.mpr ho.1)
  have he : ¬ isExempt q o s := by
    simp only [isExempt, hsingle]
    exact fun h => (not_lt_of_ge hnormal) h.2
  have hm := marginal_le_singleton f hn hf s.accepted o.current
  have heval := ho.2 (insert o.current s.accepted) (insert_subset ho.1 hA)
  have ha := ho.2 s.accepted hA
  have hp : tailPrice q k s.scale t s.count < s.scale := by
    simp only [eligible, he, ↓reduceIte, heval, ha] at hel
    linarith [hel.2]
  have hMpos : 0 < s.scale :=
    lt_of_le_of_lt (tailPrice_nonnegative q k s.scale t s.count hM) hp
  have htail : poissonTail (k*(q.T-t)) (k-q.m-s.count) < Real.exp (t-q.T) := by
    unfold tailPrice at hp
    have h := (div_lt_iff₀ (Real.exp_pos (t-q.T))).mp hp
    exact (mul_lt_mul_iff_right₀ hMpos).mp h
  have hx : releaseFunction k (k-q.m-s.count) (q.T-t) < 1 := by
    have h := mul_lt_mul_of_pos_left htail (Real.exp_pos (q.T-t))
    have heq : Real.exp (q.T-t) * Real.exp (t-q.T) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [heq] at h
    exact h
  have hd : 1 ≤ k-q.m-s.count := by omega
  have hu : q.T-t < release k (k-q.m-s.count) := by
    by_contra h
    have hcross := (release_crossing_iff k _ hk hd (q.T-t) (sub_nonneg.mpr ht)).mpr (by linarith)
    linarith
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Overshoot -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical NNReal

/-- First moment of the actual Poisson law, by a shifted exponential series. -/
theorem poisson_mean_series (r : ℝ≥0) :
    HasSum (fun z : ℕ => Real.exp (-r) * (r : ℝ)^z / (z.factorial : ℝ) * z) (r : ℝ) := by
  rw [← hasSum_nat_add_iff' 1]
  convert (ProbabilityTheory.hasSum_one_poissonMeasure r).mul_left (r : ℝ) using 1
  · funext z
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hz : (z : ℝ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring
  · simp

theorem poisson_mean_integrable (r : ℝ≥0) :
    Integrable (fun z : ℕ => (z : ℝ)) (ProbabilityTheory.poissonMeasure r) := by
  rw [ProbabilityTheory.integrable_poissonMeasure_iff]
  simpa only [Real.norm_natCast] using (poisson_mean_series r).summable

theorem poisson_mean (r : ℝ≥0) :
    (∫ z : ℕ, (z : ℝ) ∂ProbabilityTheory.poissonMeasure r) = r := by
  rw [ProbabilityTheory.integral_poissonMeasure]
  simpa only [smul_eq_mul] using (poisson_mean_series r).tsum_eq

theorem overshoot_integrable (r : ℝ≥0) (c : ℕ) :
    Integrable (fun z : ℕ => max ((z : ℝ)-c) 0) (ProbabilityTheory.poissonMeasure r) := by
  apply (poisson_mean_integrable r).mono_nonneg
    (Measurable.aestronglyMeasurable (Measurable.of_discrete))
  · exact Filter.Eventually.of_forall (fun z => le_max_right _ _)
  · filter_upwards with z
    exact max_le (sub_le_self _ (Nat.cast_nonneg c)) (Nat.cast_nonneg z)

/-- One-slot difference in expected Poisson overshoot. This is the potential
jump identity of `ek:poisson`, with no summability premise left over. -/
theorem overshoot_sub_succ (μ : ℝ) (c : ℕ) :
    overshoot μ c - overshoot μ (c+1) = poissonTail μ (c+1) := by
  let r : ℝ≥0 := ⟨max μ 0, le_max_right _ _⟩
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure r
  have hid (z : ℕ) : max ((z : ℝ)-c) 0 - max ((z : ℝ)-(c+1)) 0 =
      if c+1 ≤ z then (1 : ℝ) else 0 := by
    split_ifs with hz
    · have hz' : (c : ℝ)+1 ≤ z := by exact_mod_cast hz
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · have hz' : (z : ℝ) ≤ c := by exact_mod_cast (show z ≤ c by omega)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  change (∫ z : ℕ, max ((z : ℝ)-c) 0 ∂ProbabilityTheory.poissonMeasure r) -
    (∫ z : ℕ, max ((z : ℝ)-(c+1 : ℕ)) 0 ∂ProbabilityTheory.poissonMeasure r) = _
  rw [← integral_sub (overshoot_integrable r c) (overshoot_integrable r (c+1))]
  simp only [Nat.cast_add, Nat.cast_one]
  simp_rw [hid]
  have hi : (fun z : ℕ => if c+1 ≤ z then (1 : ℝ) else 0) =
      Set.indicator {z : ℕ | c+1 ≤ z} (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : c+1 ≤ z <;> simp [Set.indicator, hz] <;> omega
  rw [hi, integral_indicator (MeasurableSet.of_discrete)]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rfl

/-- An exact finite tail formula for the infinite-series cost. -/
theorem overshoot_eq_finite (μ : ℝ) (hμ : 0 ≤ μ) (c : ℕ) :
    overshoot μ c = μ - ∑ d ∈ range c, poissonTail μ (d+1) := by
  induction c with
  | zero =>
    simp only [range_zero, sum_empty, sub_zero]
    unfold overshoot
    simp only [Nat.cast_zero, sub_zero, max_eq_left (Nat.cast_nonneg _), max_eq_left hμ]
    exact poisson_mean ⟨μ,hμ⟩
  | succ c ih =>
    rw [sum_range_succ]
    have h := overshoot_sub_succ μ c
    rw [ih] at h
    linarith


/-- The overshoot derivative is the Poisson tail; this justifies the smooth
part of the price ledger without differentiating an infinite series. -/
theorem overshoot_derivative (μ : ℝ) (hμ : 0 < μ) (c : ℕ) :
    HasDerivAt (fun x => overshoot x c) (poissonTail μ c) μ := by
  have hs : HasDerivAt (fun x : ℝ => ∑ d ∈ range c, tailExpression (d+1) x)
      (∑ d ∈ range c, Real.exp (-μ) * μ^d / (d.factorial : ℝ)) μ := by
    exact HasDerivAt.fun_sum (fun d _ => tailExpression_derivative d μ)
  have h := (hasDerivAt_id μ).sub hs
  have hd : 1 - (∑ d ∈ range c, Real.exp (-μ) * μ^d / (d.factorial : ℝ)) =
      poissonTail μ c := by
    rw [poissonTail_eq μ hμ.le, mul_sum]
    simp only [mul_div_assoc]
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hμ] with x hx
  rw [overshoot_eq_finite x hx.le]
  congr 1
  apply sum_congr rfl
  intro d hd
  exact poissonTail_eq x hx.le (d+1)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Potential -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped NNReal

/-- A finite-tail representation of E(j+Pois(mu)-c)_+. -/
noncomputable def potential (μ : ℝ) (c j : ℕ) : ℝ :=
  overshoot μ (c-j) + (j-c : ℕ)

/-- The potential representation is exactly the paper's expectation for
nonnegative rates, including when j ≥ c. -/
theorem potential_eq_expectation (μ : ℝ) (hμ : 0 ≤ μ) (c j : ℕ) :
    potential μ c j =
      ∫ z : ℕ, max ((j : ℝ) + z - c) 0
        ∂ProbabilityTheory.poissonMeasure ⟨μ,hμ⟩ := by
  let r : ℝ≥0 := ⟨μ,hμ⟩
  haveI := ProbabilityTheory.instIsProbabilityMeasureNatPoissonMeasure r
  have hp (z : ℕ) : max ((j : ℝ)+z-c) 0 =
      max ((z : ℝ)-(c-j : ℕ)) 0 + (j-c : ℕ) := by
    by_cases hj : j ≤ c
    · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, add_zero, Nat.cast_sub hj]
      congr 1
      ring
    · have hj' : c ≤ j := by omega
      rw [Nat.sub_eq_zero_of_le hj', Nat.cast_zero, sub_zero,
        max_eq_left (Nat.cast_nonneg z), Nat.cast_sub hj']
      have hcj : (c : ℝ) ≤ j := by exact_mod_cast hj'
      rw [max_eq_left (by have hz := Nat.cast_nonneg (α := ℝ) z; linarith : 0 ≤ (j : ℝ)+z-c)]
      ring
  simp_rw [hp]
  rw [integral_add (overshoot_integrable r (c-j)) (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp only [potential, overshoot, max_eq_left hμ]
  rfl

theorem potential_jump (μ : ℝ) (c j : ℕ) :
    potential μ c (j+1) - potential μ c j = poissonTail μ (c-j) := by
  by_cases hj : j < c
  · have hc : c-(j+1)+1 = c-j := by omega
    have h1 : j+1-c = 0 := by omega
    have h0 : j-c = 0 := by omega
    have h := overshoot_sub_succ μ (c-(j+1))
    rw [hc] at h
    simpa only [potential, h1, h0, Nat.cast_zero, add_zero] using h
  · have hc : c-j = 0 := by omega
    have hc' : c-(j+1) = 0 := by omega
    have hj' : j+1-c = (j-c)+1 := by omega
    simp only [potential, hc, hc', hj', Nat.cast_add, Nat.cast_one, poissonTail_zero]
    ring

theorem potential_derivative (μ : ℝ) (hμ : 0 < μ) (c j : ℕ) :
    HasDerivAt (fun x => potential x c j) (poissonTail μ (c-j)) μ := by
  simpa only [potential] using (overshoot_derivative μ hμ (c-j)).add_const ((j-c : ℕ) : ℝ)

/-- The exact time derivative ∂t phi(t,j) = -k D(t,j) in `ek:poisson`. -/
theorem potential_time_derivative (q : Parameters) (k j : ℕ) (hk : 0 < k)
    (t : ℝ) (ht : t < q.T) :
    HasDerivAt (fun u => potential (k * (q.T-u)) (k-q.m) j)
      (-(k : ℝ) * poissonTail (k * (q.T-t)) (k-q.m-j)) t := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hμ : 0 < (k : ℝ) * (q.T-t) := mul_pos hk' (sub_pos.mpr ht)
  have htime : HasDerivAt (fun u : ℝ => (k : ℝ) * (q.T-u)) (-(k : ℝ)) t := by
    convert ((hasDerivAt_id t).const_sub q.T).const_mul (k : ℝ) using 1 <;> simp
  have h := (potential_derivative _ hμ (k-q.m) j).comp t htime
  simpa only [Function.comp_def, mul_comm] using h

/-- The integrating factor converts the posted price into the exact jump. -/
theorem weighted_price (q : Parameters) (k j : ℕ) (M t : ℝ) :
    Real.exp (t-q.T) * tailPrice q k M t j =
      M * (potential (k*(q.T-t)) (k-q.m) (j+1) -
        potential (k*(q.T-t)) (k-q.m) j) := by
  rw [potential_jump]
  unfold tailPrice
  field_simp

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PathLedger -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Continuity of the actual overshoot integral, including rate zero. -/
theorem overshoot_continuous (c : ℕ) : Continuous (fun μ => overshoot μ c) := by
  have heq : (fun μ => overshoot μ c) =
      (fun μ => max μ 0 - ∑ d ∈ range c, poissonTail (max μ 0) (d+1)) := by
    funext μ
    have hh : overshoot μ c = overshoot (max μ 0) c := by
      simp only [overshoot, max_assoc, max_self]
    rw [hh]
    exact overshoot_eq_finite _ (le_max_right _ _) c
  rw [heq]
  apply (continuous_id.max continuous_const).sub
  exact continuous_finsetSum _ (fun d _ =>
    (poissonTail_continuous (d+1)).comp (continuous_id.max continuous_const))

theorem potential_continuous (c j : ℕ) : Continuous (fun μ => potential μ c j) :=
  (overshoot_continuous (c-j)).add continuous_const

theorem potential_nonnegative (μ : ℝ) (c j : ℕ) : 0 ≤ potential μ c j := by
  apply add_nonneg _ (Nat.cast_nonneg _)
  exact integral_nonneg (fun z => le_max_right _ _)

/-- Between consecutive acceptances the weighted price integrates to exactly
the decrease in M*phi. Endpoint t=T is permitted. -/
theorem potential_holding_identity (q : Parameters) (k j : ℕ) (hk : 0 < k)
    (M a b : ℝ) (hab : a ≤ b) (hb : b ≤ q.T) :
    (∫ t in a..b, (k : ℝ) * (Real.exp (t-q.T) * tailPrice q k M t j)) =
      M * (potential (k*(q.T-a)) (k-q.m) j -
        potential (k*(q.T-b)) (k-q.m) j) := by
  have hc : Continuous (fun t : ℝ => M * potential (k*(q.T-t)) (k-q.m) j) :=
    continuous_const.mul ((potential_continuous _ _).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hd (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun u => M * potential (k*(q.T-u)) (k-q.m) j)
        (-(k : ℝ) * M * poissonTail (k*(q.T-t)) (k-q.m-j)) t := by
    have h := (potential_time_derivative q k j hk t (lt_of_lt_of_le ht.2 hb)).const_mul M
    convert h using 1 <;> ring
  have hdcont : Continuous (fun t : ℝ => -(k : ℝ) * M * poissonTail (k*(q.T-t)) (k-q.m-j)) :=
    continuous_const.mul ((poissonTail_continuous _).comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn hd
    (hdcont.intervalIntegrable a b)
  have he (t : ℝ) : (k : ℝ) * (Real.exp (t-q.T) * tailPrice q k M t j) =
      - (-(k : ℝ) * M * poissonTail (k*(q.T-t)) (k-q.m-j)) := by
    unfold tailPrice
    field_simp
  simp_rw [he]
  rw [intervalIntegral.integral_neg, h]
  ring

/-- A deterministic ledger over a list of normal acceptance times, from an
initial time and count to a final stopping time. Exempt acceptances do not
change the counter and therefore need not appear in this list. -/
noncomputable def netPriceLedger (q : Parameters) (k : ℕ) (M : ℝ)
    (stop : ℝ) : ℝ → ℕ → List ℝ → ℝ
  | start, j, [] => -(∫ t in start..stop,
      (k : ℝ) * (Real.exp (t-q.T) * tailPrice q k M t j))
  | start, j, t :: times =>
      -(∫ u in start..t, (k : ℝ) * (Real.exp (u-q.T) * tailPrice q k M u j)) +
      Real.exp (t-q.T) * tailPrice q k M t j +
      netPriceLedger q k M stop t (j+1) times

def OrderedTimes (start stop : ℝ) : List ℝ → Prop
  | [] => start ≤ stop
  | t :: times => start ≤ t ∧ OrderedTimes t stop times

theorem orderedTimes_start_le_stop {start stop : ℝ} {times : List ℝ}
    (h : OrderedTimes start stop times) : start ≤ stop := by
  induction times generalizing start with
  | nil => exact h
  | cons t times ih => exact h.1.trans (ih h.2)

/-- Exact telescoping of the Poisson potential along every ordered normal
acceptance trace. No independence or stochastic premise is used. -/
theorem netPriceLedger_eq (q : Parameters) (k : ℕ) (hk : 0 < k)
    (M stop : ℝ) (hstop : stop ≤ q.T) (times : List ℝ) (start : ℝ) (j : ℕ)
    (htimes : OrderedTimes start stop times) :
    netPriceLedger q k M stop start j times = M *
      (potential (k*(q.T-stop)) (k-q.m) (j+times.length) -
        potential (k*(q.T-start)) (k-q.m) j) := by
  induction times generalizing start j with
  | nil =>
    rw [netPriceLedger, potential_holding_identity q k j hk M start stop htimes hstop]
    simp only [List.length_nil, Nat.add_zero]
    ring
  | cons t times ih =>
    have ht : t ≤ q.T := (orderedTimes_start_le_stop htimes.2).trans hstop
    rw [netPriceLedger, potential_holding_identity q k j hk M start t htimes.1 ht,
      weighted_price, ih t (j+1) htimes.2]
    simp only [List.length_cons]
    rw [show j+1+times.length = j+(times.length+1) by omega]
    ring

/-- The pathwise price charge in `ek:lem-ledger` is at least -M*C_k.
The connection from actual execution histories to this trace is still separate. -/
theorem netPriceLedger_lower (q : Parameters) (k : ℕ) (hk : 0 < k)
    (M stop : ℝ) (hM : 0 ≤ M) (hstop : stop ≤ q.T) (times : List ℝ)
    (htimes : OrderedTimes 0 stop times) :
    -M * cost q k ≤ netPriceLedger q k M stop 0 0 times := by
  rw [netPriceLedger_eq q k hk M stop hstop times 0 0 htimes]
  have hp := mul_nonneg hM (potential_nonnegative (k*(q.T-stop)) (k-q.m) times.length)
  simp only [potential, Nat.sub_zero, Nat.zero_sub, Nat.cast_zero, add_zero,
    sub_zero, Nat.zero_add, cost] at *
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.HistoryPrefixes -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

/-- Lookup in a completed execution returns the state after all arrivals at or
before the queried analysis time. -/
theorem analysisRunList_snapshot_filtered {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (u : ℝ) (hu : 0 ≤ u)
    (hsample : ∀ i ∈ l, q.p ≤ times i)
    (hsorted : l.Pairwise (fun a b =>
      (times a-q.p)/(1-q.p) ≤ (times b-q.p)/(1-q.p))) :
    analysisSnapshot (analysisRunList q k f M times coins l) u =
      (analysisRunList q k f M times coins
        (l.filter (fun e => (times e-q.p)/(1-q.p) ≤ u))).1 := by
  let r := fun e => (times e-q.p)/(1-q.p)
  let pre := l.filter (fun e => r e ≤ u)
  let post := l.filter (fun e => u < r e)
  have hpartition : pre ++ post = l := sorted_filter_partition r l hsorted u
  have hpre : ∀ i ∈ pre, r i ≤ u := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hpost : ∀ i ∈ post, u < r i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hs : ∀ i ∈ post, q.p ≤ times i :=
    fun i hi => hsample i (List.mem_of_mem_filter hi)
  have hhist := analysisFold_snapshot_before q k f times coins (analysisRunList q k f M times coins pre)
    post u hu (analysisRunList_covers q k f M times coins pre u hu) hs hpost
  have heq : analysisRunList q k f M times coins l =
      post.foldl (analysisStep q k f times coins) (analysisRunList q k f M times coins pre) := by
    rw [← hpartition]
    exact List.foldl_append
  rw [heq, hhist]
  exact analysisRunList_snapshot_after q k f M times coins pre u hu hpre

/-- Appending arrivals at or after t leaves the integral of historical
eligibility through t unchanged. Equality at the endpoint itself is unnecessary. -/
theorem analysisRunList_exposure_append {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (o : Observation n) (t : ℝ) (ht : 0 ≤ t)
    (hsample : ∀ i ∈ post, q.p ≤ times i)
    (hlater : ∀ i ∈ post, t ≤ (times i-q.p)/(1-q.p)) :
    let s := analysisRunList q k f M times coins pre
    let full := analysisRunList q k f M times coins (pre ++ post)
    exposure q k o ⟨fun _ => 0,s.1,s.2⟩ t =
      exposure q k o ⟨fun _ => 0,full.1,full.2⟩ t := by
  classical
  dsimp only
  unfold exposure
  apply intervalIntegral.integral_congr_ae
  have hae : ∀ᵐ u : ℝ ∂volume, u ≠ t := volume.ae_ne t
  filter_upwards [hae] with u hut hu
  rw [Set.uIoc_of_le ht] at hu
  have hult : u < t := lt_of_le_of_ne hu.2 hut
  have hhist := analysisFold_snapshot_before q k f times coins
    (analysisRunList q k f M times coins pre) post u hu.1.le
    (analysisRunList_covers q k f M times coins pre u hu.1.le) hsample
    (fun i hi => hult.trans_le (hlater i hi))
  have heq : analysisRunList q k f M times coins (pre ++ post) =
      post.foldl (analysisStep q k f times coins) (analysisRunList q k f M times coins pre) := List.foldl_append
  change (if eligible q k o (analysisSnapshot (analysisRunList q k f M times coins pre) u) u then (1 : ℝ) else 0) =
    (if eligible q k o (analysisSnapshot (analysisRunList q k f M times coins (pre ++ post)) u) u then 1 else 0)
  rw [heq, hhist]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.DeletedHistory -/
section
/-! The deleted completed history gives the exact snapshot and exposure used
by an actual post-sample arrival. -/
namespace SubmodularSecretary.PoissonPrices
open Finset

noncomputable def analysisExposure {n : ℕ} (q : Parameters) (k : ℕ)
    (o : Observation n) (s : AnalysisCore n) (t : ℝ) : ℝ :=
  exposure q k o ⟨fun _ => 0, s.1, s.2⟩ t

theorem analysisBefore_exposure_completed {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (o : Observation n) (u : ℝ)
    (hu : q.p ≤ u) (hpost : ∀ i ∈ S, q.p ≤ times i) :
    analysisExposure q k o (analysisBefore q k f M times coins S u) ((u-q.p)/(1-q.p)) =
      analysisExposure q k o (analysisActiveRun q k f M times coins S) ((u-q.p)/(1-q.p)) := by
  let l := timedArrivals S times
  let pre := l.filter (fun i => times i < u)
  let post := l.filter (fun i => u ≤ times i)
  have hpart : pre ++ post = l := sorted_filter_partition_lt times l (timedArrivals_sorted S times) u
  have hp : 0 < 1-q.p := sub_pos.mpr (hq)
  have hs : ∀ i ∈ post, q.p ≤ times i := by
    intro i hi
    exact hpost i ((mem_timedArrivals S times i).mp (List.mem_of_mem_filter hi))
  have hl : ∀ i ∈ post, (u-q.p)/(1-q.p) ≤
      (times i-q.p)/(1-q.p) := by
    intro i hi
    exact div_le_div_of_nonneg_right (sub_le_sub_right (of_decide_eq_true (List.mem_filter.mp hi).2) _) hp.le
  have h := analysisRunList_exposure_append q k f M times coins pre post o
    ((u-q.p)/(1-q.p)) (div_nonneg (sub_nonneg.mpr hu) hp.le) hs hl
  change analysisExposure q k o (analysisRunList q k f M times coins pre) _ =
    analysisExposure q k o (analysisRunList q k f M times coins (pre++post)) _ at h
  rw [hpart] at h
  exact h

theorem deleted_analysis_snapshot_at_arrival {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : q.p ≤ times i)
    (hpost : ∀ j ∈ S, q.p ≤ times j) :
    analysisSnapshot (analysisActiveRun q k f M times coins (S.erase i))
      ((times i-q.p)/(1-q.p)) =
      (analysisBefore q k f M times coins S (times i)).1 := by
  have hp : 0 < 1-q.p := sub_pos.mpr (hq)
  rw [analysisBefore_delete q k f M times coins S i (times i) hinj le_rfl]
  have hs : (timedArrivals (S.erase i) times).Pairwise (fun a b =>
      (times a-q.p)/(1-q.p) ≤ (times b-q.p)/(1-q.p)) :=
    (timedArrivals_sorted (S.erase i) times).imp (fun hab =>
      div_le_div_of_nonneg_right (sub_le_sub_right hab _) hp.le)
  have hh := analysisRunList_snapshot_filtered q k f M times coins (timedArrivals (S.erase i) times)
    ((times i-q.p)/(1-q.p)) (div_nonneg (sub_nonneg.mpr hi) hp.le)
    (fun j hj => hpost j (mem_erase.mp ((mem_timedArrivals _ _ _).mp hj)).2) hs
  have heq : (timedArrivals (S.erase i) times).filter (fun j =>
      (times j-q.p)/(1-q.p) ≤ (times i-q.p)/(1-q.p)) =
      (timedArrivals (S.erase i) times).filter (fun j => times j < times i) := by
    apply List.filter_congr
    intro j hj
    have hne : times j ≠ times i := fun he => (mem_erase.mp ((mem_timedArrivals _ _ _).mp hj)).1 (hinj he)
    apply Bool.decide_congr
    rw [div_le_div_iff_of_pos_right hp]
    constructor
    · intro h; exact lt_of_le_of_ne (by linarith) hne
    · intro h; linarith
  rw [heq] at hh
  exact hh

theorem deleted_analysis_exposure_at_arrival {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : q.p ≤ times i)
    (hpost : ∀ j ∈ S, q.p ≤ times j) :
    analysisExposure q k (analysisObservation f i) (analysisBefore q k f M times coins S (times i))
      ((times i-q.p)/(1-q.p)) =
    analysisExposure q k (analysisObservation f i) (analysisActiveRun q k f M times coins (S.erase i))
      ((times i-q.p)/(1-q.p)) := by
  rw [analysisBefore_delete q k f M times coins S i (times i) hinj le_rfl]
  exact analysisBefore_exposure_completed q k hq f M times coins (S.erase i) _ (times i) hi
    (fun j hj => hpost j (mem_erase.mp hj).2)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Score -/
section
/-! Deterministic score identities for `ek:lem-ledger`. Expectations and
survival probabilities are separate obligations. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical
variable {n : ℕ}

noncomputable def itemPrice (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) : ℝ :=
  if isExempt q (analysisObservation f i) s then 0 else tailPrice q k s.scale t s.count

/-- The paper's score includes the hard-cap indicator and the exemption rule. -/
noncomputable def score (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) : ℝ :=
  if s.accepted.card < k then max (f (insert i s.accepted) - f s.accepted -
    itemPrice q k f s i t) 0 else 0

theorem itemPrice_bounds (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) (hs : 0 ≤ s.scale) :
    0 ≤ itemPrice q k f s i t ∧ itemPrice q k f s i t ≤ tailPrice q k s.scale t s.count := by
  have hp := tailPrice_nonnegative q k s.scale t s.count hs
  unfold itemPrice
  split <;> simp_all

theorem score_nonnegative (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) : 0 ≤ score q k f s i t := by
  unfold score
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem score_zero_of_member (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) (hs : 0 ≤ s.scale) (hi : i ∈ s.accepted) :
    score q k f s i t = 0 := by
  have hp := (itemPrice_bounds q k f s i t hs).1
  simp only [score, insert_eq_of_mem hi, sub_self, zero_sub]
  rw [max_eq_right (neg_nonpos.mpr hp)]
  simp

theorem analysisStep_scale_nonnegative (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) (hs : 0 ≤ s.1.scale) :
    0 ≤ (analysisStep q k f times coins s i).1.scale := by
  unfold analysisStep stepAt
  dsimp only
  split_ifs <;> simp_all

theorem analysisFold_scale_nonnegative (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (l : List (Fin n)) (hs : 0 ≤ s.1.scale) :
    0 ≤ (l.foldl (analysisStep q k f times coins) s).1.scale := by
  induction l generalizing s with
  | nil => exact hs
  | cons i l ih => exact ih _ (analysisStep_scale_nonnegative q k f times coins s i hs)

theorem analysisStep_irrevocable (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) :
    s.1.accepted ⊆ (analysisStep q k f times coins s i).1.accepted := by
  unfold analysisStep
  split
  · rw [stepAt_accepted]
    split <;> simp [analysisObservation]
  · exact Subset.rfl

theorem analysisFold_irrevocable (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (l : List (Fin n)) :
    s.1.accepted ⊆ (l.foldl (analysisStep q k f times coins) s).1.accepted := by
  induction l generalizing s with
  | nil => exact Subset.rfl
  | cons i l ih => exact (analysisStep_irrevocable q k f times coins s i).trans (ih _)

theorem analysisStep_eq_of_not_mem (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) (hp : q.p ≤ times i)
    (hi : i ∉ (analysisStep q k f times coins s i).1.accepted) :
    analysisStep q k f times coins s i = s := by
  unfold analysisStep at hi ⊢
  split_ifs with hc
  · simp only [hc, ite_true] at hi
    have hr : (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 = false := by
      cases hb : (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 with
      | false => rfl
      | true =>
        have ha := stepAt_accepted q k (analysisObservation f i) s (times i) (coins i)
        rw [hb] at ha
        exact False.elim (hi (by rw [ha]; simp [analysisObservation]))
    exact post_rejection_unchanged q k (times i) (coins i) s.1 s.2
      (analysisObservation f i) hp hr
  · rfl

/-- If an item is still unaccepted after a post-sample arrival, its deletion
leaves the entire retained state unchanged. -/
theorem analysis_delete_of_not_mem (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (pre post : List (Fin n))
    (i : Fin n) (hp : q.p ≤ times i)
    (hi : i ∉ ((pre ++ i :: post).foldl (analysisStep q k f times coins) s).1.accepted) :
    (pre ++ i :: post).foldl (analysisStep q k f times coins) s =
      (pre ++ post).foldl (analysisStep q k f times coins) s := by
  simp only [List.foldl_append, List.foldl_cons] at hi ⊢
  have hprefix := analysisFold_irrevocable q k f times coins
    (analysisStep q k f times coins (pre.foldl (analysisStep q k f times coins) s) i) post
  rw [analysisStep_eq_of_not_mem q k f times coins _ i hp (fun h => hi (hprefix h))]

/-- Pointwise score deletion for both variants. The accepted branch is zero;
the unaccepted branch agrees exactly with the deleted run. -/
theorem analysis_score_deletion (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (hs : 0 ≤ s.1.scale)
    (pre post : List (Fin n)) (i : Fin n) (hp : q.p ≤ times i) (t : ℝ) :
    score q k f ((pre ++ i :: post).foldl (analysisStep q k f times coins) s).1 i t =
      if i ∈ ((pre ++ i :: post).foldl (analysisStep q k f times coins) s).1.accepted then 0
      else score q k f ((pre ++ post).foldl (analysisStep q k f times coins) s).1 i t := by
  split_ifs with hi
  · exact score_zero_of_member q k f _ i t
      (analysisFold_scale_nonnegative q k f times coins s _ hs) hi
  · rw [analysis_delete_of_not_mem q k f times coins s pre post i hp hi]

/-- The pathwise residual estimate in `ek:lem-ledger`, including the cap loss.
No normalization or monotonicity of the objective is assumed. -/
theorem score_sum_lower (q : Parameters) (k : ℕ) (f : Objective n)
    (hf : Submodular f) (hn : Nonnegative f) (s : Snapshot n) (hs : 0 ≤ s.scale)
    (B : Finset (Fin n)) (hB : B.card ≤ k) (t : ℝ) :
    f (s.accepted ∪ B) - f s.accepted -
      (if s.accepted.card < k then (k : ℝ) * tailPrice q k s.scale t s.count else 0) -
      (if s.accepted.card < k then 0 else f B) ≤ ∑ i ∈ B, score q k f s i t := by
  have hp := tailPrice_nonnegative q k s.scale t s.count hs
  by_cases hc : s.accepted.card < k
  · simp only [hc, ite_true, sub_zero, score]
    have h := union_gain_le_positive_marginals hf s.accepted B
    have hsum : ∑ i ∈ B, max (f (insert i s.accepted) - f s.accepted) 0 ≤
        ∑ i ∈ B, (max (f (insert i s.accepted) - f s.accepted - itemPrice q k f s i t) 0 +
          tailPrice q k s.scale t s.count) := by
      apply sum_le_sum
      intro i hi
      have hprice := (itemPrice_bounds q k f s i t hs).2
      apply max_le
      · linarith [le_max_left (f (insert i s.accepted) - f s.accepted - itemPrice q k f s i t) 0]
      · exact add_nonneg (le_max_right _ _) hp
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
    have hkprice := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB : (B.card : ℝ) ≤ k) hp
    linarith
  · simp only [hc, ite_false, sub_zero, score, sum_const_zero]
    have h := hf s.accepted B
    have h0 := hn (s.accepted ∩ B)
    linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Membership -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- The internal eligibility cap forces rejection whenever the outer runner freezes. -/
theorem stepAt_false_of_cap {n : ℕ} (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (rawTime coin : ℝ) (hc : ¬ s.1.accepted.card < k) :
    (stepAt q k rawTime coin s.1 s.2 o).2 = false := by
  have he (t : ℝ) : ¬ eligible q k o s.1 t := fun h => hc h.1
  simp only [stepAt, he, false_and, ite_false]
  split_ifs <;> rfl

theorem analysisStep_accepted {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) :
    (analysisStep q k f times coins s i).1.accepted =
      if (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2
      then insert i s.1.accepted else s.1.accepted := by
  by_cases hc : s.1.accepted.card < k
  · simp only [analysisStep, hc, ite_true]
    exact stepAt_accepted q k (analysisObservation f i) s (times i) (coins i)
  · simp only [analysisStep, hc, ite_false]
    rw [stepAt_false_of_cap q k _ s _ _ hc]
    rfl

theorem analysisStep_no_recall {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) :
    (analysisStep q k f times coins s i).1.accepted ⊆ insert i s.1.accepted := by
  rw [analysisStep_accepted]
  split <;> simp

theorem analysisFold_accepted_subset {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (l : List (Fin n)) :
    (l.foldl (analysisStep q k f times coins) s).1.accepted ⊆ s.1.accepted ∪ l.toFinset := by
  induction l generalizing s with
  | nil => simp
  | cons i l ih =>
    have h := ih (analysisStep q k f times coins s i)
    intro e he
    have he' := h he
    rcases mem_union.mp he' with he' | he'
    · have hstep := analysisStep_no_recall q k f times coins s i he'
      simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto
    · simp only [List.toFinset_cons, mem_union, mem_insert] at *
      tauto

theorem analysisRunList_accepted_subset {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (analysisRunList q k f M times coins l).1.accepted ⊆ l.toFinset := by
  simpa only [analysisRunList, analysisInitial, empty_union] using
    analysisFold_accepted_subset q k f times coins (analysisInitial M) l

theorem analysisFold_membership_of_absent {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (times coins : Fin n → ℝ)
    (s : AnalysisCore n) (l : List (Fin n)) (i : Fin n) (hi : i ∉ l) :
    i ∈ (l.foldl (analysisStep q k f times coins) s).1.accepted ↔ i ∈ s.1.accepted := by
  constructor
  · intro h
    rcases mem_union.mp (analysisFold_accepted_subset q k f times coins s l h) with h | h
    · exact h
    · exact False.elim (hi (List.mem_toFinset.mp h))
  · exact fun h => analysisFold_irrevocable q k f times coins s l h


/-- The unique arrival test exactly determines membership, including hard-cap freezing. -/
theorem analysisRunList_membership_iff {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (pre post : List (Fin n)) (i : Fin n)
    (hpre : i ∉ pre) (hpost : i ∉ post) :
    let s := analysisRunList q k f M times coins pre
    i ∈ (analysisRunList q k f M times coins (pre ++ i::post)).1.accepted ↔
      (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 = true := by
  dsimp only
  have hpre' : i ∉ (analysisRunList q k f M times coins pre).1.accepted := by
    intro h
    exact hpre (List.mem_toFinset.mp (analysisRunList_accepted_subset q k f M times coins pre h))
  rw [show analysisRunList q k f M times coins (pre ++ i::post) =
    post.foldl (analysisStep q k f times coins)
      (analysisStep q k f times coins (analysisRunList q k f M times coins pre) i) by
        simp only [analysisRunList, List.foldl_append, List.foldl_cons]]
  rw [analysisFold_membership_of_absent q k f times coins _ post i hpost, analysisStep_accepted]
  split <;> simp_all

noncomputable def analysisArrivalDecision {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) : Bool :=
  let s := analysisBefore q k f M times coins S (times i)
  (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2

theorem analysisBefore_membership_iff {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (u : ℝ) :
    i ∈ (analysisBefore q k f M times coins S u).1.accepted ↔
      times i < u ∧ analysisArrivalDecision q k f M times coins S i = true := by
  by_cases hu : times i < u
  · obtain ⟨pre,post,heq,hprior,hpre,hipre,hipost⟩ := timedArrivals_split_at S times hinj i hi
    have hpreu : pre.filter (fun j => times j < u) = pre :=
      List.filter_eq_self.mpr (fun j hj => decide_eq_true ((hpre j hj).trans hu))
    have hbefore : analysisBefore q k f M times coins S (times i) = analysisRunList q k f M times coins pre := by
      simp only [analysisBefore,hprior]
    have hquery : analysisBefore q k f M times coins S u =
        analysisRunList q k f M times coins (pre ++ i::post.filter (fun j => times j < u)) := by
      simp only [analysisBefore,heq,List.filter_append,List.filter_cons,hu,decide_true,↓reduceIte,hpreu]
    simp only [hu,true_and,analysisArrivalDecision,hbefore,hquery]
    exact analysisRunList_membership_iff q k f M times coins pre (post.filter (fun j => times j < u)) i hipre
      (fun h => hipost (List.mem_of_mem_filter h))
  · have hnot : i ∉ (analysisBefore q k f M times coins S u).1.accepted := by
      intro h
      have hm := analysisRunList_accepted_subset q k f M times coins
        ((timedArrivals S times).filter (fun j => times j < u)) h
      have ht := (List.mem_filter.mp (List.mem_toFinset.mp hm)).2
      exact hu (of_decide_eq_true ht)
    simp [hu,hnot]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.DeletedArrival -/
section
/-! Exact deleted-history event equality, including cap rejection, for both variants. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem stepAt_decision {n : ℕ} (q : Parameters) (k : ℕ) (rawTime coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n)
    (hp : q.p ≤ rawTime) (hT : (rawTime-q.p)/(1-q.p) ≤ q.T) :
    (stepAt q k rawTime coin s history o).2 =
      decide (eligible q k o s ((rawTime-q.p)/(1-q.p)) ∧
        coin ≤ Real.exp (-exposure q k o ⟨fun _ => 0,s,history⟩ ((rawTime-q.p)/(1-q.p)))) := by
  unfold stepAt
  simp only [not_lt.mpr hp, ite_false, not_lt.mpr hT]
  split_ifs <;> simp_all

theorem analysisArrivalDecision_deleted {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n)
    (hinj : Function.Injective times) (hi : q.p ≤ times i)
    (hpost : ∀ j ∈ S, q.p ≤ times j)
    (hstop : (times i-q.p)/(1-q.p) ≤ q.T) :
    let d := analysisActiveRun q k f M times coins (S.erase i)
    let t := (times i-q.p)/(1-q.p)
    analysisArrivalDecision q k f M times coins S i =
      decide (eligible q k (analysisObservation f i) (analysisSnapshot d t) t ∧
        coins i ≤ Real.exp (-analysisExposure q k (analysisObservation f i) d t)) := by
  dsimp only
  have h := stepAt_decision q k (times i) (coins i)
    (analysisBefore q k f M times coins S (times i)).1
    (analysisBefore q k f M times coins S (times i)).2 (analysisObservation f i) hi hstop
  change analysisArrivalDecision q k f M times coins S i = decide
    (eligible q k (analysisObservation f i) (analysisBefore q k f M times coins S (times i)).1
      ((times i-q.p)/(1-q.p)) ∧
    coins i ≤ Real.exp (-analysisExposure q k (analysisObservation f i)
      (analysisBefore q k f M times coins S (times i)) ((times i-q.p)/(1-q.p)))) at h
  rw [deleted_analysis_exposure_at_arrival q k hq f M times coins S i hinj hi hpost,
    ← deleted_analysis_snapshot_at_arrival q k hq f M times coins S i hinj hi hpost] at h
  exact h

/-- Before any query time within the horizon, membership is exactly the
uniform-timestamp/private-coin survival event built from the deleted history. -/
theorem analysisBefore_membership_deleted {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hinj : Function.Injective times) (hpost : ∀ j ∈ S, q.p ≤ times j)
    (u : ℝ) (hstop : (u-q.p)/(1-q.p) ≤ q.T) :
    let d := analysisActiveRun q k f M times coins (S.erase i)
    let t := (times i-q.p)/(1-q.p)
    i ∈ (analysisBefore q k f M times coins S u).1.accepted ↔ times i < u ∧
      eligible q k (analysisObservation f i) (analysisSnapshot d t) t ∧
      coins i ≤ Real.exp (-analysisExposure q k (analysisObservation f i) d t) := by
  dsimp only
  rw [analysisBefore_membership_iff q k f M times coins S i hi hinj u]
  by_cases hu : times i < u
  · have ht : (times i-q.p)/(1-q.p) ≤ q.T := by
      apply le_trans _ hstop
      exact div_le_div_of_nonneg_right (sub_le_sub_right hu.le _)
        (sub_nonneg.mpr (hq).le)
    rw [analysisArrivalDecision_deleted q k hq f M times coins S i hinj (hpost i hi) hpost ht]
    simp only [decide_eq_true_eq]
  · simp [hu]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.SurvivalEligibility -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def historyEligibility {n : ℕ} (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (u : ℝ) : Bool :=
  decide (eligible q k o (analysisSnapshot s u) u)

theorem historyEligibility_true {n : ℕ} (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (u : ℝ) :
    historyEligibility q k o s u = true ↔ eligible q k o (analysisSnapshot s u) u := by
  exact decide_eq_true_iff

theorem historyEligibility_measurable {n : ℕ} (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) : Measurable (historyEligibility q k o s) := by
  have hh : MeasurableHistory (fun _ : ℝ => s.2) := by
    induction s.2 with
    | nil => exact .nil
    | cons e l ih => exact .cons measurable_const (.const _) ih
  have hs : MeasurableSnapshot (fun u : ℝ => analysisSnapshot s u) :=
    hh.lookup measurable_id (.const s.1)
  apply measurable_to_bool
  simpa only [Set.preimage, Set.mem_singleton_iff, historyEligibility_true, id_eq] using
    hs.eligible q k o measurable_id

theorem historyEligibility_exposure {n : ℕ} (q : Parameters) (k : ℕ) (o : Observation n)
    (s : AnalysisCore n) (t : ℝ) :
    booleanExposure (historyEligibility q k o s) t = analysisExposure q k o s t := by
  unfold booleanExposure analysisExposure exposure
  apply intervalIntegral.integral_congr
  intro u hu
  simp only [historyEligibility_true, analysisSnapshot]

theorem postAnalysisBefore_membership_survival {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu : u ≤ q.T) :
    let I := historyEligibility q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) seed)
    i ∈ (postAnalysisBefore q k f M S u seed).1.accepted ↔ seed.1 i < u ∧ I (seed.1 i) = true ∧
      seed.2 i ≤ Real.exp (-booleanExposure I (seed.1 i)) := by
  dsimp only
  have h := analysisBefore_membership_deleted q k hq f M (postTimes q seed.1) seed.2 S i hi
    (postTimes_injective q hq seed.1 hinj)
    (fun j hj => postRawTime_ge_sample q hq (seed.1 j) (hpos j)) (postRawTime q u)
    (by simpa only [postRawTime_rescale q hq] using hu)
  simpa [postAnalysisBefore, postAnalysisRun, postTimes, postRawTime_rescale q hq,
    (postRawTime_strictMono q hq).lt_iff_lt, historyEligibility_true,
    historyEligibility_exposure] using h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Inclusion -/
section
/-! Exact coordinate-averaged survival and the post-sample inclusion bound for
both PoissonPrice variants. The sample mixture and value ledger are separate. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Exact coordinate-averaged inclusion probability, with the deleted history
held fixed. No conditional-distribution hypothesis is assumed. -/
theorem post_inclusion_refresh {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (∫ pair, if i ∈ (postAnalysisBefore q k f M S u (refreshPricingSeed i seed pair)).1.accepted
      then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) =
    1-Real.exp (-analysisExposure q k (analysisObservation f i)
      (postAnalysisRun q k f M (S.erase i) seed) u) := by
  let I := historyEligibility q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) seed)
  have hI : Measurable I := historyEligibility_measurable _ _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have h := postAnalysisBefore_membership_survival q k hq f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : postAnalysisRun q k f M (S.erase i) (refreshPricingSeed i seed pair) =
          postAnalysisRun q k f M (S.erase i) seed :=
        (postAnalysisRun_deleted_update q k f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simp only [refreshPricingSeed, h, I]
    _ = _ := by rw [uniform_survival_identity I hI u hu0 hu1, historyEligibility_exposure]

theorem post_membership_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0)
      (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact finite_value_integrable (pricingLaw n) _ (measurable_postAnalysisBefore q k f M S u).current.accepted
    (fun A => if i ∈ A then (1 : ℝ) else 0)

/-- Every element has inclusion probability at most 1-exp(-u), in the actual
hard-cap post-sample analysis run. -/
theorem post_inclusion_bound {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (∫ seed, if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    let F := fun seed => if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0
    have hF : Integrable F (pricingLaw (n+1)) := post_membership_integrable q k f M S i u
    rw [← pricing_integral_refresh i F hF]
    have hiF := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hF
    calc
      _ ≤ ∫ _seed : PricingSeed (n+1), (1-Real.exp (-u)) ∂pricingLaw (n+1) := by
        apply integral_mono_ae hiF.integral_prod_left (integrable_const _)
        filter_upwards [pricing_timestamps_good (n+1)] with seed hs
        change (∫ pair, F (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw) ≤ _
        rw [show F = (fun seed => if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0) from rfl,
          post_inclusion_refresh q k hq f M S i hi seed hs.1 hs.2 u hu0 hu1 huT]
        have he := (booleanExposure_bounds _ (historyEligibility_measurable q k
          (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) seed)) u hu0).2
        rw [historyEligibility_exposure] at he
        have hx := Real.exp_le_exp.mpr (neg_le_neg he)
        linarith
      _ = _ := by simp

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.TimestampScore -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

/-- For every fixed sample point with distinct timestamps, actual and deleted
scores differ only when the element has already been accepted. -/
theorem analysisBefore_score_deletion {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ) (hM : 0 ≤ M) (times coins : Fin n → ℝ) (S : Finset (Fin n))
    (ht : Function.Injective times) (i : Fin n) (hi : i ∈ S)
    (hsample : q.p ≤ times i) (u t : ℝ) :
    let actual := analysisBefore q k f M times coins S u
    let deleted := analysisBefore q k f M times coins (S.erase i) u
    score q k f actual.1 i t =
      if i ∈ actual.1.accepted then 0 else score q k f deleted.1 i t := by
  classical
  dsimp only
  by_cases hu : u ≤ times i
  · have heq := analysisBefore_delete q k f M times coins S i u ht hu
    by_cases hmem : i ∈ (analysisBefore q k f M times coins S u).1.accepted
    · rw [if_pos hmem]
      exact score_zero_of_member q k f _ i t
        (analysisFold_scale_nonnegative q k f times coins (analysisInitial M) _ hM) hmem
    · rw [if_neg hmem, heq]
  · have himem : i ∈ (timedArrivals S times).filter (fun e => times e < u) := by
      simp [hi, lt_of_not_ge hu]
    obtain ⟨pre, post, heq⟩ := List.mem_iff_append.mp himem
    have hnodup := (timedArrivals_nodup S times).filter (fun e => times e < u)
    rw [heq] at hnodup
    have hparts := List.nodup_append.mp hnodup
    have hipre : i ∉ pre := fun h => hparts.2.2 i h i (by simp) rfl
    have hipost : i ∉ post := (List.nodup_cons.mp hparts.2.1).1
    have hpre : pre.filter (fun e => e ≠ i) = pre := by
      apply List.filter_eq_self.mpr
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hei => hipre (hei ▸ he)
    have hpost : post.filter (fun e => e ≠ i) = post := by
      apply List.filter_eq_self.mpr
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hei => hipost (hei ▸ he)
    have hdeleted : (timedArrivals (S.erase i) times).filter (fun e => times e < u) = pre ++ post := by
      rw [timedArrivals_erase S times ht i]
      have hcomm : ((timedArrivals S times).filter (fun e => e ≠ i)).filter (fun e => times e < u) =
          ((timedArrivals S times).filter (fun e => times e < u)).filter (fun e => e ≠ i) := by
        simp only [List.filter_filter, Bool.and_comm]
      rw [hcomm, heq]
      simp only [List.filter_append, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, hpre, hpost]
    simpa only [analysisBefore, analysisRunList, heq, hdeleted] using
      analysis_score_deletion q k f times coins (analysisInitial M) hM pre post i hsample t

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ScoreSurvival -/
section
/-! Coordinate-averaged score survival for the actual hard-cap post-sample core. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem postAnalysisBefore_deleted_update {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (i : Fin n) (u t c : ℝ) :
    postAnalysisBefore q k f M (S.erase i) u seed =
      postAnalysisBefore q k f M (S.erase i) u (refreshPricingSeed i seed (t,c)) := by
  unfold postAnalysisBefore refreshPricingSeed
  dsimp only
  rw [postTimes_update]
  exact deleted_analysis_prefix_independent q k f M (postTimes q seed.1) seed.2 S i (postRawTime q u) (postRawTime q t) c

/-- The score identity of Lemma 4.1(c), integrated over exactly the item's two
private coordinates. -/
theorem post_score_refresh {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (∫ pair, score q k f (postAnalysisBefore q k f M S u (refreshPricingSeed i seed pair)).1 i u
      ∂unitLaw.prod unitLaw) =
    Real.exp (-analysisExposure q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) seed) u) *
      score q k f (postAnalysisBefore q k f M (S.erase i) u seed).1 i u := by
  let I := historyEligibility q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) seed)
  let z := score q k f (postAnalysisBefore q k f M (S.erase i) u seed).1 i u
  have hI : Measurable I := historyEligibility_measurable _ _ _ _
  calc
    _ = ∫ pair : ℝ × ℝ, if pair.1 ≤ u ∧ I pair.1 = true ∧
        pair.2 ≤ Real.exp (-booleanExposure I pair.1) then 0 else z ∂unitLaw.prod unitLaw := by
      apply integral_congr_ae
      filter_upwards [refresh_timestamps_good i seed hinj hpos u] with pair hp
      have hscore := analysisBefore_score_deletion q k f M hM
        (postTimes q (refreshPricingSeed i seed pair).1) (refreshPricingSeed i seed pair).2 S
        (postTimes_injective q hq _ hp.1) i hi
        (postRawTime_ge_sample q hq _ (hp.2.1 i)) (postRawTime q u) u
      change score q k f (postAnalysisBefore q k f M S u (refreshPricingSeed i seed pair)).1 i u =
        if i ∈ (postAnalysisBefore q k f M S u (refreshPricingSeed i seed pair)).1.accepted then 0
        else score q k f (postAnalysisBefore q k f M (S.erase i) u (refreshPricingSeed i seed pair)).1 i u at hscore
      rw [← postAnalysisBefore_deleted_update q k f M S seed i u pair.1 pair.2] at hscore
      have h := postAnalysisBefore_membership_survival q k hq f M S i hi
        (refreshPricingSeed i seed pair) hp.1 hp.2.1 u huT
      dsimp only at h
      have hd : postAnalysisRun q k f M (S.erase i) (refreshPricingSeed i seed pair) =
          postAnalysisRun q k f M (S.erase i) seed :=
        (postAnalysisRun_deleted_update q k f M S seed i pair.1 pair.2).symm
      rw [hd] at h
      simp only [refreshPricingSeed, Function.update_self] at h
      have hlt : pair.1 < u ↔ pair.1 ≤ u := ⟨le_of_lt, fun h => lt_of_le_of_ne h hp.2.2⟩
      rw [hlt] at h
      simpa only [refreshPricingSeed, h, I, z] using hscore
    _ = _ := by rw [uniform_score_survival I hI u hu0 hu1 z, historyEligibility_exposure]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ScoreExpectation -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem MeasurableSnapshot.score {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → Snapshot n} (hs : MeasurableSnapshot s) (q : Parameters) (k : ℕ) (f : Objective n)
    (i : Fin n) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => score q k f (s ω) i (t ω)) := by
  have h₁ : Measurable (fun A : Finset (Fin n) => f (insert i A)) := Measurable.of_discrete
  have h₂ : Measurable f := Measurable.of_discrete
  have hprice : Measurable (fun ω => itemPrice q k f (s ω) i (t ω)) :=
    Measurable.ite (hs.exempt q (analysisObservation f i)) measurable_const (hs.price q k ht)
  have hcap : MeasurableSet {ω | (s ω).accepted.card < k} :=
    measurableSet_lt ((Measurable.of_discrete : Measurable (fun A : Finset (Fin n) => A.card)).comp
      hs.accepted) measurable_const
  exact Measurable.ite hcap
    ((((h₁.comp hs.accepted).sub (h₂.comp hs.accepted)).sub hprice).max measurable_const)
    measurable_const

/-- Scores have a bound independent of timestamps and prices for every finite
objective; neither normalization nor submodularity is needed here. -/
theorem score_norm_bound {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (hM : 0 ≤ s.scale) (i : Fin n) (t : ℝ) :
    ‖score q k f s i t‖ ≤ 2 * ∑ A : Finset (Fin n), ‖f A‖ := by
  have hp := (itemPrice_bounds q k f s i t hM).1
  have h₁ : ‖f (insert i s.accepted)‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  have h₂ : ‖f s.accepted‖ ≤ ∑ A : Finset (Fin n), ‖f A‖ :=
    single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (score_nonnegative q k f s i t)]
  unfold score
  split
  · apply max_le
    · have ha := le_abs_self (f (insert i s.accepted))
      have hb := neg_le_abs (f s.accepted)
      rw [Real.norm_eq_abs] at h₁ h₂
      linarith
    · positivity
  · positivity

theorem score_integrable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (ν : Measure Ω) [IsFiniteMeasure ν] {s : Ω → Snapshot n}
    (hs : MeasurableSnapshot s) (q : Parameters) (k : ℕ) (f : Objective n) (i : Fin n)
    (t : Ω → ℝ) (ht : Measurable t) (hM : ∀ ω, 0 ≤ (s ω).scale) :
    Integrable (fun ω => score q k f (s ω) i (t ω)) ν := by
  apply Integrable.of_bound (hs.score q k f i ht).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun ω => score_norm_bound q k f (s ω) (hM ω) i (t ω))

theorem post_score_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M) (S : Finset (Fin n)) (i : Fin n) (u : ℝ) :
    Integrable (fun seed => score q k f (postAnalysisBefore q k f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact score_integrable (pricingLaw n) (measurable_postAnalysisBefore q k f M S u).current q k f i
    (fun _ => u) measurable_const (fun seed =>
      analysisFold_scale_nonnegative q k f (postTimes q seed.1) seed.2 (analysisInitial M) _ hM)

/-- Unconditional score survival in the fixed-sample post-sample execution.
The remaining net-gain integration and sample averaging are separate. -/
theorem post_score_expectation {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) =
    ∫ seed, Real.exp (-analysisExposure q k (analysisObservation f i)
      (postAnalysisRun q k f M (S.erase i) seed) u) *
      score q k f (postAnalysisBefore q k f M (S.erase i) u seed).1 i u ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [← pricing_integral_refresh i _ (post_score_integrable q k f M hM S i u)]
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    exact post_score_refresh q k hq f M hM S i hi seed hs.1 hs.2 u hu0 hu1 huT

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.NetGain -/
section
/-! Exact net gain of an executed arrival and its private-coin integral. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem eligible_full_iff {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) :
    eligible q k (analysisObservation f i) s t ↔
      s.accepted.card < k ∧ itemPrice q k f s i t < f (insert i s.accepted) - f s.accepted := by
  simp only [eligible, analysisObservation_value]
  rfl

theorem eligible_iff_score_pos {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) (t : ℝ) :
    eligible q k (analysisObservation f i) s t ↔ 0 < score q k f s i t := by
  rw [eligible_full_iff]
  by_cases hc : s.accepted.card < k <;> simp [score, hc, sub_pos]

theorem stepAt_true_iff {n : ℕ} (q : Parameters) (k : ℕ) (raw coin : ℝ)
    (s : Snapshot n) (history : List (ℝ × Snapshot n)) (o : Observation n) :
    (stepAt q k raw coin s history o).2 = true ↔
      q.p ≤ raw ∧ (raw-q.p)/(1-q.p) ≤ q.T ∧
      eligible q k o s ((raw-q.p)/(1-q.p)) ∧
      coin ≤ Real.exp (-exposure q k o ⟨fun _ => 0,s,history⟩ ((raw-q.p)/(1-q.p))) := by
  unfold stepAt
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

noncomputable def stepNetGain {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (i : Fin n) (raw coin : ℝ) : ℝ :=
  if (stepAt q k raw coin s.1 s.2 (analysisObservation f i)).2 then
    score q k f s.1 i ((raw-q.p)/(1-q.p)) else 0

/-- This score-based definition is exactly the accepted marginal minus its
charged price, and zero on rejection. -/
theorem stepNetGain_eq_gain_sub_price {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (i : Fin n) (raw coin : ℝ) :
    stepNetGain q k f s i raw coin =
      if (stepAt q k raw coin s.1 s.2 (analysisObservation f i)).2 then
        f (insert i s.1.accepted) - f s.1.accepted -
          itemPrice q k f s.1 i ((raw-q.p)/(1-q.p)) else 0 := by
  unfold stepNetGain
  split_ifs with ha
  · have he := (eligible_full_iff q k f s.1 i _).mp ((stepAt_true_iff q k raw coin _ _ _).mp ha).2.2.1
    simp only [score, he.1, ite_true, max_eq_left (sub_nonneg.mpr he.2.le)]
  · rfl

theorem stepNetGain_nonnegative {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (i : Fin n) (raw coin : ℝ) : 0 ≤ stepNetGain q k f s i raw coin := by
  unfold stepNetGain
  split
  · exact score_nonnegative q k f s.1 i _
  · exact le_rfl

theorem stepNetGain_norm_bound {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (hM : 0 ≤ s.1.scale) (i : Fin n) (raw coin : ℝ) :
    ‖stepNetGain q k f s i raw coin‖ ≤ 2 * ∑ A : Finset (Fin n), ‖f A‖ := by
  unfold stepNetGain
  split
  · exact score_norm_bound q k f s.1 hM i _
  · simp; positivity

theorem stepNetGain_coin_form {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (i : Fin n) (raw coin : ℝ)
    (hp : q.p ≤ raw) (hT : (raw-q.p)/(1-q.p) ≤ q.T) :
    stepNetGain q k f s i raw coin =
      if coin ≤ Real.exp (-analysisExposure q k (analysisObservation f i) s ((raw-q.p)/(1-q.p)))
      then score q k f s.1 i ((raw-q.p)/(1-q.p)) else 0 := by
  unfold stepNetGain
  rw [stepAt_decision q k raw coin s.1 s.2 _ hp hT]
  by_cases he : eligible q k (analysisObservation f i) s.1 ((raw-q.p)/(1-q.p))
  · simp only [he, true_and, decide_eq_true_eq, analysisExposure]
    rfl
  · have hz : score q k f s.1 i ((raw-q.p)/(1-q.p)) = 0 := by
      have hn := score_nonnegative q k f s.1 i ((raw-q.p)/(1-q.p))
      have hnpos := mt (eligible_iff_score_pos q k f s.1 i _).mpr he
      linarith
    simp only [he, false_and, decide_false, Bool.false_eq_true, ite_false, hz, ite_self]

/-- Exact expected net gain over the current private coin. -/
theorem stepNetGain_coin_integral {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : AnalysisCore n) (i : Fin n) (raw : ℝ)
    (hp : q.p ≤ raw) (hT : (raw-q.p)/(1-q.p) ≤ q.T)
    (ht0 : 0 ≤ (raw-q.p)/(1-q.p)) :
    (∫ coin, stepNetGain q k f s i raw coin ∂unitLaw) =
      Real.exp (-analysisExposure q k (analysisObservation f i) s ((raw-q.p)/(1-q.p))) *
        score q k f s.1 i ((raw-q.p)/(1-q.p)) := by
  simp_rw [stepNetGain_coin_form q k f s i raw _ hp hT]
  apply uniform_attenuation_test
  rw [← historyEligibility_exposure]
  exact (booleanExposure_bounds _ (historyEligibility_measurable _ _ _ _) _ ht0).1

theorem measurable_stepNetGain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Parameters) (k : ℕ) (f : Objective n) (s : Ω → AnalysisCore n)
    (hs : MeasurableAnalysisCore s) (i : Fin n) (raw coin : Ω → ℝ)
    (hr : Measurable raw) (hc : Measurable coin) :
    Measurable (fun ω => stepNetGain q k f (s ω) i (raw ω) (coin ω)) := by
  have hm : MeasurableMemory (fun ω => ⟨fun _ => coin ω, (s ω).1, (s ω).2⟩) :=
    ⟨fun _ => hc, hs.current, hs.history⟩
  have hd := (measurable_step q k (analysisObservation f i) _ hm raw hr).2
  exact Measurable.ite (hd (measurableSet_singleton true))
    (hs.current.score q k f i ((hr.sub measurable_const).div_const _)) measurable_const

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PostHistory -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Away from an arrival timestamp, the completed history and strict prefix
have exactly the same snapshot. -/
theorem post_snapshot_before {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (hu : 0 ≤ u) (hne : ∀ j ∈ S, seed.1 j ≠ u) :
    analysisSnapshot (postAnalysisRun q k f M S seed) u = (postAnalysisBefore q k f M S u seed).1 := by
  have hs := timedArrivals_sorted S (postTimes q seed.1)
  have hsorted : (timedArrivals S (postTimes q seed.1)).Pairwise (fun a b =>
      (postTimes q seed.1 a-q.p)/(1-q.p) ≤
      (postTimes q seed.1 b-q.p)/(1-q.p)) :=
    hs.imp (fun h => div_le_div_of_nonneg_right (sub_le_sub_right h _)
      (sub_nonneg.mpr (hq).le))
  have h := analysisRunList_snapshot_filtered q k f M (postTimes q seed.1) seed.2
    (timedArrivals S (postTimes q seed.1)) u hu
    (fun j _ => postRawTime_ge_sample q hq (seed.1 j) (hpos j)) hsorted
  have heq : (timedArrivals S (postTimes q seed.1)).filter (fun j =>
      (postTimes q seed.1 j-q.p)/(1-q.p) ≤ u) =
      (timedArrivals S (postTimes q seed.1)).filter (fun j => postTimes q seed.1 j < postRawTime q u) := by
    apply List.filter_congr
    intro j hj
    apply Bool.decide_congr
    dsimp only [postTimes]
    rw [postRawTime_rescale q hq, (postRawTime_strictMono q hq).lt_iff_lt]
    exact ⟨fun hjle => lt_of_le_of_ne hjle (hne j ((mem_timedArrivals _ _ _).mp hj)), le_of_lt⟩
  rw [heq] at h
  exact h

/-- The prefix exposure is the exposure of the completed execution. -/
theorem post_exposure_before {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j)
    (o : Observation n) (u : ℝ) (hu : 0 ≤ u) :
    analysisExposure q k o (postAnalysisBefore q k f M S u seed) u = analysisExposure q k o (postAnalysisRun q k f M S seed) u := by
  have h := analysisBefore_exposure_completed q k hq f M (postTimes q seed.1) seed.2 S o (postRawTime q u)
    (postRawTime_ge_sample q hq u hu) (fun j _ => postRawTime_ge_sample q hq _ (hpos j))
  simpa only [postAnalysisBefore, postAnalysisRun, postRawTime_rescale q hq] using h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PostNetGain -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def priceWeight (q : Parameters) (t : ℝ) : ℝ := Real.exp (t-q.T)

theorem MeasurableAnalysisCore.comp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n : ℕ}
    {s : Ω → AnalysisCore n} (hq : MeasurableAnalysisCore s) {g : Ξ → Ω} (hg : Measurable g) :
    MeasurableAnalysisCore (s ∘ g) := ⟨hq.current.comp hg, hq.history.comp hg⟩

theorem MeasurableAnalysisCore.exposure {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {s : Ω → AnalysisCore n} (hs : MeasurableAnalysisCore s) (q : Parameters) (k : ℕ)
    (o : Observation n) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable (fun ω => analysisExposure q k o (s ω) (t ω)) := by
  have hm : MeasurableMemory (fun ω => ⟨fun _ => 0, (s ω).1, (s ω).2⟩) :=
    ⟨fun _ => measurable_const, hs.current, hs.history⟩
  exact hm.exposure q k o ht

theorem measurable_postAnalysisBefore_joint {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) :
    MeasurableAnalysisCore (fun x : PricingSeed n × ℝ => postAnalysisBefore q k f M S x.2 x.1) := by
  exact measurable_analysisBefore q k f M (fun x : PricingSeed n × ℝ => postTimes q x.1.1) (fun x : PricingSeed n × ℝ => x.1.2)
    (postTimes_measurable q (fun x : PricingSeed n × ℝ => x.1.1) (fun i => (measurable_pi_apply i).comp measurable_fst.fst))
    (fun i => (measurable_pi_apply i).comp measurable_fst.snd) S
    (fun x : PricingSeed n × ℝ => postRawTime q x.2) (measurable_const.add (measurable_snd.const_mul _))

noncomputable def postItemNetGain {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) : ℝ :=
  if 0 ≤ seed.1 i ∧ seed.1 i ≤ q.T then
    priceWeight q (seed.1 i)*stepNetGain q k f (postAnalysisBefore q k f M S (seed.1 i) seed) i
      (postRawTime q (seed.1 i)) (seed.2 i)
  else 0

theorem postItemNetGain_measurable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (postItemNetGain q k f M S i) := by
  have ht : Measurable (fun seed : PricingSeed n => seed.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hc : Measurable (fun seed : PricingSeed n => seed.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hq := (measurable_postAnalysisBefore_joint q k f M S).comp (measurable_id.prodMk ht)
  have hg := measurable_stepNetGain q k f _ hq i (fun seed => postRawTime q (seed.1 i))
    (fun seed => seed.2 i) (measurable_const.add (ht.const_mul _)) hc
  have hw : Measurable (fun seed : PricingSeed n => priceWeight q (seed.1 i)) :=
    (ht.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const))
    (hw.mul hg) measurable_const

theorem postItemNetGain_bounds {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    0 ≤ postItemNetGain q k f M S i seed ∧
      ‖postItemNetGain q k f M S i seed‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hscale : 0 ≤ (postAnalysisBefore q k f M S (seed.1 i) seed).1.scale :=
    analysisFold_scale_nonnegative q k f (postTimes q seed.1) seed.2 (analysisInitial M) _ hM
  have hg := stepNetGain_nonnegative q k f (postAnalysisBefore q k f M S (seed.1 i) seed) i
    (postRawTime q (seed.1 i)) (seed.2 i)
  have hb := stepNetGain_norm_bound q k f (postAnalysisBefore q k f M S (seed.1 i) seed) hscale i
    (postRawTime q (seed.1 i)) (seed.2 i)
  unfold postItemNetGain
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight q (seed.1 i) := (Real.exp_pos _).le
    have hw1 : priceWeight q (seed.1 i) ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    refine ⟨mul_nonneg hw0 hg, ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem postItemNetGain_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) : Integrable (postItemNetGain q k f M S i) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (postItemNetGain_measurable q k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun seed => (postItemNetGain_bounds q k f M hM S i seed).2)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExecutedPotential -/
section
/-! Price-potential accounting along the actual hard-cap analysis transition.
Holding costs stop at the cap; dropping those later costs only improves the
potential lower bound. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def traceTime (q : Parameters) (raw : ℝ) : ℝ :=
  min q.T (max 0 ((raw-q.p)/(1-q.p)))

theorem traceTime_nonnegative (q : Parameters) (hT : 0 ≤ q.T) (raw : ℝ) :
    0 ≤ traceTime q raw := le_min hT (le_max_left _ _)

theorem traceTime_le_stop (q : Parameters) (raw : ℝ) : traceTime q raw ≤ q.T := min_le_left _ _

theorem traceTime_mono (q : Parameters) (hq : q.p < 1) : Monotone (traceTime q) := by
  intro x y hxy
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (sub_pos.mpr hq).le))

noncomputable def statePotential {n : ℕ} (q : Parameters) (k : ℕ) (s : AnalysisCore n) (u : ℝ) : ℝ :=
  s.1.scale * potential (k*(q.T-u)) (k-q.m) s.1.count

noncomputable def pathPrice {n : ℕ} (q : Parameters) (k : ℕ) (s : AnalysisCore n) (u : ℝ) : ℝ :=
  if s.1.accepted.card < k then priceWeight q u * tailPrice q k s.1.scale u s.1.count else 0

noncomputable def pricePayment {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) : ℝ :=
  if (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 then
    priceWeight q (traceTime q (times i)) * itemPrice q k f s.1 i (traceTime q (times i)) else 0

theorem analysisStep_scale_fixed {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) (hp : q.p ≤ times i) :
    (analysisStep q k f times coins s i).1.scale = s.1.scale := by
  unfold analysisStep
  split
  · exact post_scale_fixed q k (times i) (coins i) s.1 s.2 _ hp
  · rfl

/-- Every actually charged price is exactly the potential jump. -/
theorem analysisStep_potential_jump {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) (hp : q.p ≤ times i) :
    statePotential q k (analysisStep q k f times coins s i) (traceTime q (times i)) -
      statePotential q k s (traceTime q (times i)) = pricePayment q k f times coins s i := by
  unfold statePotential
  rw [analysisStep_scale_fixed q k f times coins s i hp]
  by_cases hc : s.1.accepted.card < k
  · simp only [analysisStep, hc, ite_true]
    by_cases ha : (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 = true
    · have hj := acceptance_counter q k (times i) (coins i) s.1 s.2 (analysisObservation f i) ha
      rw [hj]
      unfold pricePayment itemPrice
      simp only [ha, ite_true]
      split_ifs with he
      · simp
      · rw [show priceWeight q (traceTime q (times i)) = Real.exp (traceTime q (times i)-q.T) from rfl,
          weighted_price]
        ring
    · have hr := post_rejection_unchanged q k (times i) (coins i) s.1 s.2
        (analysisObservation f i) hp (Bool.eq_false_iff.mpr ha)
      rw [hr]
      simp [pricePayment, ha]
  · have hr := stepAt_false_of_cap q k (analysisObservation f i) s (times i) (coins i) hc
    simp only [analysisStep, hc, ite_false, pricePayment, hr, Bool.false_eq_true, sub_self]

theorem pathPrice_holding_lower {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (s : AnalysisCore n) (hs : 0 ≤ s.1.scale) (a b : ℝ) (hab : a ≤ b) (hb : b ≤ q.T) :
    statePotential q k s b - statePotential q k s a ≤
      -(k : ℝ) * (∫ u in a..b, pathPrice q k s u) := by
  have h := potential_holding_identity q k s.1.count hk s.1.scale a b hab hb
  rw [intervalIntegral.integral_const_mul] at h
  by_cases hc : s.1.accepted.card < k
  · simp only [pathPrice, hc, ite_true, statePotential, priceWeight]
    linarith
  · have hi : 0 ≤ ∫ u in a..b, Real.exp (u-q.T) * tailPrice q k s.1.scale u s.1.count :=
      intervalIntegral.integral_nonneg hab (fun u _ =>
        mul_nonneg (Real.exp_pos _).le (tailPrice_nonnegative q k _ _ _ hs))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    simp only [pathPrice, hc, ite_false, intervalIntegral.integral_zero, mul_zero, statePotential]
    nlinarith

/-- The finite executed price ledger dominates the exact potential difference,
with cap freezing and exempt acceptances handled by the actual transition. -/
theorem executed_price_trace_bound {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (f : Objective n) (times coins : Fin n → ℝ) (s : AnalysisCore n) (hs : 0 ≤ s.1.scale)
    (start : ℝ) (l : List (Fin n)) (hstart : start ≤ q.T)
    (hpost : ∀ i ∈ l, q.p ≤ times i)
    (hsort : l.Pairwise (fun i j => traceTime q (times i) ≤ traceTime q (times j)))
    (ht : ∀ i ∈ l, start ≤ traceTime q (times i)) :
    statePotential q k (l.foldl (analysisStep q k f times coins) s) q.T -
      statePotential q k s start ≤
      foldPayments (analysisStep q k f times coins) (pricePayment q k f times coins) s l -
        (k : ℝ) * pathIntegral (analysisStep q k f times coins) (fun i => traceTime q (times i))
          (pathPrice q k) q.T s start l := by
  induction l generalizing s start with
  | nil =>
    simpa only [List.foldl_nil, foldPayments, pathIntegral, zero_sub, neg_mul] using
      pathPrice_holding_lower q k hk s hs start q.T hstart le_rfl
  | cons i l ih =>
    have hi : q.p ≤ times i := hpost i (by simp)
    have hsorted := List.pairwise_cons.mp hsort
    have htail := ih (analysisStep q k f times coins s i)
      (analysisStep_scale_nonnegative q k f times coins s i hs)
      (traceTime q (times i)) (traceTime_le_stop q (times i))
      (fun j hj => hpost j (by simp [hj])) hsorted.2 hsorted.1
    have hhold := pathPrice_holding_lower q k hk s hs start (traceTime q (times i))
      (ht i (by simp)) (traceTime_le_stop q (times i))
    have hjump := analysisStep_potential_jump q k f times coins s i hi
    simp only [List.foldl_cons, foldPayments, pathIntegral]
    linarith

/-- The actual post-sample price trace has charge at least -M*C_k. -/
theorem executed_price_ledger_lower {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (hT : 0 ≤ q.T) (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, q.p ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j)) :
    -M * cost q k ≤
      foldPayments (analysisStep q k f times coins) (pricePayment q k f times coins) (analysisInitial M) l -
        (k : ℝ) * pathIntegral (analysisStep q k f times coins) (fun i => traceTime q (times i))
          (pathPrice q k) q.T (analysisInitial M) 0 l := by
  have h := executed_price_trace_bound q k hk f times coins (analysisInitial M) hM 0 l hT hpost
    (hsort.imp (fun hab => traceTime_mono q hq hab)) (fun i _ => traceTime_nonnegative q hT (times i))
  have hnonneg : 0 ≤ statePotential q k (l.foldl (analysisStep q k f times coins) (analysisInitial M)) q.T :=
    mul_nonneg (analysisFold_scale_nonnegative q k f times coins (analysisInitial M) l hM)
      (potential_nonnegative _ _ _)
  have hinitial : statePotential q k (analysisInitial (n := n) M) 0 = M * cost q k := by
    simp [statePotential, analysisInitial, potential, cost]
  rw [hinitial] at h
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptCounts -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- The exemption counter equals the number of accepted normal elements and
cannot exceed the normal-slot barrier. -/
def ExemptCountInvariant {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) : Prop :=
  s.count ≤ k-q.m ∧ s.count = (s.accepted.filter (fun i => f {i} ≤ s.scale)).card

theorem analysisStep_exempt_counts {n : ℕ} (q : Parameters) (k : ℕ) (hv : q.variant = .exempt)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n)
    (hp : q.p ≤ times i) (hM : 0 ≤ s.1.scale) (hs : ExemptCountInvariant q k f s.1) :
    ExemptCountInvariant q k f (analysisStep q k f times coins s i).1 := by
  have hcurrent : (analysisObservation f i).current = i := rfl
  by_cases hc : s.1.accepted.card < k
  · simp only [analysisStep, hc, ite_true]
    by_cases hT : q.T < (times i-q.p)/(1-q.p)
    · simpa only [stepAt, not_lt.mpr hp, ite_false, hT, ite_true] using hs
    · by_cases ha : eligible q k (analysisObservation f i) s.1 ((times i-q.p)/(1-q.p)) ∧
          coins i ≤ Real.exp (-exposure q k (analysisObservation f i) ⟨fun _ => 0,s.1,s.2⟩ ((times i-q.p)/(1-q.p)))
      · have hnmem : i ∉ s.1.accepted := by
          intro hi
          have hel := ha.1.2
          simp only [analysisObservation_value, hcurrent, insert_eq_of_mem hi, sub_self] at hel
          split_ifs at hel
          · linarith
          · exact not_lt_of_ge (tailPrice_nonnegative q k s.1.scale _ s.1.count hM) hel
        have ho : Consistent (analysisObservation f i) f := by
          constructor
          · exact mem_univ i
          · intro A hA; exact analysisObservation_value f i A
        by_cases hnormal : f {i} ≤ s.1.scale
        · have he : ¬ isExempt q (analysisObservation f i) s.1 := by
            simp only [isExempt, analysisObservation_value]
            exact fun h => (not_lt_of_ge hnormal) h.2
          have hcount : s.1.count < k-q.m := by
            by_contra hh
            exact normal_ineligible q k f hn hf _ s.1 ho (subset_univ _) hM hnormal
              _ (le_of_not_gt hT) (by omega) ha.1
          simp only [stepAt, not_lt.mpr hp, ite_false, hT, ha, ite_true, he,
            and_self, ExemptCountInvariant, hcurrent]
          constructor
          · omega
          · simp [filter_insert, hnormal, hnmem, hs.2]
        · have he : isExempt q (analysisObservation f i) s.1 := by
            exact ⟨hv, by simpa only [analysisObservation_value, hcurrent] using lt_of_not_ge hnormal⟩
          simpa only [stepAt, not_lt.mpr hp, ite_false, hT, ha, ite_true, he,
            and_self, ExemptCountInvariant, hcurrent, Nat.add_zero, filter_insert, hnormal, ite_false] using hs
      · simpa only [stepAt, not_lt.mpr hp, ite_false, hT, ha] using hs
  · simpa only [analysisStep, hc, ite_false] using hs

theorem analysisRunList_exempt_counts {n : ℕ} (q : Parameters) (k : ℕ) (hv : q.variant = .exempt)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (times coins : Fin n → ℝ) (l : List (Fin n)) (hpost : ∀ i ∈ l, q.p ≤ times i) :
    ExemptCountInvariant q k f (analysisRunList q k f M times coins l).1 := by
  have hfold (s : AnalysisCore n) (hsM : 0 ≤ s.1.scale) (hs : ExemptCountInvariant q k f s.1)
      (l : List (Fin n)) (hl : ∀ i ∈ l, q.p ≤ times i) :
      ExemptCountInvariant q k f (l.foldl (analysisStep q k f times coins) s).1 := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih =>
      apply ih
      · exact analysisStep_scale_nonnegative q k f times coins s i hsM
      · exact analysisStep_exempt_counts q k hv f hf hn times coins s i (hl i (by simp)) hsM hs
      · intro j hj; exact hl j (by simp [hj])
  exact hfold (analysisInitial (n := n) M) hM (by
    constructor
    · exact Nat.zero_le _
    · change 0 = ((∅ : Finset (Fin n)).filter (fun i => f {i} ≤ M)).card
      rw [Finset.filter_empty, Finset.card_empty]) l hpost

/-- Reaching the hard cap in the exempt variant requires at least m accepted
exceptional items. This is the deterministic prerequisite of `ek:lem-exempt`. -/
theorem exempt_cap_requires_exceptions {n : ℕ} (q : Parameters) (k : ℕ) (hm : q.m ≤ k)
    (f : Objective n) (s : Snapshot n) (hs : ExemptCountInvariant q k f s)
    (hcap : k ≤ s.accepted.card) :
    q.m ≤ (s.accepted.filter (fun i => s.scale < f {i})).card := by
  have h := card_filter_add_card_filter_not (s := s.accepted) (fun i => f {i} ≤ s.scale)
  simp only [not_le] at h
  rw [← hs.2] at h
  have hbound := hs.1
  omega

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformCounts -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- In the uniform variant the counter is exactly the accepted cardinality. -/
theorem analysisStep_uniform_count {n : ℕ} (q : Parameters) (k : ℕ) (hv : q.variant = .uniform)
    (f : Objective n) (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n)
    (hp : q.p ≤ times i) (hM : 0 ≤ s.1.scale) (hs : s.1.count = s.1.accepted.card) :
    (analysisStep q k f times coins s i).1.count = (analysisStep q k f times coins s i).1.accepted.card := by
  have hcurrent : (analysisObservation f i).current = i := rfl
  have he : ¬ isExempt q (analysisObservation f i) s.1 := by simp [isExempt, hv]
  by_cases hc : s.1.accepted.card < k
  · simp only [analysisStep, hc, ite_true]
    by_cases hT : q.T < (times i-q.p)/(1-q.p)
    · simpa only [stepAt, not_lt.mpr hp, ite_false, hT, ite_true] using hs
    · by_cases ha : eligible q k (analysisObservation f i) s.1 ((times i-q.p)/(1-q.p)) ∧
          coins i ≤ Real.exp (-exposure q k (analysisObservation f i) ⟨fun _ => 0,s.1,s.2⟩ ((times i-q.p)/(1-q.p)))
      · have hnmem : i ∉ s.1.accepted := by
          intro hi
          have hel := ha.1.2
          simp only [he, ite_false, analysisObservation_value, hcurrent, insert_eq_of_mem hi, sub_self] at hel
          exact not_lt_of_ge (tailPrice_nonnegative q k s.1.scale _ s.1.count hM) hel
        simp only [stepAt, not_lt.mpr hp, ite_false, hT, ha, and_self, ite_true, he, hcurrent,
          card_insert_of_notMem hnmem, hs]
      · simpa only [stepAt, not_lt.mpr hp, ite_false, hT, ha] using hs
  · simpa only [analysisStep, hc, ite_false] using hs

theorem analysisRunList_uniform_count {n : ℕ} (q : Parameters) (k : ℕ) (hv : q.variant = .uniform)
    (f : Objective n) (M : ℝ) (hM : 0 ≤ M) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, q.p ≤ times i) :
    (analysisRunList q k f M times coins l).1.count =
      (analysisRunList q k f M times coins l).1.accepted.card := by
  have hfold (s : AnalysisCore n) (hsM : 0 ≤ s.1.scale) (hs : s.1.count = s.1.accepted.card)
      (l : List (Fin n)) (hl : ∀ i ∈ l, q.p ≤ times i) :
      (l.foldl (analysisStep q k f times coins) s).1.count =
        (l.foldl (analysisStep q k f times coins) s).1.accepted.card := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih =>
      exact ih _ (analysisStep_scale_nonnegative q k f times coins s i hsM)
        (analysisStep_uniform_count q k hv f times coins s i (hl i (by simp)) hsM hs)
        (fun j hj => hl j (by simp [hj]))
  exact hfold (analysisInitial (n := n) M) hM rfl l hpost

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Residual -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem postAnalysisBefore_subset {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (u : ℝ) (seed : PricingSeed n) :
    (postAnalysisBefore q k f M S u seed).1.accepted ⊆ S := by
  intro i hi
  have h := analysisRunList_accepted_subset q k f M (postTimes q seed.1) seed.2 _ hi
  exact (mem_timedArrivals S (postTimes q seed.1) i).mp
    (List.mem_of_mem_filter (List.mem_toFinset.mp h))

theorem post_inclusion_bound_all {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (∫ seed, if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0 ∂pricingLaw n)
      ≤ 1-Real.exp (-u) := by
  by_cases hi : i ∈ S
  · exact post_inclusion_bound q k hq f M S i hi u hu0 hu1 huT
  · have hzero : (fun seed => if i ∈ (postAnalysisBefore q k f M S u seed).1.accepted then (1 : ℝ) else 0) =
        (fun _ : PricingSeed n => (0 : ℝ)) := by
      funext seed
      exact if_neg (fun h => hi (postAnalysisBefore_subset q k f M S u seed h))
    rw [hzero, integral_zero]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0))

/-- The random-set residual estimate in Lemma 4.3, for the executed prefix. -/
theorem post_residual_bound {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n)
    (hf : Submodular f) (M : ℝ) (S O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (huT : u ≤ q.T) :
    (μ+(1-μ)*Real.exp (-u))*f O ≤
      ∫ seed, f (O ∪ (postAnalysisBefore q k f M S u seed).1.accepted) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have h := measure_union_monotonicity_bound (pricingLaw n)
    (fun seed => (postAnalysisBefore q k f M S u seed).1.accepted)
    (measurable_postAnalysisBefore q k f M S u).current.accepted f hf O μ hμ
    (1-Real.exp (-u))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)))
    (fun i => post_inclusion_bound_all q k hq f M S i u hu0 hu1 huT)
  simpa only [sub_sub_cancel] using h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.AcceptanceRanks -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def arrivalEnumeration {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ) :
    Fin S.card → Fin n := fun j => (timedArrivals S times).get
      ⟨j.val, by simpa [timedArrivals] using j.isLt⟩

theorem arrivalEnumeration_mem {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ) (j : Fin S.card) :
    arrivalEnumeration S times j ∈ S :=
  (mem_timedArrivals S times _).mp (List.get_mem _ _)

theorem arrivalEnumeration_injective {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ) :
    Function.Injective (arrivalEnumeration S times) := by
  intro i j hij
  have h := (List.nodup_iff_injective_get.mp (timedArrivals_nodup S times)) hij
  exact Fin.ext (congrArg (fun a : Fin (timedArrivals S times).length => a.val) h)

theorem arrivalEnumeration_surjective {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ)
    (i : Fin n) (hi : i ∈ S) : ∃ j, arrivalEnumeration S times j = i := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((mem_timedArrivals S times i).mpr hi)
  refine ⟨⟨j.val, by simpa [timedArrivals] using j.isLt⟩, ?_⟩
  exact hj

theorem arrivalEnumeration_strictMono {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ)
    (hinj : Function.Injective times) : StrictMono (times ∘ arrivalEnumeration S times) := by
  intro i j hij
  have hle := (List.pairwise_iff_get.mp (timedArrivals_sorted S times))
    ⟨i.val, by simpa [timedArrivals] using i.isLt⟩
    ⟨j.val, by simpa [timedArrivals] using j.isLt⟩ hij
  apply lt_of_le_of_ne hle
  intro heq
  exact (ne_of_lt hij) (arrivalEnumeration_injective S times (hinj heq))

/-- The chronological rank of an accepted item is the number of accepted
items with earlier timestamps. -/
theorem arrivalEnumeration_card_before {n : ℕ} (S : Finset (Fin n)) (times : Fin n → ℝ)
    (hinj : Function.Injective times) (j : Fin S.card) :
    (S.filter (fun i => times i < times (arrivalEnumeration S times j))).card = j.val := by
  have hmono := arrivalEnumeration_strictMono S times hinj
  have hcard : (Iio j).card = (S.filter (fun i => times i < times (arrivalEnumeration S times j))).card := by
    apply card_bij (fun i _ => arrivalEnumeration S times i)
    · intro i hi
      exact mem_filter.mpr ⟨arrivalEnumeration_mem S times i, hmono (mem_Iio.mp hi)⟩
    · intro i hi a ha hia
      exact arrivalEnumeration_injective S times hia
    · intro i hi
      obtain ⟨a, ha⟩ := arrivalEnumeration_surjective S times i (mem_filter.mp hi).1
      refine ⟨a, ?_, ha⟩
      apply mem_Iio.mpr
      apply hmono.lt_iff_lt.mp
      simpa only [Function.comp_def, ha] using (mem_filter.mp hi).2
  rw [Fin.card_Iio] at hcard
  exact hcard.symm

/-- Accepted sets at earlier prefixes are obtained by filtering the accepted
set at a later prefix, even with cap freezing. -/
theorem post_prefix_accepted_filter {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (u v : ℝ) (huv : u ≤ v) :
    ((postAnalysisBefore q k f M S v seed).1.accepted.filter (fun i => seed.1 i < u)) =
      (postAnalysisBefore q k f M S u seed).1.accepted := by
  have hinj' : Function.Injective (postTimes q seed.1) :=
    (postRawTime_strictMono q hq).injective.comp hinj
  ext i
  by_cases hi : i ∈ S
  · have hv := analysisBefore_membership_iff q k f M (postTimes q seed.1) seed.2 S i hi hinj' (postRawTime q v)
    have hu := analysisBefore_membership_iff q k f M (postTimes q seed.1) seed.2 S i hi hinj' (postRawTime q u)
    rw [mem_filter]
    unfold postAnalysisBefore
    rw [hv, hu]
    simp only [postTimes, (postRawTime_strictMono q hq).lt_iff_lt]
    constructor
    · intro h; exact ⟨h.2, h.1.2⟩
    · intro h; exact ⟨⟨h.1.trans_le huv, h.2⟩, h.1⟩
  · have hnu : i ∉ (postAnalysisBefore q k f M S u seed).1.accepted :=
      fun h => hi (postAnalysisBefore_subset q k f M S u seed h)
    have hnv : i ∉ (postAnalysisBefore q k f M S v seed).1.accepted :=
      fun h => hi (postAnalysisBefore_subset q k f M S v seed h)
    simp [hnu, hnv]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformTrace -/
section
/-! The deterministic last-normal-acceptance argument in `ek:lem-cox`.
The theorem is stated for a chronological acceptance trace; a separate bridge
must show that the actual execution supplies this trace and its release tests. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem normal_release_inside_window (q : Parameters) (k d : ℕ) (hd : 1 ≤ d)
    (hdc : d ≤ k-q.m) (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) (hrt : r ≤ t)
    (hrel : q.T-release k d < r) : t-window q k d t < r := by
  have hd0 : d ≠ 0 := by omega
  simp only [window, hd0, hdc, ite_false, ite_true, min_def, max_def]
  split_ifs <;> linarith

/-- A full uniform acceptance trace crosses one of the exceptional-arrival
windows. The last normal acceptance supplies the window; if none exists,
all k acceptances are exceptional. -/
theorem uniform_acceptance_trace_crossing (q : Parameters) (k : ℕ) (hm : q.m ≤ k)
    (t : ℝ) (ht : 0 ≤ t) (times : Fin k → ℝ) (exceptional : Fin k → Bool)
    (hsort : Monotone times) (htimes : ∀ i, 0 < times i ∧ times i ≤ t)
    (hnormal : ∀ i, exceptional i = false →
      i.val < k-q.m ∧ q.T-release k (k-q.m-i.val) < times i) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k-q.m+1 ∧ barrier q k d ≤
      (univ.filter (fun i => exceptional i = true ∧ t-window q k d t < times i ∧ times i ≤ t)).card := by
  let N := univ.filter (fun i : Fin k => exceptional i = false)
  by_cases hN : N.Nonempty
  · let j := N.max' hN
    have hj : j ∈ N := max'_mem N hN
    have hjnormal : exceptional j = false := (mem_filter.mp hj).2
    have hjrel := hnormal j hjnormal
    let d := k-q.m-j.val
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hdc : d ≤ k-q.m := Nat.sub_le _ _
    refine ⟨d, hd, by omega, ?_⟩
    have hsub : Ioi j ⊆ univ.filter (fun i => exceptional i = true ∧
        t-window q k d t < times i ∧ times i ≤ t) := by
      intro i hi
      have hji : j < i := mem_Ioi.mp hi
      have hei : exceptional i = true := by
        cases hei : exceptional i with
        | true => rfl
        | false =>
          have hiN : i ∈ N := mem_filter.mpr ⟨mem_univ _, hei⟩
          have hij := le_max' N i hiN
          exact False.elim ((not_le_of_gt hji) hij)
      have htime : t-window q k d t < times i :=
        (normal_release_inside_window q k d hd hdc t (times j) ht (htimes j).1 (htimes j).2 hjrel.2).trans_le
          (hsort hji.le)
      exact mem_filter.mpr ⟨mem_univ _, hei, htime, (htimes i).2⟩
    have hcard := card_le_card hsub
    rw [Fin.card_Ioi] at hcard
    have hb : barrier q k d = k-1-j.val := by
      simp only [barrier, hdc, ite_true]
      dsimp [d]
      omega
    rw [hb]
    exact hcard
  · have hall : ∀ i : Fin k, exceptional i = true := by
      intro i
      cases hei : exceptional i with
      | true => rfl
      | false => exact False.elim (hN ⟨i, mem_filter.mpr ⟨mem_univ i, hei⟩⟩)
    refine ⟨k-q.m+1, by omega, le_rfl, ?_⟩
    have hdc : ¬ k-q.m+1 ≤ k-q.m := by omega
    have hd0 : k-q.m+1 ≠ 0 := by omega
    simp only [barrier, window, hdc, hd0, ite_false, sub_self, hall, true_and]
    have hf : univ.filter (fun i : Fin k => 0 < times i ∧ times i ≤ t) = univ := by
      apply filter_eq_self.mpr
      intro i hi
      exact htimes i
    rw [hf, card_univ, Fintype.card_fin]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptExposure -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Every retained snapshot has the fixed scale and an accepted subset of the
current accepted set. -/
def PostHistoryInvariant {n : ℕ} (M : ℝ) (s : AnalysisCore n) : Prop :=
  s.1.scale = M ∧ ∀ e ∈ s.2, e.2.scale = M ∧ e.2.accepted ⊆ s.1.accepted

theorem analysisStep_post_history {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n)
    (hp : q.p ≤ times i) (hs : PostHistoryInvariant M s) :
    PostHistoryInvariant M (analysisStep q k f times coins s i) := by
  unfold analysisStep
  split
  · unfold stepAt
    rw [if_neg (not_lt.mpr hp)]
    dsimp only
    split
    · exact hs
    · split
      · refine ⟨hs.1, ?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hs.1, subset_rfl⟩
        · exact ⟨(hs.2 e he).1, (hs.2 e he).2.trans (subset_insert _ _)⟩
      · exact hs
  · exact hs

theorem analysisRunList_post_history {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, q.p ≤ times i) :
    PostHistoryInvariant M (analysisRunList q k f M times coins l) := by
  have hfold (s : AnalysisCore n) (hs : PostHistoryInvariant M s) (l : List (Fin n))
      (hl : ∀ i ∈ l, q.p ≤ times i) :
      PostHistoryInvariant M (l.foldl (analysisStep q k f times coins) s) := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih =>
      exact ih _ (analysisStep_post_history q k f M times coins s i (hl i (by simp)) hs)
        (fun j hj => hl j (by simp [hj]))
  apply hfold (analysisInitial (n := n) M) _ l hpost
  simp [PostHistoryInvariant, analysisInitial]

theorem post_history_snapshot {n : ℕ} (M : ℝ) (s : AnalysisCore n)
    (hs : PostHistoryInvariant M s) (u : ℝ) :
    (analysisSnapshot s u).scale = M ∧ (analysisSnapshot s u).accepted ⊆ s.1.accepted := by
  have hscale (l : List (ℝ × Snapshot n)) (hl : ∀ e ∈ l, e.2.scale = M) :
      ((l.find? (fun e => e.1 ≤ u)).getD (0,s.1)).2.scale = M := by
    induction l with
    | nil => exact hs.1
    | cons e l ih =>
      by_cases he : e.1 ≤ u
      · simpa [he] using hl e (by simp)
      · simpa [he] using ih (fun e he => hl e (by simp [he]))
  exact ⟨hscale s.2 (fun e he => (hs.2 e he).1),
    snapshot_observed ⟨fun _ => 0,s.1,s.2⟩ s.1.accepted subset_rfl (fun e he => (hs.2 e he).2) u⟩

/-- An eligible exempt item was eligible throughout its preceding history.
Submodularity and irrevocability force its exposure to equal elapsed time. -/
theorem exempt_exposure_eq_time {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (hf : Submodular f) (M : ℝ) (s : AnalysisCore n) (hs : PostHistoryInvariant M s)
    (i : Fin n) (t : ℝ) (he : isExempt q (analysisObservation f i) s.1)
    (hel : eligible q k (analysisObservation f i) s.1 t) :
    analysisExposure q k (analysisObservation f i) s t = t := by
  have hcurrent : (analysisObservation f i).current = i := rfl
  have hpos : 0 < f (insert i s.1.accepted)-f s.1.accepted := by
    simpa only [eligible, he, ite_true, analysisObservation_value, hcurrent] using hel.2
  have hnmem : i ∉ s.1.accepted := by
    intro hi
    simpa only [insert_eq_of_mem hi, sub_self, lt_self_iff_false] using hpos
  have hall (u : ℝ) : eligible q k (analysisObservation f i) (analysisSnapshot s u) u := by
    have hh := post_history_snapshot M s hs u
    have hex : isExempt q (analysisObservation f i) (analysisSnapshot s u) := by
      rcases he with ⟨hv, he⟩
      refine ⟨hv, ?_⟩
      rw [hh.1, ← hs.1]
      exact he
    have hm := diminishing_returns hf hh.2 hnmem
    refine ⟨(card_le_card hh.2).trans_lt hel.1, ?_⟩
    simp only [hex, ite_true, analysisObservation_value, hcurrent]
    exact lt_of_lt_of_le hpos hm
  unfold analysisExposure exposure
  simp only [show ∀ u, eligible q k (analysisObservation f i) (snapshot ⟨fun _ => 0,s.1,s.2⟩ u) u from hall,
    ite_true, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Every accepted exempt item passes the independent thinning test used in
`ek:lem-exempt`. The history invariant is proved for all post-sample runs. -/
theorem exempt_acceptance_coin_bound {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (hf : Submodular f) (M : ℝ) (s : AnalysisCore n) (hs : PostHistoryInvariant M s)
    (i : Fin n) (raw coin : ℝ) (he : isExempt q (analysisObservation f i) s.1)
    (ha : (stepAt q k raw coin s.1 s.2 (analysisObservation f i)).2 = true) :
    coin ≤ Real.exp (-((raw-q.p)/(1-q.p))) := by
  have h := (stepAt_true_iff q k raw coin s.1 s.2 (analysisObservation f i)).mp ha
  have ht := exempt_exposure_eq_time q k f hf M s hs i _ he h.2.2.1
  change exposure q k (analysisObservation f i) ⟨fun _ => 0,s.1,s.2⟩ _ = _ at ht
  rw [ht] at h
  exact h.2.2.2

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ActualUniformTrace -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem analysisStep_cap {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) (hs : s.1.accepted.card ≤ k) :
    (analysisStep q k f times coins s i).1.accepted.card ≤ k := by
  unfold analysisStep
  split_ifs with hc
  · rw [stepAt_accepted q k (analysisObservation f i) s (times i) (coins i)]
    split
    · exact (card_insert_le _ _).trans (by omega)
    · exact hs
  · exact hs

theorem analysisRunList_cap {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n)) :
    (analysisRunList q k f M times coins l).1.accepted.card ≤ k := by
  have hfold (s : AnalysisCore n) (hs : s.1.accepted.card ≤ k) (l : List (Fin n)) :
      (l.foldl (analysisStep q k f times coins) s).1.accepted.card ≤ k := by
    induction l generalizing s with
    | nil => exact hs
    | cons i l ih => exact ih _ (analysisStep_cap q k f times coins s i hs)
  exact hfold (analysisInitial (n := n) M) (by simp [analysisInitial]) l

/-- The actual uniform capped execution satisfies the paper's deterministic
union of exceptional-arrival crossing events. The probability/recursion
identification of this union is separate. -/
theorem post_uniform_cap_crossing_windows {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hm : q.m ≤ k) (hv : q.variant = .uniform) (hq : q.p < 1)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (seed : PricingSeed n) (hinj : Function.Injective seed.1)
    (hpos : ∀ i, 0 < seed.1 i) (t : ℝ) (ht : 0 ≤ t)
    (hcap : k ≤ (postAnalysisBefore q k f M S t seed).1.accepted.card) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ k-q.m+1 ∧ barrier q k d ≤
      (S.filter (fun i => M < f {i} ∧ t-window q k d t < seed.1 i ∧ seed.1 i ≤ t)).card := by
  let A := (postAnalysisBefore q k f M S t seed).1.accepted
  have hAcard : A.card = k := le_antisymm
    (analysisRunList_cap q k f M (postTimes q seed.1) seed.2 _) hcap
  let e : Fin k → Fin n := fun j => arrivalEnumeration A seed.1 (Fin.cast hAcard.symm j)
  have heinj : Function.Injective e := (arrivalEnumeration_injective A seed.1).comp (Fin.cast_injective _)
  have heA (j : Fin k) : e j ∈ A := arrivalEnumeration_mem A seed.1 _
  have hiS (j : Fin k) : e j ∈ S := postAnalysisBefore_subset q k f M S t seed (heA j)
  have hinj' : Function.Injective (postTimes q seed.1) := (postRawTime_strictMono q hq).injective.comp hinj
  have hmem (j : Fin k) := (analysisBefore_membership_iff q k f M (postTimes q seed.1) seed.2 S
    (e j) (hiS j) hinj' (postRawTime q t)).mp (heA j)
  have htimes (j : Fin k) : 0 < seed.1 (e j) ∧ seed.1 (e j) ≤ t := by
    exact ⟨hpos _, ((postRawTime_strictMono q hq).lt_iff_lt.mp (hmem j).1).le⟩
  have hsort : Monotone (fun j => seed.1 (e j)) := by
    intro i j hij
    exact (arrivalEnumeration_strictMono A seed.1 hinj).monotone hij
  have hnormal (j : Fin k) (hj : decide (M < f {e j}) = false) :
      j.val < k-q.m ∧ q.T-release k (k-q.m-j.val) < seed.1 (e j) := by
    let s := postAnalysisBefore q k f M S (seed.1 (e j)) seed
    have hhist : PostHistoryInvariant M s := analysisRunList_post_history q k f M (postTimes q seed.1) seed.2 _
      (fun i _ => postRawTime_ge_sample q hq _ (hpos i).le)
    have hcount := analysisRunList_uniform_count q k hv f M hM (postTimes q seed.1) seed.2
      ((timedArrivals S (postTimes q seed.1)).filter (fun i => postTimes q seed.1 i < postRawTime q (seed.1 (e j))))
      (fun i _ => postRawTime_ge_sample q hq _ (hpos i).le)
    have hbefore := post_prefix_accepted_filter q k hq f M S seed hinj (seed.1 (e j)) t (htimes j).2
    have hrank := arrivalEnumeration_card_before A seed.1 hinj (Fin.cast hAcard.symm j)
    have hsj : s.1.count = j.val := by
      change s.1.count = s.1.accepted.card at hcount
      rw [hcount, ← hbefore]
      exact hrank
    have ha := (stepAt_true_iff q k (postTimes q seed.1 (e j)) (seed.2 (e j)) s.1 s.2
      (analysisObservation f (e j))).mp (hmem j).2
    have ho : Consistent (analysisObservation f (e j)) f :=
      ⟨mem_univ _, fun B hB => analysisObservation_value f (e j) B⟩
    have hnorm : f {(analysisObservation f (e j)).current} ≤ s.1.scale := by
      change f {e j} ≤ s.1.scale
      rw [hhist.1]
      exact le_of_not_gt (of_decide_eq_false hj)
    have h := normal_eligible_release q k hk f hn hf _ s.1 ho (subset_univ _)
      (by rw [hhist.1]; exact hM) hnorm _ ha.2.1 ha.2.2.1
    simpa only [hsj, postTimes, postRawTime_rescale q hq] using h
  obtain ⟨d, hd, hdc, hcross⟩ := uniform_acceptance_trace_crossing q k hm t ht
    (fun j => seed.1 (e j)) (fun j => decide (M < f {e j})) hsort htimes hnormal
  refine ⟨d, hd, hdc, hcross.trans ?_⟩
  apply card_le_card_of_injOn e
  · intro j hj
    have h := mem_filter.mp hj
    exact mem_filter.mpr ⟨hiS j, of_decide_eq_true h.2.1, h.2.2⟩
  · intro i hi j hj hij
    exact heinj hij

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.SampleExecution -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset MeasureTheory
open scoped Classical

/-- The initial sample is exactly an initial-scale update, followed by the
capped active-set execution. -/
theorem analysis_sample_decomposition {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (f : Objective n) (times coins : Fin n → ℝ)
    (hinj : Function.Injective times) :
    let S₀ := univ.filter (fun i => times i < q.p)
    analysisActiveRun q k f 0 times coins univ =
      analysisActiveRun q k f (sampleScale f S₀) times coins (univ \ S₀) := by
  let S₀ := univ.filter (fun i => times i < q.p)
  let l := timedArrivals univ times
  let pre := l.filter (fun i => times i < q.p)
  let post := l.filter (fun i => q.p ≤ times i)
  have hpart : pre++post = l := sorted_filter_partition_lt times l (timedArrivals_sorted univ times) _
  have hpre : ∀ i ∈ pre, times i < q.p := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hset : pre.toFinset = S₀ := by ext i; simp [pre,l,S₀]
  have hfold := analysisFold_sample q k hk f times coins pre hpre ∅
  simp only [sampleScale_empty, empty_union, hset] at hfold
  have hR : univ \ S₀ = univ.filter (fun i => q.p ≤ times i) := by
    ext i
    simp [S₀,not_lt]
  have hpost : timedArrivals (univ \ S₀) times = post := by
    rw [hR, timedArrivals_filter univ times hinj]
  change analysisRunList q k f 0 times coins l = analysisRunList q k f (sampleScale f S₀) times coins _
  rw [hpost, ← hpart]
  unfold analysisRunList
  rw [List.foldl_append, hfold]

theorem spliceTimes_sample_iff {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (hp : 0 < q.p) (hp1 : q.p < 1) (flags times : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ times i ∧ times i < 1) (i : Fin n) :
    spliceTimes (q.p) flags times i < q.p ↔ i ∈ sampleSet (q.p) flags := by
  unfold spliceTimes uniformSplice sampleSet
  simp only [mem_filter, mem_univ, true_and]
  split_ifs with hi
  · simp only [hi, iff_true]
    nlinarith [(ht i).2]
  · simp only [hi, iff_false]
    have hmul := mul_nonneg (sub_nonneg.mpr hp1.le) (ht i).1
    linarith

theorem spliceTimes_injective {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (hp : 0 < q.p) (hp1 : q.p < 1) (flags times : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ times i ∧ times i < 1) (hinj : Function.Injective times) :
    Function.Injective (spliceTimes (q.p) flags times) := by
  intro i j hij
  have hi := spliceTimes_sample_iff q k hk hp hp1 flags times ht i
  have hj := spliceTimes_sample_iff q k hk hp hp1 flags times ht j
  have hsame : flags i ≤ q.p ↔ flags j ≤ q.p := by
    rw [hij] at hi
    simpa only [sampleSet, mem_filter, mem_univ, true_and] using hi.symm.trans hj
  unfold spliceTimes uniformSplice at hij
  by_cases h : flags i ≤ q.p
  · rw [if_pos h, if_pos (hsame.mp h)] at hij
    exact hinj (mul_left_cancel₀ hp.ne' hij)
  · rw [if_neg h, if_neg (fun hj => h (hsame.mpr hj))] at hij
    apply hinj
    nlinarith

/-- Under the mixture representation, the actual capped run is exactly the
fixed-sample run already analyzed. -/
theorem splice_execution {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (hp : 0 < q.p) (hp1 : q.p < 1) (f : Objective n)
    (flags : Fin n → ℝ) (seed : PricingSeed n) (ht : ∀ i, 0 ≤ seed.1 i ∧ seed.1 i < 1)
    (hinj : Function.Injective seed.1) :
    let S₀ := sampleSet (q.p) flags
    analysisActiveRun q k f 0 (spliceSeed (q.p) flags seed).1 seed.2 univ =
      postAnalysisRun q k f (sampleScale f S₀) (univ \ S₀) seed := by
  have h := analysis_sample_decomposition q k hk f (spliceTimes (q.p) flags seed.1) seed.2
    (spliceTimes_injective q k hk hp hp1 flags seed.1 ht hinj)
  have hS : univ.filter (fun i => spliceTimes (q.p) flags seed.1 i < q.p) =
      sampleSet (q.p) flags := by
    ext i
    simp only [mem_filter, mem_univ, true_and, spliceTimes_sample_iff q k hk hp hp1 flags seed.1 ht i]
  dsimp only at h ⊢
  rw [hS] at h
  change analysisActiveRun q k f 0 (spliceTimes (q.p) flags seed.1) seed.2 univ = _
  rw [h]
  apply analysisActiveRun_eq_of_eqOn
  · intro i hi
    have hnot : ¬flags i ≤ q.p := by simpa [sampleSet] using (mem_sdiff.mp hi).2
    simp [spliceTimes, uniformSplice, hnot, postTimes, postRawTime]
  · intro i hi; rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.SampleHistory -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- Completed history agrees with the actual prefix even when the execution
contains the initial sampling phase. -/
theorem analysis_snapshot_with_sample {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (f : Objective n) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hsort : l.Pairwise (fun i j => times i ≤ times j)) (u : ℝ) (hu : 0 ≤ u) :
    analysisSnapshot (analysisRunList q k f 0 times coins l) u =
      (analysisRunList q k f 0 times coins (l.filter (fun i => times i ≤ postRawTime q u))).1 := by
  let pre := l.filter (fun i => times i < q.p)
  let post := l.filter (fun i => q.p ≤ times i)
  have hpart : pre ++ post = l := sorted_filter_partition_lt times l hsort q.p
  have hpre : ∀ i ∈ pre, times i < q.p := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hpost : ∀ i ∈ post, q.p ≤ times i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hfold := analysisFold_sample q k hk f times coins pre hpre ∅
  simp only [sampleScale_empty, empty_union] at hfold
  have hfull : analysisRunList q k f 0 times coins l =
      analysisRunList q k f (sampleScale f pre.toFinset) times coins post := by
    rw [← hpart]
    unfold analysisRunList
    rw [List.foldl_append, hfold]
  have hkeep : pre.filter (fun i => times i ≤ postRawTime q u) = pre := by
    apply List.filter_eq_self.mpr
    intro i hi
    exact decide_eq_true ((hpre i hi).le.trans (postRawTime_ge_sample q hq u hu))
  have hfiltered : analysisRunList q k f 0 times coins
      (l.filter (fun i => times i ≤ postRawTime q u)) =
      analysisRunList q k f (sampleScale f pre.toFinset) times coins
        (post.filter (fun i => times i ≤ postRawTime q u)) := by
    rw [← hpart, List.filter_append, hkeep]
    unfold analysisRunList
    rw [List.foldl_append, hfold]
  have hs : post.Pairwise (fun i j => (times i-q.p)/(1-q.p) ≤ (times j-q.p)/(1-q.p)) := by
    apply (hsort.filter _).imp
    intro i j hij
    exact div_le_div_of_nonneg_right (sub_le_sub_right hij _) (sub_nonneg.mpr hq.le)
  rw [hfull, hfiltered, analysisRunList_snapshot_filtered q k f _ times coins post u hu hpost hs]
  congr 2
  apply List.filter_congr
  intro i hi
  apply Bool.decide_congr
  rw [div_le_iff₀ (sub_pos.mpr hq)]
  unfold postRawTime
  constructor <;> intro h <;> nlinarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.SampleAverage -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

noncomputable def sampleRun {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (flags : Fin n → ℝ) (seed : PricingSeed n) : AnalysisCore n :=
  postAnalysisRun q k f (sampleScale f (sampleSet (q.p) flags)) (univ \ sampleSet (q.p) flags) seed

/-- Exact averaging over the initial sample, for every integrable statistic of
the implemented capped execution. -/
theorem sample_average {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (hp0 : 0 < q.p) (hp1 : q.p < 1) (f : Objective n) (H : AnalysisCore n → ℝ)
    (hH : Integrable (fun seed : PricingSeed n => H (analysisActiveRun q k f 0 seed.1 seed.2 univ)) (pricingLaw n)) :
    Integrable (fun flags => ∫ seed, H (sampleRun q k f flags seed) ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, H (sampleRun q k f flags seed) ∂pricingLaw n ∂uniformClocks n) =
      ∫ seed, H (analysisActiveRun q k f 0 seed.1 seed.2 univ) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  let F := fun seed : PricingSeed n => H (analysisActiveRun q k f 0 seed.1 seed.2 univ)
  have hp := spliceSeed_preserving n (q.p) hp0.le hp1.le
  have hi : Integrable (fun x : (Fin n → ℝ) × PricingSeed n => F (spliceSeed (q.p) x.1 x.2))
      ((uniformClocks n).prod (pricingLaw n)) := hp.integrable_comp_of_integrable hH
  have hinner (flags : Fin n → ℝ) :
      (∫ seed, F (spliceSeed (q.p) flags seed) ∂pricingLaw n) =
        ∫ seed, H (sampleRun q k f flags seed) ∂pricingLaw n := by
    apply integral_congr_ae
    filter_upwards [pricing_timestamps_good n, pricing_timestamps_interior n] with seed hs ht
    change H (analysisActiveRun q k f 0 (spliceSeed (q.p) flags seed).1 seed.2 univ) = _
    rw [splice_execution q k hk hp0 hp1 f flags seed ht hs.1]
    rfl
  constructor
  · have h := hi.integral_prod_left
    simp_rw [hinner] at h
    exact h
  · calc
      _ = ∫ flags, ∫ seed, F (spliceSeed (q.p) flags seed) ∂pricingLaw n ∂uniformClocks n := by
        simp_rw [hinner]
      _ = ∫ x, F (spliceSeed (q.p) x.1 x.2) ∂(uniformClocks n).prod (pricingLaw n) :=
        (integral_prod _ hi).symm
      _ = _ := preserving_integral hp F hH.aestronglyMeasurable

theorem output_eq_analysis {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (seed : PricingSeed n) :
    output q n k f seed = (analysisActiveRun q k f 0 seed.1 seed.2 univ).1.accepted := by
  have h := congrArg (fun s : AnalysisCore n => s.1.accepted)
    (runList_analysisCore q k f seed.1 seed.2 (timedArrivals univ seed.1))
  have hc := (runList_consistent q k f seed.1 seed.2 (timedArrivals univ seed.1)).1
  exact hc.symm.trans h

theorem sample_value_average {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp0 : 0 < q.p) (hp1 : q.p < 1) (f : Objective n) :
    Integrable (fun flags => ∫ seed, f (sampleRun q k f flags seed).1.accepted ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, f (sampleRun q k f flags seed).1.accepted ∂pricingLaw n ∂uniformClocks n) =
      value q n k f := by
  have hi := policy_admissible q n k f
  simp_rw [output_eq_analysis] at hi
  have h := sample_average q k hk hp0 hp1 f (fun s => f s.1.accepted) hi
  simpa only [value, output_eq_analysis] using h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExecutedHistory -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

theorem analysis_path_snapshot {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, q.p ≤ times i)
    (hsort : l.Pairwise (fun i j => times i ≤ times j)) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) (q.T)) :
    (pathAt (analysisStep q k f times coins) (fun i => traceTime q (times i)) (analysisInitial M) l u).1 =
      analysisSnapshot (analysisRunList q k f M times coins l) u := by
  have hsorted : l.Pairwise (fun i j => traceTime q (times i) ≤ traceTime q (times j)) :=
    hsort.imp (fun h => traceTime_mono q hq h)
  rw [pathAt_eq_fold_filter _ _ _ _ hsorted]
  have heq : l.filter (fun i => traceTime q (times i) ≤ u) =
      l.filter (fun i => (times i-q.p)/(1-q.p) ≤ u) := by
    apply List.filter_congr
    intro i hi
    simp only [traceTime, min_le_iff, max_le_iff, not_le.mpr hu.2, hu.1.le, false_or, true_and]
  rw [heq]
  symm
  apply analysisRunList_snapshot_filtered q k f M times coins l u hu.1.le hpost
  apply hsort.imp
  intro i j hij
  exact div_le_div_of_nonneg_right (sub_le_sub_right hij _) (sub_nonneg.mpr (hq).le)

theorem analysis_path_integral {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (times coins : Fin n → ℝ) (l : List (Fin n))
    (hpost : ∀ i ∈ l, q.p ≤ times i) (hsort : l.Pairwise (fun i j => times i ≤ times j))
    (H : Snapshot n → ℝ → ℝ) (hH : ∀ s, Continuous (H s)) :
    IntervalIntegrable (fun u => H (analysisSnapshot (analysisRunList q k f M times coins l) u) u) volume 0 (q.T) ∧
    pathIntegral (analysisStep q k f times coins) (fun i => traceTime q (times i)) (fun s u => H s.1 u)
      (q.T) (analysisInitial M) 0 l =
      ∫ u in 0..q.T, H (analysisSnapshot (analysisRunList q k f M times coins l) u) u := by
  have h := pathIntegral_eq_integral (analysisStep q k f times coins) (fun i => traceTime q (times i))
    (fun s u => H s.1 u) (fun s => hH s.1) (q.T) (analysisInitial M) 0 l hT
    (hsort.imp (fun hij => traceTime_mono q hq hij))
    (fun i hi => ⟨traceTime_nonnegative q hT (times i), traceTime_le_stop q (times i)⟩)
  have heq : (Set.Ioo (0 : ℝ) (q.T)).EqOn
      (fun u => H (pathAt (analysisStep q k f times coins) (fun i => traceTime q (times i)) (analysisInitial M) l u).1 u)
      (fun u => H (analysisSnapshot (analysisRunList q k f M times coins l) u) u) := by
    intro u hu
    dsimp only
    rw [analysis_path_snapshot q k hq f M times coins l hpost hsort u hu]
  exact ⟨h.1.congr_uIoo (by simpa only [Set.uIoo_of_le hT] using heq),
    h.2.trans (intervalIntegral.integral_congr_Ioo_of_le hT heq)⟩

/-- The completed historical integrand agrees almost everywhere in time with
the actual strict-prefix integrand. -/
theorem post_history_integrand_ae {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : Snapshot n → ℝ → ℝ) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 (q.T) →
      H (analysisSnapshot (postAnalysisRun q k f M S seed) u) u = H (postAnalysisBefore q k f M S u seed).1 u := by
  have ha : ∀ᵐ u : ℝ ∂volume, ∀ j, u ≠ seed.1 j :=
    Filter.eventually_all.mpr (fun j => volume.ae_ne (seed.1 j))
  filter_upwards [ha] with u hu hut
  rw [Set.uIoc_of_le hT] at hut
  rw [post_snapshot_before q k hq f M S seed hpos u hut.1.le (fun j _ => (hu j).symm)]

theorem post_history_integral {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : Snapshot n → ℝ → ℝ) :
    (∫ u in 0..q.T, H (analysisSnapshot (postAnalysisRun q k f M S seed) u) u) =
      ∫ u in 0..q.T, H (postAnalysisBefore q k f M S u seed).1 u :=
  intervalIntegral.integral_congr_ae (post_history_integrand_ae q k hq hT f M S seed hpos H)

theorem post_path_integrable {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (H : Snapshot n → ℝ → ℝ) (hH : ∀ q, Continuous (H q)) :
    IntervalIntegrable (fun u => H (postAnalysisBefore q k f M S u seed).1 u) volume 0 (q.T) := by
  have h := (analysis_path_integral q k hq hT f M (postTimes q seed.1) seed.2
    (timedArrivals S (postTimes q seed.1))
    (fun j _ => postRawTime_ge_sample q hq _ (hpos j)) (timedArrivals_sorted S _) H hH).1
  exact h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (post_history_integrand_ae q k hq hT f M S seed hpos H))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExecutedValue -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem priceWeight_integral (q : Parameters) (s t : ℝ) :
    (∫ u in s..t, priceWeight q u) = priceWeight q t - priceWeight q s := by
  have hd (u : ℝ) : HasDerivAt (priceWeight q) (priceWeight q u) u := by
    change HasDerivAt (fun x : ℝ => Real.exp (x-q.T)) (Real.exp (u-q.T)) u
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).sub_const q.T).exp
  have hc : Continuous (priceWeight q) := by unfold priceWeight; fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable s t)

noncomputable def valuePayment {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n) : ℝ :=
  priceWeight q (traceTime q (times i)) *
    (f (analysisStep q k f times coins s i).1.accepted - f s.1.accepted)

/-- Integration by parts is exact finite telescoping along the executed path. -/
theorem executed_value_trace {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (start : ℝ) (l : List (Fin n)) :
    foldPayments (analysisStep q k f times coins) (valuePayment q k f times coins) s l =
      f (l.foldl (analysisStep q k f times coins) s).1.accepted -
        priceWeight q start * f s.1.accepted -
        pathIntegral (analysisStep q k f times coins) (fun i => traceTime q (times i))
          (fun s u => priceWeight q u * f s.1.accepted) q.T s start l := by
  induction l generalizing s start with
  | nil =>
    simp only [foldPayments, List.foldl_nil, pathIntegral]
    rw [intervalIntegral.integral_mul_const, priceWeight_integral]
    simp only [priceWeight, sub_self, Real.exp_zero]
    ring
  | cons i l ih =>
    simp only [foldPayments, List.foldl_cons, pathIntegral, valuePayment,
      intervalIntegral.integral_mul_const, priceWeight_integral]
    rw [ih _ (traceTime q (times i))]
    ring

theorem foldPayments_sub {E Q : Type*} (step : Q → E → Q) (pay₁ pay₂ : Q → E → ℝ)
    (s : Q) (l : List E) :
    foldPayments step pay₁ s l - foldPayments step pay₂ s l =
      foldPayments step (fun s i => pay₁ s i - pay₂ s i) s l := by
  induction l generalizing s with
  | nil => simp [foldPayments]
  | cons i l ih => simp only [foldPayments]; rw [← ih]; ring

theorem step_net_payment {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (times coins : Fin n → ℝ) (s : AnalysisCore n) (i : Fin n)
    (hp : q.p ≤ times i) (ht0 : 0 ≤ (times i-q.p)/(1-q.p)) :
    valuePayment q k f times coins s i - pricePayment q k f times coins s i =
      priceWeight q ((times i-q.p)/(1-q.p)) * stepNetGain q k f s i (times i) (coins i) := by
  by_cases hT : (times i-q.p)/(1-q.p) ≤ q.T
  · have hclip : traceTime q (times i) = (times i-q.p)/(1-q.p) := by
      simp only [traceTime, max_eq_right ht0, min_eq_right hT]
    rw [stepNetGain_eq_gain_sub_price]
    unfold valuePayment pricePayment
    rw [hclip, analysisStep_accepted]
    split_ifs <;> ring
  · have ha : (stepAt q k (times i) (coins i) s.1 s.2 (analysisObservation f i)).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      exact hT ((stepAt_true_iff q k (times i) (coins i) s.1 s.2 _).mp h).2.1
    simp only [valuePayment, pricePayment, stepNetGain, analysisStep_accepted, ha,
      Bool.false_eq_true, ite_false, sub_self, mul_zero]

/-- The difference of the two actual trace payments is precisely the sum of
the weighted per-item net gains used in the stochastic estimate. -/
theorem post_net_ledger {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ i, 0 ≤ seed.1 i) :
    foldPayments (analysisStep q k f (postTimes q seed.1) seed.2)
      (valuePayment q k f (postTimes q seed.1) seed.2) (analysisInitial M)
      (timedArrivals S (postTimes q seed.1)) -
    foldPayments (analysisStep q k f (postTimes q seed.1) seed.2)
      (pricePayment q k f (postTimes q seed.1) seed.2) (analysisInitial M)
      (timedArrivals S (postTimes q seed.1)) = ∑ i ∈ S, postItemNetGain q k f M S i seed := by
  let l := timedArrivals S (postTimes q seed.1)
  have hs := list_strict_sorted_of_injective (postTimes q seed.1) (postTimes_injective q hq seed.1 hinj)
    l (timedArrivals_sorted S _) (timedArrivals_nodup S _)
  rw [foldPayments_sub, foldPayments_eq_prefix_sum _ _ (postTimes q seed.1) _ _ hs,
    nodup_map_sum _ (timedArrivals_nodup S _)]
  have hl : l.toFinset = S := by ext i; simp [l]
  change (∑ i ∈ l.toFinset, _) = _
  rw [hl]
  apply sum_congr rfl
  intro i hi
  have hp := step_net_payment q k f (postTimes q seed.1) seed.2
    (postAnalysisBefore q k f M S (seed.1 i) seed) i
    (postRawTime_ge_sample q hq _ (hpos i))
    (by simpa only [postTimes, postRawTime_rescale q hq] using hpos i)
  change valuePayment q k f (postTimes q seed.1) seed.2
      (postAnalysisBefore q k f M S (seed.1 i) seed) i -
    pricePayment q k f (postTimes q seed.1) seed.2
      (postAnalysisBefore q k f M S (seed.1 i) seed) i = _
  rw [hp]
  simp only [postTimes, postRawTime_rescale q hq]
  unfold postItemNetGain
  by_cases ht : seed.1 i ≤ q.T
  · simp only [hpos i, ht, and_self, ite_true]
  · have ha : (stepAt q k (postRawTime q (seed.1 i)) (seed.2 i)
        (postAnalysisBefore q k f M S (seed.1 i) seed).1
        (postAnalysisBefore q k f M S (seed.1 i) seed).2 (analysisObservation f i)).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hh := ((stepAt_true_iff q k _ _ _ _ _).mp h).2.1
      exact ht (by simpa only [postRawTime_rescale q hq] using hh)
    simp only [ht, and_false, ite_false, stepNetGain, ha, Bool.false_eq_true, mul_zero]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WeightedScore -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def postWeightedScore {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  if 0 ≤ x.2 ∧ x.2 ≤ q.T then
    priceWeight q x.2*score q k f (postAnalysisBefore q k f M S x.2 x.1).1 i x.2 else 0

theorem postWeightedScore_measurable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (postWeightedScore q k f M S i) := by
  have hs := (measurable_postAnalysisBefore_joint q k f M S).current.score q k f i measurable_snd
  have hw : Measurable (fun x : PricingSeed n × ℝ => priceWeight q x.2) :=
    (measurable_snd.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const)) (hw.mul hs) measurable_const

theorem postWeightedScore_bounds {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ postWeightedScore q k f M S i x ∧
      ‖postWeightedScore q k f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hscale : 0 ≤ (postAnalysisBefore q k f M S x.2 x.1).1.scale :=
    analysisFold_scale_nonnegative q k f (postTimes q x.1.1) x.1.2 (analysisInitial M) _ hM
  have hb := score_norm_bound q k f (postAnalysisBefore q k f M S x.2 x.1).1 hscale i x.2
  unfold postWeightedScore
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight q x.2 := (Real.exp_pos _).le
    have hw1 : priceWeight q x.2 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    refine ⟨mul_nonneg hw0 (score_nonnegative q k f _ i x.2), ?_⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · exact ⟨le_rfl, by simp; positivity⟩

theorem postWeightedScore_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (postWeightedScore q k f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (postWeightedScore_measurable q k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (postWeightedScore_bounds q k f M hM S i x).2)

/-- Time and execution expectation can be exchanged for the bounded weighted
score process. -/
theorem post_score_fubini {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (hT0 : 0 ≤ q.T) (hT1 : q.T ≤ 1) :
    (∫ seed, ∫ u, postWeightedScore q k f M S i (seed,u) ∂unitLaw ∂pricingLaw n) =
    ∫ u in 0..q.T, priceWeight q u*
      (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  rw [integral_integral_swap (f := fun seed u => postWeightedScore q k f M S i (seed,u))
    (postWeightedScore_integrable q k f M hM S i)]
  calc
    _ = ∫ u, if u ≤ q.T then priceWeight q u*
        (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) else 0 ∂unitLaw := by
      apply integral_congr_ae
      have ha : ∀ᵐ u ∂unitLaw, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
      filter_upwards [ha] with u hu
      by_cases h : u ≤ q.T
      · simp only [postWeightedScore, hu.1, h, and_self, ↓reduceIte, integral_const_mul]
      · simp only [postWeightedScore, h, and_false, ↓reduceIte, integral_zero]
    _ = _ := unit_integral_truncate _ _ hT0 hT1

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ArrivalNet -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- The arrival state after refreshing i is exactly the unchanged deleted
prefix at the fresh time. -/
theorem post_arrival_refresh_state {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ)
    (hinj : Function.Injective (refreshPricingSeed i seed pair).1) :
    postAnalysisBefore q k f M S pair.1 (refreshPricingSeed i seed pair) =
      postAnalysisBefore q k f M (S.erase i) pair.1 seed := by
  have h := analysisBefore_delete q k f M (postTimes q (refreshPricingSeed i seed pair).1)
    (refreshPricingSeed i seed pair).2 S i (postRawTime q pair.1)
    (postTimes_injective q hq _ hinj) (by simp [postTimes, refreshPricingSeed])
  change postAnalysisBefore q k f M S pair.1 (refreshPricingSeed i seed pair) =
    postAnalysisBefore q k f M (S.erase i) pair.1 (refreshPricingSeed i seed pair) at h
  rw [← postAnalysisBefore_deleted_update q k f M S seed i pair.1 pair.1 pair.2] at h
  exact h

noncomputable def deletedArrivalNet {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) : ℝ :=
  if 0 ≤ pair.1 ∧ pair.1 ≤ q.T then
    priceWeight q pair.1 * stepNetGain q k f (postAnalysisBefore q k f M (S.erase i) pair.1 seed) i
      (postRawTime q pair.1) pair.2 else 0

theorem postItemNetGain_refresh {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (fun pair => postItemNetGain q k f M S i (refreshPricingSeed i seed pair)) =ᵐ[unitLaw.prod unitLaw]
      deletedArrivalNet q k f M S i seed := by
  filter_upwards [refresh_timestamps_good i seed hinj hpos 0] with pair hp
  unfold postItemNetGain deletedArrivalNet
  simp only [refreshPricingSeed, Function.update_self]
  have h := post_arrival_refresh_state q k hq f M S i seed pair hp.1
  simp only [refreshPricingSeed] at h
  rw [h]


/-- The private-coin average is exactly the weighted deleted score. -/
theorem deletedArrivalNet_coin_integral {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) (u : ℝ) (hu0 : 0 ≤ u) (huT : u ≤ q.T) :
    (∫ coin, deletedArrivalNet q k f M S i seed (u,coin) ∂unitLaw) =
      priceWeight q u * (Real.exp (-analysisExposure q k (analysisObservation f i)
        (postAnalysisRun q k f M (S.erase i) seed) u) *
        score q k f (postAnalysisBefore q k f M (S.erase i) u seed).1 i u) := by
  simp only [deletedArrivalNet, hu0, huT, and_self, ite_true, integral_const_mul]
  rw [stepNetGain_coin_integral q k f _ i _
    (postRawTime_ge_sample q hq u hu0)
    (by simpa only [postRawTime_rescale q hq] using huT)
    (by simpa only [postRawTime_rescale q hq] using hu0), postRawTime_rescale q hq]
  rw [post_exposure_before q k hq f M (S.erase i) seed hpos _ u hu0]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.DeletedWeightedScore -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem measurable_postAnalysisRun {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) : MeasurableAnalysisCore (postAnalysisRun q k f M S) := by
  exact measurable_analysisActiveRun q k f M (fun seed => postTimes q seed.1) Prod.snd
    (postTimes_measurable q Prod.fst (fun i => (measurable_pi_apply i).comp measurable_fst))
    (fun i => (measurable_pi_apply i).comp measurable_snd) S

noncomputable def deletedWeightedScore {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) : ℝ :=
  Real.exp (-analysisExposure q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) x.1) x.2)*
    postWeightedScore q k f M (S.erase i) i x

theorem deletedWeightedScore_measurable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) : Measurable (deletedWeightedScore q k f M S i) := by
  have he := ((measurable_postAnalysisRun q k f M (S.erase i)).comp measurable_fst).exposure q k
    (analysisObservation f i) measurable_snd
  exact he.neg.exp.mul (postWeightedScore_measurable q k f M (S.erase i) i)

theorem deletedWeightedScore_bounds {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (x : PricingSeed n × ℝ) :
    0 ≤ deletedWeightedScore q k f M S i x ∧
      ‖deletedWeightedScore q k f M S i x‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hb := postWeightedScore_bounds q k f M hM (S.erase i) i x
  refine ⟨mul_nonneg (Real.exp_pos _).le hb.1, ?_⟩
  by_cases ht : 0 ≤ x.2 ∧ x.2 ≤ q.T
  · have he0 : 0 ≤ analysisExposure q k (analysisObservation f i) (postAnalysisRun q k f M (S.erase i) x.1) x.2 :=
      by
        rw [← historyEligibility_exposure]
        exact (booleanExposure_bounds _ (historyEligibility_measurable _ _ _ _) _ ht.1).1
    have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr he0)
    unfold deletedWeightedScore
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right he1 (norm_nonneg _)).trans (by simpa using hb.2)
  · simp only [deletedWeightedScore, postWeightedScore, ht, ↓reduceIte, mul_zero, norm_zero]
    positivity

theorem deletedWeightedScore_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (deletedWeightedScore q k f M S i) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (deletedWeightedScore_measurable q k f M S i).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (fun x => (deletedWeightedScore_bounds q k f M hM S i x).2)

theorem deletedWeightedScore_expectation {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT1 : q.T ≤ 1) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (u : ℝ) :
    (∫ seed, deletedWeightedScore q k f M S i (seed,u) ∂pricingLaw n) =
      ∫ seed, postWeightedScore q k f M S i (seed,u) ∂pricingLaw n := by
  by_cases ht : 0 ≤ u ∧ u ≤ q.T
  · have h := post_score_expectation q k hq f M hM S i hi u ht.1
      (ht.2.trans hT1) ht.2
    calc
      _ = priceWeight q u * (∫ seed, Real.exp (-analysisExposure q k (analysisObservation f i)
          (postAnalysisRun q k f M (S.erase i) seed) u)*
          score q k f (postAnalysisBefore q k f M (S.erase i) u seed).1 i u ∂pricingLaw n) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [deletedWeightedScore, postWeightedScore]
        rw [if_pos ht]
        ring
      _ = priceWeight q u * (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) :=
        congrArg (fun x : ℝ => priceWeight q u*x) h.symm
      _ = _ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with seed
        dsimp only [postWeightedScore]
        rw [if_pos ht]

  · simp only [deletedWeightedScore, postWeightedScore, ht, ↓reduceIte, mul_zero, integral_zero]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ArrivalIntegral -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem deletedArrivalNet_measurable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Measurable (deletedArrivalNet q k f M S i seed) := by
  have hq := (measurable_postAnalysisBefore_joint q k f M (S.erase i)).comp
    ((measurable_const (a := seed)).prodMk (measurable_fst : Measurable (fun x : ℝ × ℝ => x.1)))
  have hg := measurable_stepNetGain q k f _ hq i (fun x : ℝ × ℝ => postRawTime q x.1) Prod.snd
    (measurable_const.add (measurable_fst.const_mul _)) measurable_snd
  have hw : Measurable (fun x : ℝ × ℝ => priceWeight q x.1) := (measurable_fst.sub measurable_const).exp
  exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)) (hw.mul hg) measurable_const

theorem deletedArrivalNet_norm_bound {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (pair : ℝ × ℝ) :
    ‖deletedArrivalNet q k f M S i seed pair‖ ≤ 2*∑ A : Finset (Fin n), ‖f A‖ := by
  have hscale : 0 ≤ (postAnalysisBefore q k f M (S.erase i) pair.1 seed).1.scale :=
    analysisFold_scale_nonnegative q k f (postTimes q seed.1) seed.2 (analysisInitial M) _ hM
  have hb := stepNetGain_norm_bound q k f (postAnalysisBefore q k f M (S.erase i) pair.1 seed) hscale i
    (postRawTime q pair.1) pair.2
  unfold deletedArrivalNet
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight q pair.1 := (Real.exp_pos _).le
    have hw1 : priceWeight q pair.1 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans (by simpa using hb)
  · simp; positivity

theorem deletedArrivalNet_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) :
    Integrable (deletedArrivalNet q k f M S i seed) (unitLaw.prod unitLaw) := by
  apply Integrable.of_bound (deletedArrivalNet_measurable q k f M S i seed).aestronglyMeasurable
    (2*∑ A : Finset (Fin n), ‖f A‖)
  exact Filter.Eventually.of_forall (deletedArrivalNet_norm_bound q k f M hM S i seed)

/-- Fubini over the two refreshed coordinates yields the one-item weighted
net-gain comparison for each fixed background execution. -/
theorem deletedArrivalNet_integral_bound {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (seed : PricingSeed n) (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u, deletedWeightedScore q k f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, deletedArrivalNet q k f M S i seed pair ∂unitLaw.prod unitLaw := by
  have hg := deletedArrivalNet_integrable q k f M hM S i seed
  have hd : Integrable (fun u => deletedWeightedScore q k f M S i (seed,u)) unitLaw := by
    apply Integrable.of_bound
      ((deletedWeightedScore_measurable q k f M S i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2*∑ A : Finset (Fin n), ‖f A‖)
    exact Filter.Eventually.of_forall (fun u => (deletedWeightedScore_bounds q k f M hM S i (seed,u)).2)
  rw [integral_prod _ hg]
  apply integral_mono hd hg.integral_prod_left
  intro u
  by_cases hu : 0 ≤ u ∧ u ≤ q.T
  · have h := (deletedArrivalNet_coin_integral q k hq f M S i seed hpos u hu.1 hu.2).ge
    simpa [deletedWeightedScore, postWeightedScore, hu, mul_assoc, mul_comm, mul_left_comm] using h
  · simp only [deletedWeightedScore, postWeightedScore, deletedArrivalNet, hu, ↓reduceIte,
      mul_zero, integral_zero, le_refl]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.NetExpectation -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Lemma 4.2 for one actual item, with the paper's integrating factor. -/
theorem post_item_net_expectation {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT1 : q.T ≤ 1) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hT : 0 ≤ q.T) :
    (∫ u in 0..q.T, priceWeight q u*
      (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, postItemNetGain q k f M S i seed ∂pricingLaw n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    haveI := pricingLaw_probability (n+1)
    have hW := postWeightedScore_integrable q k f M hM S i
    have hD := deletedWeightedScore_integrable q k f M hM S i
    have hG := postItemNetGain_integrable q k f M hM S i
    have heq : (∫ seed, ∫ u, deletedWeightedScore q k f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1)) =
        ∫ seed, ∫ u, postWeightedScore q k f M S i (seed,u) ∂unitLaw ∂pricingLaw (n+1) := by
      rw [integral_integral_swap (f := fun seed u => deletedWeightedScore q k f M S i (seed,u)) hD,
        integral_integral_swap (f := fun seed u => postWeightedScore q k f M S i (seed,u)) hW]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (deletedWeightedScore_expectation q k hq hT1 f M hM S i hi)
    rw [← post_score_fubini q k f M hM S i hT hT1,
      ← heq, ← pricing_integral_refresh i _ hG]
    have hrefresh := (refreshPricingSeed_preserving i).integrable_comp_of_integrable hG
    apply integral_mono_ae hD.integral_prod_left hrefresh.integral_prod_left
    filter_upwards [pricing_timestamps_good (n+1)] with seed hs
    change (∫ u, deletedWeightedScore q k f M S i (seed,u) ∂unitLaw) ≤
      ∫ pair, postItemNetGain q k f M S i (refreshPricingSeed i seed pair) ∂unitLaw.prod unitLaw
    rw [integral_congr_ae (postItemNetGain_refresh q k hq f M S i seed hs.1 hs.2)]
    exact deletedArrivalNet_integral_bound q k hq f M hM S i seed hs.2

/-- Sum the one-item inequalities and discard only nonnegative gains. -/
theorem post_net_expectation_sum {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT1 : q.T ≤ 1) (f : Objective n)
    (M : ℝ) (hM : 0 ≤ M)
    (S O : Finset (Fin n)) (hO : O ⊆ S) (hT : 0 ≤ q.T) :
    (∑ i ∈ O, ∫ u in 0..q.T, priceWeight q u*
      (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n)) ≤
      ∫ seed, ∑ i ∈ S, postItemNetGain q k f M S i seed ∂pricingLaw n := by
  rw [integral_finset_sum _ (fun i hi => postItemNetGain_integrable q k f M hM S i)]
  calc
    _ ≤ ∑ i ∈ O, ∫ seed, postItemNetGain q k f M S i seed ∂pricingLaw n :=
      sum_le_sum (fun i hi => post_item_net_expectation q k hq hT1 f M hM S i (hO hi) hT)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hO (fun i hi hni =>
      integral_nonneg (fun seed => (postItemNetGain_bounds q k f M hM S i seed).1))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ValueLedger -/
section
/-! The pathwise value ledger in `ek:lem-ledger`, for the actual post-sample
execution and its cap indicator. Expectation and sample averaging are separate. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem tailPrice_continuous (q : Parameters) (k : ℕ) (M : ℝ) (j : ℕ) :
    Continuous (fun t => tailPrice q k M t j) := by
  have htail := (poissonTail_continuous (k-q.m-j)).comp
    (continuous_const.mul (continuous_const.sub continuous_id) :
      Continuous (fun t : ℝ => (k : ℝ)*(q.T-t)))
  exact (continuous_const.mul htail).div
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)) (fun t => (Real.exp_pos _).ne')

theorem score_continuous {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n)
    (s : Snapshot n) (i : Fin n) : Continuous (fun u => score q k f s i u) := by
  have hp := tailPrice_continuous q k s.scale s.count
  have hip : Continuous (fun u => itemPrice q k f s i u) := by
    unfold itemPrice
    split_ifs
    · exact continuous_const
    · exact hp
  unfold score
  split_ifs
  · exact (continuous_const.sub hip).max continuous_const
  · exact continuous_const

theorem pathPrice_continuous {n : ℕ} (q : Parameters) (k : ℕ) (s : AnalysisCore n) :
    Continuous (pathPrice q k s) := by
  have hw : Continuous (priceWeight q) := by unfold priceWeight; fun_prop
  unfold pathPrice
  split_ifs
  · exact hw.mul (tailPrice_continuous q k s.1.scale s.1.count)
  · exact continuous_const

theorem post_price_integral {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ i, 0 ≤ seed.1 i) :
    pathIntegral (analysisStep q k f (postTimes q seed.1) seed.2)
      (fun i => traceTime q (postTimes q seed.1 i)) (pathPrice q k) q.T
      (analysisInitial M) 0 (timedArrivals S (postTimes q seed.1)) =
      ∫ u in 0..q.T, pathPrice q k (postAnalysisBefore q k f M S u seed) u := by
  have h := (analysis_path_integral q k hq hT f M (postTimes q seed.1) seed.2
    (timedArrivals S (postTimes q seed.1))
    (fun i _ => postRawTime_ge_sample q hq _ (hpos i)) (timedArrivals_sorted S _)
    (fun s u => pathPrice q k (s,[]) u) (fun s => pathPrice_continuous q k (s,[]))).2
  exact h.trans (post_history_integral q k hq hT f M S seed hpos
    (fun s u => pathPrice q k (s,[]) u))

theorem post_gain_ledger {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ i, 0 ≤ seed.1 i) :
    foldPayments (analysisStep q k f (postTimes q seed.1) seed.2)
      (valuePayment q k f (postTimes q seed.1) seed.2) (analysisInitial M)
      (timedArrivals S (postTimes q seed.1)) =
      f (postAnalysisRun q k f M S seed).1.accepted - priceWeight q 0 * f ∅ -
        ∫ u in 0..q.T, priceWeight q u * f (postAnalysisBefore q k f M S u seed).1.accepted := by
  have h := (analysis_path_integral q k hq hT f M (postTimes q seed.1) seed.2
    (timedArrivals S (postTimes q seed.1))
    (fun i _ => postRawTime_ge_sample q hq _ (hpos i)) (timedArrivals_sorted S _)
    (fun s u => priceWeight q u * f s.accepted) (fun s => by unfold priceWeight; fun_prop)).2
  have heq := h.trans (post_history_integral q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * f s.accepted))
  rw [executed_value_trace q k f (postTimes q seed.1) seed.2 (analysisInitial M) 0, heq]
  rfl

/-- Full deterministic ledger before expectation. The displayed cap loss is
the actual prefix-cap indicator, not an abstract stopping-process hypothesis. -/
theorem post_value_ledger {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (hT : 0 ≤ q.T) (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (S B : Finset (Fin n)) (hB : B.card ≤ k)
    (seed : PricingSeed n) (hinj : Function.Injective seed.1) (hpos : ∀ i, 0 ≤ seed.1 i) :
    (∫ u in 0..q.T, priceWeight q u * f (B ∪ (postAnalysisBefore q k f M S u seed).1.accepted)) +
      (∑ i ∈ S, postItemNetGain q k f M S i seed) -
      (∫ u in 0..q.T, priceWeight q u * ∑ i ∈ B, score q k f (postAnalysisBefore q k f M S u seed).1 i u) -
      (∫ u in 0..q.T, priceWeight q u *
        (if (postAnalysisBefore q k f M S u seed).1.accepted.card < k then 0 else f B)) -
      M * cost q k ≤ f (postAnalysisRun q k f M S seed).1.accepted := by
  have hfi := post_path_integrable q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * f s.accepted) (fun s => by unfold priceWeight; fun_prop)
  have hpi := post_path_integrable q k hq hT f M S seed hpos
    (fun s u => pathPrice q k (s,[]) u) (fun s => pathPrice_continuous q k (s,[]))
  have hzi := post_path_integrable q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * ∑ i ∈ B, score q k f s i u) (fun s =>
      (show Continuous (priceWeight q) by unfold priceWeight; fun_prop).mul
        (continuous_finsetSum _ (fun i _ => score_continuous q k f s i)))
  have hli := post_path_integrable q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * (if s.accepted.card < k then 0 else f B))
    (fun s => (show Continuous (priceWeight q) by unfold priceWeight; fun_prop).mul continuous_const)
  have hui := post_path_integrable q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * f (B ∪ s.accepted)) (fun s => by unfold priceWeight; fun_prop)
  have hres := intervalIntegral.integral_mono_on hT hui
    (((hfi.add (hpi.const_mul k)).add hzi).add hli) (by
      intro u hu
      have hscale : 0 ≤ (postAnalysisBefore q k f M S u seed).1.scale :=
        analysisFold_scale_nonnegative q k f (postTimes q seed.1) seed.2 (analysisInitial M) _ hM
      have hr := mul_le_mul_of_nonneg_left
        (score_sum_lower q k f hf hn (postAnalysisBefore q k f M S u seed).1 hscale B hB u)
        (show 0 ≤ priceWeight q u from (Real.exp_pos _).le)
      rw [union_comm] at hr
      by_cases hc : (postAnalysisBefore q k f M S u seed).1.accepted.card < k
      all_goals simp only [pathPrice, hc, ite_true, ite_false] at hr ⊢
      all_goals nlinarith)
  rw [intervalIntegral.integral_add ((hfi.add (hpi.const_mul k)).add hzi) hli,
    intervalIntegral.integral_add (hfi.add (hpi.const_mul k)) hzi,
    intervalIntegral.integral_add hfi (hpi.const_mul k), intervalIntegral.integral_const_mul] at hres
  have hprice := executed_price_ledger_lower q k hk hq hT f M hM (postTimes q seed.1) seed.2
    (timedArrivals S (postTimes q seed.1))
    (fun i _ => postRawTime_ge_sample q hq _ (hpos i)) (timedArrivals_sorted S _)
  rw [post_price_integral q k hq hT f M S seed hpos] at hprice
  have hgain := post_gain_ledger q k hq hT f M S seed hpos
  have hnet := post_net_ledger q k hq f M S seed hinj hpos
  change -M * cost q k ≤ _ - (k : ℝ) *
    (∫ u in 0..q.T, pathPrice q k ((postAnalysisBefore q k f M S u seed).1, []) u) at hprice
  have hzero : 0 ≤ priceWeight q 0 * f ∅ := mul_nonneg (Real.exp_pos _).le (hn ∅)
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ValueIntegrals -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def postUnionIntegrand {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) (x : PricingSeed n × ℝ) : ℝ :=
  priceWeight q x.2*f (O ∪ (postAnalysisBefore q k f M S x.2 x.1).1.accepted)

theorem post_union_window_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) :
    Integrable (timeWindow (q.T) (postUnionIntegrand q k f M S O)) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  have hv : Measurable (fun A : Finset (Fin n) => f (O ∪ A)) := Measurable.of_discrete
  have hw : Measurable (fun x : PricingSeed n × ℝ => priceWeight q x.2) :=
    (measurable_snd.sub measurable_const).exp
  have hg : Measurable (postUnionIntegrand q k f M S O) :=
    hw.mul (hv.comp (measurable_postAnalysisBefore_joint q k f M S).current.accepted)
  have hm : Measurable (timeWindow (q.T) (postUnionIntegrand q k f M S O)) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hg measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ A : Finset (Fin n), ‖f A‖)
  filter_upwards with x
  unfold timeWindow postUnionIntegrand
  split_ifs with ht
  · have hw0 : 0 ≤ priceWeight q x.2 := (Real.exp_pos _).le
    have hw1 : priceWeight q x.2 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    exact (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)).trans
      (by simpa only [one_mul] using
        (single_le_sum (fun A _ => norm_nonneg (f A)) (mem_univ
          (O ∪ (postAnalysisBefore q k f M S x.2 x.1).1.accepted))))
  · simp; positivity

noncomputable def postCapIntegrand {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) (x : PricingSeed n × ℝ) : ℝ :=
  priceWeight q x.2*(if (postAnalysisBefore q k f M S x.2 x.1).1.accepted.card < k then 0 else f O)

theorem post_cap_window_integrable {n : ℕ} (q : Parameters) (k : ℕ) (f : Objective n) (M : ℝ)
    (S O : Finset (Fin n)) :
    Integrable (timeWindow (q.T) (postCapIntegrand q k f M S O)) ((pricingLaw n).prod unitLaw) := by
  haveI := pricingLaw_probability n
  have hv : Measurable (fun A : Finset (Fin n) => (if A.card < k then 0 else f O)) := Measurable.of_discrete
  have hw : Measurable (fun x : PricingSeed n × ℝ => priceWeight q x.2) :=
    (measurable_snd.sub measurable_const).exp
  have hg : Measurable (postCapIntegrand q k f M S O) :=
    hw.mul (hv.comp (measurable_postAnalysisBefore_joint q k f M S).current.accepted)
  have hm : Measurable (timeWindow (q.T) (postCapIntegrand q k f M S O)) :=
    Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hg measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable ‖f O‖
  filter_upwards with x
  unfold timeWindow postCapIntegrand
  split_ifs with ht hc
  · simp
  · have hw0 : 0 ≤ priceWeight q x.2 := (Real.exp_pos _).le
    have hw1 : priceWeight q x.2 ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 (norm_nonneg (f O))
  · simp

theorem priceWeight_mixture_integral (q : Parameters) (μ : ℝ) :
    (∫ u in 0..q.T, priceWeight q u*(μ+(1-μ)*Real.exp (-u))) =
      μ*(1-Real.exp (-q.T))+(1-μ)*q.T*Real.exp (-q.T) := by
  have heq : (fun u => priceWeight q u*(μ+(1-μ)*Real.exp (-u))) =
      (fun u => μ*priceWeight q u+(1-μ)*Real.exp (-q.T)) := by
    funext u
    have he : priceWeight q u*Real.exp (-u) = Real.exp (-q.T) := by
      rw [priceWeight, ← Real.exp_add]
      congr 1; ring
    calc
      _ = μ*priceWeight q u+(1-μ)*(priceWeight q u*Real.exp (-u)) := by ring
      _ = _ := by rw [he]
  rw [heq, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, priceWeight_integral, intervalIntegral.integral_const]
  · simp only [priceWeight, sub_self, Real.exp_zero, zero_sub, sub_zero, smul_eq_mul]
    ring
  · exact ((show Continuous (priceWeight q) by unfold priceWeight; fun_prop).const_mul μ).intervalIntegrable _ _
  · exact intervalIntegrable_const

/-- Expected integrated residual value, with the exact μ-dependent leading term. -/
theorem post_union_integral_bound {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT1 : q.T ≤ 1) (hT : 0 ≤ q.T)
    (f : Objective n) (hf : Submodular f) (M : ℝ) (S O : Finset (Fin n)) (μ : ℝ)
    (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B) :
    (μ*(1-Real.exp (-q.T))+(1-μ)*q.T*Real.exp (-q.T))*f O ≤
      ∫ seed, (∫ u in 0..q.T, postUnionIntegrand q k f M S O (seed,u)) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  have hi := post_union_window_integrable q k f M S O
  rw [timeWindow_fubini (pricingLaw n) _ hT hT1 _ hi]
  have hl : IntervalIntegrable (fun u => priceWeight q u*(μ+(1-μ)*Real.exp (-u))*f O) volume 0 (q.T) :=
    (show Continuous (fun u => priceWeight q u*(μ+(1-μ)*Real.exp (-u))*f O) by unfold priceWeight; fun_prop).intervalIntegrable _ _
  have hb := intervalIntegral.integral_mono_on hT hl
    (timeWindow_time_integrable (pricingLaw n) _ hT hT1 _ hi) (by
      intro u hu
      have h := mul_le_mul_of_nonneg_left
        (post_residual_bound q k hq f hf M S O μ hμ u hu.1 (hu.2.trans hT1) hu.2)
        (show 0 ≤ priceWeight q u from (Real.exp_pos _).le)
      simpa only [postUnionIntegrand, integral_const_mul, mul_assoc] using h)
  rw [intervalIntegral.integral_mul_const, priceWeight_mixture_integral] at hb
  exact hb

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ScoreIntegrals -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Integrability over executions of the weighted score's time integral. -/
theorem post_score_path_integrable {n : ℕ} (q : Parameters) (k : ℕ) (hT1 : q.T ≤ 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) :
    Integrable (fun seed => ∫ u in 0..q.T,
      priceWeight q u*score q k f (postAnalysisBefore q k f M S u seed).1 i u) (pricingLaw n) := by
  haveI := pricingLaw_probability n
  exact timeWindow_path_integrable (pricingLaw n) _ hT hT1 _
    (postWeightedScore_integrable q k f M hM S i)

theorem post_score_path_expectation {n : ℕ} (q : Parameters) (k : ℕ) (hT1 : q.T ≤ 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (hM : 0 ≤ M)
    (S : Finset (Fin n)) (i : Fin n) :
    (∫ seed, (∫ u in 0..q.T,
      priceWeight q u*score q k f (postAnalysisBefore q k f M S u seed).1 i u) ∂pricingLaw n) =
    ∫ u in 0..q.T, priceWeight q u*
      (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) := by
  haveI := pricingLaw_probability n
  have h := timeWindow_fubini (pricingLaw n) _ hT hT1 _
    (postWeightedScore_integrable q k f M hM S i)
  simpa only [integral_const_mul] using h

/-- Integrating the finite score sum is the sum of the score integrals. -/
theorem post_score_sum_path {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1) (hT : 0 ≤ q.T)
    (f : Objective n) (M : ℝ) (S O : Finset (Fin n)) (seed : PricingSeed n)
    (hpos : ∀ j, 0 ≤ seed.1 j) :
    (∫ u in 0..q.T, priceWeight q u*(∑ i ∈ O, score q k f (postAnalysisBefore q k f M S u seed).1 i u)) =
      ∑ i ∈ O, ∫ u in 0..q.T, priceWeight q u*score q k f (postAnalysisBefore q k f M S u seed).1 i u := by
  simp_rw [mul_sum]
  apply intervalIntegral.integral_finset_sum
  intro i hi
  exact post_path_integrable q k hq hT f M S seed hpos
    (fun s u => priceWeight q u*score q k f s i u) (fun s =>
      (show Continuous (priceWeight q) by unfold priceWeight; fun_prop).mul
        (score_continuous q k f s i))

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExpectedValue -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Expected value ledger for a fixed sample, active set, and scale.
The cap loss is still the actual execution probability; no crossing estimate
is assumed here. Initial sample averaging is separate. -/
theorem post_value_bound {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k) (hq : q.p < 1) (hT1 : q.T ≤ 1) (hT : 0 ≤ q.T)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (M : ℝ) (hM : 0 ≤ M) (S O : Finset (Fin n))
    (hOS : O ⊆ S) (hO : O.card ≤ k) (μ : ℝ) (hμ : ∀ B, O ⊆ B → μ*f O ≤ f B) :
    (μ*(1-Real.exp (-q.T))+(1-μ)*q.T*Real.exp (-q.T))*f O -
      (∫ seed, (∫ u in 0..q.T, postCapIntegrand q k f M S O (seed,u)) ∂pricingLaw n) -
      M*cost q k ≤
      ∫ seed, f (postAnalysisRun q k f M S seed).1.accepted ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  let U := fun seed => ∫ u in 0..q.T, postUnionIntegrand q k f M S O (seed,u)
  let N := fun seed => ∑ i ∈ S, postItemNetGain q k f M S i seed
  let Z := fun seed => ∑ i ∈ O, ∫ u in 0..q.T,
    priceWeight q u*score q k f (postAnalysisBefore q k f M S u seed).1 i u
  let C := fun seed => ∫ u in 0..q.T, postCapIntegrand q k f M S O (seed,u)
  let V := fun seed => f (postAnalysisRun q k f M S seed).1.accepted
  have hU : Integrable U (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT
    hT1 _ (post_union_window_integrable q k f M S O)
  have hN : Integrable N (pricingLaw n) := integrable_finset_sum S
    (fun i _ => postItemNetGain_integrable q k f M hM S i)
  have hz (i : Fin n) := post_score_path_integrable q k hT1 hT f M hM S i
  have hZ : Integrable Z (pricingLaw n) := integrable_finset_sum O (fun i _ => hz i)
  have hC : Integrable C (pricingLaw n) := timeWindow_path_integrable (pricingLaw n) _ hT
    hT1 _ (post_cap_window_integrable q k f M S O)
  have hcost : Integrable (fun _ : PricingSeed n => M*cost q k) (pricingLaw n) := integrable_const _
  have hV : Integrable V (pricingLaw n) := finite_value_integrable (pricingLaw n) _
    (measurable_postAnalysisRun q k f M S).current.accepted f
  have havg := integral_mono_ae ((((hU.add hN).sub hZ).sub hC).sub hcost) hV (by
    filter_upwards [pricing_timestamps_good n] with seed hs
    have h := post_value_ledger q k hk hq hT f hf hn M hM S O hO seed hs.1 hs.2
    rw [post_score_sum_path q k hq hT f M S O seed hs.2] at h
    exact h)
  erw [integral_sub (((hU.add hN).sub hZ).sub hC) hcost,
    integral_sub ((hU.add hN).sub hZ) hC,
    integral_sub (hU.add hN) hZ, integral_add hU hN] at havg
  have hres := post_union_integral_bound q k hq hT1 hT f hf M S O μ hμ
  have hnet : (∫ seed, Z seed ∂pricingLaw n) ≤ ∫ seed, N seed ∂pricingLaw n := by
    change (∫ seed, ∑ i ∈ O, _ ∂pricingLaw n) ≤ _
    rw [integral_finset_sum _ (fun i _ => hz i)]
    calc
      _ = ∑ i ∈ O, ∫ u in 0..q.T, priceWeight q u*
          (∫ seed, score q k f (postAnalysisBefore q k f M S u seed).1 i u ∂pricingLaw n) := by
        apply sum_congr rfl
        intro i hi
        exact post_score_path_expectation q k hT1 hT f M hM S i
      _ ≤ _ := post_net_expectation_sum q k hq hT1 f M hM S O hOS hT
  change (∫ seed, U seed ∂pricingLaw n)+(∫ seed, N seed ∂pricingLaw n)-
    (∫ seed, Z seed ∂pricingLaw n)-(∫ seed, C seed ∂pricingLaw n)-
    (∫ _ : PricingSeed n, M*cost q k ∂pricingLaw n) ≤ ∫ seed, V seed ∂pricingLaw n at havg
  change _ ≤ ∫ seed, U seed ∂pricingLaw n at hres
  change _ ≤ ∫ seed, V seed ∂pricingLaw n
  simp only [integral_const, probReal_univ, one_smul] at havg
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Mixture -/
section
namespace SubmodularSecretary.PoissonPrices

/-- Exact cancellation used in `ek:thm-poisson`. This is an algebraic lemma,
not a proof of the PoissonPrice ledger or its stochastic crossing estimate. -/
theorem mixture_cancellation (s C : ℝ) (hs : 0 < s) (hC : 0 ≤ C) :
    (1-s/(s+C))*s = (s/(s+C))*C := by
  have hd : s+C ≠ 0 := ne_of_gt (by linarith)
  field_simp
  <;> ring

/-- The mixture step of `ek:thm-poisson`, given a ledger bound for the price
branch and a singleton bound. All missing stochastic input remains explicit. -/
theorem mixture_bound (s C Ck B W U V Vsingle : ℝ)
    (hs : 0 < s) (hC : 0 ≤ C) (hCk : Ck ≤ C) (hU : 0 ≤ U)
    (hprice : B*W-Ck*U ≤ V) (hsingle : s*U ≤ Vsingle) :
    s/(s+C)*(B*W) ≤ s/(s+C)*V + (1-s/(s+C))*Vsingle := by
  have hd : 0 < s+C := by linarith
  have ha : 0 ≤ s/(s+C) := div_nonneg hs.le hd.le
  have hb : 0 ≤ 1-s/(s+C) := sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
  have h1 := mul_le_mul_of_nonneg_left hprice ha
  have h2 := mul_le_mul_of_nonneg_left hsingle hb
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCk hU) ha
  have hc := congrArg (fun x : ℝ => x*U) (mixture_cancellation s C hs hC)
  nlinarith

/-- Monotonicity transfer, including the finite probe-loss term. -/
theorem ledger_weaken (a J Jbar δ δbar C Cbar W U V : ℝ)
    (hW : 0 ≤ W) (hU : 0 ≤ U) (hJ : J ≤ Jbar) (hδ : δ ≤ δbar)
    (hC : C ≤ Cbar) (hledger : (a-J-δ)*W-C*U ≤ V) :
    (a-Jbar-δbar)*W-Cbar*U ≤ V := by
  have h1 := mul_le_mul_of_nonneg_right hJ hW
  have h2 := mul_le_mul_of_nonneg_right hδ hW
  have h3 := mul_le_mul_of_nonneg_right hC hU
  nlinarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.LedgerAssembly -/
section
/-! The deterministic assembly after the stochastic analysis. The open ledger
and cap-crossing claims below are hypotheses of supporting theorems, NOT axioms
or claims that the headline has been proved. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical NNReal

noncomputable def capProbability (q : Parameters) (n k : ℕ)
    (f : Objective n) (t : ℝ) : ℝ :=
  (pricingLaw n).real {seed | k ≤
    (timedRun (policy q n k) k f seed.2 seed.1
      (univ.filter (fun i => seed.1 i ≤ q.p + (1-q.p)*t))).accepted.card}

noncomputable def capIntegral (q : Parameters) (n k : ℕ) (f : Objective n) : ℝ :=
  ∫ t in 0..q.T, Real.exp (t-q.T) * capProbability q n k f t

/-- The ideal (unlimited-probe) statement of `ek:lem-ledger`. Still unproved. -/
def LedgerBound (q : Parameters) (n k : ℕ) (f : Objective n) : Prop :=
  (mainTerm q - capIntegral q n k f) * optimum k f -
    cost q k * singletonMaximum f ≤ value q n k f

/-- The integrated consequence of `ek:lem-cox` or `ek:lem-exempt`.
Still unproved for the actual policy. -/
def CrossingBound (q : Parameters) (n k : ℕ) (f : Objective n) : Prop :=
  capIntegral q n k f ≤ crossingIntegral q k

theorem singletonMaximum_nonnegative {n : ℕ} (f : Objective n) :
    0 ≤ singletonMaximum f := by
  exact Finset.le_sup' id (mem_insert_self _ _)

theorem cost_nonnegative (q : Parameters) (k : ℕ) : 0 ≤ cost q k := by
  exact integral_nonneg (fun z => le_max_right _ _)

/-- Exact analytic verification of the source's e^3/256 < 2/25 comparison.
No native evaluation is used. -/
theorem probeBase_lt : Real.exp 3 / 256 < (2/25 : ℝ) := by
  have he : Real.exp 1 < (68/25 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hp : (Real.exp 1)^3 < (68/25 : ℝ)^3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have he3 : Real.exp (3 : ℝ) = (Real.exp 1)^3 := by
    simpa using Real.exp_nat_mul 1 3
  rw [he3]
  nlinarith

theorem probeLoss_le (n K : ℕ) (hKn : K ≤ n) : probeLoss n ≤ (2/25 : ℝ)^K := by
  calc
    probeLoss n ≤ (2/25 : ℝ)^n :=
      pow_le_pow_left₀ (by positivity) probeBase_lt.le n
    _ ≤ (2/25 : ℝ)^K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hKn

/-- Full scalar assembly for the exact mixture, conditional on the three
open stochastic/analytic inputs. This theorem DOES NOT discharge those inputs. -/
theorem poissonMixture_from_components (q : Parameters) (K n k : ℕ) (s C J : ℝ)
    (hKn : K ≤ n) (hs : 0 < s) (hse : s ≤ Real.exp (-1))
    (hC : cost q k ≤ C) (hJ : crossingIntegral q k ≤ J)
    (f : Objective n) (hn : Nonnegative f)
    (hledger : LedgerBound q n k f) (hcross : CrossingBound q n k f) :
    mixedRatio q K s C J * optimum k f ≤
      s/(s+C) * (value q n k f - probeLoss n * optimum k f) +
      (1-s/(s+C)) * (Real.exp (-1) * singletonMaximum f) := by
  have hW := optimum_nonnegative k f hn
  have hU := singletonMaximum_nonnegative f
  have hC0 := (cost_nonnegative q k).trans hC
  have hJ' : capIntegral q n k f ≤ J := hcross.trans hJ
  have hδ := probeLoss_le n K hKn
  have hprice : (mainTerm q - J - (2/25 : ℝ)^K) * optimum k f -
      cost q k * singletonMaximum f ≤ value q n k f - probeLoss n * optimum k f := by
    have h1 := mul_le_mul_of_nonneg_right hJ' hW
    have h2 := mul_le_mul_of_nonneg_right hδ hW
    unfold LedgerBound at hledger
    nlinarith
  have hsingle := mul_le_mul_of_nonneg_right hse hU
  have h := mixture_bound s C (cost q k) (mainTerm q - J - (2/25 : ℝ)^K)
    (optimum k f) (singletonMaximum f) (value q n k f - probeLoss n * optimum k f)
    (Real.exp (-1) * singletonMaximum f) hs hC0 hC hU hprice hsingle
  simpa only [mixedRatio, mul_assoc] using h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CapHistory -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def historyCapIntegrand {n : ℕ} (q : Parameters) (k : ℕ)
    (s : AnalysisCore n) (u : ℝ) : ℝ :=
  priceWeight q u * (if k ≤ (analysisSnapshot s u).accepted.card then 1 else 0)

noncomputable def historyCap {n : ℕ} (q : Parameters) (k : ℕ) (s : AnalysisCore n) : ℝ :=
  ∫ u in 0..q.T, historyCapIntegrand q k s u

theorem historyCap_nonnegative {n : ℕ} (q : Parameters) (k : ℕ) (hT : 0 ≤ q.T)
    (s : AnalysisCore n) : 0 ≤ historyCap q k s := by
  apply intervalIntegral.integral_nonneg hT
  intro u hu
  unfold historyCapIntegrand priceWeight
  positivity

theorem historyCap_window_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {n : ℕ} (q : Parameters) (k : ℕ) (s : Ω → AnalysisCore n)
    (hs : MeasurableAnalysisCore s) :
    Integrable (timeWindow q.T (fun x : Ω × ℝ => historyCapIntegrand q k (s x.1) x.2))
      (ν.prod unitLaw) := by
  have hsp := hs.comp (measurable_fst : Measurable (Prod.fst : Ω × ℝ → Ω))
  have hm : MeasurableSnapshot (fun x : Ω × ℝ => analysisSnapshot (s x.1) x.2) :=
    hsp.history.lookup measurable_snd hsp.current
  have hc : Measurable (fun A : Finset (Fin n) => if k ≤ A.card then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  have hw : Measurable (fun x : Ω × ℝ => priceWeight q x.2) :=
    (measurable_snd.sub measurable_const).exp
  have hg := hw.mul (hc.comp hm.accepted)
  apply Integrable.of_bound (Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)) hg measurable_const).aestronglyMeasurable 1
  filter_upwards with x
  change ‖timeWindow q.T (fun x : Ω × ℝ => historyCapIntegrand q k (s x.1) x.2) x‖ ≤ 1
  unfold timeWindow historyCapIntegrand
  dsimp only
  split_ifs with ht hc
  · simp only [mul_one, priceWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht.2)
  · simp
  · simp

theorem historyCap_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {n : ℕ} (q : Parameters) (k : ℕ) (hT : 0 ≤ q.T) (hT1 : q.T ≤ 1)
    (s : Ω → AnalysisCore n) (hs : MeasurableAnalysisCore s) :
    Integrable (fun ω => historyCap q k (s ω)) ν :=
  timeWindow_path_integrable ν q.T hT hT1 _ (historyCap_window_integrable ν q k s hs)

theorem actual_prefix_eq_snapshot {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (f : Objective n) (seed : PricingSeed n) (hinj : Function.Injective seed.1)
    (u : ℝ) (hu : 0 ≤ u) :
    (timedRun (policy q n k) k f seed.2 seed.1
      (univ.filter (fun i => seed.1 i ≤ postRawTime q u))).accepted =
      (analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u).accepted := by
  unfold analysisActiveRun
  rw [analysis_snapshot_with_sample q k hk hq f seed.1 seed.2 _ (timedArrivals_sorted _ _) u hu]
  have h := congrArg (fun s : AnalysisCore n => s.1.accepted)
    (runList_analysisCore q k f seed.1 seed.2 (timedArrivals (univ.filter (fun i => seed.1 i ≤ postRawTime q u)) seed.1))
  have hc := (runList_consistent q k f seed.1 seed.2 (timedArrivals (univ.filter (fun i => seed.1 i ≤ postRawTime q u)) seed.1)).1
  have ha := hc.symm.trans h
  simpa only [timedRun, timedArrivals_filter univ seed.1 hinj, analysisRunList, analysisInitial] using ha

theorem historyCap_actual_average {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (hT : 0 ≤ q.T) (hT1 : q.T ≤ 1) (f : Objective n) :
    (∫ seed, historyCap q k (analysisActiveRun q k f 0 seed.1 seed.2 univ) ∂pricingLaw n) =
      capIntegral q n k f := by
  haveI := pricingLaw_probability n
  have hs := measurable_analysisActiveRun q k f 0 (Prod.fst : PricingSeed n → _) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) univ
  rw [show (∫ seed, historyCap q k (analysisActiveRun q k f 0 seed.1 seed.2 univ) ∂pricingLaw n) =
      ∫ u in 0..q.T, ∫ seed, historyCapIntegrand q k (analysisActiveRun q k f 0 seed.1 seed.2 univ) u ∂pricingLaw n from
    timeWindow_fubini (pricingLaw n) q.T hT hT1 _ (historyCap_window_integrable _ q k _ hs)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hT] at hu
  have hlookup : MeasurableSnapshot (fun seed : PricingSeed n =>
      analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u) :=
    hs.history.lookup measurable_const hs.current
  have hm : MeasurableSet {seed : PricingSeed n | k ≤
      (analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u).accepted.card} :=
    (measurableSet_le measurable_const
      ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp hlookup.accepted))
  have heq : (pricingLaw n).real {seed | k ≤
      (analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u).accepted.card} = capProbability q n k f u := by
    apply measureReal_congr
    filter_upwards [pricing_timestamps_good n] with seed hseed
    change (k ≤ _) = (k ≤ _)
    exact congrArg (fun A : Finset (Fin n) => k ≤ A.card)
      (actual_prefix_eq_snapshot q k hk hq f seed hseed.1 u hu.1).symm
  dsimp only [historyCapIntegrand]
  rw [integral_const_mul]
  congr 1
  rw [← heq]
  simpa only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply] using
    (integral_indicator_one (μ := pricingLaw n) hm)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CapValue -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem post_cap_integral_eq {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (hT : 0 ≤ q.T) (f : Objective n) (M : ℝ) (S O : Finset (Fin n))
    (seed : PricingSeed n) (hpos : ∀ i, 0 ≤ seed.1 i) :
    (∫ u in 0..q.T, postCapIntegrand q k f M S O (seed,u)) =
      f O * historyCap q k (postAnalysisRun q k f M S seed) := by
  have h := post_history_integral q k hq hT f M S seed hpos
    (fun s u => priceWeight q u * (if s.accepted.card < k then 0 else f O))
  change (∫ u in 0..q.T, priceWeight q u *
      (if (postAnalysisBefore q k f M S u seed).1.accepted.card < k then 0 else f O)) = _
  rw [← h, historyCap, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  unfold historyCapIntegrand
  by_cases hc : (analysisSnapshot (postAnalysisRun q k f M S seed) u).accepted.card < k
  · simp [hc, not_le.mpr hc]
  · simp [hc, Nat.le_of_not_lt hc, mul_comm]

theorem post_cap_expectation_eq {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.p < 1)
    (hT : 0 ≤ q.T) (f : Objective n) (M : ℝ) (S O : Finset (Fin n)) :
    (∫ seed, (∫ u in 0..q.T, postCapIntegrand q k f M S O (seed,u)) ∂pricingLaw n) =
      f O * ∫ seed, historyCap q k (postAnalysisRun q k f M S seed) ∂pricingLaw n := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [pricing_timestamps_good n] with seed hs
  exact post_cap_integral_eq q k hq hT f M S O seed hs.2

/-- Fixed-sample stochastic ledger with the loss charged at global optimum. -/
theorem post_value_bound_optimum {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (hT : 0 ≤ q.T) (hT1 : q.T ≤ 1)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (M : ℝ) (hM : 0 ≤ M)
    (S O : Finset (Fin n)) (hOS : O ⊆ S) (hO : O.card ≤ k) :
    q.T*Real.exp (-q.T)*f O - optimum k f *
      (∫ seed, historyCap q k (postAnalysisRun q k f M S seed) ∂pricingLaw n) - M*cost q k ≤
      ∫ seed, f (postAnalysisRun q k f M S seed).1.accepted ∂pricingLaw n := by
  have h := post_value_bound q k hk hq hT1 hT f hf hn M hM S O hOS hO 0
    (by intro B hB; simpa using hn B)
  simp only [zero_mul, zero_add, sub_zero, one_mul] at h
  rw [post_cap_expectation_eq q k hq hT f M S O] at h
  have hcap : 0 ≤ ∫ seed, historyCap q k (postAnalysisRun q k f M S seed) ∂pricingLaw n :=
    integral_nonneg (fun seed => historyCap_nonnegative q k hT _)
  have hle := mul_le_mul_of_nonneg_right (le_optimum k f O hO) hcap
  linarith

/-- Sample-averaged history loss equals the cap integral of the original
observed-set policy, with no stochastic crossing hypothesis. -/
theorem sample_cap_average {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp0 : 0 < q.p) (hq : q.p < 1) (hT : 0 ≤ q.T) (hT1 : q.T ≤ 1) (f : Objective n) :
    Integrable (fun flags => ∫ seed, historyCap q k (sampleRun q k f flags seed) ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, historyCap q k (sampleRun q k f flags seed) ∂pricingLaw n ∂uniformClocks n) =
      capIntegral q n k f := by
  haveI := pricingLaw_probability n
  have hs := measurable_analysisActiveRun q k f 0 (Prod.fst : PricingSeed n → _) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) univ
  have h := sample_average q k hk hp0 hq f (historyCap q k)
    (historyCap_integrable (pricingLaw n) q k hT hT1 _ hs)
  exact ⟨h.1, h.2.trans (historyCap_actual_average q k hk hq hT hT1 f)⟩

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CapIndicator -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def historyCapIndicator {n : ℕ} (k : ℕ) (s : AnalysisCore n) (u : ℝ) : ℝ :=
  if k ≤ (analysisSnapshot s u).accepted.card then 1 else 0

theorem historyCapIndicator_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {n : ℕ} (k : ℕ) (s : Ω → AnalysisCore n)
    (hs : MeasurableAnalysisCore s) (u : ℝ) :
    Integrable (fun ω => historyCapIndicator k (s ω) u) ν := by
  have hm := hs.history.lookup (measurable_const (a := u)) hs.current
  exact finite_value_integrable ν _ hm.accepted (fun A => if k ≤ A.card then 1 else 0)

theorem capProbability_eq_history {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (f : Objective n) (u : ℝ) (hu : 0 ≤ u) :
    capProbability q n k f u =
      ∫ seed, historyCapIndicator k (analysisActiveRun q k f 0 seed.1 seed.2 univ) u ∂pricingLaw n := by
  have hs := measurable_analysisActiveRun q k f 0 (Prod.fst : PricingSeed n → _) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) univ
  have hlookup := hs.history.lookup (measurable_const (a := u)) hs.current
  have hm : MeasurableSet {seed : PricingSeed n | k ≤
      (analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u).accepted.card} :=
    measurableSet_le measurable_const
      ((show Measurable (fun A : Finset (Fin n) => A.card) from Measurable.of_discrete).comp hlookup.accepted)
  have heq : (pricingLaw n).real {seed | k ≤
      (analysisSnapshot (analysisActiveRun q k f 0 seed.1 seed.2 univ) u).accepted.card} = capProbability q n k f u := by
    apply measureReal_congr
    filter_upwards [pricing_timestamps_good n] with seed hseed
    exact congrArg (fun A : Finset (Fin n) => k ≤ A.card)
      (actual_prefix_eq_snapshot q k hk hq f seed hseed.1 u hu).symm
  rw [← heq]
  symm
  simpa only [historyCapIndicator, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply] using
    (integral_indicator_one (μ := pricingLaw n) hm)

theorem sample_capProbability_average {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hq : q.p < 1) (f : Objective n) (u : ℝ) (hu : 0 ≤ u) :
    Integrable (fun flags => ∫ seed, historyCapIndicator k (sampleRun q k f flags seed) u ∂pricingLaw n) (uniformClocks n) ∧
    (∫ flags, ∫ seed, historyCapIndicator k (sampleRun q k f flags seed) u ∂pricingLaw n ∂uniformClocks n) =
      capProbability q n k f u := by
  haveI := pricingLaw_probability n
  have hs := measurable_analysisActiveRun q k f 0 (Prod.fst : PricingSeed n → _) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) univ
  have h := sample_average q k hk hp hq f (fun s => historyCapIndicator k s u)
    (historyCapIndicator_integrable (pricingLaw n) k _ hs u)
  exact ⟨h.1, h.2.trans (capProbability_eq_history q k hk hq f u hu).symm⟩

theorem pricing_timestamps_ne (n : ℕ) (u : ℝ) :
    ∀ᵐ seed ∂pricingLaw n, ∀ i, seed.1 i ≠ u := by
  apply Filter.eventually_all.mpr
  intro i
  have h := (measurePreserving_eval (fun _ : Fin n => unitLaw) i).quasiMeasurePreserving.ae (unitLaw.ae_ne u)
  exact (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)).quasiMeasurePreserving.ae h

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformRankDomination -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- The correlated finite ranked-prefix crossing event. All windows use the
same sampled prefix and the same independent timestamps. -/
noncomputable def rankCrossingIndicator {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) (flags : Fin n → ℝ) (seed : PricingSeed n) : ℝ :=
  if ∃ d : Fin (k-q.m+1), barrier q k (d.val+1) ≤
    thinnedRankPrefix n (fun i => decide (flags (e i) ≤ q.p))
      (fun i => decide (t-window q k (d.val+1) t < seed.1 (e i) ∧ seed.1 (e i) ≤ t))
  then 1 else 0

theorem post_uniform_cap_rank_crossing {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hm : q.m ≤ k) (hv : q.variant = .uniform) (hq : q.p < 1)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (flags : Fin n → ℝ) (seed : PricingSeed n) (hinj : Function.Injective seed.1)
    (hpos : ∀ i, 0 < seed.1 i) (t : ℝ) (ht : 0 ≤ t)
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, i ≤ j → f {e j} ≤ f {e i})
    (hcap : k ≤ (postAnalysisBefore q k f (sampleScale f (sampleSet q.p flags))
      (univ \ sampleSet q.p flags) t seed).1.accepted.card) :
    rankCrossingIndicator q k t e flags seed = 1 := by
  let M := sampleScale f (sampleSet q.p flags)
  let S := univ \ sampleSet q.p flags
  obtain ⟨d, hd, hdc, hcross⟩ := post_uniform_cap_crossing_windows q k hk hm hv hq f hf hn M
    (sampleScale_nonnegative f _) S seed hinj hpos t ht hcap
  let B := S.filter (fun i => M < f {i} ∧ t-window q k d t < seed.1 i ∧ seed.1 i ≤ t)
  have hcount := card_le_thinnedRankPrefix (fun i => decide (flags (e i) ≤ q.p))
    (fun i => decide (t-window q k d t < seed.1 (e i) ∧ seed.1 (e i) ≤ t))
    (B.map e.symm.toEmbedding) (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      have hj' := (mem_filter.mp hj).2
      simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      refine ⟨decide_eq_true hj'.2, ?_⟩
      intro a ha
      have hnot := exceptional_rank_unsampled f (sampleSet q.p flags) e he (e.symm j)
        (by simpa using hj'.1) a ha
      simpa only [sampleSet, mem_filter, mem_univ, true_and, decide_eq_false_iff_not] using hnot)
  rw [card_map] at hcount
  have hr := hcross.trans hcount
  unfold rankCrossingIndicator
  apply if_pos
  refine ⟨⟨d-1, by omega⟩, ?_⟩
  simpa only [show d-1+1 = d by omega] using hr

theorem rankCrossingIndicator_measurable {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) :
    Measurable (fun x : (Fin n → ℝ) × PricingSeed n => rankCrossingIndicator q k t e x.1 x.2) := by
  have hsample : Measurable (fun x : (Fin n → ℝ) × PricingSeed n =>
      fun i => decide (x.1 (e i) ≤ q.p)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_private_mark q.p).comp ((measurable_pi_apply (e i)).comp measurable_fst)
  have hwindow : Measurable (fun x : (Fin n → ℝ) × PricingSeed n =>
      fun d : Fin (k-q.m+1) => fun i : Fin n =>
        decide (t-window q k (d.val+1) t < x.2.1 (e i) ∧ x.2.1 (e i) ≤ t)) := by
    apply measurable_pi_lambda
    intro d
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (measurableSet_lt measurable_const ((measurable_pi_apply (e i)).comp measurable_snd.fst)).inter
      (measurableSet_le ((measurable_pi_apply (e i)).comp measurable_snd.fst) measurable_const)
  exact (show Measurable (fun x : (Fin n → Bool) × (Fin (k-q.m+1) → Fin n → Bool) =>
    if ∃ d, barrier q k (d.val+1) ≤ thinnedRankPrefix n x.1 (x.2 d) then (1 : ℝ) else 0)
    from Measurable.of_discrete).comp (hsample.prodMk hwindow)

theorem rankCrossingIndicator_integrable {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) :
    Integrable (fun x : (Fin n → ℝ) × PricingSeed n => rankCrossingIndicator q k t e x.1 x.2)
      ((uniformClocks n).prod (pricingLaw n)) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (rankCrossingIndicator_measurable q k t e).aestronglyMeasurable 1
  filter_upwards with x
  unfold rankCrossingIndicator
  split_ifs <;> norm_num

/-- Actual uniform cap probability is bounded by the joint finite geometric-
prefix event. Equality of its limit with `crossing` is not asserted here. -/
theorem uniform_capProbability_le_rank {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hq : q.p < 1) (hm : q.m ≤ k) (hv : q.variant = .uniform)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) (t : ℝ) (ht : 0 ≤ t)
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, i ≤ j → f {e j} ≤ f {e i}) :
    capProbability q n k f t ≤
      ∫ flags, ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n ∂uniformClocks n := by
  haveI := pricingLaw_probability n
  have hsample := sample_capProbability_average q k hk hp hq f t ht
  have hR := rankCrossingIndicator_integrable q k t e
  have hinner (flags : Fin n → ℝ) :
      (∫ seed, historyCapIndicator k (sampleRun q k f flags seed) t ∂pricingLaw n) ≤
        ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n := by
    let M := sampleScale f (sampleSet q.p flags)
    let S := univ \ sampleSet q.p flags
    have hC := historyCapIndicator_integrable (pricingLaw n) k (postAnalysisRun q k f M S)
      (measurable_postAnalysisRun q k f M S) t
    have hr : Integrable (fun seed => rankCrossingIndicator q k t e flags seed) (pricingLaw n) := by
      apply Integrable.of_bound ((rankCrossingIndicator_measurable q k t e).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      filter_upwards with seed
      unfold rankCrossingIndicator
      dsimp only [Function.comp_def, id_eq]
      split_ifs <;> norm_num
    apply integral_mono_ae hC hr
    filter_upwards [pricing_timestamps_good n, pricing_timestamps_ne n t, pricing_timestamps_ne n 0] with seed hs hne hne0
    have hpos : ∀ i, 0 < seed.1 i := fun i => lt_of_le_of_ne (hs.2 i) (hne0 i).symm
    change (if k ≤ (analysisSnapshot (postAnalysisRun q k f M S seed) t).accepted.card then (1 : ℝ) else 0) ≤ _
    rw [post_snapshot_before q k hq f M S seed hs.2 t ht (fun i _ => hne i)]
    by_cases hc : k ≤ (postAnalysisBefore q k f M S t seed).1.accepted.card
    · rw [if_pos hc, post_uniform_cap_rank_crossing q k hk hm hv hq f hf hn flags seed hs.1 hpos t ht e he hc]
    · rw [if_neg hc]
      unfold rankCrossingIndicator
      split_ifs <;> norm_num
  have havg := integral_mono hsample.1 hR.integral_prod_left hinner
  rw [hsample.2] at havg
  exact havg

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformRankMonotonicity -/
section
/-! Budget monotonicity of the actual finite ranked-prefix comparison event.
Passing this comparison to the recursion still requires its distribution law. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem thinnedRankPrefix_mono_retained {n : ℕ} (sampled retained retained' : Fin n → Bool)
    (h : ∀ i, retained i = true → retained' i = true) :
    thinnedRankPrefix n sampled retained ≤ thinnedRankPrefix n sampled retained' := by
  simp only [thinnedRankPrefix_eq_sum]
  apply sum_le_sum
  intro i hi
  by_cases hb : retained i = true ∧ ∀ j, j ≤ i → sampled j = false
  · rw [if_pos hb, if_pos ⟨h i hb.1, hb.2⟩]
  · simp only [hb, ite_false, Nat.zero_le]

noncomputable def rankedWindowCount {n : ℕ} (sampled : Fin n → Bool)
    (times : Fin n → ℝ) (t w : ℝ) : ℕ :=
  thinnedRankPrefix n sampled (fun i => decide (t-w < times i ∧ times i ≤ t))

theorem rankedWindowCount_monotone {n : ℕ} (sampled : Fin n → Bool)
    (times : Fin n → ℝ) (t : ℝ) : Monotone (rankedWindowCount sampled times t) := by
  intro w v hwv
  apply thinnedRankPrefix_mono_retained
  intro i hi
  simp only [decide_eq_true_eq] at hi ⊢
  exact ⟨lt_of_le_of_lt (sub_le_sub_left hwv t) hi.1, hi.2⟩

theorem rankCrossingIndicator_eq_joint {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) (flags : Fin n → ℝ) (seed : PricingSeed n) :
    rankCrossingIndicator q k t e flags seed =
      if JointCrossingEvent q k t (rankedWindowCount
        (fun i => decide (flags (e i) ≤ q.p)) (fun i => seed.1 (e i)) t) then 1 else 0 := by
  unfold rankCrossingIndicator
  congr 1
  apply propext
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d.val+1, by omega, by have := d.isLt; omega, hd⟩
  · rintro ⟨d, hd, hdc, hcross⟩
    refine ⟨⟨d-1, by omega⟩, ?_⟩
    simpa only [show d-1+1 = d by omega, rankedWindowCount] using hcross

/-- A finite-prefix crossing at a larger budget is contained in the event at
any smaller valid budget, with the same flags, ranking and timestamps. -/
theorem rankCrossingIndicator_antitone_budget {n : ℕ} (q : Parameters) (k K : ℕ)
    (hk : 0 < k) (hm : q.m ≤ k) (hkK : k ≤ K) (t : ℝ) (ht : 0 ≤ t)
    (e : Equiv.Perm (Fin n)) (flags : Fin n → ℝ) (seed : PricingSeed n) :
    rankCrossingIndicator q K t e flags seed ≤ rankCrossingIndicator q k t e flags seed := by
  rw [rankCrossingIndicator_eq_joint, rankCrossingIndicator_eq_joint]
  have himp := jointCrossingEvent_antitone_budget q k K hk hm hkK t ht _
    (rankedWindowCount_monotone (fun i => decide (flags (e i) ≤ q.p))
      (fun i => seed.1 (e i)) t)
  split_ifs with hK hk'
  · exact le_rfl
  · exact (hk' (himp hK)).elim
  · norm_num
  · exact le_rfl

/-- The integrated finite-prefix comparison probability is budget-antitone.
This theorem makes no claim yet about the recursion-defined `crossing`. -/
theorem rankCrossingProbability_antitone_budget {n : ℕ} (q : Parameters) (k K : ℕ)
    (hk : 0 < k) (hm : q.m ≤ k) (hkK : k ≤ K) (t : ℝ) (ht : 0 ≤ t)
    (e : Equiv.Perm (Fin n)) :
    (∫ flags, ∫ seed, rankCrossingIndicator q K t e flags seed ∂pricingLaw n ∂uniformClocks n) ≤
      ∫ flags, ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n ∂uniformClocks n := by
  haveI := pricingLaw_probability n
  have hK := rankCrossingIndicator_integrable q K t e
  have hk' := rankCrossingIndicator_integrable q k t e
  rw [← integral_prod _ hK, ← integral_prod _ hk']
  apply integral_mono hK hk'
  intro x
  exact rankCrossingIndicator_antitone_budget q k K hk hm hkK t ht e x.1 x.2

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ThinningLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

noncomputable def thinningMark (t : ℝ) (x : ℝ × ℝ) : Bool :=
  decide (x.1 ≤ t ∧ x.2 ≤ Real.exp (-x.1))

theorem thinningMark_measurable (t : ℝ) : Measurable (thinningMark t) := by
  apply measurable_to_bool
  simp only [thinningMark, Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  exact (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_snd measurable_fst.neg.exp)

theorem thinning_bit_integrable (t : ℝ) (b : Bool) :
    Integrable (fun x : ℝ × ℝ => if thinningMark t x = b then (1 : ℝ) else 0) (unitLaw.prod unitLaw) := by
  apply Integrable.of_bound (Measurable.ite
    ((thinningMark_measurable t) (measurableSet_singleton b)) measurable_const measurable_const).aestronglyMeasurable 1
  filter_upwards with x
  split_ifs <;> norm_num

theorem thinning_bit_integral (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (b : Bool) :
    (∫ x : ℝ × ℝ, if thinningMark t x = b then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) =
      if b then 1-Real.exp (-t) else Real.exp (-t) := by
  have hx (u : ℝ) : booleanExposure (fun _ => true) u = u := by
    simp [booleanExposure]
  have htrue : (∫ x : ℝ × ℝ, if thinningMark t x = true then (1 : ℝ) else 0 ∂unitLaw.prod unitLaw) =
      1-Real.exp (-t) := by
    simpa only [thinningMark, decide_eq_true_eq, hx, Bool.true_eq, true_and] using
      uniform_survival_identity (fun _ => true) measurable_const t ht ht1
  cases b with
  | true => exact htrue
  | false =>
    have heq : (fun x : ℝ × ℝ => if thinningMark t x = false then (1 : ℝ) else 0) =
        (fun x => 1-(if thinningMark t x = true then (1 : ℝ) else 0)) := by
      funext x
      cases thinningMark t x <;> simp
    rw [heq, integral_sub (integrable_const 1) (thinning_bit_integrable t true), htrue]
    simp

theorem coordinate_thinning_average (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ)
    (F : (Fin n → Bool) → ℝ) :
    (∫ pairs, F (fun i => thinningMark t (pairs i)) ∂coordinateLaw n) =
      markAverage (1-Real.exp (-t)) n F := by
  have hpoint (pairs : Fin n → ℝ × ℝ) : F (fun i => thinningMark t (pairs i)) =
      ∑ marks : Fin n → Bool, (∏ i, if thinningMark t (pairs i) = marks i then (1 : ℝ) else 0)*F marks := by
    simp only [prod_boole, mem_univ, forall_const]
    simp only [← funext_iff]
    simp
  have hi (marks : Fin n → Bool) :
      Integrable (fun pairs : Fin n → ℝ × ℝ =>
        (∏ i, if thinningMark t (pairs i) = marks i then (1 : ℝ) else 0)*F marks) (coordinateLaw n) := by
    exact (Integrable.fintype_prod_dep (fun i => thinning_bit_integrable t (marks i))).mul_const _
  simp_rw [hpoint]
  rw [integral_finsetSum univ (fun marks hm => hi marks)]
  unfold markAverage
  apply sum_congr rfl
  intro marks hm
  rw [integral_mul_const]
  congr 1
  have hprod := integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n => unitLaw.prod unitLaw)
    (fun i (x : ℝ × ℝ) => if thinningMark t x = marks i then (1 : ℝ) else 0)
  simpa only [thinning_bit_integral t ht ht1, markWeight, sub_sub_cancel, coordinateLaw] using hprod

theorem pricing_thinning_average (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ)
    (F : (Fin n → Bool) → ℝ) :
    (∫ seed : PricingSeed n, F (fun i => thinningMark t (seed.1 i, seed.2 i)) ∂pricingLaw n) =
      markAverage (1-Real.exp (-t)) n F := by
  have hm : Measurable (fun seed : PricingSeed n => fun i => thinningMark t (seed.1 i, seed.2 i)) := by
    apply measurable_pi_lambda
    intro i
    exact (thinningMark_measurable t).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => unitLaw) (fun _ => unitLaw)
  have h := preserving_integral hp _ ((show Measurable F from Measurable.of_discrete).comp hm).aestronglyMeasurable
  calc
    _ = ∫ pairs, F (fun i => thinningMark t (pairs i)) ∂coordinateLaw n := h.symm
    _ = _ := coordinate_thinning_average t ht ht1 n F

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankThinningLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem markAverage_reindex {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Equiv.Perm (Fin n)) (F : (Fin n → Bool) → ℝ) :
    markAverage p n (fun marks => F (marks ∘ e)) = markAverage p n F := by
  rw [← uniform_marks_average p hp hp1 n, ← uniform_marks_average p hp hp1 n]
  exact uniform_integral_reindex e (fun coins => F (privateMarks p coins))

noncomputable def rankThinningIndicator {n : ℕ} (p t : ℝ) (m : ℕ) (e : Equiv.Perm (Fin n))
    (flags : Fin n → ℝ) (seed : PricingSeed n) : ℝ :=
  if m ≤ thinnedRankPrefix n (fun i => decide (flags (e i) ≤ p))
    (fun i => thinningMark t (seed.1 (e i), seed.2 (e i))) then 1 else 0

theorem rankThinningIndicator_inner (n : ℕ) (p t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (m : ℕ) (e : Equiv.Perm (Fin n)) (flags : Fin n → ℝ) :
    (∫ seed, rankThinningIndicator p t m e flags seed ∂pricingLaw n) =
      markAverage (1-Real.exp (-t)) n (fun retained =>
        if m ≤ thinnedRankPrefix n (fun i => decide (flags (e i) ≤ p)) retained then 1 else 0) := by
  have hb : 0 ≤ 1-Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hb1 : 1-Real.exp (-t) ≤ 1 := by linarith [Real.exp_pos (-t)]
  have h := pricing_thinning_average t ht ht1 n (fun retained =>
    if m ≤ thinnedRankPrefix n (fun i => decide (flags (e i) ≤ p)) (retained ∘ e) then (1 : ℝ) else 0)
  exact h.trans (markAverage_reindex _ hb hb1 e (fun retained =>
    if m ≤ thinnedRankPrefix n (fun i => decide (flags (e i) ≤ p)) retained then (1 : ℝ) else 0))

/-- The exact independent sampling/thinning law, after any fixed permutation
of singleton ranks. -/
theorem rankThinningIndicator_average (n : ℕ) (p t : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) (e : Equiv.Perm (Fin n)) :
    (∫ flags, ∫ seed, rankThinningIndicator p t m e flags seed ∂pricingLaw n ∂uniformClocks n) =
      thinnedRankTail p (1-Real.exp (-t)) n m := by
  simp_rw [rankThinningIndicator_inner n p t ht ht1 m e]
  have h := uniform_marks_average p hp hp1 n (fun sampled =>
    markAverage (1-Real.exp (-t)) n (fun retained =>
      if m ≤ thinnedRankPrefix n (sampled ∘ e) retained then (1 : ℝ) else 0))
  exact h.trans (markAverage_reindex p hp hp1 e (fun sampled =>
    markAverage (1-Real.exp (-t)) n (fun retained =>
      if m ≤ thinnedRankPrefix n sampled retained then (1 : ℝ) else 0)))

theorem rankThinningIndicator_measurable {n : ℕ} (p t : ℝ) (m : ℕ) (e : Equiv.Perm (Fin n)) :
    Measurable (fun x : (Fin n → ℝ) × PricingSeed n => rankThinningIndicator p t m e x.1 x.2) := by
  have hsample : Measurable (fun x : (Fin n → ℝ) × PricingSeed n =>
      fun i => decide (x.1 (e i) ≤ p)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_private_mark p).comp ((measurable_pi_apply (e i)).comp measurable_fst)
  have hthin : Measurable (fun x : (Fin n → ℝ) × PricingSeed n =>
      fun i => thinningMark t (x.2.1 (e i), x.2.2 (e i))) := by
    apply measurable_pi_lambda
    intro i
    exact (thinningMark_measurable t).comp
      (((measurable_pi_apply (e i)).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply (e i)).comp measurable_snd.snd))
  exact (show Measurable (fun x : (Fin n → Bool) × (Fin n → Bool) =>
    if m ≤ thinnedRankPrefix n x.1 x.2 then (1 : ℝ) else 0) from Measurable.of_discrete).comp
      (hsample.prodMk hthin)

theorem rankThinningIndicator_integrable {n : ℕ} (p t : ℝ) (m : ℕ) (e : Equiv.Perm (Fin n)) :
    Integrable (fun x : (Fin n → ℝ) × PricingSeed n => rankThinningIndicator p t m e x.1 x.2)
      ((uniformClocks n).prod (pricingLaw n)) := by
  haveI := pricingLaw_probability n
  apply Integrable.of_bound (rankThinningIndicator_measurable p t m e).aestronglyMeasurable 1
  filter_upwards with x
  unfold rankThinningIndicator
  split_ifs <;> norm_num

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankPrefixLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Joint window event among the first l ranks, with no sampled flags left. -/
noncomputable def prefixWindowCrossing {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (l : ℕ) (times : Fin n → ℝ) : ℝ :=
  if ∃ d : Fin (k-q.m+1), barrier q k (d.val+1) ≤
    ∑ i : Fin n, if (t-window q k (d.val+1) t < times i ∧ times i ≤ t) ∧ i.val < l
      then (1 : ℕ) else 0 then 1 else 0

theorem rankCrossingIndicator_eq_prefix {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) (flags : Fin n → ℝ) (seed : PricingSeed n) :
    rankCrossingIndicator q k t e flags seed =
      prefixWindowCrossing q k t (rankedPrefixLength n (fun i => decide (flags (e i) ≤ q.p)))
        (fun i => seed.1 (e i)) := by
  unfold rankCrossingIndicator prefixWindowCrossing
  simp only [thinnedRankPrefix_eq_length_sum, decide_eq_true_eq]

/-- Exact geometric-prefix decomposition of the sampled crossing event for
fixed timestamps. It retains the joint event over all windows. -/
theorem rankCrossingIndicator_sample_average {n : ℕ} (q : Parameters) (k : ℕ)
    (hp : 0 ≤ q.p) (hp1 : q.p ≤ 1) (t : ℝ) (e : Equiv.Perm (Fin n)) (seed : PricingSeed n) :
    (∫ flags, rankCrossingIndicator q k t e flags seed ∂uniformClocks n) =
      (∑ j ∈ range n, q.p*(1-q.p)^j*prefixWindowCrossing q k t j (fun i => seed.1 (e i))) +
        (1-q.p)^n*prefixWindowCrossing q k t n (fun i => seed.1 (e i)) := by
  simp_rw [rankCrossingIndicator_eq_prefix]
  have h := uniform_marks_average q.p hp hp1 n (fun sampled =>
    prefixWindowCrossing q k t (rankedPrefixLength n (sampled ∘ e)) (fun i => seed.1 (e i)))
  have hr := markAverage_reindex q.p hp hp1 e (fun sampled =>
    prefixWindowCrossing q k t (rankedPrefixLength n sampled) (fun i => seed.1 (e i)))
  exact (h.trans hr).trans (rankedPrefixLength_average q.p n
    (fun j => prefixWindowCrossing q k t j (fun i => seed.1 (e i))))

theorem prefixWindowCrossing_measurable {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ) (l : ℕ) :
    Measurable (prefixWindowCrossing (n := n) q k t l) := by
  have hmarks : Measurable (fun times : Fin n → ℝ => fun d : Fin (k-q.m+1) => fun i : Fin n =>
      decide (t-window q k (d.val+1) t < times i ∧ times i ≤ t)) := by
    apply measurable_pi_lambda
    intro d
    apply measurable_pi_lambda
    intro i
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hF := (show Measurable (fun marks : Fin (k-q.m+1) → Fin n → Bool =>
      if ∃ d, barrier q k (d.val+1) ≤ ∑ i : Fin n,
        if marks d i = true ∧ i.val < l then (1 : ℕ) else 0 then (1 : ℝ) else 0)
      from Measurable.of_discrete).comp hmarks
  unfold prefixWindowCrossing
  simpa only [Function.comp_def, decide_eq_true_eq] using hF

theorem prefixWindowCrossing_integrable {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ) (l : ℕ)
    (e : Equiv.Perm (Fin n)) :
    Integrable (fun seed : PricingSeed n => prefixWindowCrossing q k t l (fun i => seed.1 (e i)))
      (pricingLaw n) := by
  haveI := pricingLaw_probability n
  have htimes : Measurable (fun seed : PricingSeed n => fun i => seed.1 (e i)) := by
    apply measurable_pi_lambda
    intro i
    exact (measurable_pi_apply (e i)).comp measurable_fst
  apply Integrable.of_bound ((prefixWindowCrossing_measurable q k t l).comp htimes).aestronglyMeasurable 1
  filter_upwards with seed
  dsimp only [Function.comp_def]
  unfold prefixWindowCrossing
  split_ifs <;> norm_num

/-- Exact finite geometric mixture after averaging timestamps as well. The
last summand is the all-unsampled remainder, not an omitted error term. -/
theorem rankCrossingProbability_geometric {n : ℕ} (q : Parameters) (k : ℕ)
    (hp : 0 ≤ q.p) (hp1 : q.p ≤ 1) (t : ℝ) (e : Equiv.Perm (Fin n)) :
    (∫ flags, ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n ∂uniformClocks n) =
      (∑ j ∈ range n, q.p*(1-q.p)^j*
        ∫ seed, prefixWindowCrossing q k t j (fun i => seed.1 (e i)) ∂pricingLaw n) +
      (1-q.p)^n * ∫ seed, prefixWindowCrossing q k t n (fun i => seed.1 (e i)) ∂pricingLaw n := by
  haveI := pricingLaw_probability n
  rw [integral_integral_swap (rankCrossingIndicator_integrable q k t e)]
  simp_rw [rankCrossingIndicator_sample_average q k hp hp1 t e]
  rw [integral_add (integrable_finset_sum _ (fun j _ =>
    (prefixWindowCrossing_integrable q k t j e).const_mul _))
    ((prefixWindowCrossing_integrable q k t n e).const_mul _)]
  rw [integral_finset_sum _ (fun j _ => (prefixWindowCrossing_integrable q k t j e).const_mul _)]
  simp only [integral_const_mul]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowCountHistogram -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem wordHistogram_sum_filter {ι : Type*} [Fintype ι] (n : ℕ) (word : Fin n → ι) (B : Finset ι) :
    (∑ i ∈ B, wordHistogram n word i) = (univ.filter (fun j : Fin n => word j ∈ B)).card := by
  simp only [wordHistogram, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [sum_comm]
  simp [eq_comm]

/-- Nested window counts are exactly cumulative category histogram counts. -/
theorem window_count_eq_histogram (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (n : ℕ) (times : Fin n → ℝ) (d : ℕ) (hd : d ≤ D) :
    (∑ i ∈ univ.filter (fun i : Fin (D+1) => i.val < d),
      wordHistogram n (fun j => windowCategory D w t (times j)) i) =
      (univ.filter (fun j : Fin n => t-w d < times j ∧ times j ≤ t)).card := by
  rw [wordHistogram_sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, windowCategory_lt_iff D w hw hw0 t _ d hd]

noncomputable def histogramCrosses (q : Parameters) (k : ℕ)
    (counts : Fin (k-q.m+2) →₀ ℕ) : Prop :=
  ∃ d : Fin (k-q.m+1), barrier q k (d.val+1) ≤
    ∑ i ∈ univ.filter (fun i : Fin (k-q.m+2) => i.val < d.val+1), counts i

/-- The full-prefix crossing test is exactly the joint histogram event, using
one timestamp partition for all barriers. -/
theorem prefixWindowCrossing_eq_histogram {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (t : ℝ) (ht : 0 ≤ t) (times : Fin n → ℝ) :
    prefixWindowCrossing q k t n times =
      if histogramCrosses q k (wordHistogram n (fun j =>
        windowCategory (k-q.m+1) (fun d => window q k d t) t (times j))) then (1 : ℝ) else 0 := by
  have hw := window_monotone_threshold q k hk t ht
  have hw0 : window q k 0 t = 0 := by simp only [window, ite_true]
  unfold prefixWindowCrossing histogramCrosses
  congr 1
  apply propext
  apply exists_congr
  intro d
  have h := window_count_eq_histogram (k-q.m+1) (fun d => window q k d t) hw hw0 t n times
    (d.val+1) (by have := d.isLt; omega)
  rw [h]
  simp only [Fin.isLt, and_true]
  congr 1
  simp

theorem wordHistogram_total {ι : Type*} [Fintype ι] (n : ℕ) (word : Fin n → ι) :
    (wordHistogram n word).sum (fun _ m => m) = n := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [wordHistogram, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [sum_comm]
  simp

/-- Every surviving inside-window histogram lies in a finite box of side k. -/
theorem histogram_survives_bin_lt (q : Parameters) (k : ℕ) (counts : Fin (k-q.m+2) →₀ ℕ)
    (h : ¬ histogramCrosses q k counts) (i : Fin (k-q.m+2)) (hi : i.val < k-q.m+1) :
    counts i < k := by
  have hn := not_exists.mp h (Fin.last (k-q.m))
  have hb : barrier q k (k-q.m+1) = k := by
    simp only [barrier, show ¬ k-q.m+1 ≤ k-q.m by omega, ite_false]
  have hs : (∑ j ∈ univ.filter (fun j : Fin (k-q.m+2) => j.val < k-q.m+1), counts j) < k := by
    simpa only [Fin.val_last, hb] using lt_of_not_ge hn
  have hle : counts i ≤ ∑ j ∈ univ.filter (fun j : Fin (k-q.m+2) => j.val < k-q.m+1), counts j :=
    single_le_sum (fun _ _ => Nat.zero_le _) (by simp only [mem_filter, mem_univ, true_and]; exact hi)
  exact hle.trans_lt hs

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.HistogramReconstruction -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def histogramPrefix {D : ℕ} (counts : Fin (D+1) →₀ ℕ) (d : ℕ) : ℕ :=
  ∑ i ∈ univ.filter (fun i : Fin (D+1) => i.val < d), counts i

@[simp] theorem histogramPrefix_zero {D : ℕ} (counts : Fin (D+1) →₀ ℕ) :
    histogramPrefix counts 0 = 0 := by simp [histogramPrefix]

theorem histogramPrefix_succ {D : ℕ} (counts : Fin (D+1) →₀ ℕ) (d : ℕ) (hd : d ≤ D) :
    histogramPrefix counts (d+1) = histogramPrefix counts d + counts ⟨d, by omega⟩ := by
  have he : univ.filter (fun i : Fin (D+1) => i.val < d+1) =
      insert ⟨d, by omega⟩ (univ.filter (fun i : Fin (D+1) => i.val < d)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  unfold histogramPrefix
  rw [he, sum_insert (by simp)]
  omega

theorem histogramPrefix_monotone {D : ℕ} (counts : Fin (D+1) →₀ ℕ) :
    Monotone (histogramPrefix counts) := by
  intro d e h
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  · intros; exact Nat.zero_le _

theorem histogramPrefix_total {D : ℕ} (counts : Fin (D+1) →₀ ℕ) :
    histogramPrefix counts D + counts (Fin.last D) = counts.sum (fun _ m => m) := by
  have hs := histogramPrefix_succ counts D le_rfl
  change histogramPrefix counts (D+1) = histogramPrefix counts D + counts (Fin.last D) at hs
  rw [← hs]
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [histogramPrefix, Fin.isLt, filter_true]

theorem histogramPrefix_eq_incrementTotal {D : ℕ} (counts : Fin (D+1) →₀ ℕ)
    (z : ℕ → ℕ) (hz : ∀ i : Fin D, counts i.castSucc = z i.val) (d : ℕ) (hd : d ≤ D) :
    histogramPrefix counts d = incrementTotal z d := by
  induction d with
  | zero => simp [incrementTotal]
  | succ d ih =>
    rw [histogramPrefix_succ counts d (by omega), ih (by omega), incrementTotal_succ]
    rw [show counts ⟨d, by omega⟩ = z d from hz ⟨d, by omega⟩]

theorem histogram_inside_iff_prefix {D : ℕ} (counts : Fin (D+1) →₀ ℕ) (z : ℕ → ℕ) :
    (∀ i : Fin D, counts i.castSucc = z i.val) ↔
      ∀ d, d ≤ D → histogramPrefix counts d = incrementTotal z d := by
  constructor
  · exact fun h d hd => histogramPrefix_eq_incrementTotal counts z h d hd
  · intro h i
    have h₁ := h (i.val+1) (by have := i.isLt; omega)
    have h₀ := h i.val (by have := i.isLt; omega)
    rw [histogramPrefix_succ counts i.val (by have := i.isLt; omega), incrementTotal_succ, h₀] at h₁
    exact Nat.add_left_cancel h₁

theorem histogram_eq_window_iff {D n : ℕ} (counts : Fin (D+1) →₀ ℕ)
    (htotal : counts.sum (fun _ m => m) = n) (z : ℕ → ℕ) (r : ℕ)
    (hn : n = incrementTotal z D+r) :
    counts = windowHistogram D z r ↔ ∀ i : Fin D, counts i.castSucc = z i.val := by
  constructor
  · intro h i
    rw [h, windowHistogram_apply]
    simp
  · intro h
    have hp := histogramPrefix_eq_incrementTotal counts z h D le_rfl
    have ht := histogramPrefix_total counts
    rw [htotal, hn, hp] at ht
    have hout : counts (Fin.last D) = r := Nat.add_left_cancel ht
    ext i
    rw [windowHistogram_apply]
    split_ifs with hi
    · exact h ⟨i.val, hi⟩
    · have he : i = Fin.last D := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
      rw [he, hout]

theorem histogram_inside_total_le {D n : ℕ} (counts : Fin (D+1) →₀ ℕ)
    (htotal : counts.sum (fun _ m => m) = n) (z : ℕ → ℕ)
    (h : ∀ i : Fin D, counts i.castSucc = z i.val) : incrementTotal z D ≤ n := by
  have ht := histogramPrefix_total counts
  rw [histogramPrefix_eq_incrementTotal counts z h D le_rfl, htotal] at ht
  omega

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.GeometricJointMass -/
section
/-! Summation over the number of prefix arrivals outside the final window.
This proves the numerical mass formula, not its identification with timestamps. -/
namespace SubmodularSecretary.PoissonPrices
open Finset

theorem geometric_outside_mass_hasSum (p w C B : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (Z : ℕ) :
    HasSum (fun r : ℕ => p*(1-p)^(Z+r)*((Z+r).choose Z : ℝ)*C*B*(1-w)^r)
      (p*(1-p)^Z*C*B/(p+(1-p)*w)^(Z+1)) := by
  let r := (1-p)*(1-w)
  have hr : 0 ≤ r := mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hw1)
  have hr1 : r < 1 := by
    have h := mul_le_mul_of_nonneg_left (show 1-w ≤ 1 by linarith) (sub_nonneg.mpr hp1.le)
    dsimp [r]
    nlinarith
  have hnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have hd : 1-r = p+(1-p)*w := by dsimp [r]; ring
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one Z hnorm).mul_left (p*(1-p)^Z*C*B)
  rw [hd] at h
  have heq : p*(1-p)^Z*C*B*(1/(p+(1-p)*w)^(Z+1)) =
      p*(1-p)^Z*C*B/(p+(1-p)*w)^(Z+1) := by ring
  rw [heq] at h
  apply h.congr_fun
  intro j
  simp only [r, pow_add, mul_pow, Nat.add_comm]
  ring

theorem geometric_mass_normalize (p w C B : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hw : 0 ≤ w) (Z : ℕ) :
    p*(1-p)^Z*C*B/(p+(1-p)*w)^(Z+1) =
      (p/(1-p))*C*B/(p/(1-p)+w)^(Z+1) := by
  have hp0 : 1-p ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
  have ha : p/(1-p)+w ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (div_pos hp (sub_pos.mpr hp1)) hw)
  have heq : p+(1-p)*w = (1-p)*(p/(1-p)+w) := by field_simp
  rw [heq, mul_pow, pow_succ (1-p)]
  field_simp
  <;> ring

/-- The geometric mixture of the multinomial terms is exactly the joint Cox
kernel product. The separate timestamp-counting lemma is still required. -/
theorem geometric_joint_mass_eq_cox (p : ℝ) (w : ℕ → ℝ) (z : ℕ → ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hw0 : w 0 = 0) (hw : ∀ d, 0 ≤ w d)
    (D : ℕ) (hw1 : w D ≤ 1) :
    HasSum (fun r : ℕ =>
      p*(1-p)^(incrementTotal z D+r)*((incrementTotal z D+r).choose (incrementTotal z D) : ℝ)*
        (incrementCoefficient z D : ℝ)*(∏ d ∈ range D, (w (d+1)-w d)^(z d))*(1-w D)^r)
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (incrementTotal z d) (z d)) := by
  have ha : 0 < p/(1-p) := div_pos hp (sub_pos.mpr hp1)
  rw [cox_joint_product _ w z hw0 ha.ne' (fun d => ne_of_gt (add_pos_of_pos_of_nonneg ha (hw d)))]
  rw [← geometric_mass_normalize p (w D) _ _ hp hp1 (hw D)]
  exact geometric_outside_mass_hasSum p (w D) _ _ hp hp1 (hw D) hw1 (incrementTotal z D)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowJointLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem windowHistogram_mass_prod (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : w 0 = 0) (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (z : ℕ → ℕ) (r : ℕ) :
    (windowHistogram D z r).prod (fun i m => categoryMass (windowCategory D w t) i ^ m) =
      (∏ d ∈ range D, (w (d+1)-w d)^(z d))*(1-w D)^r := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_castSucc]
  simp only [windowHistogram_apply, Fin.val_castSucc, Fin.isLt, ite_true,
    Fin.val_last, lt_self_iff_false, ite_false]
  simp_rw [windowCategory_mass D w hw hw0 t ht1 hwD,
    windowCategory_outside_mass D w hw hw0 t ht1 hwD]
  rw [Fin.prod_univ_eq_prod_range (fun d => (w (d+1)-w d)^(z d)) D]

/-- The exact joint mass of all disjoint window increments and the outside
count, under the actual finite product of uniform timestamps. -/
theorem uniform_window_histogram_mass (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w)
    (hw0 : w 0 = 0) (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (z : ℕ → ℕ) (r : ℕ) :
    (∫ times, if wordHistogram (incrementTotal z D+r) (fun j => windowCategory D w t (times j)) =
      windowHistogram D z r then (1 : ℝ) else 0 ∂uniformClocks (incrementTotal z D+r)) =
      ((incrementTotal z D+r).choose (incrementTotal z D) : ℝ) * (incrementCoefficient z D : ℝ) *
        (∏ d ∈ range D, (w (d+1)-w d)^(z d))*(1-w D)^r := by
  have h := uniform_category_histogram (windowCategory D w t) (windowCategory_measurable D w t)
    (incrementTotal z D+r) (windowHistogram D z r)
  rw [windowHistogram_total, if_pos rfl, windowHistogram_multinomial, Nat.cast_mul,
    windowHistogram_mass_prod D w hw hw0 t ht1 hwD] at h
  simp only [mul_assoc] at h ⊢
  convert h using 1
  apply integral_congr_ae
  filter_upwards with times
  split_ifs <;> rfl

/-- Exact Cox joint law after summing the geometric number of ranks. This is
a timestamp probability identity for each fixed vector of window increments;
assembling all surviving vectors into the crossing event remains separate. -/
theorem window_joint_mass_hasSum (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (z : ℕ → ℕ) :
    HasSum (fun r : ℕ => p*(1-p)^(incrementTotal z D+r)*
      ∫ times, if wordHistogram (incrementTotal z D+r) (fun j => windowCategory D w t (times j)) =
        windowHistogram D z r then (1 : ℝ) else 0 ∂uniformClocks (incrementTotal z D+r))
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (incrementTotal z d) (z d)) := by
  have hwpos : ∀ d, 0 ≤ w d := fun d => by simpa only [hw0] using hw (Nat.zero_le d)
  have h := geometric_joint_mass_eq_cox p w z hp hp1 hw0 hwpos D (hwD.trans ht1)
  apply h.congr_fun
  intro r
  rw [uniform_window_histogram_mass D w hw hw0 t ht1 hwD]
  ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowIncrementSeries -/
section
set_option maxHeartbeats 800000

namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- The actual joint inside-bin event, with unrestricted outside count. -/
noncomputable def windowIncrementProbability (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (z : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∫ times, if ∀ i : Fin D,
    wordHistogram n (fun j => windowCategory D w t (times j)) i.castSucc = z i.val
    then (1 : ℝ) else 0 ∂uniformClocks n

theorem windowIncrementProbability_add (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (z : ℕ → ℕ) (r : ℕ) :
    windowIncrementProbability D w t z (incrementTotal z D+r) =
      ∫ times, if wordHistogram (incrementTotal z D+r)
        (fun j => windowCategory D w t (times j)) = windowHistogram D z r
        then (1 : ℝ) else 0 ∂uniformClocks (incrementTotal z D+r) := by
  apply integral_congr_ae
  filter_upwards with times
  have h := histogram_eq_window_iff
    (wordHistogram (incrementTotal z D+r) (fun j => windowCategory D w t (times j)))
    (wordHistogram_total _ _) z r rfl
  simp only [h]

theorem windowIncrementProbability_zero (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (z : ℕ → ℕ) (n : ℕ) (hn : n < incrementTotal z D) :
    windowIncrementProbability D w t z n = 0 := by
  unfold windowIncrementProbability
  have hzero (times : Fin n → ℝ) : ¬ ∀ i : Fin D,
      wordHistogram n (fun j => windowCategory D w t (times j)) i.castSucc = z i.val := by
    intro h
    exact (not_le_of_gt hn) (histogram_inside_total_le _ (wordHistogram_total _ _) z h)
  simp only [hzero, ite_false, integral_zero]

/-- Unrestricted geometric-prefix mass of each inside-bin vector, indexed by
all prefix lengths. Initial lengths below the required count contribute zero. -/
theorem windowIncrementProbability_hasSum (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (z : ℕ → ℕ) :
    HasSum (fun n : ℕ => p*(1-p)^n * windowIncrementProbability D w t z n)
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (incrementTotal z d) (z d)) := by
  have h := window_joint_mass_hasSum p hp hp1 D w hw hw0 t ht1 hwD z
  have hshift : HasSum (fun r : ℕ => p*(1-p)^(r+incrementTotal z D) *
      windowIncrementProbability D w t z (r+incrementTotal z D))
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (incrementTotal z d) (z d)) := by
    apply h.congr_fun
    intro r
    rw [Nat.add_comm r (incrementTotal z D), windowIncrementProbability_add]
  have hfull := (hasSum_nat_add_iff (f := fun n : ℕ =>
    p*(1-p)^n * windowIncrementProbability D w t z n) (incrementTotal z D)).mp hshift
  have hzero : (∑ n ∈ range (incrementTotal z D),
      p*(1-p)^n * windowIncrementProbability D w t z n) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [windowIncrementProbability_zero D w t z n (mem_range.mp hn), mul_zero]
  simpa only [hzero, add_zero] using hfull

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowCountSeries -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- A joint cylinder for the cumulative counts of all nested windows. -/
noncomputable def windowCountProbability (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (s : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∫ times, if ∀ d, d ≤ D →
    histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) d = s d
    then (1 : ℝ) else 0 ∂uniformClocks n

theorem incrementTotal_differences (D : ℕ) (s : ℕ → ℕ) (hzero : s 0 = 0)
    (hmono : ∀ j, j < D → s j ≤ s (j+1)) (d : ℕ) (hd : d ≤ D) :
    incrementTotal (fun j => s (j+1)-s j) d = s d := by
  induction d with
  | zero => simp [incrementTotal, hzero]
  | succ d ih =>
    rw [incrementTotal_succ, ih (by omega)]
    exact Nat.add_sub_of_le (hmono d (by omega))

theorem windowCountProbability_increments (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (s : ℕ → ℕ) (hzero : s 0 = 0) (hmono : ∀ j, j < D → s j ≤ s (j+1)) (n : ℕ) :
    windowCountProbability D w t s n =
      windowIncrementProbability D w t (fun j => s (j+1)-s j) n := by
  apply integral_congr_ae
  filter_upwards with times
  have h := histogram_inside_iff_prefix
    (wordHistogram n (fun j => windowCategory D w t (times j))) (fun j => s (j+1)-s j)
  have he : (∀ d, d ≤ D → histogramPrefix
      (wordHistogram n (fun j => windowCategory D w t (times j))) d = s d) ↔
      (∀ i : Fin D, wordHistogram n (fun j => windowCategory D w t (times j)) i.castSucc =
        s (i.val+1)-s i.val) := by
    rw [h]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro hd
    rw [incrementTotal_differences D s hzero hmono d hd]
  simp only [he]

/-- A decreasing count trajectory is impossible under nested windows. -/
theorem windowCountProbability_decrease (D : ℕ) (w : ℕ → ℝ) (t : ℝ)
    (s : ℕ → ℕ) (j : ℕ) (hj : j < D) (hdec : s (j+1) < s j) (n : ℕ) :
    windowCountProbability D w t s n = 0 := by
  unfold windowCountProbability
  have hzero (times : Fin n → ℝ) : ¬ ∀ d, d ≤ D →
      histogramPrefix (wordHistogram n (fun j => windowCategory D w t (times j))) d = s d := by
    intro h
    have hm := histogramPrefix_monotone
      (wordHistogram n (fun j => windowCategory D w t (times j))) (Nat.le_succ j)
    rw [h j (by omega), h (j+1) (by omega)] at hm
    omega
  simp only [hzero, ite_false, integral_zero]

/-- Exact joint law for each increasing cumulative-count trajectory, after
mixing over every finite timestamp-prefix length. -/
theorem windowCountProbability_hasSum (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (D : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t)
    (s : ℕ → ℕ) (hzero : s 0 = 0) (hmono : ∀ j, j < D → s j ≤ s (j+1)) :
    HasSum (fun n : ℕ => p*(1-p)^n * windowCountProbability D w t s n)
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (s d) (s (d+1)-s d)) := by
  have h := windowIncrementProbability_hasSum p hp hp1 D w hw hw0 t ht1 hwD (fun j => s (j+1)-s j)
  have he : (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1))
      (incrementTotal (fun j => s (j+1)-s j) d) (s (d+1)-s d)) =
      (∏ d ∈ range D, coxIncrement (p/(1-p)) (w d) (w (d+1)) (s d) (s (d+1)-s d)) := by
    apply prod_congr rfl
    intro d hd
    rw [incrementTotal_differences D s hzero hmono d (Nat.le_of_lt (mem_range.mp hd))]
  rw [he] at h
  apply h.congr_fun
  intro n
  rw [windowCountProbability_increments D w t s hzero hmono]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxMass -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def coxTransition (a s t : ℝ) (x y : ℕ) : ℝ :=
  if x ≤ y then coxIncrement a s t x (y-x) else 0

theorem coxTransition_nonnegative (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (x y : ℕ) : 0 ≤ coxTransition a s t x y := by
  unfold coxTransition
  split_ifs
  · exact coxIncrement_nonnegative a s t ha hs hst x _
  · exact le_rfl

theorem coxTransition_sum_range (a s t : ℝ) (x B : ℕ) :
    (∑ y ∈ range B, coxTransition a s t x y) =
      ∑ j ∈ range (B-x), coxIncrement a s t x j := by
  unfold coxTransition
  rw [← sum_filter]
  apply sum_bij (fun y _ => y-x)
  · intro y hy
    have hy' := mem_filter.mp hy
    simp only [mem_range] at hy' ⊢
    omega
  · intro y hy z hz heq
    have hy' := (mem_filter.mp hy).2
    have hz' := (mem_filter.mp hz).2
    omega
  · intro j hj
    have hj' := mem_range.mp hj
    refine ⟨x+j, mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro y hy
    rfl

theorem coxTransition_row_bound (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hst : s ≤ t)
    (x B : ℕ) : (∑ y ∈ range B, coxTransition a s t x y) ≤ 1 := by
  rw [coxTransition_sum_range]
  have h := coxIncrement_hasSum a s t ha hs hst x
  exact (Summable.sum_le_tsum (range (B-x))
    (fun j _ => coxIncrement_nonnegative a s t ha hs hst x j) h.summable).trans_eq h.tsum_eq

/-- Every finite partial sum of retained mass is at most one. No numeric
certificate or interpretation of the actual crossing event is assumed. -/
theorem retainedMass_sum_le_one (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) (ht : 0 ≤ t) (d B : ℕ) :
    (∑ y ∈ range B, retainedMass q k t d y) ≤ 1 := by
  induction d generalizing B with
  | zero => cases B <;> simp [retainedMass]
  | succ d ih =>
    let a := q.p/(1-q.p)
    let s := window q k d t
    let u := window q k (d+1) t
    have ha : 0 < a := div_pos hp (sub_pos.mpr hp1)
    have hs : 0 ≤ s := (window_bounds q k d t ht).1
    have hsu : s ≤ u := window_monotone_threshold q k hk t ht (Nat.le_succ d)
    have hnon (x : ℕ) := retainedMass_nonnegative q k hk hp hp1 t ht d x
    have hpoint (y : ℕ) (hy : y ∈ range B) :
        retainedMass q k t (d+1) y ≤ ∑ x ∈ range B,
          retainedMass q k t d x * coxTransition a s u x y := by
      rw [retainedMass_step]
      split_ifs with hbar
      · have heq : (∑ x ∈ range (y+1), retainedMass q k t d x *
            coxIncrement a s u x (y-x)) = ∑ x ∈ range B,
              retainedMass q k t d x * coxTransition a s u x y := by
          calc
            _ = ∑ x ∈ range (y+1), retainedMass q k t d x * coxTransition a s u x y := by
              apply sum_congr rfl
              intro x hx
              rw [coxTransition, if_pos (by have := mem_range.mp hx; omega)]
            _ = _ := sum_subset (range_mono (by have := mem_range.mp hy; omega)) (by
              intro x hx hnot
              have hxy : ¬ x ≤ y := by simp only [mem_range] at hnot; omega
              simp only [coxTransition, hxy, ite_false, mul_zero])
        exact heq.le
      · exact sum_nonneg (fun x hx => mul_nonneg (hnon x) (coxTransition_nonnegative a s u ha hs hsu x y))
    calc
      _ ≤ ∑ y ∈ range B, ∑ x ∈ range B, retainedMass q k t d x * coxTransition a s u x y :=
        sum_le_sum hpoint
      _ = ∑ x ∈ range B, retainedMass q k t d x * (∑ y ∈ range B, coxTransition a s u x y) := by
        rw [sum_comm]
        simp only [mul_sum]
      _ ≤ ∑ x ∈ range B, retainedMass q k t d x := by
        apply sum_le_sum
        intro x hx
        exact (mul_le_mul_of_nonneg_left (coxTransition_row_bound a s u ha hs hsu x B) (hnon x)).trans_eq (mul_one _)
      _ ≤ 1 := ih B

theorem crossing_bounds (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ crossing q k t ∧ crossing q k t ≤ 1 := by
  have hu := retainedMass_sum_le_one q k hk hp hp1 t ht (k-q.m+1) k
  have hl := sum_nonneg (fun y (_ : y ∈ range k) =>
    retainedMass_nonnegative q k hk hp hp1 t ht (k-q.m+1) y)
  unfold crossing
  constructor <;> linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxComposition -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset

noncomputable def waitingWeight (p : ℝ) (x j : ℕ) : ℝ :=
  ((x+j).choose x : ℝ)*p^(x+1)*(1-p)^j

/-- Exact negative-binomial composition, as a finite polynomial identity. -/
theorem waitingWeight_comp (p r : ℝ) (x n : ℕ) :
    (∑ j ∈ range (n+1), waitingWeight p x j * waitingWeight r (x+j) (n-j)) =
      waitingWeight (p*r) x n := by
  have hterm (j : ℕ) (hj : j ∈ range (n+1)) :
      waitingWeight p x j * waitingWeight r (x+j) (n-j) =
        (((x+n).choose x : ℝ)*(p*r)^(x+1))*
          ((r*(1-p))^j*(1-r)^(n-j)*(n.choose j : ℝ)) := by
    have hjn : j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
    have hchoose : ((x+j).choose x : ℝ)*((x+n).choose (x+j) : ℝ) =
        ((x+n).choose x : ℝ)*(n.choose j : ℝ) := by
      rw [mul_comm]
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := x+n) (k := x+j) (s := x) (Nat.le_add_right _ _)))
    calc
      _ = (((x+j).choose x : ℝ)*((x+n).choose (x+j) : ℝ))*
          (p*r)^(x+1)*(r*(1-p))^j*(1-r)^(n-j) := by
        simp only [waitingWeight, show x+j+(n-j) = x+n by omega,
          show x+j+1 = (x+1)+j by omega, pow_add, mul_pow]
        ring
      _ = _ := by rw [hchoose]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← add_pow]
  rw [show r*(1-p)+(1-r) = 1-p*r by ring]
  rfl

theorem coxIncrement_eq_waiting (a s t : ℝ) (ht : a+t ≠ 0) (x j : ℕ) :
    coxIncrement a s t x j = waitingWeight ((a+s)/(a+t)) x j := by
  have heq : (t-s)/(a+t) = 1-(a+s)/(a+t) := by field_simp; ring
  simp only [coxIncrement, waitingWeight, heq]

/-- Refining a time grid preserves the finite Cox count transition law. -/
theorem coxIncrement_comp (a s t u : ℝ) (ht : a+t ≠ 0) (hu : a+u ≠ 0) (x n : ℕ) :
    (∑ j ∈ range (n+1), coxIncrement a s t x j * coxIncrement a t u (x+j) (n-j)) =
      coxIncrement a s u x n := by
  simp_rw [coxIncrement_eq_waiting a s t ht, coxIncrement_eq_waiting a t u hu,
    coxIncrement_eq_waiting a s u hu]
  rw [waitingWeight_comp]
  have heq : (a+s)/(a+t)*((a+t)/(a+u)) = (a+s)/(a+u) := by
    field_simp
  rw [heq]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxFinite -/
section
/-! A finite count chain, lumping every count at least B into the last state.
Its transition rows are honest probability vectors and never decrease counts.
This construction is internal analysis, not an assumption on the actual policy. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def coxFiniteRow (B : ℕ) (a s t : ℝ) (x y : Fin (B+1)) : ℝ :=
  if y.val < B then coxTransition a s t x.val y.val else
    1 - ∑ z ∈ range B, coxTransition a s t x.val z

theorem coxFiniteRow_nonnegative (B : ℕ) (a s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s)
    (hst : s ≤ t) (x y : Fin (B+1)) : 0 ≤ coxFiniteRow B a s t x y := by
  unfold coxFiniteRow
  split_ifs
  · exact coxTransition_nonnegative a s t ha hs hst x.val y.val
  · exact sub_nonneg.mpr (coxTransition_row_bound a s t ha hs hst x.val B)

theorem coxFiniteRow_sum (B : ℕ) (a s t : ℝ) (x : Fin (B+1)) :
    (∑ y : Fin (B+1), coxFiniteRow B a s t x y) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coxFiniteRow, Fin.val_castSucc, Fin.isLt, ite_true, Fin.val_last,
    lt_self_iff_false, ite_false]
  rw [Fin.sum_univ_eq_sum_range]
  simp

theorem coxFiniteRow_zero_of_lt (B : ℕ) (a s t : ℝ) (x y : Fin (B+1)) (hyx : y < x) :
    coxFiniteRow B a s t x y = 0 := by
  have hy : y.val < B := by have := x.isLt; exact lt_of_lt_of_le hyx (Nat.le_of_lt_succ x.isLt)
  have hxy : ¬ x.val ≤ y.val := not_le.mpr (show y.val < x.val from hyx)
  simp only [coxFiniteRow, hy, ite_true, coxTransition, hxy, ite_false]

theorem coxFiniteRow_top (B : ℕ) (a s t : ℝ) (y : Fin (B+1)) :
    coxFiniteRow B a s t (Fin.last B) y = if y = Fin.last B then 1 else 0 := by
  by_cases hy : y = Fin.last B
  · subst y
    simp only [coxFiniteRow, Fin.val_last, lt_self_iff_false, ite_false, ite_true]
    have hzero : (∑ z ∈ range B, coxTransition a s t B z) = 0 := by
      apply sum_eq_zero
      intro z hz
      simp only [coxTransition, not_le.mpr (mem_range.mp hz), ite_false]
    rw [hzero, sub_zero]
  · rw [if_neg hy]
    apply coxFiniteRow_zero_of_lt
    have hle : y ≤ Fin.last B := Fin.le_last y
    exact lt_of_le_of_ne hle hy

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxKilled -/
section
/-! The retained-mass recursion is exactly the surviving mass of a finite
capped count chain killed at each barrier. Its relation to the independent
geometric-prefix arrival model is still a separate proof obligation. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def killedCoxMass (q : Parameters) (k : ℕ) (t : ℝ) : ℕ → Fin (k+1) → ℝ
  | 0, y => if y.val = 0 then 1 else 0
  | d+1, y => if y.val < barrier q k (d+1) then
      ∑ x : Fin (k+1), killedCoxMass q k t d x *
        coxFiniteRow k (q.p/(1-q.p)) (window q k d t) (window q k (d+1) t) x y
    else 0

theorem barrier_le_budget (q : Parameters) (k d : ℕ) (hm : q.m ≤ k) : barrier q k d ≤ k := by
  unfold barrier
  split_ifs <;> omega

theorem retainedMass_zero_large (q : Parameters) (k : ℕ) (hk : 0 < k) (hm : q.m ≤ k)
    (t : ℝ) (d y : ℕ) (hy : k ≤ y) : retainedMass q k t d y = 0 := by
  cases d with
  | zero => simp only [retainedMass, show y ≠ 0 by omega, ite_false]
  | succ d =>
    have hb := barrier_le_budget q k (d+1) hm
    simp only [retainedMass, show ¬ y < barrier q k (d+1) by omega, ite_false]

/-- Exact identification with the finite killed chain, including the absorbing
state. This is a probability-model identity, not yet the actual-event bound. -/
theorem killedCoxMass_eq_retained (q : Parameters) (k : ℕ) (hm : q.m ≤ k)
    (t : ℝ) (d : ℕ) (y : Fin (k+1)) :
    killedCoxMass q k t d y = retainedMass q k t d y.val := by
  induction d generalizing y with
  | zero => rfl
  | succ d ih =>
    rw [killedCoxMass, retainedMass_step]
    split_ifs with hy
    · have hyk : y.val < k := hy.trans_le (barrier_le_budget q k (d+1) hm)
      simp only [coxFiniteRow, hyk, ite_true, ih]
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => retainedMass q k t d x *
        coxTransition (q.p/(1-q.p)) (window q k d t) (window q k (d+1) t) x y.val) (k+1)]
      simp only [coxTransition]
      have hfilter : (∑ x ∈ range (k+1), if x ≤ y.val then
            retainedMass q k t d x * coxIncrement (q.p/(1-q.p)) (window q k d t) (window q k (d+1) t) x (y.val-x) else 0) =
          ∑ x ∈ range (y.val+1), retainedMass q k t d x *
            coxIncrement (q.p/(1-q.p)) (window q k d t) (window q k (d+1) t) x (y.val-x) := by
        rw [← sum_filter]
        congr 1
        ext x
        simp only [mem_filter, mem_range]
        omega
      simpa only [mul_ite, mul_zero] using hfilter
    · rfl

theorem killedCoxMass_nonnegative (q : Parameters) (k : ℕ) (hk : 0 < k) (hm : q.m ≤ k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) (ht : 0 ≤ t) (d : ℕ) (y : Fin (k+1)) :
    0 ≤ killedCoxMass q k t d y := by
  rw [killedCoxMass_eq_retained q k hm]
  exact retainedMass_nonnegative q k hk hp hp1 t ht d y.val

/-- The paper's crossing value is one minus the total surviving finite-chain
mass at the last barrier. -/
theorem crossing_eq_killed_complement (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hm : q.m ≤ k) (t : ℝ) :
    crossing q k t = 1 - ∑ y : Fin (k+1), killedCoxMass q k t (k-q.m+1) y := by
  simp_rw [killedCoxMass_eq_retained q k hm]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, retainedMass_zero_large q k hk hm t _ k le_rfl, add_zero]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FinitePathAverage -/
section
/-! Finite trajectory expectations. All sums are finite; this supplies an
explicit common-path space for the count chain, without a stochastic axiom. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def finitePathAverage {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) : ℕ → ((ℕ → ι) → ℝ) → ℝ
  | 0, F => F (fun _ => x₀)
  | d+1, F => finitePathAverage x₀ P d (fun path =>
      ∑ y, P d (path d) y * F (Function.update path (d+1) y))

theorem finitePathAverage_congr {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (d : ℕ) (F G : (ℕ → ι) → ℝ)
    (h : ∀ path, F path = G path) : finitePathAverage x₀ P d F = finitePathAverage x₀ P d G := by
  congr 1
  exact funext h

theorem finitePathAverage_add {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (d : ℕ) (F G : (ℕ → ι) → ℝ) :
    finitePathAverage x₀ P d (fun path => F path + G path) =
      finitePathAverage x₀ P d F + finitePathAverage x₀ P d G := by
  induction d generalizing F G with
  | zero => rfl
  | succ d ih => simp only [finitePathAverage, mul_add, sum_add_distrib, ih]

theorem finitePathAverage_mul {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (d : ℕ) (c : ℝ) (F : (ℕ → ι) → ℝ) :
    finitePathAverage x₀ P d (fun path => c * F path) =
      c * finitePathAverage x₀ P d F := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    simp only [finitePathAverage]
    have hmul : ∀ a b : ℝ, a * (c * b) = c * (a * b) := fun a b => by ring
    simp_rw [hmul, ← mul_sum]
    exact ih _

theorem finitePathAverage_sum {ι α : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (d : ℕ) (s : Finset α) (F : α → (ℕ → ι) → ℝ) :
    finitePathAverage x₀ P d (fun path => ∑ z ∈ s, F z path) =
      ∑ z ∈ s, finitePathAverage x₀ P d (F z) := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    simp only [finitePathAverage, mul_sum]
    simp_rw [sum_comm (s := univ) (t := s)]
    exact ih _

theorem finitePathAverage_const {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (hP : ∀ d x, ∑ y, P d x y = 1) (d : ℕ) (c : ℝ) :
    finitePathAverage x₀ P d (fun _ => c) = c := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [finitePathAverage, ← sum_mul, hP, one_mul, ih]

theorem finitePathAverage_mono {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (hP : ∀ d x y, 0 ≤ P d x y) (d : ℕ)
    (F G : (ℕ → ι) → ℝ) (hFG : ∀ path, F path ≤ G path) :
    finitePathAverage x₀ P d F ≤ finitePathAverage x₀ P d G := by
  induction d generalizing F G with
  | zero => exact hFG _
  | succ d ih =>
    apply ih
    intro path
    exact sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hFG _) (hP d _ y))

/-- All barriers after the initial state, on a single trajectory. -/
def finitePathSurvives {ι : Type*} (b : ℕ → ι → Prop) (d : ℕ) (path : ℕ → ι) : Prop :=
  ∀ j, j < d → b (j+1) (path (j+1))

theorem finitePathSurvives_update {ι : Type*} (b : ℕ → ι → Prop)
    (d : ℕ) (path : ℕ → ι) (y : ι) :
    finitePathSurvives b (d+1) (Function.update path (d+1) y) ↔
      finitePathSurvives b d path ∧ b (d+1) y := by
  constructor
  · intro h
    constructor
    · intro j hj
      have he : j+1 ≠ d+1 := by omega
      simpa only [Function.update_of_ne he] using h j (by omega)
    · simpa only [Function.update_self] using h d (by omega)
  · rintro ⟨h, hy⟩ j hj
    by_cases he : j = d
    · subst j; simpa only [Function.update_self] using hy
    · have hne : j+1 ≠ d+1 := by omega
      simpa only [Function.update_of_ne hne] using h j (by omega)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FiniteKilledPath -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def finiteKilledMass {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (b : ℕ → ι → Prop) : ℕ → ι → ℝ
  | 0, y => if y = x₀ then 1 else 0
  | d+1, y => if b (d+1) y then ∑ x, finiteKilledMass x₀ P b d x * P d x y else 0

/-- The killed recursion is the exact marginal of the surviving trajectories.
No independence, measurability, or probability-model premise is assumed here. -/
theorem finitePathAverage_survival_endpoint {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (b : ℕ → ι → Prop) (d : ℕ) (F : ι → ℝ) :
    finitePathAverage x₀ P d (fun path => if finitePathSurvives b d path then F (path d) else 0) =
      ∑ x, finiteKilledMass x₀ P b d x * F x := by
  induction d generalizing F with
  | zero => simp [finitePathAverage, finitePathSurvives, finiteKilledMass]
  | succ d ih =>
    rw [finitePathAverage]
    simp only [finitePathSurvives_update, Function.update_self]
    have hrearrange : (fun path : ℕ → ι => ∑ y, P d (path d) y *
        (if finitePathSurvives b d path ∧ b (d+1) y then F y else 0)) =
        (fun path => if finitePathSurvives b d path then
          ∑ y, P d (path d) y * (if b (d+1) y then F y else 0) else 0) := by
      funext path
      by_cases h : finitePathSurvives b d path <;> simp [h]
    rw [hrearrange, ih (fun x => ∑ y, P d x y * (if b (d+1) y then F y else 0))]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y hy
    by_cases hb : b (d+1) y
    · simp only [finiteKilledMass, hb, ite_true, sum_mul, mul_assoc]
    · simp only [finiteKilledMass, hb, ite_false, mul_zero, sum_const_zero, zero_mul]

/-- Total mass killed by some barrier is the expectation of the crossing event
on the same finite trajectories used for every checkpoint. -/
theorem finitePathAverage_crossing {ι : Type*} [Fintype ι] (x₀ : ι)
    (P : ℕ → ι → ι → ℝ) (hP : ∀ d x, ∑ y, P d x y = 1)
    (b : ℕ → ι → Prop) (d : ℕ) :
    finitePathAverage x₀ P d (fun path => if ¬ finitePathSurvives b d path then 1 else 0) =
      1 - ∑ x, finiteKilledMass x₀ P b d x := by
  have hpoint : (fun path : ℕ → ι =>
      (if finitePathSurvives b d path then (1 : ℝ) else 0) +
      (if ¬ finitePathSurvives b d path then (1 : ℝ) else 0)) = (fun _ => 1) := by
    funext path
    by_cases h : finitePathSurvives b d path <;> simp [h]
  have hadd := finitePathAverage_add x₀ P d
    (fun path => if finitePathSurvives b d path then 1 else 0)
    (fun path => if ¬ finitePathSurvives b d path then 1 else 0)
  rw [hpoint, finitePathAverage_const x₀ P hP] at hadd
  have hsurv := finitePathAverage_survival_endpoint x₀ P b d (fun _ => 1)
  simp only [mul_one] at hsurv
  rw [hsurv] at hadd
  linarith

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxPath -/
section
/-! The crossing recursion as an explicit finite trajectory event. This is
an internal chain identity, not the missing ranked-prefix distribution law. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def coxPathAverage (q : Parameters) (k : ℕ) (t : ℝ) (d : ℕ)
    (F : (ℕ → Fin (k+1)) → ℝ) : ℝ :=
  finitePathAverage (0 : Fin (k+1))
    (fun j => coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t)) d F

def coxPathCrosses (q : Parameters) (k : ℕ) (d : ℕ) (path : ℕ → Fin (k+1)) : Prop :=
  ∃ j, j < d ∧ barrier q k (j+1) ≤ (path (j+1)).val

theorem cox_finiteKilledMass (q : Parameters) (k : ℕ) (t : ℝ) (d : ℕ) (x : Fin (k+1)) :
    finiteKilledMass (0 : Fin (k+1))
      (fun j => coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t))
      (fun j y => y.val < barrier q k j) d x = killedCoxMass q k t d x := by
  induction d generalizing x with
  | zero => simp only [finiteKilledMass, killedCoxMass, Fin.ext_iff, Fin.val_zero]
  | succ d ih => simp only [finiteKilledMass, killedCoxMass, ih]

theorem coxPathAverage_const (q : Parameters) (k : ℕ) (t : ℝ) (d : ℕ) (c : ℝ) :
    coxPathAverage q k t d (fun _ => c) = c :=
  finitePathAverage_const _ _ (fun _ _ => coxFiniteRow_sum ..) d c

theorem coxPathAverage_mono (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) (ht : 0 ≤ t) (d : ℕ)
    (F G : (ℕ → Fin (k+1)) → ℝ) (hFG : ∀ path, F path ≤ G path) :
    coxPathAverage q k t d F ≤ coxPathAverage q k t d G := by
  apply finitePathAverage_mono _ _ _ d F G hFG
  intro j x y
  exact coxFiniteRow_nonnegative k _ _ _ (div_pos hp (sub_pos.mpr hp1))
    (window_bounds q k j t ht).1
    (window_monotone_threshold q k hk t ht (Nat.le_succ j)) x y

/-- Exact path-event interpretation of the paper's retained-mass crossing
recursion. Every barrier is tested on the same capped count trajectory. -/
theorem crossing_eq_pathAverage (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hm : q.m ≤ k) (t : ℝ) :
    crossing q k t = coxPathAverage q k t (k-q.m+1)
      (fun path => if coxPathCrosses q k (k-q.m+1) path then 1 else 0) := by
  have hnot : ∀ d path, (¬ finitePathSurvives
      (fun j (y : Fin (k+1)) => y.val < barrier q k j) d path) ↔
      coxPathCrosses q k d path := by
    intro d path
    simp only [finitePathSurvives, coxPathCrosses, not_forall, not_lt, exists_prop]
  rw [crossing_eq_killed_complement q k hk hm]
  unfold coxPathAverage
  have h := finitePathAverage_crossing (0 : Fin (k+1))
    (fun j => coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t))
    (fun _ _ => coxFiniteRow_sum ..) (fun j y => y.val < barrier q k j) (k-q.m+1)
  simp only [hnot, cox_finiteKilledMass] at h
  exact h.symm

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxCylinder -/
section
/-! Exact point masses of finite count trajectories. These support the final
finite sum of surviving paths in the uniform crossing identity. -/
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

theorem finiteKilledMass_single_path {ι : Type*} [Fintype ι]
    (x₀ : ι) (P : ℕ → ι → ι → ℝ) (target : ℕ → ι) (hzero : target 0 = x₀)
    (d : ℕ) (x : ι) :
    finiteKilledMass x₀ P (fun j y => y = target j) d x =
      if x = target d then ∏ j ∈ range d, P j (target j) (target (j+1)) else 0 := by
  induction d generalizing x with
  | zero => simp only [finiteKilledMass, hzero, range_zero, prod_empty]
  | succ d ih =>
    rw [finiteKilledMass]
    simp only [ih, ite_mul, zero_mul]
    simp only [sum_ite_eq', mem_univ, ite_true]
    rw [prod_range_succ]
    by_cases hx : x = target (d+1) <;> simp only [hx, ite_true, ite_false]

theorem finitePathAverage_single_path {ι : Type*} [Fintype ι]
    (x₀ : ι) (P : ℕ → ι → ι → ℝ) (target : ℕ → ι) (hzero : target 0 = x₀) (d : ℕ) :
    finitePathAverage x₀ P d
      (fun path => if finitePathSurvives (fun j y => y = target j) d path then (1 : ℝ) else 0) =
      ∏ j ∈ range d, P j (target j) (target (j+1)) := by
  have h := finitePathAverage_survival_endpoint x₀ P (fun j y => y = target j) d (fun _ => 1)
  simp only [finiteKilledMass_single_path x₀ P target hzero, mul_one] at h
  simpa only [sum_ite_eq', mem_univ, ite_true] using h

/-- Finite count-chain cylinders have the product of their transition masses. -/
theorem coxPathAverage_single_path (q : Parameters) (k : ℕ) (t : ℝ)
    (target : ℕ → Fin (k+1)) (hzero : target 0 = 0) (D : ℕ) :
    coxPathAverage q k t D
      (fun path => if finitePathSurvives (fun j y => y = target j) D path then (1 : ℝ) else 0) =
      ∏ j ∈ range D, coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t)
        (target j) (target (j+1)) :=
  finitePathAverage_single_path _ _ target hzero D

/-- For increasing paths below the cap, the cylinder mass uses precisely the
uncapped increment kernels appearing in the timestamp joint law. -/
theorem coxPathAverage_single_path_below (q : Parameters) (k : ℕ) (t : ℝ)
    (target : ℕ → Fin (k+1)) (hzero : target 0 = 0) (D : ℕ)
    (hbelow : ∀ j, j < D → (target (j+1)).val < k)
    (hmono : ∀ j, j < D → target j ≤ target (j+1)) :
    coxPathAverage q k t D
      (fun path => if finitePathSurvives (fun j y => y = target j) D path then (1 : ℝ) else 0) =
      ∏ j ∈ range D, coxIncrement (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t)
        (target j).val ((target (j+1)).val-(target j).val) := by
  rw [coxPathAverage_single_path q k t target hzero D]
  apply prod_congr rfl
  intro j hj
  simp only [coxFiniteRow, hbelow j (mem_range.mp hj), ite_true,
    coxTransition, hmono j (mem_range.mp hj)]
  rw [if_pos (show (target j).val ≤ (target (j+1)).val from hmono j (mem_range.mp hj))]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.FinitePathEnumeration -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def trajectoryFromWord {ι : Type*} (x₀ : ι) (D : ℕ) (word : Fin D → ι) (j : ℕ) : ι :=
  if h : 0 < j ∧ j ≤ D then word ⟨j-1, by omega⟩ else x₀

@[simp] theorem trajectoryFromWord_zero {ι : Type*} (x₀ : ι) (D : ℕ) (word : Fin D → ι) :
    trajectoryFromWord x₀ D word 0 = x₀ := by simp [trajectoryFromWord]

@[simp] theorem trajectoryFromWord_succ {ι : Type*} (x₀ : ι) (D : ℕ)
    (word : Fin D → ι) (j : Fin D) : trajectoryFromWord x₀ D word (j.val+1) = word j := by
  rw [trajectoryFromWord, dif_pos (show 0 < j.val+1 ∧ j.val+1 ≤ D by have := j.isLt; omega)]
  rfl

noncomputable def trajectoryWord {ι : Type*} (D : ℕ) (path : ℕ → ι) : Fin D → ι :=
  fun j => path (j.val+1)

theorem survives_single_path_iff_word {ι : Type*} (x₀ : ι) (D : ℕ) (word : Fin D → ι) (path : ℕ → ι) :
    finitePathSurvives (fun j y => y = trajectoryFromWord x₀ D word j) D path ↔
      trajectoryWord D path = word := by
  constructor
  · intro h
    funext j
    simpa only [trajectoryWord, trajectoryFromWord_succ] using h j.val j.isLt
  · intro h j hj
    have hh := congrFun h (⟨j, hj⟩ : Fin D)
    rw [trajectoryFromWord_succ x₀ D word (⟨j, hj⟩ : Fin D)]
    exact hh

/-- Finite trajectory expectation is an ordinary finite sum of cylinder masses.
This theorem requires no row normalization or positivity assumptions. -/
theorem finitePathAverage_enumerate {ι : Type*} [Fintype ι]
    (x₀ : ι) (P : ℕ → ι → ι → ℝ) (D : ℕ) (F : (Fin D → ι) → ℝ) :
    finitePathAverage x₀ P D (fun path => F (trajectoryWord D path)) =
      ∑ word : Fin D → ι,
        (∏ j ∈ range D, P j (trajectoryFromWord x₀ D word j) (trajectoryFromWord x₀ D word (j+1))) * F word := by
  have hpoint (path : ℕ → ι) : F (trajectoryWord D path) =
      ∑ word : Fin D → ι, F word * (if trajectoryWord D path = word then (1 : ℝ) else 0) := by simp
  simp_rw [hpoint]
  rw [finitePathAverage_sum]
  apply sum_congr rfl
  intro word hw
  rw [finitePathAverage_mul]
  have hc := finitePathAverage_single_path x₀ P (trajectoryFromWord x₀ D word)
    (trajectoryFromWord_zero x₀ D word) D
  simp_rw [survives_single_path_iff_word] at hc
  rw [hc]
  exact mul_comm _ _

/-- The probability of surviving every barrier is a finite sum over count
trajectories, with exactly the same barriers as the killed recursion. -/
theorem finitePathAverage_survival_enumerate {ι : Type*} [Fintype ι]
    (x₀ : ι) (P : ℕ → ι → ι → ℝ) (b : ℕ → ι → Prop) (D : ℕ) :
    finitePathAverage x₀ P D (fun path => if finitePathSurvives b D path then (1 : ℝ) else 0) =
      ∑ word : Fin D → ι,
        (∏ j ∈ range D, P j (trajectoryFromWord x₀ D word j) (trajectoryFromWord x₀ D word (j+1))) *
          (if ∀ j : Fin D, b (j.val+1) (word j) then 1 else 0) := by
  have hiff (path : ℕ → ι) : finitePathSurvives b D path ↔
      ∀ j : Fin D, b (j.val+1) (trajectoryWord D path j) := by
    constructor
    · intro h j; exact h j.val j.isLt
    · intro h j hj; exact h ⟨j, hj⟩
  simp_rw [hiff]
  exact finitePathAverage_enumerate x₀ P D (fun word => if ∀ j : Fin D, b (j.val+1) (word j) then 1 else 0)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CountWordPartition -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

noncomputable def countTrajectory (D k : ℕ) (word : Fin D → Fin (k+1)) (d : ℕ) : ℕ :=
  (trajectoryFromWord 0 D word d).val

@[simp] theorem countTrajectory_zero (D k : ℕ) (word : Fin D → Fin (k+1)) :
    countTrajectory D k word 0 = 0 := by simp [countTrajectory]

@[simp] theorem countTrajectory_succ (D k : ℕ) (word : Fin D → Fin (k+1)) (i : Fin D) :
    countTrajectory D k word (i.val+1) = (word i).val := by
  simp [countTrajectory]

theorem histogram_trajectory_iff (D k : ℕ) (counts : Fin (D+1) →₀ ℕ)
    (word : Fin D → Fin (k+1)) :
    (∀ d, d ≤ D → histogramPrefix counts d = countTrajectory D k word d) ↔
      ∀ i : Fin D, histogramPrefix counts (i.val+1) = (word i).val := by
  constructor
  · intro h i
    simpa only [countTrajectory_succ] using h (i.val+1) (by have := i.isLt; omega)
  · intro h d hd
    cases d with
    | zero => simp
    | succ d =>
      simpa only [countTrajectory_succ D k word (⟨d, by omega⟩ : Fin D)] using h ⟨d, by omega⟩

/-- A bounded survival event is partitioned exactly by its finite count words.
No monotonicity assumption on the supplied counts is needed. -/
theorem count_word_partition (D k : ℕ) (f b : Fin D → ℕ) (hb : ∀ i, b i ≤ k+1) :
    (if ∀ i, f i < b i then (1 : ℝ) else 0) =
      ∑ word : Fin D → Fin (k+1),
        (if ∀ i, f i = (word i).val then (1 : ℝ) else 0) *
        (if ∀ i, (word i).val < b i then 1 else 0) := by
  by_cases hs : ∀ i, f i < b i
  · let v : Fin D → Fin (k+1) := fun i => ⟨f i, (hs i).trans_le (hb i)⟩
    have he (word : Fin D → Fin (k+1)) : (∀ i, f i = (word i).val) ↔ word = v := by
      constructor
      · intro h
        funext i
        exact Fin.ext (h i).symm
      · rintro rfl i; rfl
    simp only [hs, ite_true, he, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ]
    simp only [v, hs, ite_true]
  · rw [if_neg hs]
    symm
    apply sum_eq_zero
    intro word _
    by_cases he : ∀ i, f i = (word i).val
    · have hn : ¬ ∀ i, (word i).val < b i := by
        intro h
        apply hs
        intro i
        rw [he i]
        exact h i
      simp only [hn, ite_false, mul_zero]
    · simp only [he, ite_false, zero_mul]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CountCylinderLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Below the absorbing cap, every finite count word has the same geometric
prefix mass as its Cox transition product, including impossible decreasing words. -/
theorem countCylinder_hasSum (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (D k : ℕ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : w 0 = 0)
    (t : ℝ) (ht1 : t ≤ 1) (hwD : w D ≤ t) (word : Fin D → Fin (k+1))
    (hbelow : ∀ i, (word i).val < k) :
    HasSum (fun n : ℕ => p*(1-p)^n *
      windowCountProbability D w t (countTrajectory D k word) n)
      (∏ d ∈ range D, coxFiniteRow k (p/(1-p)) (w d) (w (d+1))
        (trajectoryFromWord 0 D word d) (trajectoryFromWord 0 D word (d+1))) := by
  by_cases hm : ∀ j, j < D → countTrajectory D k word j ≤ countTrajectory D k word (j+1)
  · have h := windowCountProbability_hasSum p hp hp1 D w hw hw0 t ht1 hwD
      (countTrajectory D k word) (countTrajectory_zero D k word) hm
    convert h using 1
    apply prod_congr rfl
    intro d hd
    have hdb := hbelow (⟨d, mem_range.mp hd⟩ : Fin D)
    have hds := trajectoryFromWord_succ 0 D word (⟨d, mem_range.mp hd⟩ : Fin D)
    simp only [coxFiniteRow, hds, hdb, ite_true, coxTransition]
    rw [if_pos (by simpa only [countTrajectory, hds] using hm d (mem_range.mp hd))]
    simp only [countTrajectory, hds]
  · obtain ⟨j, hj, hdec⟩ : ∃ j, j < D ∧ countTrajectory D k word (j+1) < countTrajectory D k word j := by
      push_neg at hm
      exact hm
    have hz (n : ℕ) := windowCountProbability_decrease D w t (countTrajectory D k word) j hj hdec n
    simp only [hz, mul_zero]
    have hprod : (∏ d ∈ range D, coxFiniteRow k (p/(1-p)) (w d) (w (d+1))
        (trajectoryFromWord 0 D word d) (trajectoryFromWord 0 D word (d+1))) = 0 := by
      apply prod_eq_zero (mem_range.mpr hj)
      have hjs := trajectoryFromWord_succ 0 D word (⟨j, hj⟩ : Fin D)
      have hjb := hbelow (⟨j, hj⟩ : Fin D)
      simp only [coxFiniteRow, hjs, hjb, ite_true, coxTransition]
      apply if_neg
      simpa only [countTrajectory, hjs] using not_le_of_gt hdec
    rw [hprod]
    exact hasSum_zero

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformPrefixDimension -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory
open scoped Classical

theorem thinnedRankPrefix_mono_castSucc (n : ℕ) (sampled retained : Fin (n+1) → Bool) :
    thinnedRankPrefix n (fun i => sampled i.castSucc) (fun i => retained i.castSucc) ≤
      thinnedRankPrefix (n+1) sampled retained := by
  induction n with
  | zero => simp only [thinnedRankPrefix, Nat.zero_le]
  | succ n ih =>
    rw [thinnedRankPrefix, thinnedRankPrefix]
    cases hs : sampled 0 with
    | true => simp [hs]
    | false =>
      simp only [Fin.castSucc_zero, hs, Bool.false_eq_true, ite_false]
      exact Nat.add_le_add_right (ih (Fin.tail sampled) (Fin.tail retained)) _

theorem uniform_castSucc_preserving (n : ℕ) :
    MeasurePreserving (fun times : Fin (n+1) → ℝ => fun i : Fin n => times i.castSucc)
      (uniformClocks (n+1)) (uniformClocks n) := by
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitLaw) (Fin.last n)
  have hs := (measurePreserving_snd (μ := unitLaw) (ν := uniformClocks n)).comp hp
  change MeasurePreserving (fun times : Fin (n+1) → ℝ => fun i : Fin n => times ((Fin.last n).succAbove i))
    (uniformClocks (n+1)) (uniformClocks n) at hs
  simpa only [Fin.succAbove_last] using hs

noncomputable def prefixSeedProjection (n : ℕ) (seed : PricingSeed (n+1)) : PricingSeed n :=
  ((fun i => seed.1 i.castSucc), (fun i => seed.2 i.castSucc))

theorem prefixSeedProjection_preserving (n : ℕ) :
    MeasurePreserving (prefixSeedProjection n) (pricingLaw (n+1)) (pricingLaw n) :=
  (uniform_castSucc_preserving n).prod (uniform_castSucc_preserving n)

theorem rankCrossingIndicator_mono_dimension (n : ℕ) (q : Parameters) (k : ℕ) (t : ℝ)
    (flags : Fin (n+1) → ℝ) (seed : PricingSeed (n+1)) :
    rankCrossingIndicator q k t (Equiv.refl (Fin n)) (fun i => flags i.castSucc) (prefixSeedProjection n seed) ≤
      rankCrossingIndicator q k t (Equiv.refl (Fin (n+1))) flags seed := by
  let A : Prop := ∃ d : Fin (k-q.m+1), barrier q k (d.val+1) ≤
    thinnedRankPrefix n (fun i => decide (flags i.castSucc ≤ q.p))
      (fun i => decide (t-window q k (d.val+1) t < seed.1 i.castSucc ∧ seed.1 i.castSucc ≤ t))
  let B : Prop := ∃ d : Fin (k-q.m+1), barrier q k (d.val+1) ≤
    thinnedRankPrefix (n+1) (fun i => decide (flags i ≤ q.p))
      (fun i => decide (t-window q k (d.val+1) t < seed.1 i ∧ seed.1 i ≤ t))
  have himp : A → B := by
    rintro ⟨d, hd⟩
    exact ⟨d, hd.trans (thinnedRankPrefix_mono_castSucc n
      (fun i => decide (flags i ≤ q.p))
      (fun i => decide (t-window q k (d.val+1) t < seed.1 i ∧ seed.1 i ≤ t)))⟩
  change (if A then (1 : ℝ) else 0) ≤ if B then 1 else 0
  by_cases hA : A
  · rw [if_pos hA, if_pos (himp hA)]
  · rw [if_neg hA]
    split_ifs <;> norm_num

/-- Extending the ranked population can only increase its joint prefix event
probability. Sampling still stops at the first sampled rank. -/
theorem rankCrossingProbability_mono_dimension (n : ℕ) (q : Parameters) (k : ℕ) (t : ℝ) :
    (∫ flags, ∫ seed, rankCrossingIndicator q k t (Equiv.refl (Fin n)) flags seed
      ∂pricingLaw n ∂uniformClocks n) ≤
    ∫ flags, ∫ seed, rankCrossingIndicator q k t (Equiv.refl (Fin (n+1))) flags seed
      ∂pricingLaw (n+1) ∂uniformClocks (n+1) := by
  haveI := pricingLaw_probability n
  haveI := pricingLaw_probability (n+1)
  let proj := Prod.map (fun flags : Fin (n+1) → ℝ => fun i : Fin n => flags i.castSucc)
    (prefixSeedProjection n)
  have hproj : MeasurePreserving proj ((uniformClocks (n+1)).prod (pricingLaw (n+1)))
      ((uniformClocks n).prod (pricingLaw n)) :=
    (uniform_castSucc_preserving n).prod (prefixSeedProjection_preserving n)
  let F := fun x : (Fin n → ℝ) × PricingSeed n =>
    rankCrossingIndicator q k t (Equiv.refl (Fin n)) x.1 x.2
  have hF := rankCrossingIndicator_integrable q k t (Equiv.refl (Fin n))
  have hG := rankCrossingIndicator_integrable q k t (Equiv.refl (Fin (n+1)))
  rw [← integral_prod _ hF, ← integral_prod _ hG]
  have hm : AEStronglyMeasurable F (Measure.map proj ((uniformClocks (n+1)).prod (pricingLaw (n+1)))) := by
    rw [hproj.map_eq]
    exact hF.aestronglyMeasurable
  have heq := integral_map hproj.measurable.aemeasurable hm
  rw [hproj.map_eq] at heq
  rw [heq]
  apply integral_mono ((hproj.integrable_comp hF.aestronglyMeasurable).mpr hF) hG
  intro x
  exact rankCrossingIndicator_mono_dimension n q k t x.1 x.2

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PrefixWindowProjection -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory
open scoped Classical

theorem prefixWindowCrossing_castSucc (n j : ℕ) (hj : j ≤ n) (q : Parameters) (k : ℕ) (t : ℝ)
    (times : Fin (n+1) → ℝ) :
    prefixWindowCrossing q k t j times =
      prefixWindowCrossing q k t j (fun i : Fin n => times i.castSucc) := by
  unfold prefixWindowCrossing
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last,
    show ¬ n < j by omega, and_false, ite_false, add_zero]

theorem prefixWindowIntegral_castSucc (n j : ℕ) (hj : j ≤ n) (q : Parameters) (k : ℕ) (t : ℝ) :
    (∫ times : Fin (n+1) → ℝ, prefixWindowCrossing q k t j times ∂uniformClocks (n+1)) =
      ∫ times : Fin n → ℝ, prefixWindowCrossing q k t j times ∂uniformClocks n := by
  simp_rw [prefixWindowCrossing_castSucc n j hj]
  exact preserving_integral (uniform_castSucc_preserving n) _
    (prefixWindowCrossing_measurable q k t j).aestronglyMeasurable

/-- Unused later timestamp coordinates do not change any prefix-window event. -/
theorem prefixWindowIntegral_restrict (q : Parameters) (k : ℕ) (t : ℝ) (j n : ℕ) (hj : j ≤ n) :
    (∫ times : Fin n → ℝ, prefixWindowCrossing q k t j times ∂uniformClocks n) =
      ∫ times : Fin j → ℝ, prefixWindowCrossing q k t j times ∂uniformClocks j := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [prefixWindowIntegral_castSucc n j hn, ih]

theorem prefixWindowIntegral_pricing (q : Parameters) (k : ℕ) (t : ℝ) (j n : ℕ) :
    (∫ seed : PricingSeed n, prefixWindowCrossing q k t j seed.1 ∂pricingLaw n) =
      ∫ times : Fin n → ℝ, prefixWindowCrossing q k t j times ∂uniformClocks n :=
  preserving_integral (measurePreserving_fst (μ := uniformClocks n) (ν := uniformClocks n)) _
    (prefixWindowCrossing_measurable q k t j).aestronglyMeasurable

noncomputable def fullPrefixCrossingProbability (q : Parameters) (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ times : Fin n → ℝ, prefixWindowCrossing q k t n times ∂uniformClocks n

/-- The geometric expansion with every prefix evaluated in its own dimension.
The remainder has the same n-coordinate full-prefix probability. -/
theorem rankCrossingProbability_geometric_full (q : Parameters) (k : ℕ)
    (hp : 0 ≤ q.p) (hp1 : q.p ≤ 1) (t : ℝ) (n : ℕ) :
    (∫ flags, ∫ seed, rankCrossingIndicator q k t (Equiv.refl (Fin n)) flags seed
      ∂pricingLaw n ∂uniformClocks n) =
      (∑ j ∈ Finset.range n, q.p*(1-q.p)^j*fullPrefixCrossingProbability q k t j) +
        (1-q.p)^n*fullPrefixCrossingProbability q k t n := by
  rw [rankCrossingProbability_geometric q k hp hp1 t (Equiv.refl (Fin n))]
  simp only [Equiv.refl_apply]
  simp_rw [prefixWindowIntegral_pricing]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [prefixWindowIntegral_restrict q k t j n (Nat.le_of_lt (Finset.mem_range.mp hj))]
  rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.WindowSurvivalPartition -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- Finite categorical averaging commutes with a finite sum without requiring
separate measurability proofs for each function on the finite category space. -/
theorem uniform_category_average_sum {ι β : Type*} [Fintype ι] [Fintype β]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (mark : ℝ → ι) (hm : Measurable mark) (n : ℕ) (F : β → (Fin n → ι) → ℝ) :
    (∫ times, ∑ b, F b (fun j => mark (times j)) ∂uniformClocks n) =
      ∑ b, ∫ times, F b (fun j => mark (times j)) ∂uniformClocks n := by
  rw [uniform_category_average mark hm n (fun word => ∑ b, F b word)]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact (uniform_category_average mark hm n (F b)).symm

theorem uniform_category_average_complement {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (mark : ℝ → ι) (hm : Measurable mark) (n : ℕ) (F : (Fin n → ι) → ℝ) :
    (∫ times, 1-F (fun j => mark (times j)) ∂uniformClocks n) =
      1-∫ times, F (fun j => mark (times j)) ∂uniformClocks n := by
  have hone := uniform_category_average mark hm n (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hone
  rw [uniform_category_average mark hm n (fun word => 1-F word),
    uniform_category_average mark hm n F]
  simp only [mul_sub, mul_one, sum_sub_distrib]
  rw [← hone]

theorem histogram_survival_partition (q : Parameters) (k : ℕ) (hm : q.m ≤ k)
    (counts : Fin (k-q.m+2) →₀ ℕ) :
    (1-(if histogramCrosses q k counts then (1 : ℝ) else 0)) =
      ∑ word : Fin (k-q.m+1) → Fin (k+1),
        (if ∀ d, d ≤ k-q.m+1 → histogramPrefix counts d =
            countTrajectory (k-q.m+1) k word d then (1 : ℝ) else 0) *
        (if ∀ i, (word i).val < barrier q k (i.val+1) then 1 else 0) := by
  have hiff : (∀ i : Fin (k-q.m+1), histogramPrefix counts (i.val+1) < barrier q k (i.val+1)) ↔
      ¬ histogramCrosses q k counts := by
    simp only [histogramCrosses, not_exists, not_le, histogramPrefix]
  have he : (1-(if histogramCrosses q k counts then (1 : ℝ) else 0)) =
      if ∀ i : Fin (k-q.m+1), histogramPrefix counts (i.val+1) < barrier q k (i.val+1)
        then 1 else 0 := by
    simp only [hiff]
    by_cases h : histogramCrosses q k counts <;> simp [h]
  rw [he, count_word_partition (k-q.m+1) k _ _
    (fun i => (barrier_le_budget q k (i.val+1) hm).trans (Nat.le_succ k))]
  apply sum_congr rfl
  intro word _
  simp only [histogram_trajectory_iff]

/-- Exact finite partition of actual timestamp-prefix survival into cumulative
count cylinders below all of the paper's barriers. -/
theorem fullPrefix_survival_sum (q : Parameters) (k : ℕ) (hk : 0 < k) (hm : q.m ≤ k)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    1-fullPrefixCrossingProbability q k t n =
      ∑ word : Fin (k-q.m+1) → Fin (k+1),
        windowCountProbability (k-q.m+1) (fun d => window q k d t) t
          (countTrajectory (k-q.m+1) k word) n *
        (if ∀ i, (word i).val < barrier q k (i.val+1) then 1 else 0) := by
  let mark := windowCategory (k-q.m+1) (fun d => window q k d t) t
  have hmark : Measurable mark := windowCategory_measurable _ _ _
  have hc : fullPrefixCrossingProbability q k t n =
      ∫ times, if histogramCrosses q k (wordHistogram n (fun j => mark (times j))) then (1 : ℝ) else 0
        ∂uniformClocks n := by
    unfold fullPrefixCrossingProbability
    apply integral_congr_ae
    filter_upwards with times
    exact prefixWindowCrossing_eq_histogram q k hk t ht times
  rw [hc, ← uniform_category_average_complement mark hmark n
    (fun word => if histogramCrosses q k (wordHistogram n word) then (1 : ℝ) else 0)]
  simp_rw [histogram_survival_partition q k hm]
  rw [uniform_category_average_sum mark hmark n
    (fun word cat => (if ∀ d, d ≤ k-q.m+1 → histogramPrefix (wordHistogram n cat) d =
      countTrajectory (k-q.m+1) k word d then (1 : ℝ) else 0) *
      (if ∀ i, (word i).val < barrier q k (i.val+1) then 1 else 0))]
  apply sum_congr rfl
  intro word _
  rw [integral_mul_const]
  rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CoxSurvivalSum -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- Exact finite sum of surviving count-trajectory masses for the paper's
recursion. This finite sum is matched with the geometric histogram expansion
in `UniformPrefixIdentity.lean`. -/
theorem cox_survival_sum (q : Parameters) (k : ℕ) (hk : 0 < k) (hm : q.m ≤ k) (t : ℝ) :
    1-crossing q k t =
      ∑ word : Fin (k-q.m+1) → Fin (k+1),
        (∏ j ∈ range (k-q.m+1),
          coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t)
            (trajectoryFromWord 0 (k-q.m+1) word j)
            (trajectoryFromWord 0 (k-q.m+1) word (j+1))) *
          (if ∀ j : Fin (k-q.m+1), (word j).val < barrier q k (j.val+1) then 1 else 0) := by
  let P := fun j => coxFiniteRow k (q.p/(1-q.p)) (window q k j t) (window q k (j+1) t)
  let b := fun j (y : Fin (k+1)) => y.val < barrier q k j
  have h := finitePathAverage_survival_endpoint (0 : Fin (k+1)) P b (k-q.m+1) (fun _ => 1)
  simp only [P, b, cox_finiteKilledMass, mul_one] at h
  calc
    1-crossing q k t = ∑ y : Fin (k+1), killedCoxMass q k t (k-q.m+1) y := by
      rw [crossing_eq_killed_complement q k hk hm]
      ring
    _ = finitePathAverage (0 : Fin (k+1)) P (k-q.m+1)
        (fun path => if finitePathSurvives b (k-q.m+1) path then (1 : ℝ) else 0) := h.symm
    _ = _ := finitePathAverage_survival_enumerate (0 : Fin (k+1)) P b (k-q.m+1)
    _ = _ := by
      apply sum_congr rfl
      intro word hword
      dsimp only [P, b]
      split_ifs <;> rfl

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptThinning -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset MeasureTheory
open scoped Classical

/-- An exceptional item in the actual exempt prefix passes the independent
arrival/coin thinning test. -/
theorem post_exempt_membership_thinning {n : ℕ} (q : Parameters) (k : ℕ)
    (hv : q.variant = .exempt) (hq : q.p < 1) (f : Objective n) (hf : Submodular f)
    (M : ℝ) (S : Finset (Fin n)) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (u : ℝ) (i : Fin n) (hiM : M < f {i})
    (hi : i ∈ (postAnalysisBefore q k f M S u seed).1.accepted) :
    thinningMark u (seed.1 i, seed.2 i) = true := by
  have hiS := postAnalysisBefore_subset q k f M S u seed hi
  have hinj' : Function.Injective (postTimes q seed.1) :=
    (postRawTime_strictMono q hq).injective.comp hinj
  have hm := (analysisBefore_membership_iff q k f M (postTimes q seed.1) seed.2 S i hiS
    hinj' (postRawTime q u)).mp hi
  let s := analysisBefore q k f M (postTimes q seed.1) seed.2 S (postTimes q seed.1 i)
  have hs : PostHistoryInvariant M s := analysisRunList_post_history q k f M (postTimes q seed.1) seed.2 _
    (fun j _ => postRawTime_ge_sample q hq _ (hpos j))
  have he : isExempt q (analysisObservation f i) s.1 := by
    refine ⟨hv, ?_⟩
    change s.1.scale < (analysisObservation f i).value {i}
    rw [analysisObservation_value, hs.1]
    exact hiM
  have hcoin := exempt_acceptance_coin_bound q k f hf M s hs i
    (postTimes q seed.1 i) (seed.2 i) he hm.2
  have ht : seed.1 i < u := (postRawTime_strictMono q hq).lt_iff_lt.mp hm.1
  simp only [postTimes, postRawTime_rescale q hq] at hcoin
  exact decide_eq_true ⟨ht.le, hcoin⟩

/-- Pointwise reduction of the executed exempt cap event to the finite ranked
geometric-thinning event. No distributional assumption is hidden in this step. -/
theorem post_exempt_cap_rank_tail {n : ℕ} (q : Parameters) (k : ℕ)
    (hv : q.variant = .exempt) (hq : q.p < 1) (hm : q.m ≤ k)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (flags : Fin n → ℝ) (seed : PricingSeed n)
    (hinj : Function.Injective seed.1) (hpos : ∀ j, 0 ≤ seed.1 j)
    (e : Equiv.Perm (Fin n)) (he : ∀ i j, i ≤ j → f {e j} ≤ f {e i}) (u : ℝ)
    (hcap : k ≤ (postAnalysisBefore q k f (sampleScale f (sampleSet q.p flags))
      (univ \ sampleSet q.p flags) u seed).1.accepted.card) :
    q.m ≤ thinnedRankPrefix n (fun i => decide (flags (e i) ≤ q.p))
      (fun i => thinningMark u (seed.1 (e i), seed.2 (e i))) := by
  let M := sampleScale f (sampleSet q.p flags)
  let S := univ \ sampleSet q.p flags
  let s := postAnalysisBefore q k f M S u seed
  let B := s.1.accepted.filter (fun i => M < f {i})
  have hhist : PostHistoryInvariant M s := analysisRunList_post_history q k f M (postTimes q seed.1) seed.2 _
    (fun j _ => postRawTime_ge_sample q hq _ (hpos j))
  have hcounts : ExemptCountInvariant q k f s.1 := analysisRunList_exempt_counts q k hv f hf hn M
    (sampleScale_nonnegative f _) (postTimes q seed.1) seed.2 _
    (fun j _ => postRawTime_ge_sample q hq _ (hpos j))
  have hB : q.m ≤ B.card := by
    have h := exempt_cap_requires_exceptions q k hm f s.1 hcounts hcap
    simpa only [hhist.1] using h
  have hrank := card_le_thinnedRankPrefix (fun i => decide (flags (e i) ≤ q.p))
    (fun i => thinningMark u (seed.1 (e i), seed.2 (e i))) (B.map e.symm.toEmbedding) (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      have hj' := mem_filter.mp hj
      simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
      refine ⟨post_exempt_membership_thinning q k hv hq f hf M S seed hinj hpos u j hj'.2 hj'.1, ?_⟩
      intro a ha
      have hnot := exceptional_rank_unsampled f (sampleSet q.p flags) e he (e.symm j)
        (by simpa using hj'.2) a ha
      simpa only [sampleSet, mem_filter, mem_univ, true_and, decide_eq_false_iff_not] using hnot)
  rw [card_map] at hrank
  exact hB.trans hrank

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptCrossing -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

/-- `ek:lem-exempt`, for the actual observed-set policy and its cap probability.
All sampling, ranking and thinning premises are discharged. -/
theorem exempt_capProbability_le {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hq : q.p < 1) (hm : q.m ≤ k) (hv : q.variant = .exempt)
    (f : Objective n) (hf : Submodular f) (hn : Nonnegative f)
    (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    capProbability q n k f u ≤ exemptTail q u := by
  haveI := pricingLaw_probability n
  obtain ⟨e, he⟩ := exists_value_ranking (fun i : Fin n => f {i})
  have hsample := sample_capProbability_average q k hk hp hq f u hu
  have hR := rankThinningIndicator_integrable q.p u q.m e
  have hinner (flags : Fin n → ℝ) :
      (∫ seed, historyCapIndicator k (sampleRun q k f flags seed) u ∂pricingLaw n) ≤
        ∫ seed, rankThinningIndicator q.p u q.m e flags seed ∂pricingLaw n := by
    let M := sampleScale f (sampleSet q.p flags)
    let S := univ \ sampleSet q.p flags
    have hC := historyCapIndicator_integrable (pricingLaw n) k (postAnalysisRun q k f M S)
      (measurable_postAnalysisRun q k f M S) u
    have hr : Integrable (fun seed => rankThinningIndicator q.p u q.m e flags seed) (pricingLaw n) := by
      apply Integrable.of_bound ((rankThinningIndicator_measurable q.p u q.m e).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      filter_upwards with seed
      unfold rankThinningIndicator
      dsimp only [Function.comp_def, id_eq]
      split_ifs <;> norm_num
    apply integral_mono_ae hC hr
    filter_upwards [pricing_timestamps_good n, pricing_timestamps_ne n u] with seed hs hne
    change (if k ≤ (analysisSnapshot (postAnalysisRun q k f M S seed) u).accepted.card then (1 : ℝ) else 0) ≤ _
    rw [post_snapshot_before q k hq f M S seed hs.2 u hu (fun i _ => hne i)]
    by_cases hc : k ≤ (postAnalysisBefore q k f M S u seed).1.accepted.card
    · have ht := post_exempt_cap_rank_tail q k hv hq hm f hf hn flags seed hs.1 hs.2 e he u hc
      simp only [hc, ite_true, rankThinningIndicator, ht]
      exact le_rfl
    · simp only [hc, ite_false]
      unfold rankThinningIndicator
      split_ifs <;> norm_num
  have havg := integral_mono hsample.1 hR.integral_prod_left hinner
  rw [hsample.2, rankThinningIndicator_average n q.p u hp.le hq.le hu hu1 q.m e] at havg
  have hb : 0 ≤ 1-Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have hb1 : 1-Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
  exact havg.trans (thinnedRankTail_le hp hq.le hb hb1 n q.m)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptIntegral -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem exemptTail_bounds (q : Parameters) (hp : 0 < q.p) (hp1 : q.p ≤ 1)
    (u : ℝ) (hu : 0 ≤ u) : 0 ≤ exemptTail q u ∧ exemptTail q u ≤ 1 := by
  have hb : 0 ≤ 1-Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have ha := mul_nonneg (sub_nonneg.mpr hp1) hb
  have hd : 0 < q.p+(1-q.p)*(1-Real.exp (-u)) := by linarith
  have hr0 := div_nonneg ha hd.le
  have hr1 : (1-q.p)*(1-Real.exp (-u))/(q.p+(1-q.p)*(1-Real.exp (-u))) ≤ 1 :=
    (div_le_one hd).mpr (by linarith)
  exact ⟨pow_nonneg hr0 _, pow_le_one₀ hr0 hr1⟩

theorem exempt_integrand_integrable (q : Parameters) (hp : 0 < q.p) (hp1 : q.p ≤ 1)
    (hT : 0 ≤ q.T) :
    IntervalIntegrable (fun u => Real.exp (u-q.T)*exemptTail q u) volume 0 q.T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hm : Measurable (fun u => Real.exp (u-q.T)*exemptTail q u) := by
    unfold exemptTail
    fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hb := exemptTail_bounds q hp hp1 u hu.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hb.1)]
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu.2)) hb.1 hb.2

theorem cap_integrand_integrable {n : ℕ} (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hq : q.p < 1) (hT : 0 ≤ q.T) (hT1 : q.T ≤ 1) (f : Objective n) :
    IntervalIntegrable (fun u => Real.exp (u-q.T)*capProbability q n k f u) volume 0 q.T := by
  haveI := pricingLaw_probability n
  have hs := measurable_analysisActiveRun q k f 0 (Prod.fst : PricingSeed n → _) Prod.snd
    (fun i => (measurable_pi_apply i).comp measurable_fst)
    (fun i => (measurable_pi_apply i).comp measurable_snd) univ
  have h := timeWindow_time_integrable (pricingLaw n) q.T hT hT1 _
    (historyCap_window_integrable (pricingLaw n) q k _ hs)
  apply h.congr_uIoo
  intro u hu
  rw [Set.uIoo_of_le hT] at hu
  change (∫ seed, priceWeight q u * historyCapIndicator k
    (analysisActiveRun q k f 0 seed.1 seed.2 univ) u ∂pricingLaw n) = _
  rw [integral_const_mul, ← capProbability_eq_history q k hk hq f u hu.1.le]
  rfl

/-- The integrated exempt crossing estimate required by `ek:thm-poisson`,
proved for the actual capped PoissonPrice policy. -/
theorem exempt_crossingBound {n : ℕ} (q : Parameters) (k : ℕ) (hvalid : q.Valid k)
    (hv : q.variant = .exempt) (f : Objective n) (hf : Submodular f) (hn : Nonnegative f) :
    CrossingBound q n k f := by
  rcases hvalid with ⟨hp, hp1, hT, hT1, hm, hmk⟩
  have hk : 0 < k := by omega
  unfold CrossingBound capIntegral crossingIntegral
  simp only [hv, reduceCtorEq, ite_false]
  apply intervalIntegral.integral_mono_on hT.le
    (cap_integrand_integrable q k hk hp1 hT.le hT1 f)
    (exempt_integrand_integrable q hp hp1.le hT.le)
  intro u hu
  exact mul_le_mul_of_nonneg_left
    (exempt_capProbability_le q k hk hp hp1 hmk.le hv f hf hn u hu.1 (hu.2.trans hT1))
    (Real.exp_pos _).le

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformIntegral -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

@[fun_prop] theorem window_measurable (q : Parameters) (k d : ℕ) :
    Measurable (fun t => window q k d t) := by
  unfold window
  split_ifs <;> fun_prop

@[fun_prop] theorem retainedMass_measurable (q : Parameters) (k d y : ℕ) :
    Measurable (fun t => retainedMass q k t d y) := by
  induction d generalizing y with
  | zero => simp only [retainedMass]; exact measurable_const
  | succ d ih =>
    simp only [retainedMass]
    split_ifs
    · apply Finset.measurable_sum
      intro x hx
      have hxM := ih x
      fun_prop
    · exact measurable_const

@[fun_prop] theorem crossing_measurable (q : Parameters) (k : ℕ) :
    Measurable (fun t => crossing q k t) := by
  unfold crossing
  fun_prop

theorem uniform_integrand_integrable (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hp : 0 < q.p) (hp1 : q.p < 1) (hT : 0 ≤ q.T) :
    IntervalIntegrable (fun u => Real.exp (u-q.T)*crossing q k u) volume 0 q.T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hm : Measurable (fun u => Real.exp (u-q.T)*crossing q k u) := by fun_prop
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hb := crossing_bounds q k hk hp hp1 u hu.1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hb.1)]
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hu.2)) hb.1 hb.2

/-- All integration obligations for the uniform cap estimate are discharged;
only the explicitly supplied pointwise stochastic bound remains. -/
theorem uniform_crossingBound_of_pointwise {n : ℕ} (q : Parameters) (k : ℕ)
    (hvalid : q.Valid k) (hv : q.variant = .uniform) (f : Objective n)
    (h : ∀ u, 0 ≤ u → u ≤ q.T → capProbability q n k f u ≤ crossing q k u) :
    CrossingBound q n k f := by
  rcases hvalid with ⟨hp, hp1, hT, hT1, hm, hmk⟩
  have hk : 0 < k := by omega
  unfold CrossingBound capIntegral crossingIntegral
  simp only [hv, ite_true]
  apply intervalIntegral.integral_mono_on hT.le
    (cap_integrand_integrable q k hk hp1 hT.le hT1 f)
    (uniform_integrand_integrable q k hk hp hp1 hT.le)
  intro u hu
  exact mul_le_mul_of_nonneg_left (h u hu.1 hu.2) (Real.exp_pos _).le

theorem uniform_crossingIntegral_antitone_of_pointwise (q : Parameters) (k K : ℕ)
    (hvalid : q.Valid k) (hv : q.variant = .uniform) (hkK : k ≤ K)
    (h : ∀ u, 0 ≤ u → u ≤ q.T → crossing q K u ≤ crossing q k u) :
    crossingIntegral q K ≤ crossingIntegral q k := by
  rcases hvalid with ⟨hp, hp1, hT, hT1, hm, hmk⟩
  have hk : 0 < k := by omega
  unfold crossingIntegral
  simp only [hv, ite_true]
  apply intervalIntegral.integral_mono_on hT.le
    (uniform_integrand_integrable q K (hk.trans_le hkK) hp hp1 hT.le)
    (uniform_integrand_integrable q k hk hp hp1 hT.le)
  intro u hu
  exact mul_le_mul_of_nonneg_left (h u hu.1 hu.2) (Real.exp_pos _).le

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.QueryCap -/
section
/-! Internal caps for counted implementations. This lets the singleton branch
run inside the common k-cap runner without making any further oracle calls
once its own cap is reached. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

variable {Ω : Type} {n : ℕ}

noncomputable def QueryPolicy.withCap (P : QueryPolicy Ω n) (r : ℕ) : QueryPolicy Ω n where
  State := P.State
  initial := P.initial
  step := fun s t seen accepted i =>
    if accepted.card < r then P.step s t seen accepted i else .pure (s, false)

noncomputable def QueryPolicy.capState (P : QueryPolicy Ω n) (r : ℕ)
    (s : TimedState P.compile) : TimedState (P.withCap r).compile :=
  ⟨s.memory, s.seen, s.accepted⟩

theorem QueryPolicy.advance_withCap (P : QueryPolicy Ω n) (r k : ℕ) (hrk : r ≤ k)
    (f : Objective n) (times : Fin n → ℝ) (s : TimedState P.compile) (i : Fin n) :
    timedAdvance (P.withCap r).compile k f times (P.capState r s) i =
      P.capState r (timedAdvance P.compile r f times s i) := by
  by_cases hr : s.accepted.card < r
  · have hk : s.accepted.card < k := hr.trans_le hrk
    simp only [timedAdvance, QueryPolicy.capState, QueryPolicy.compile, QueryPolicy.withCap,
      hr, hk, ite_true]
    rfl
  · by_cases hk : s.accepted.card < k
    · simp only [timedAdvance, QueryPolicy.capState, QueryPolicy.compile, QueryPolicy.withCap,
        hr, hk, ite_false, ite_true, QueryProgram.run, Nat.add_zero, Bool.false_eq_true]
      rfl
    · simp only [timedAdvance, QueryPolicy.capState, hr, hk, ite_false]

theorem QueryPolicy.runList_withCap (P : QueryPolicy Ω n) (r k : ℕ) (hrk : r ≤ k)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) :
    timedRunList (P.withCap r).compile k f seed times l =
      P.capState r (timedRunList P.compile r f seed times l) := by
  have hfold : ∀ (l : List (Fin n)) (s : TimedState P.compile),
      l.foldl (timedAdvance (P.withCap r).compile k f times) (P.capState r s) =
        P.capState r (l.foldl (timedAdvance P.compile r f times) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      simp only [List.foldl_cons, P.advance_withCap r k hrk]
      exact ih _
  exact hfold l ⟨P.compile.initial seed (f ∅), ∅, ∅⟩

/-- Internal capping preserves the smaller-cap output exactly. -/
theorem QueryPolicy.output_withCap (P : QueryPolicy Ω n) (r k : ℕ) (hrk : r ≤ k)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (P.withCap r).output k f seed times = P.output r f seed times := by
  unfold QueryPolicy.output timedOutput timedRun
  rw [P.runList_withCap r k hrk]
  rfl

/-- Internal capping also preserves the complete query count, including the
initial empty-set query. -/
theorem QueryPolicy.queries_withCap (P : QueryPolicy Ω n) (r k : ℕ) (hrk : r ≤ k)
    (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (P.withCap r).queries k f seed times = P.queries r f seed times := by
  unfold QueryPolicy.queries timedRun
  rw [P.runList_withCap r k hrk]
  rfl

theorem QueryPolicy.withCap_admissible [MeasurableSpace Ω] (P : QueryPolicy Ω n)
    (law : Measure Ω) (r k : ℕ) (hrk : r ≤ k) (hP : P.Admissible law r) :
    (P.withCap r).Admissible law k := by
  intro f
  simpa only [P.output_withCap r k hrk] using hP f

theorem QueryPolicy.withCap_queryBound (P : QueryPolicy Ω n)
    (r k Q : ℕ) (hrk : r ≤ k) (hP : P.QueryBound r Q) :
    (P.withCap r).QueryBound k Q := by
  intro f seed times
  rw [P.queries_withCap r k hrk]
  exact hP f seed times

theorem QueryPolicy.value_withCap [MeasurableSpace Ω] (P : QueryPolicy Ω n)
    (law : Measure Ω) (r k : ℕ) (hrk : r ≤ k) (f : Objective n) :
    (P.withCap r).value law k f = P.value law r f := by
  unfold QueryPolicy.value
  simp only [P.output_withCap r k hrk]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.QuerySum -/
section
/-! A branch chosen solely by the private seed. Its decision trees and query
counts are exactly those of the selected counted policy. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

variable {n : ℕ} {α β Ω Ξ : Type}

def QueryProgram.map (g : α → β) : QueryProgram n α → QueryProgram n β
  | .pure a => .pure (g a)
  | .ask S next => .ask S (fun r => (next r).map g)

theorem QueryProgram.run_map (g : α → β) (o : Observation n) (p : QueryProgram n α) :
    (p.map g).run o = (g (p.run o).1, (p.run o).2) := by
  induction p with
  | pure a => rfl
  | ask S next ih => simp only [QueryProgram.map, QueryProgram.run, ih]

noncomputable def QueryPolicy.sum (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n) : QueryPolicy (Ω ⊕ Ξ) n where
  State := P.State ⊕ Q.State
  initial := fun seed v => seed.elim (fun a => .inl (P.initial a v)) (fun b => .inr (Q.initial b v))
  step := fun s t seen accepted i => s.elim
    (fun a => (P.step a t seen accepted i).map (fun out => (.inl out.1, out.2)))
    (fun b => (Q.step b t seen accepted i).map (fun out => (.inr out.1, out.2)))

noncomputable def QueryPolicy.sumStateLeft (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (s : TimedState P.compile) : TimedState (P.sum Q).compile :=
  ⟨(.inl s.memory.1, s.memory.2), s.seen, s.accepted⟩

noncomputable def QueryPolicy.sumStateRight (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (s : TimedState Q.compile) : TimedState (P.sum Q).compile :=
  ⟨(.inr s.memory.1, s.memory.2), s.seen, s.accepted⟩

theorem QueryPolicy.advance_sum_left (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ) (s : TimedState P.compile) (i : Fin n) :
    timedAdvance (P.sum Q).compile k f times (P.sumStateLeft Q s) i =
      P.sumStateLeft Q (timedAdvance P.compile k f times s i) := by
  by_cases h : s.accepted.card < k <;>
    simp only [timedAdvance, QueryPolicy.sumStateLeft, QueryPolicy.compile, QueryPolicy.sum,
      h, ite_true, ite_false, Sum.elim_inl, QueryProgram.run_map] <;> rfl

theorem QueryPolicy.advance_sum_right (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (times : Fin n → ℝ) (s : TimedState Q.compile) (i : Fin n) :
    timedAdvance (P.sum Q).compile k f times (P.sumStateRight Q s) i =
      P.sumStateRight Q (timedAdvance Q.compile k f times s i) := by
  by_cases h : s.accepted.card < k <;>
    simp only [timedAdvance, QueryPolicy.sumStateRight, QueryPolicy.compile, QueryPolicy.sum,
      h, ite_true, ite_false, Sum.elim_inr, QueryProgram.run_map] <;> rfl

theorem QueryPolicy.runList_sum_left (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ) (l : List (Fin n)) :
    timedRunList (P.sum Q).compile k f (.inl seed) times l =
      P.sumStateLeft Q (timedRunList P.compile k f seed times l) := by
  have hfold : ∀ (l : List (Fin n)) (s : TimedState P.compile),
      l.foldl (timedAdvance (P.sum Q).compile k f times) (P.sumStateLeft Q s) =
        P.sumStateLeft Q (l.foldl (timedAdvance P.compile k f times) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      simp only [List.foldl_cons, P.advance_sum_left Q]
      exact ih _
  exact hfold l ⟨P.compile.initial seed (f ∅), ∅, ∅⟩

theorem QueryPolicy.runList_sum_right (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ξ) (times : Fin n → ℝ) (l : List (Fin n)) :
    timedRunList (P.sum Q).compile k f (.inr seed) times l =
      P.sumStateRight Q (timedRunList Q.compile k f seed times l) := by
  have hfold : ∀ (l : List (Fin n)) (s : TimedState Q.compile),
      l.foldl (timedAdvance (P.sum Q).compile k f times) (P.sumStateRight Q s) =
        P.sumStateRight Q (l.foldl (timedAdvance Q.compile k f times) s) := by
    intro l
    induction l with
    | nil => intro s; rfl
    | cons i l ih =>
      intro s
      simp only [List.foldl_cons, P.advance_sum_right Q]
      exact ih _
  exact hfold l ⟨Q.compile.initial seed (f ∅), ∅, ∅⟩

theorem QueryPolicy.output_sum_left (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (P.sum Q).output k f (.inl seed) times = P.output k f seed times := by
  unfold QueryPolicy.output timedOutput timedRun
  rw [P.runList_sum_left Q]
  rfl

theorem QueryPolicy.output_sum_right (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ξ) (times : Fin n → ℝ) :
    (P.sum Q).output k f (.inr seed) times = Q.output k f seed times := by
  unfold QueryPolicy.output timedOutput timedRun
  rw [P.runList_sum_right Q]
  rfl

theorem QueryPolicy.queries_sum_left (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ω) (times : Fin n → ℝ) :
    (P.sum Q).queries k f (.inl seed) times = P.queries k f seed times := by
  unfold QueryPolicy.queries timedRun
  rw [P.runList_sum_left Q]
  rfl

theorem QueryPolicy.queries_sum_right (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k : ℕ) (f : Objective n) (seed : Ξ) (times : Fin n → ℝ) :
    (P.sum Q).queries k f (.inr seed) times = Q.queries k f seed times := by
  unfold QueryPolicy.queries timedRun
  rw [P.runList_sum_right Q]
  rfl

theorem QueryPolicy.sum_queryBound (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (k B : ℕ) (hP : P.QueryBound k B) (hQ : Q.QueryBound k B) :
    (P.sum Q).QueryBound k B := by
  intro f seed times
  cases seed with
  | inl a => simpa only [P.queries_sum_left Q] using hP f a times
  | inr b => simpa only [P.queries_sum_right Q] using hQ f b times

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PrivateMixtureLaw -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

variable {Ω Ξ Τ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Τ]

noncomputable def privateMixtureLaw (w : ℝ) (μ : Measure Ω) (ν : Measure Ξ) : Measure (Ω ⊕ Ξ) :=
  ENNReal.ofReal w • μ.map Sum.inl + ENNReal.ofReal (1-w) • ν.map Sum.inr

theorem privateMixtureLaw_probability (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (privateMixtureLaw w μ ν) := by
  constructor
  simp only [privateMixtureLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ,
    Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw (sub_nonneg.mpr hw1)]
  norm_num

theorem privateMixtureLaw_prod (w : ℝ) (ρ : Measure Τ) (μ : Measure Ω) (ν : Measure Ξ)
    [SFinite ρ] [SFinite μ] [SFinite ν] :
    ρ.prod (privateMixtureLaw w μ ν) =
      ENNReal.ofReal w • (ρ.prod μ).map (Prod.map id Sum.inl) +
      ENNReal.ofReal (1-w) • (ρ.prod ν).map (Prod.map id Sum.inr) := by
  unfold privateMixtureLaw
  rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
  have hl := Measure.map_prod_map ρ μ measurable_id (@measurable_inl Ω Ξ _ _)
  have hr := Measure.map_prod_map ρ ν measurable_id (@measurable_inr Ω Ξ _ _)
  simp only [Measure.map_id] at hl hr
  rw [hl, hr]

theorem privateMixture_left_embedding : MeasurableEmbedding (Prod.map (id : Τ → Τ) (@Sum.inl Ω Ξ)) :=
  MeasurableEmbedding.id.prodMap ⟨Sum.inl_injective, measurable_inl, fun _ h => h.inl_image⟩

theorem privateMixture_right_embedding : MeasurableEmbedding (Prod.map (id : Τ → Τ) (@Sum.inr Ω Ξ)) :=
  MeasurableEmbedding.id.prodMap ⟨Sum.inr_injective, measurable_inr, fun _ h => h.inr_image⟩

theorem privateMixtureLaw_integrable (w : ℝ) (ρ : Measure Τ) (μ : Measure Ω) (ν : Measure Ξ)
    [SFinite ρ] [SFinite μ] [SFinite ν] (F : Τ × (Ω ⊕ Ξ) → ℝ)
    (hL : Integrable (F ∘ Prod.map id Sum.inl) (ρ.prod μ))
    (hR : Integrable (F ∘ Prod.map id Sum.inr) (ρ.prod ν)) :
    Integrable F (ρ.prod (privateMixtureLaw w μ ν)) := by
  rw [privateMixtureLaw_prod]
  exact (((privateMixture_left_embedding.integrable_map_iff).mpr hL).smul_measure ENNReal.ofReal_ne_top).add_measure
    (((privateMixture_right_embedding.integrable_map_iff).mpr hR).smul_measure ENNReal.ofReal_ne_top)

theorem privateMixtureLaw_integral (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ρ : Measure Τ) (μ : Measure Ω) (ν : Measure Ξ) [SFinite ρ] [SFinite μ] [SFinite ν]
    (F : Τ × (Ω ⊕ Ξ) → ℝ)
    (hL : Integrable (F ∘ Prod.map id Sum.inl) (ρ.prod μ))
    (hR : Integrable (F ∘ Prod.map id Sum.inr) (ρ.prod ν)) :
    (∫ x, F x ∂ρ.prod (privateMixtureLaw w μ ν)) =
      w * (∫ x, F (Prod.map id Sum.inl x) ∂ρ.prod μ) +
      (1-w) * (∫ x, F (Prod.map id Sum.inr x) ∂ρ.prod ν) := by
  rw [privateMixtureLaw_prod]
  rw [integral_add_measure
    (((privateMixture_left_embedding.integrable_map_iff).mpr hL).smul_measure ENNReal.ofReal_ne_top)
    (((privateMixture_right_embedding.integrable_map_iff).mpr hR).smul_measure ENNReal.ofReal_ne_top)]
  rw [integral_smul_measure, integral_smul_measure,
    privateMixture_left_embedding.integral_map, privateMixture_right_embedding.integral_map]
  simp only [ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal (sub_nonneg.mpr hw1), smul_eq_mul]

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.QueryMixture -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

variable {n : ℕ} {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem QueryPolicy.sum_admissible (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : ℝ) (k : ℕ) (hP : P.Admissible μ k) (hQ : Q.Admissible ν k) :
    (P.sum Q).Admissible (privateMixtureLaw w μ ν) k := by
  intro f
  apply privateMixtureLaw_integrable w (uniformClocks n) μ ν
  · simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, P.output_sum_left Q] using hP f
  · simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, P.output_sum_right Q] using hQ f

/-- The counted policy has exactly the desired mixture value, with the branch
chosen at initialization independently of all arrival timestamps. -/
theorem QueryPolicy.value_sum (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (k : ℕ)
    (hP : P.Admissible μ k) (hQ : Q.Admissible ν k) (f : Objective n) :
    (P.sum Q).value (privateMixtureLaw w μ ν) k f = w * P.value μ k f + (1-w) * Q.value ν k f := by
  unfold QueryPolicy.value
  rw [privateMixtureLaw_integral w hw hw1 (uniformClocks n) μ ν _
    (by simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, P.output_sum_left Q] using hP f)
    (by simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, P.output_sum_right Q] using hQ f)]
  simp only [Prod.map_fst, Prod.map_snd, id_eq, P.output_sum_left Q, P.output_sum_right Q]

/-- Assemble arbitrary counted branches under a common query cap. The input
inequality is about the actual branch values, not an abstract attainable ratio. -/
theorem achievable_of_counted_mixture (P : QueryPolicy Ω n) (Q : QueryPolicy Ξ n)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (k B : ℕ) (g : ℝ)
    (hP : P.Admissible μ k) (hQ : Q.Admissible ν k)
    (hPB : P.QueryBound k B) (hQB : Q.QueryBound k B)
    (hvalue : ∀ f : Objective n, Nonnegative f → Submodular f →
      optimum k f * g ≤ w * P.value μ k f + (1-w) * Q.value ν k f) :
    Achievable n k B g := by
  refine ⟨Ω ⊕ Ξ, inferInstance, privateMixtureLaw w μ ν,
    privateMixtureLaw_probability w hw hw1 μ ν, P.sum Q,
    P.sum_admissible Q μ ν w k hP hQ, P.sum_queryBound Q k B hPB hQB, ?_⟩
  intro f hn hf
  rw [P.value_sum Q μ ν w hw hw1 k hP hQ f]
  exact hvalue f hn hf

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Cost -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped NNReal

/-- The exact difference identity in the proof of `ek:lem-cost`. -/
theorem overshoot_diagonal_difference (μ T : ℝ) (hμ : 0 < μ) (hT : 0 ≤ T) (c : ℕ) :
    overshoot (μ+T) (c+1) - overshoot μ c =
      (∫ v in μ..μ+T, poissonTail v (c+1)) - poissonTail μ (c+1) := by
  have hFTC : (∫ v in μ..μ+T, poissonTail v (c+1)) =
      overshoot (μ+T) (c+1) - overshoot μ (c+1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v => overshoot v (c+1)) (f' := fun v => poissonTail v (c+1))
    · intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact overshoot_derivative v (lt_of_lt_of_le hμ hv.1) (c+1)
    · exact (poissonTail_continuous (c+1)).intervalIntegrable _ _
  have hdiff := overshoot_sub_succ μ c
  linarith

theorem cost_difference (q : Parameters) (k : ℕ) (hk : 0 < k)
    (hm : q.m ≤ k) (hT : 0 < q.T) :
    cost q (k+1) - cost q k =
      (∫ v in (k:ℝ)*q.T..(k:ℝ)*q.T+q.T, poissonTail v (k-q.m+1)) -
        poissonTail (k*q.T) (k-q.m+1) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : k+1-q.m = (k-q.m)+1 := by omega
  have hr : ((k+1 : ℕ) : ℝ)*q.T = (k : ℝ)*q.T + q.T := by push_cast; ring
  unfold cost
  rw [hc, hr]
  exact overshoot_diagonal_difference _ _ (mul_pos hk' hT) hT.le _

noncomputable def poissonMass (μ : ℝ) (c : ℕ) : ℝ :=
  Real.exp (-μ) * μ^c / (c.factorial : ℝ)

noncomputable def tailProduct (μ : ℝ) (c l : ℕ) : ℝ :=
  ∏ i ∈ range l, μ / (c+i+1 : ℕ)

/-- The finite product in the cost criterion is an exact ratio of Poisson masses. -/
theorem poissonMass_mul_product (μ : ℝ) (c l : ℕ) :
    poissonMass μ c * tailProduct μ c l = poissonMass μ (c+l) := by
  induction l with
  | zero => simp [tailProduct]
  | succ l ih =>
    rw [tailProduct, prod_range_succ]
    change poissonMass μ c * (tailProduct μ c l * (μ / (c+l+1 : ℕ))) = _
    rw [← mul_assoc, ih]
    unfold poissonMass
    rw [show c+(l+1) = (c+l)+1 by omega, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    <;> ring

/-- A finite block of masses is bounded by the complete upper tail. This is
all that the finite cost-monotonicity certificate needs from the infinite sum. -/
theorem finite_mass_sum_le_tail (μ : ℝ) (hμ : 0 ≤ μ) (c L : ℕ) :
    (∑ l ∈ range L, poissonMass μ (c+l+1)) ≤ poissonTail μ (c+1) := by
  have htel : (∑ l ∈ range L, poissonMass μ (c+l+1)) =
      poissonTail μ (c+1) - poissonTail μ (c+L+1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [sum_range_succ, ih]
      have h := poissonTail_succ_sub μ hμ (c+L+1)
      change _ = poissonMass μ (c+L+1) at h
      have he : c+(L+1)+1 = (c+L+1)+1 := by omega
      rw [he]
      linarith
  rw [htel]
  exact sub_le_self _ (poissonTail_nonnegative _ _)

theorem finite_product_sum_le_tail (μ : ℝ) (hμ : 0 ≤ μ) (c L : ℕ) :
    poissonMass μ c * (∑ l ∈ range L, tailProduct μ c (l+1)) ≤
      poissonTail μ (c+1) := by
  rw [mul_sum]
  simp_rw [poissonMass_mul_product]
  simpa only [Nat.add_assoc] using finite_mass_sum_le_tail μ hμ c L


/-- Each factor in the finite cost certificate is a lower bound on its
corresponding Poisson mass ratio, uniformly in larger budgets and later rates. -/
theorem costFactor_le (q : Parameters) (K k i : ℕ) (hK : q.m < K)
    (hKk : K ≤ k) (hi : 1 ≤ i) (hT : 0 ≤ q.T) (v : ℝ) (hv : k*q.T ≤ v) :
    costFactor q K i ≤ v / (k-q.m+i : ℕ) := by
  have hmk : q.m ≤ k := by omega
  have hmK : q.m ≤ K := by omega
  have hk0 : (0 : ℝ) < k-q.m+i := by
    have h : (q.m : ℝ) < k := by exact_mod_cast (show q.m < k by omega)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hK0 : (0 : ℝ) < K-q.m+i := by
    have h : (q.m : ℝ) < K := by exact_mod_cast hK
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  rw [Nat.cast_add, Nat.cast_sub hmk]
  unfold costFactor
  split_ifs with him
  · apply (le_div_iff₀ hk0).mpr
    have him' : (i : ℝ) ≤ q.m := by exact_mod_cast him
    nlinarith
  · apply (div_le_div_iff₀ hK0 hk0).mpr
    have hKk' : (K : ℝ) ≤ k := by exact_mod_cast hKk
    have hmi' : (q.m : ℝ) < i := by exact_mod_cast (show q.m < i by omega)
    have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hKk')
      (sub_nonneg.mpr hmi'.le)) hT
    have hbound := mul_le_mul_of_nonneg_right hv hK0.le
    nlinarith

theorem costFactor_nonnegative (q : Parameters) (K i : ℕ) (hK : q.m < K)
    (hT : 0 ≤ q.T) : 0 ≤ costFactor q K i := by
  unfold costFactor
  split_ifs
  · exact hT
  · have h : (q.m : ℝ) < K := by exact_mod_cast hK
    apply div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT)
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith

/-- The finite cost sum controls the logarithmic derivative of the tail.
This statement is the uniform analytic bridge for the certificate's Sigma. -/
theorem costPartialSum_mass_le (q : Parameters) (K k L : ℕ) (hK : q.m < K)
    (hKk : K ≤ k) (hT : 0 ≤ q.T) (v : ℝ) (hv : k*q.T ≤ v) :
    poissonMass v (k-q.m) * costPartialSum q K L ≤ poissonTail v (k-q.m+1) := by
  have hv0 : 0 ≤ v := (mul_nonneg (Nat.cast_nonneg _) hT).trans hv
  have hprod (l : ℕ) : (∏ i ∈ range (l+1), costFactor q K (i+1)) ≤
      tailProduct v (k-q.m) (l+1) := by
    unfold tailProduct
    apply prod_le_prod₀
    · intro i hi
      exact costFactor_nonnegative q K (i+1) hK hT
    · intro i hi
      simpa only [Nat.add_assoc] using costFactor_le q K k (i+1) hK hKk (by omega) hT v hv
  have hsum := sum_le_sum (fun l (_ : l ∈ range L) => hprod l)
  have hmass : 0 ≤ poissonMass v (k-q.m) := by unfold poissonMass; positivity
  exact (mul_le_mul_of_nonneg_left hsum hmass).trans
    (finite_product_sum_le_tail v hv0 (k-q.m) L)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CostMonotonicity -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset

/-- Positive partial sum Sigma in the paper's finite cost criterion. -/
theorem costPartialSum_pos (q : Parameters) (K L : ℕ) (hK : q.m < K)
    (hm : 1 ≤ q.m) (hL : 1 ≤ L) (hT : 0 < q.T) : 0 < costPartialSum q K L := by
  apply sum_pos'
  · intro l hl
    exact prod_nonneg (fun i hi => costFactor_nonnegative q K (i+1) hK hT.le)
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    simpa only [zero_add, prod_range_one, costFactor, hm, ↓reduceIte] using hT

/-- Sigma and xi imply H' ≤ xi H, uniformly for all larger budgets/rates. -/
theorem cost_tail_derivative_bound (q : Parameters) (K k L : ℕ)
    (hK : q.m < K) (hm : 1 ≤ q.m) (hKk : K ≤ k) (hL : 1 ≤ L)
    (hT : 0 < q.T) (ξ : ℝ) (hξ : 0 < ξ)
    (hsumBound : 1 / costPartialSum q K L ≤ ξ) (v : ℝ) (hv : k*q.T ≤ v) :
    poissonMass v (k-q.m) ≤ ξ * poissonTail v (k-q.m+1) := by
  have hs := costPartialSum_pos q K L hK hm hL hT
  have hv0 : 0 ≤ v := (mul_nonneg (Nat.cast_nonneg _) hT.le).trans hv
  have hmass : 0 ≤ poissonMass v (k-q.m) := by unfold poissonMass; positivity
  have h1 : 1 ≤ ξ * costPartialSum q K L := (div_le_iff₀ hs).mp hsumBound
  have h2 := mul_le_mul_of_nonneg_left h1 hmass
  have h3 := mul_le_mul_of_nonneg_left
    (costPartialSum_mass_le q K k L hK hKk hT.le v hv) hξ.le
  nlinarith

/-- The analytic step in `ek:lem-cost`: an upper logarithmic derivative and
xi*T ≤ log(1+xi) make the crossing-tail integral at most its initial value. -/
theorem tail_integral_le_initial (μ T ξ : ℝ) (c : ℕ) (hμ : 0 < μ) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hlog : ξ*T ≤ Real.log (1+ξ))
    (hbound : ∀ v, μ ≤ v → poissonMass v c ≤ ξ * poissonTail v (c+1)) :
    (∫ v in μ..μ+T, poissonTail v (c+1)) ≤ poissonTail μ (c+1) := by
  have hgrowth (v : ℝ) (hv : v ∈ Set.Icc μ (μ+T)) :
      poissonTail v (c+1) ≤ poissonTail μ (c+1) * Real.exp (ξ*(v-μ)) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun v => poissonTail v (c+1)) (f' := fun v => poissonMass v c)
      (δ := poissonTail μ (c+1)) (K := ξ) (ε := 0)
      (a := μ) (b := μ+T) (poissonTail_continuous (c+1)).continuousOn
      (fun v hv => (poissonTail_derivative c v (lt_of_lt_of_le hμ hv.1)).hasDerivWithinAt)
      (by rw [Real.norm_eq_abs, abs_of_nonneg (poissonTail_nonnegative _ _)])
      (by
        intro v hv
        have hv0 : 0 ≤ v := hμ.le.trans hv.1
        have hp : 0 ≤ poissonMass v c := by unfold poissonMass; positivity
        simpa only [Real.norm_eq_abs, abs_of_nonneg hp,
          abs_of_nonneg (poissonTail_nonnegative v (c+1)), add_zero] using hbound v hv.1)
      v hv
    simpa only [Real.norm_eq_abs, abs_of_nonneg (poissonTail_nonnegative _ _),
      gronwallBound_ε0] using h
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show μ ≤ μ+T by linarith)
    ((poissonTail_continuous (c+1)).intervalIntegrable _ _)
    (show IntervalIntegrable (fun v => poissonTail μ (c+1) * Real.exp (ξ*(v-μ))) volume μ (μ+T)
      from (by fun_prop : Continuous _).intervalIntegrable _ _)
    hgrowth
  have hFTC : (∫ v in μ..μ+T, poissonTail μ (c+1) * Real.exp (ξ*(v-μ))) =
      poissonTail μ (c+1) / ξ * (Real.exp (ξ*T)-1) := by
    have hderiv (v : ℝ) : HasDerivAt
        (fun w => poissonTail μ (c+1) / ξ * Real.exp (ξ*(w-μ)))
        (poissonTail μ (c+1) * Real.exp (ξ*(v-μ))) v := by
      have h := ((((hasDerivAt_id v).sub_const μ).const_mul ξ).exp).const_mul
        (poissonTail μ (c+1) / ξ)
      convert h using 1
      · rfl
      · dsimp
        field_simp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := μ) (b := μ+T) (fun v _ => hderiv v)
      ((by fun_prop : Continuous (fun v => poissonTail μ (c+1) * Real.exp (ξ*(v-μ)))).intervalIntegrable μ (μ+T))
    convert h using 1 <;> simp <;> ring
  rw [hFTC] at hi
  have he : Real.exp (ξ*T) ≤ 1+ξ := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by linarith : 0 < 1+ξ)] at h
  have hnonneg : 0 ≤ poissonTail μ (c+1) / ξ :=
    div_nonneg (poissonTail_nonnegative _ _) hξ.le
  have hmul := mul_le_mul_of_nonneg_left (show Real.exp (ξ*T)-1 ≤ ξ by linarith) hnonneg
  rw [div_mul_cancel₀ _ hξ.ne'] at hmul
  exact hi.trans hmul

/-- `ek:lem-cost`, first criterion, fully uniform over k ≥ K. -/
theorem cost_antitone_step (q : Parameters) (K : ℕ) (hq : q.Valid K)
    (hcost : CostCondition q K) (k : ℕ) (hKk : K ≤ k) : cost q (k+1) ≤ cost q k := by
  obtain ⟨L, ξ, hL, hξ, hsumBound, hlog⟩ := hcost
  have hk : 0 < k := by have := hq.2.2.2.2.2; omega
  have hm : q.m ≤ k := by have := hq.2.2.2.2.2; omega
  have hT : 0 < q.T := hq.2.2.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hi := tail_integral_le_initial (k*q.T) q.T ξ (k-q.m)
    (mul_pos hk' hT) hT.le hξ hlog
    (cost_tail_derivative_bound q K k L hq.2.2.2.2.2 hq.2.2.2.2.1
      hKk hL hT ξ hξ hsumBound)
  have hd := cost_difference q k hk hm hT
  linarith

/-- The uniform bound C_k ≤ C_K used by `ek:thm-poisson`. -/
theorem cost_le_at_base (q : Parameters) (K : ℕ) (hq : q.Valid K)
    (hcost : CostCondition q K) (k : ℕ) (hKk : K ≤ k) : cost q k ≤ cost q K := by
  induction k, hKk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (cost_antitone_step q K hq hcost k hk).trans ih

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.Obligations -/
section
/-! Exact remaining internal stochastic obligations for `ek:thm-poisson`.
These are unproved propositions, not axioms and not external-workstream
contracts. The conditional theorem below must not be called a headline proof. -/
namespace SubmodularSecretary.PoissonPrices

/-- The actual-policy score/deletion analysis and averaging over the initial
sample must establish `ek:lem-ledger` with unlimited probes. -/
def StochasticLedger : Prop :=
  ∀ (q : Parameters) (n k : ℕ), q.Valid k → k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → LedgerBound q n k f

/-- The actual cap probability must satisfy the integrated Cox/exempt estimate. -/
def CapCrossingEstimate : Prop :=
  ∀ (q : Parameters) (n k : ℕ), q.Valid k → k ≤ n →
    ∀ f : Objective n, Nonnegative f → Submodular f → CrossingBound q n k f

/-- Budget monotonicity of the crossing integral. The exempt case is proved
below; the uniform case still needs the joint crossing-process coupling. -/
def CrossingIntegralAntitone : Prop :=
  ∀ (q : Parameters) (K k : ℕ), q.Valid K → K ≤ k →
    crossingIntegral q k ≤ crossingIntegral q K

theorem crossingIntegral_exempt_eq (q : Parameters) (hv : q.variant = .exempt)
    (k K : ℕ) : crossingIntegral q k = crossingIntegral q K := by
  simp only [crossingIntegral, hv, reduceCtorEq, ↓reduceIte]

/-- The exact mixture-value headline follows from the three named internal
stochastic obligations. Cost monotonicity, admissibility, finite probe loss,
and mixture algebra have all been discharged. This remains CONDITIONAL. -/
theorem poissonMixture_of_stochastic (hledger : StochasticLedger)
    (hcross : CapCrossingEstimate) (hmono : CrossingIntegralAntitone) : PoissonMixtureBound := by
  intro q K s C J hq hs hse hC hJ hcost n k hKk hkn
  have hqk : q.Valid k := by
    rcases hq with ⟨hp, hp1, hT, hT1, hm, hmK⟩
    exact ⟨hp, hp1, hT, hT1, hm, lt_of_lt_of_le hmK hKk⟩
  refine ⟨policy_admissible q n k, ?_⟩
  intro f hn hf
  exact poissonMixture_from_components q K n k s C J (hKk.trans hkn) hs hse
    ((cost_le_at_base q K hq hcost k hKk).trans hC)
    ((hmono q K k hq hKk).trans hJ) f hn
    (hledger q n k hqk hkn f hn hf) (hcross q n k hqk hkn f hn hf)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.StochasticLedger -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem sampleScale_le_singletonMaximum {n : ℕ} (f : Objective n) (S : Finset (Fin n)) :
    sampleScale f S ≤ singletonMaximum f := by
  apply sampleScale_le f S _ (singletonMaximum_nonnegative f)
  intro i hi
  unfold singletonMaximum
  apply Finset.le_sup' id
  exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ i, rfl⟩)

/-- `ek:lem-ledger`: the unconditional expected-value ledger for the actual
observed-set PoissonPrice policy, including both variants, attenuation,
sampling and hard-cap freezing. No internal stochastic hypothesis is used. -/
theorem stochasticLedger : StochasticLedger := by
  intro q n k hq hkn f hn hf
  rcases hq with ⟨hp0, hp1, hT0, hT1, hm, hmk⟩
  have hk : 0 < k := by omega
  haveI := pricingLaw_probability n
  obtain ⟨O, hO, hOW⟩ := exists_optimum_value k f
  let a := q.T * Real.exp (-q.T)
  let U := fun flags : Fin n → ℝ => f (O \ sampleSet q.p flags)
  let C := fun flags : Fin n → ℝ => ∫ seed, historyCap q k (sampleRun q k f flags seed) ∂pricingLaw n
  let V := fun flags : Fin n → ℝ => ∫ seed, f (sampleRun q k f flags seed).1.accepted ∂pricingLaw n
  have hU : Integrable U (uniformClocks n) := finite_value_integrable (uniformClocks n)
    (sampleSet q.p) (sampleSet_measurable n q.p) (fun A => f (O \ A))
  have hCdata := sample_cap_average q k hk hp0 hp1 hT0.le hT1 f
  have hVdata := sample_value_average q k hk hp0 hp1 f
  have hC : Integrable C (uniformClocks n) := hCdata.1
  have hV : Integrable V (uniformClocks n) := hVdata.1
  have hcost : Integrable (fun _ : Fin n → ℝ => cost q k * singletonMaximum f) (uniformClocks n) :=
    integrable_const _
  have havg := integral_mono (((hU.const_mul a).sub (hC.const_mul (optimum k f))).sub hcost) hV (by
    intro flags
    have hOS : O \ sampleSet q.p flags ⊆ univ \ sampleSet q.p flags := by
      intro i hi
      exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
    have hcard : (O \ sampleSet q.p flags).card ≤ k := (card_le_card sdiff_subset).trans hO
    have h := post_value_bound_optimum q k hk hp1 hT0.le hT1 f hf hn
      (sampleScale f (sampleSet q.p flags)) (sampleScale_nonnegative f _)
      (univ \ sampleSet q.p flags) (O \ sampleSet q.p flags) hOS hcard
    have hscale := mul_le_mul_of_nonneg_right
      (sampleScale_le_singletonMaximum f (sampleSet q.p flags)) (cost_nonnegative q k)
    change a * U flags - optimum k f * C flags - cost q k * singletonMaximum f ≤ V flags
    change a * U flags - optimum k f * C flags - sampleScale f (sampleSet q.p flags) * cost q k ≤ V flags at h
    nlinarith)
  erw [integral_sub ((hU.const_mul a).sub (hC.const_mul (optimum k f))) hcost,
    integral_sub (hU.const_mul a) (hC.const_mul (optimum k f)),
    integral_const_mul, integral_const_mul] at havg
  have hc : (∫ flags, C flags ∂uniformClocks n) = capIntegral q n k f := hCdata.2
  have hv : (∫ flags, V flags ∂uniformClocks n) = value q n k f := hVdata.2
  change a * (∫ flags, U flags ∂uniformClocks n) - optimum k f * (∫ flags, C flags ∂uniformClocks n) -
    (∫ _ : Fin n → ℝ, cost q k * singletonMaximum f ∂uniformClocks n) ≤
      ∫ flags, V flags ∂uniformClocks n at havg
  rw [hc, hv] at havg
  simp only [integral_const, probReal_univ, one_smul] at havg
  have hremain := sample_remaining_value f hf hn O q.p hp0.le hp1.le
  rw [hOW] at hremain
  have ha : 0 ≤ a := mul_nonneg hT0.le (Real.exp_pos _).le
  have hmain := mul_le_mul_of_nonneg_left hremain ha
  change a * ((1-q.p)*optimum k f) ≤ a * (∫ flags, U flags ∂uniformClocks n) at hmain
  unfold LedgerBound mainTerm
  dsimp only [a] at havg hmain
  nlinarith

/-- After the actual stochastic ledger, only the two internal crossing inputs
remain in the mathematical mixture bound. This is still conditional. -/
theorem poissonMixture_of_crossing (hcross : CapCrossingEstimate)
    (hmono : CrossingIntegralAntitone) : PoissonMixtureBound :=
  poissonMixture_of_stochastic stochasticLedger hcross hmono

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.ExemptMixture -/
section
namespace SubmodularSecretary.PoissonPrices

/-- The mathematical mixture-value part of `ek:thm-poisson`, restricted to
its exempt variant. Both internal stochastic inputs for this variant are
proved. Counted implementation assembly and the uniform variant are separate. -/
theorem poissonMixture_exempt (q : Parameters) (hv : q.variant = .exempt)
    (K : ℕ) (s C J : ℝ) (hq : q.Valid K) (hs : 0 < s) (hse : s ≤ Real.exp (-1))
    (hC : cost q K ≤ C) (hJ : crossingIntegral q K ≤ J) (hcost : CostCondition q K)
    (n k : ℕ) (hKk : K ≤ k) (hkn : k ≤ n) :
    Admissible q n k ∧ ∀ f : Objective n, Nonnegative f → Submodular f →
      mixedRatio q K s C J * optimum k f ≤
        s/(s+C) * (value q n k f - probeLoss n * optimum k f) +
        (1-s/(s+C)) * (Real.exp (-1) * singletonMaximum f) := by
  have hqk : q.Valid k := by
    rcases hq with ⟨hp, hp1, hT, hT1, hm, hmK⟩
    exact ⟨hp, hp1, hT, hT1, hm, lt_of_lt_of_le hmK hKk⟩
  refine ⟨policy_admissible q n k, ?_⟩
  intro f hn hf
  apply poissonMixture_from_components q K n k s C J (hKk.trans hkn) hs hse
    ((cost_le_at_base q K hq hcost k hKk).trans hC)
  · rw [crossingIntegral_exempt_eq q hv k K]
    exact hJ
  · exact hn
  · exact stochasticLedger q n k hqk hkn f hn hf
  · exact exempt_crossingBound q k hqk hv f hf hn

/-- Once the uniform crossing estimate is supplied, the exempt case is already
proved. This reduction does not assert the uniform estimate. -/
theorem capCrossingEstimate_of_uniform
    (h : ∀ (q : Parameters) (n k : ℕ), q.Valid k → k ≤ n → q.variant = .uniform →
      ∀ f : Objective n, Nonnegative f → Submodular f → CrossingBound q n k f) :
    CapCrossingEstimate := by
  intro q n k hq hkn f hn hf
  cases hv : q.variant with
  | uniform => exact h q n k hq hkn hv f hn hf
  | exempt => exact exempt_crossingBound q k hq hv f hf hn

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.CountedAssembly -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory

/-- Turn the exact ideal-mixture inequality into a counted online algorithm,
using only the two named external implementation contracts. -/
theorem countedPoissonMixture (hprobe : PoissonProbeImplementation) (hsingle : SingletonImplementation)
    (q : Parameters) (K : ℕ) (s C J : ℝ) (hq : q.Valid K) (hs : 0 < s)
    (hC : cost q K ≤ C) (n k : ℕ) (hKk : K ≤ k) (hkn : k ≤ n)
    (hmath : ∀ f : Objective n, Nonnegative f → Submodular f →
      mixedRatio q K s C J * optimum k f ≤
        s/(s+C) * (value q n k f - probeLoss n * optimum k f) +
        (1-s/(s+C)) * (Real.exp (-1) * singletonMaximum f)) :
    Achievable n k (queryLimit q.variant n) (mixedRatio q K s C J) := by
  have hqk : q.Valid k := by
    rcases hq with ⟨hp, hp1, hT, hT1, hm, hmK⟩
    exact ⟨hp, hp1, hT, hT1, hm, lt_of_lt_of_le hmK hKk⟩
  have hk1 : 1 ≤ k := by have := hqk.2.2.2.2; omega
  obtain ⟨Ω, mΩ, μ, hμ, P, hPa, hPb, hPv⟩ := hprobe q n k hqk hkn
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := hμ
  obtain ⟨Ξ, mΞ, ν, hν, Q, hQa, hQb, hQv⟩ := hsingle n (hk1.trans hkn)
  letI : MeasurableSpace Ξ := mΞ
  letI : IsProbabilityMeasure ν := hν
  have hC0 : 0 ≤ C := (cost_nonnegative q K).trans hC
  have hd : 0 < s+C := by linarith
  have hw : 0 ≤ s/(s+C) := div_nonneg hs.le hd.le
  have hw1 : s/(s+C) ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hquery : n+1 ≤ queryLimit q.variant n := by unfold queryLimit; split_ifs <;> omega
  apply achievable_of_counted_mixture P (Q.withCap 1) μ ν (s/(s+C)) hw hw1 k
    (queryLimit q.variant n) (mixedRatio q K s C J) hPa
    (Q.withCap_admissible ν 1 k hk1 hQa) hPb
    (fun f seed times => (Q.withCap_queryBound 1 k (n+1) hk1 hQb f seed times).trans hquery)
  intro f hn hf
  rw [Q.value_withCap ν 1 k hk1]
  calc
    optimum k f * mixedRatio q K s C J = mixedRatio q K s C J * optimum k f := mul_comm _ _
    _ ≤ _ := hmath f hn hf
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hPv f hn hf) hw)
      (mul_le_mul_of_nonneg_left (hQv f hn hf) (sub_nonneg.mpr hw1))

/-- Implementation assembly for both variants is complete once the exact
mathematical mixture bound is established. No crossing premise is hidden here. -/
theorem poissonPriceGuarantee_of_mixture (h : PoissonMixtureBound) : PoissonPriceGuarantee := by
  refine ⟨h, ?_⟩
  intro hprobe hsingle q K s C J hq hs hse hC hJ hcost n k hKk hkn
  exact countedPoissonMixture hprobe hsingle q K s C J hq hs hC n k hKk hkn
    (h q K s C J hq hs hse hC hJ hcost n k hKk hkn).2

/-- Full counted guarantee for the exempt variant of `ek:thm-poisson`,
conditional only on the named external probe and singleton implementations.
The uniform variant and numerical certificates are not asserted. -/
theorem poissonPriceGuarantee_exempt (hprobe : PoissonProbeImplementation) (hsingle : SingletonImplementation)
    (q : Parameters) (hv : q.variant = .exempt) (K : ℕ) (s C J : ℝ)
    (hq : q.Valid K) (hs : 0 < s) (hse : s ≤ Real.exp (-1))
    (hC : cost q K ≤ C) (hJ : crossingIntegral q K ≤ J) (hcost : CostCondition q K)
    (n k : ℕ) (hKk : K ≤ k) (hkn : k ≤ n) :
    Achievable n k (queryLimit q.variant n) (mixedRatio q K s C J) :=
  countedPoissonMixture hprobe hsingle q K s C J hq hs hC n k hKk hkn
    (poissonMixture_exempt q hv K s C J hq hs hse hC hJ hcost n k hKk hkn).2

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.PrefixLimitReduction -/
section
/-! The remaining internal distribution identity for the uniform variant.
This is an unproved proposition, not an axiom or an external contract. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Filter
open scoped Topology

noncomputable def uniformRankProbability (q : Parameters) (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  ∫ flags, ∫ seed, rankCrossingIndicator q k t (Equiv.refl (Fin n)) flags seed
    ∂pricingLaw n ∂uniformClocks n

/-- Exact limiting joint law still to be proved internally. All windows use
one geometric prefix and the same timestamps. This proposition is NOT assumed
by any completed exempt guarantee and is NOT asserted as a theorem. -/
def UniformPrefixLimit : Prop :=
  ∀ (q : Parameters) (k : ℕ), q.Valid k → q.variant = .uniform →
    ∀ t : ℝ, 0 ≤ t → t ≤ q.T →
      Tendsto (uniformRankProbability q k t) atTop (𝓝 (crossing q k t))

theorem rankCrossingProbability_reindex {n : ℕ} (q : Parameters) (k : ℕ) (t : ℝ)
    (e : Equiv.Perm (Fin n)) :
    (∫ flags, ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n ∂uniformClocks n) =
      uniformRankProbability q k t n := by
  haveI := pricingLaw_probability n
  have hp := (uniform_reindex_preserving e).prod
    ((uniform_reindex_preserving e).prod (MeasurePreserving.id (uniformClocks n)))
  have hF := rankCrossingIndicator_integrable q k t (Equiv.refl (Fin n))
  have h := preserving_integral hp
    (fun x : (Fin n → ℝ) × PricingSeed n => rankCrossingIndicator q k t (Equiv.refl (Fin n)) x.1 x.2)
    hF.aestronglyMeasurable
  rw [← integral_prod _ (rankCrossingIndicator_integrable q k t e)]
  unfold uniformRankProbability
  rw [← integral_prod _ hF]
  exact h

theorem uniformRankProbability_monotone (q : Parameters) (k : ℕ) (t : ℝ) :
    Monotone (uniformRankProbability q k t) :=
  monotone_nat_of_le_succ (fun n => rankCrossingProbability_mono_dimension n q k t)

theorem uniform_capProbability_of_prefixLimit (hlimit : UniformPrefixLimit)
    {n : ℕ} (q : Parameters) (k : ℕ) (hq : q.Valid k) (hv : q.variant = .uniform)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f)
    (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ q.T) : capProbability q n k f t ≤ crossing q k t := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  obtain ⟨e, he⟩ := exists_value_ranking (fun i : Fin n => f {i})
  have hcap := uniform_capProbability_le_rank q k hk hq.1 hq.2.1 hq.2.2.2.2.2.le hv
    f hf hn t ht e he
  rw [rankCrossingProbability_reindex] at hcap
  exact hcap.trans ((uniformRankProbability_monotone q k t).ge_of_tendsto
    (hlimit q k hq hv t ht htT) n)

theorem uniform_crossing_antitone_of_prefixLimit (hlimit : UniformPrefixLimit)
    (q : Parameters) (K k : ℕ) (hq : q.Valid K) (hv : q.variant = .uniform)
    (hKk : K ≤ k) (t : ℝ) (ht : 0 ≤ t) (htT : t ≤ q.T) :
    crossing q k t ≤ crossing q K t := by
  have hqk : q.Valid k := by
    rcases hq with ⟨hp, hp1, hT, hT1, hm, hmK⟩
    exact ⟨hp, hp1, hT, hT1, hm, lt_of_lt_of_le hmK hKk⟩
  have hK : 0 < K := by have := hq.2.2.2.2; omega
  apply le_of_tendsto_of_tendsto' (hlimit q k hqk hv t ht htT) (hlimit q K hq hv t ht htT)
  intro n
  exact rankCrossingProbability_antitone_budget q K k hK hq.2.2.2.2.2.le hKk t ht (Equiv.refl (Fin n))

/-- The entire first target is reduced to one explicit internal joint-law
limit. This is a conditional reduction, NOT a completed headline theorem. -/
theorem poissonPriceGuarantee_of_prefixLimit (hlimit : UniformPrefixLimit) : PoissonPriceGuarantee := by
  apply poissonPriceGuarantee_of_mixture
  apply poissonMixture_of_crossing
  · apply capCrossingEstimate_of_uniform
    intro q n k hq hkn hv f hn hf
    exact uniform_crossingBound_of_pointwise q k hq hv f
      (fun t ht htT => uniform_capProbability_of_prefixLimit hlimit q k hq hv f hn hf t ht htT)
  · intro q K k hq hKk
    cases hv : q.variant with
    | exempt => exact le_of_eq (crossingIntegral_exempt_eq q hv k K)
    | uniform =>
      exact uniform_crossingIntegral_antitone_of_pointwise q K k hq hv hKk
        (fun t ht htT => uniform_crossing_antitone_of_prefixLimit hlimit q K k hq hv hKk t ht htT)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankedLimit -/
section
/-! Existence and monotonicity of the actual ranked-prefix limit. Identifying
this limit with the retained-mass recursion is the remaining internal gap. -/
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Filter
open scoped Topology

theorem uniformRankProbability_bounds (q : Parameters) (k : ℕ) (t : ℝ) (n : ℕ) :
    0 ≤ uniformRankProbability q k t n ∧ uniformRankProbability q k t n ≤ 1 := by
  haveI := pricingLaw_probability n
  unfold uniformRankProbability
  rw [← integral_prod _ (rankCrossingIndicator_integrable q k t (Equiv.refl (Fin n)))]
  constructor
  · apply integral_nonneg
    intro x
    change 0 ≤ rankCrossingIndicator q k t (Equiv.refl (Fin n)) x.1 x.2
    unfold rankCrossingIndicator
    split_ifs <;> norm_num
  · calc
      _ ≤ ∫ _ : (Fin n → ℝ) × PricingSeed n, (1 : ℝ) ∂(uniformClocks n).prod (pricingLaw n) := by
        apply integral_mono (rankCrossingIndicator_integrable q k t (Equiv.refl (Fin n))) (integrable_const 1)
        intro x
        change rankCrossingIndicator q k t (Equiv.refl (Fin n)) x.1 x.2 ≤ 1
        unfold rankCrossingIndicator
        split_ifs <;> norm_num
      _ = 1 := by simp

noncomputable def uniformRankLimit (q : Parameters) (k : ℕ) (t : ℝ) : ℝ :=
  ⨆ n, uniformRankProbability q k t n

theorem uniformRankProbability_tendsto (q : Parameters) (k : ℕ) (t : ℝ) :
    Tendsto (uniformRankProbability q k t) atTop (𝓝 (uniformRankLimit q k t)) := by
  apply tendsto_atTop_ciSup (uniformRankProbability_monotone q k t)
  refine ⟨1, ?_⟩
  rintro x ⟨n, rfl⟩
  exact (uniformRankProbability_bounds q k t n).2

theorem uniformRankProbability_le_limit (q : Parameters) (k : ℕ) (t : ℝ) (n : ℕ) :
    uniformRankProbability q k t n ≤ uniformRankLimit q k t :=
  (uniformRankProbability_monotone q k t).ge_of_tendsto (uniformRankProbability_tendsto q k t) n

theorem uniformRankLimit_bounds (q : Parameters) (k : ℕ) (t : ℝ) :
    0 ≤ uniformRankLimit q k t ∧ uniformRankLimit q k t ≤ 1 := by
  constructor
  · exact (uniformRankProbability_bounds q k t 0).1.trans (uniformRankProbability_le_limit q k t 0)
  · exact le_of_tendsto' (uniformRankProbability_tendsto q k t)
      (fun n => (uniformRankProbability_bounds q k t n).2)

theorem uniformRankLimit_antitone_budget (q : Parameters) (k K : ℕ)
    (hk : 0 < k) (hm : q.m ≤ k) (hkK : k ≤ K) (t : ℝ) (ht : 0 ≤ t) :
    uniformRankLimit q K t ≤ uniformRankLimit q k t := by
  apply le_of_tendsto_of_tendsto' (uniformRankProbability_tendsto q K t) (uniformRankProbability_tendsto q k t)
  intro n
  exact rankCrossingProbability_antitone_budget q k K hk hm hkK t ht (Equiv.refl (Fin n))

/-- Actual uniform-policy cap domination by the genuine ranked-prefix limit.
The replacement of that limit by `crossing` is proved in `UniformPrefixIdentity`. -/
theorem uniform_capProbability_le_limit {n : ℕ} (q : Parameters) (k : ℕ)
    (hq : q.Valid k) (hv : q.variant = .uniform) (f : Objective n)
    (hn : Nonnegative f) (hf : Submodular f) (t : ℝ) (ht : 0 ≤ t) :
    capProbability q n k f t ≤ uniformRankLimit q k t := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  obtain ⟨e, he⟩ := exists_value_ranking (fun i : Fin n => f {i})
  have hcap := uniform_capProbability_le_rank q k hk hq.1 hq.2.1 hq.2.2.2.2.2.le hv
    f hf hn t ht e he
  rw [rankCrossingProbability_reindex] at hcap
  exact hcap.trans (uniformRankProbability_le_limit q k t n)

/-- Proposition form of the joint-prefix identity, proved by
`uniformPrefixIdentity` in `UniformPrefixIdentity.lean`. -/
def UniformPrefixIdentity : Prop :=
  ∀ (q : Parameters) (k : ℕ), q.Valid k → q.variant = .uniform →
    ∀ t : ℝ, 0 ≤ t → t ≤ q.T → uniformRankLimit q k t = crossing q k t

theorem uniformPrefixLimit_iff_identity : UniformPrefixLimit ↔ UniformPrefixIdentity := by
  constructor
  · intro h q k hq hv t ht htT
    exact tendsto_nhds_unique (uniformRankProbability_tendsto q k t) (h q k hq hv t ht htT)
  · intro h q k hq hv t ht htT
    rw [← h q k hq hv t ht htT]
    exact uniformRankProbability_tendsto q k t

/-- The headline reduction, instantiated by `uniformPrefixIdentity` in the
completed proof of `poissonPriceGuarantee`. -/
theorem poissonPriceGuarantee_of_prefixIdentity (h : UniformPrefixIdentity) : PoissonPriceGuarantee :=
  poissonPriceGuarantee_of_prefixLimit (uniformPrefixLimit_iff_identity.mpr h)

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankPrefixRemainder -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Finset
open scoped Classical

theorem prefixWindowCrossing_probability_bounds {n : ℕ} (q : Parameters) (k : ℕ)
    (t : ℝ) (l : ℕ) (e : Equiv.Perm (Fin n)) :
    0 ≤ (∫ seed, prefixWindowCrossing q k t l (fun i => seed.1 (e i)) ∂pricingLaw n) ∧
      (∫ seed, prefixWindowCrossing q k t l (fun i => seed.1 (e i)) ∂pricingLaw n) ≤ 1 := by
  haveI := pricingLaw_probability n
  constructor
  · apply integral_nonneg
    intro seed
    unfold prefixWindowCrossing
    dsimp only
    split_ifs <;> norm_num
  · calc
      _ ≤ ∫ _ : PricingSeed n, (1 : ℝ) ∂pricingLaw n := by
        apply integral_mono (prefixWindowCrossing_integrable q k t l e) (integrable_const 1)
        intro seed
        unfold prefixWindowCrossing
        dsimp only
        split_ifs <;> norm_num
      _ = 1 := by simp

/-- The omitted all-unsampled term in a truncated geometric expansion is
nonnegative and at most (1-p)^n, uniformly over every joint window event. -/
theorem rankCrossingProbability_remainder {n : ℕ} (q : Parameters) (k : ℕ)
    (hp : 0 ≤ q.p) (hp1 : q.p ≤ 1) (t : ℝ) (e : Equiv.Perm (Fin n)) :
    let r := (∫ flags, ∫ seed, rankCrossingIndicator q k t e flags seed ∂pricingLaw n ∂uniformClocks n) -
      (∑ j ∈ range n, q.p*(1-q.p)^j*
        ∫ seed, prefixWindowCrossing q k t j (fun i => seed.1 (e i)) ∂pricingLaw n)
    0 ≤ r ∧ r ≤ (1-q.p)^n := by
  dsimp only
  rw [rankCrossingProbability_geometric q k hp hp1 t e, add_sub_cancel_left]
  have hb := prefixWindowCrossing_probability_bounds q k t n e
  have hpw : 0 ≤ (1-q.p)^n := pow_nonneg (sub_nonneg.mpr hp1) _
  exact ⟨mul_nonneg hpw hb.1, by simpa using mul_le_mul_of_nonneg_left hb.2 hpw⟩

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.RankedGeometricSeries -/
section
namespace SubmodularSecretary.PoissonPrices
open MeasureTheory Filter Finset
open scoped Topology

theorem fullPrefixCrossingProbability_bounds (q : Parameters) (k : ℕ) (t : ℝ) (n : ℕ) :
    0 ≤ fullPrefixCrossingProbability q k t n ∧ fullPrefixCrossingProbability q k t n ≤ 1 := by
  have h := prefixWindowCrossing_probability_bounds q k t n (Equiv.refl (Fin n))
  simp only [Equiv.refl_apply] at h
  rw [prefixWindowIntegral_pricing] at h
  exact h

/-- The actual ranked-prefix limit is the convergent geometric mixture of
full finite timestamp-prefix crossing probabilities. -/
theorem uniformRankLimit_hasSum (q : Parameters) (k : ℕ) (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) :
    HasSum (fun n : ℕ => q.p*(1-q.p)^n*fullPrefixCrossingProbability q k t n)
      (uniformRankLimit q k t) := by
  have hn : ∀ n, 0 ≤ q.p*(1-q.p)^n*fullPrefixCrossingProbability q k t n :=
    fun n => mul_nonneg (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1.le) _))
      (fullPrefixCrossingProbability_bounds q k t n).1
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp1.le)
    (show 1-q.p < 1 by linarith)
  have hrem : Tendsto (fun n : ℕ => (1-q.p)^n*fullPrefixCrossingProbability q k t n) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1.le) _) (fullPrefixCrossingProbability_bounds q k t n).1
    · intro n
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (fullPrefixCrossingProbability_bounds q k t n).2
        (pow_nonneg (sub_nonneg.mpr hp1.le) n)
    · exact hpow
  have h := (uniformRankProbability_tendsto q k t).sub hrem
  simp only [sub_zero] at h
  apply h.congr
  intro n
  change uniformRankProbability q k t n - _ = _
  rw [uniformRankProbability, rankCrossingProbability_geometric_full q k hp.le hp1.le t n]
  exact add_sub_cancel_right _ _

/-- Equivalent survival formulation, convenient because surviving cumulative
counts lie below the finite budget. -/
theorem uniformRankLimit_survival_hasSum (q : Parameters) (k : ℕ)
    (hp : 0 < q.p) (hp1 : q.p < 1) (t : ℝ) :
    HasSum (fun n : ℕ => q.p*(1-q.p)^n*(1-fullPrefixCrossingProbability q k t n))
      (1-uniformRankLimit q k t) := by
  have hgeom := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1.le)
    (show 1-q.p < 1 by linarith)).mul_left q.p
  have heq : q.p*(1-(1-q.p))⁻¹ = 1 := by rw [sub_sub_cancel]; exact mul_inv_cancel₀ hp.ne'
  rw [heq] at hgeom
  have h := hgeom.sub (uniformRankLimit_hasSum q k hp hp1 t)
  apply h.congr_fun
  intro n
  ring

end SubmodularSecretary.PoissonPrices
end

/-! ## PoissonPrices.UniformPrefixIdentity -/
section
namespace SubmodularSecretary.PoissonPrices
open Finset
open scoped Classical

/-- The actual geometric timestamp-prefix survival law equals the killed Cox
recursion, by a finite partition into joint count cylinders. -/
theorem uniformRankLimit_eq_crossing (q : Parameters) (k : ℕ) (hq : q.Valid k)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    uniformRankLimit q k t = crossing q k t := by
  have hk : 0 < k := by have := hq.2.2.2.2; omega
  have hm : q.m ≤ k := hq.2.2.2.2.2.le
  let D := k-q.m+1
  let w := fun d => window q k d t
  let B := fun word : Fin D → Fin (k+1) =>
    if ∀ i, (word i).val < barrier q k (i.val+1) then (1 : ℝ) else 0
  let P := fun word : Fin D → Fin (k+1) =>
    ∏ d ∈ range D, coxFiniteRow k (q.p/(1-q.p)) (w d) (w (d+1))
      (trajectoryFromWord 0 D word d) (trajectoryFromWord 0 D word (d+1))
  have hword (word : Fin D → Fin (k+1)) :
      HasSum (fun n : ℕ => (q.p*(1-q.p)^n *
        windowCountProbability D w t (countTrajectory D k word) n)*B word) (P word*B word) := by
    by_cases hs : ∀ i, (word i).val < barrier q k (i.val+1)
    · have hbelow : ∀ i, (word i).val < k :=
        fun i => (hs i).trans_le (barrier_le_budget q k (i.val+1) hm)
      exact (countCylinder_hasSum q.p hq.1 hq.2.1 D k w
        (window_monotone_threshold q k hk t ht) (by simp [w, window])
        t ht1 (window_bounds q k D t ht).2 word hbelow).mul_right (B word)
    · simp only [B, hs, ite_false, mul_zero]
      exact hasSum_zero
  have hsum := hasSum_sum (s := (univ : Finset (Fin D → Fin (k+1)))) (fun word _ => hword word)
  have hsurv : HasSum (fun n : ℕ => q.p*(1-q.p)^n*(1-fullPrefixCrossingProbability q k t n))
      (1-crossing q k t) := by
    have hend : (∑ word : Fin D → Fin (k+1), P word*B word) = 1-crossing q k t := by
      exact (cox_survival_sum q k hk hm t).symm
    rw [hend] at hsum
    apply hsum.congr_fun
    intro n
    rw [fullPrefix_survival_sum q k hk hm t ht n, mul_sum]
    apply sum_congr rfl
    intro word _
    dsimp only [B, D, w]
    split_ifs <;> ring
  have he := (uniformRankLimit_survival_hasSum q k hq.1 hq.2.1 t).unique hsurv
  linarith

/-- Full joint-prefix identity; no internal distributional hypothesis remains. -/
theorem uniformPrefixIdentity : UniformPrefixIdentity := by
  intro q k hq _ t ht htT
  exact uniformRankLimit_eq_crossing q k hq t ht (htT.trans hq.2.2.2.1)

/-- `ek:thm-poisson`: both counter variants and the counted singleton mixture.
Only the explicitly named external implementation contracts in the statement
remain as hypotheses; all internal analytic and stochastic obligations are proved. -/
theorem poissonPriceGuarantee : PoissonPriceGuarantee :=
  poissonPriceGuarantee_of_prefixIdentity uniformPrefixIdentity

end SubmodularSecretary.PoissonPrices
end
