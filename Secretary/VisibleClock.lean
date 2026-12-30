import Secretary.VisibleIntensity

/-! A finite construction of the clock at one label. Given the Poisson count,
the points are independent with density proportional to the speed. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

def mass := ∫ y in start..1, speed y

theorem speed_positive {y : ℝ} (hy : start ≤ y) : 0 < speed y :=
  inv_pos.mpr (start_lt.1.trans_le (hor_range hy).1)

theorem mass_pos : 0 < mass := by
  have hh : start < 1 := start_lt.2.1.trans freeze_lt
  have hc := speed_cont
  rw [region,uIcc_of_le span] at hc
  exact intervalIntegral.integral_pos hh hc (fun _ h => (speed_positive h.1.le).le)
    ⟨start,left_mem_Icc.mpr span,speed_positive le_rfl⟩

def rate : ℝ≥0 := ⟨mass,mass_pos.le⟩

def pointLaw := (volume.restrict (Ioc start 1)).withDensity
    (fun y => ENNReal.ofReal (speed y / mass))

theorem density {S : Set ℝ} (h : MeasurableSet S) (hs : S ⊆ Ioc start 1) :
    pointLaw S = ENNReal.ofReal ((∫ y in S, speed y) / mass) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le span).mp
    (show FiniteInt speed from speed_cont.intervalIntegrable)
  have hj : IntegrableOn (fun y => speed y / mass) S volume :=
    (hi.mono_set hs).div_const mass
  rw [pointLaw,withDensity_apply _ h,Measure.restrict_restrict_of_subset hs,
    ← integral_div,← ofReal_integral_eq_lintegral_ofReal hj]
  filter_upwards [ae_restrict_mem h] with y hy
  exact (div_pos (speed_positive (hs hy).1.le) mass_pos).le

instance : IsProbabilityMeasure pointLaw where
  measure_univ := by
    have hh := density measurableSet_Ioc (Subset.refl (Ioc start 1))
    rw [← intervalIntegral.integral_of_le span,show (∫ y in start..1, speed y) = mass from rfl,
      div_self mass_pos.ne',ENNReal.ofReal_one] at hh
    rw [pointLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    rwa [pointLaw,withDensity_apply _ measurableSet_Ioc,Measure.restrict_restrict_of_subset (Subset.refl _)] at hh

def active (b s u : ℝ) := {y | b ≤ horizon y} ∩ Ioc s u

theorem active_meas (b s u : ℝ) : MeasurableSet (active b s u) :=
  (measurableSet_le measurable_const horizon_meas).inter measurableSet_Ioc

variable {s u : ℝ}

theorem active_rate (b : ℝ) (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    pointLaw.real (active b s u) * mass = ∫ y in s..u, intensity b y := by
  have h := active_meas b s u
  have hsub : active b s u ⊆ Ioc start 1 :=
    inter_subset_right.trans (Ioc_subset_Ioc hs hu)
  have hp : 0 ≤ (∫ y in active b s u, speed y) / mass := by
    apply div_nonneg _ mass_pos.le
    exact setIntegral_nonneg h fun _ hy => (speed_positive (hsub hy).1.le).le
  rw [Measure.real,density h hsub,ENNReal.toReal_ofReal hp,div_mul_cancel₀ _ mass_pos.ne',
    intervalIntegral.integral_of_le hsu]
  change _ = ∫ y in Ioc s u, {y | b ≤ horizon y}.indicator speed y
  rw [integral_indicator (measurableSet_le measurable_const horizon_meas),
    Measure.restrict_restrict (measurableSet_le measurable_const horizon_meas)]
  rfl

/-- Only the first k entries are used, with zero padding after k. -/
abbrev Clock := ℕ × (ℕ → ℝ)

def pack (k : ℕ) (v : Fin k → ℝ) : Clock :=
  (k,fun j => if h : j < k then v ⟨j,h⟩ else 0)

theorem pack_meas (k : ℕ) : Measurable (pack k) := by
  refine measurable_const.prodMk (Measurable.of_eval fun j => ?_)
  by_cases h : j < k
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

def given (k : ℕ) := (Measure.pi (fun _ : Fin k => pointLaw)).map (pack k)

instance (k : ℕ) : IsProbabilityMeasure (given k) :=
  ⟨by rw [given,Measure.map_apply (pack_meas k) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def clockLaw := (poissonMeasure rate).bind given

instance : IsProbabilityMeasure clockLaw where
  measure_univ := by
    rw [clockLaw,Measure.bind_apply MeasurableSet.univ (measurable_of_countable given).aemeasurable]
    simp

def avoids (S : Set ℝ) := {w : Clock | ∀ j, j < w.1 → w.2 j ∉ S}

theorem avoids_meas {S : Set ℝ} (hS : MeasurableSet S) : MeasurableSet (avoids S) := by
  unfold avoids
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun j => (measurableSet_lt measurable_const measurable_fst).imp
    (hS.preimage ((measurable_pi_apply j).comp measurable_snd)).compl

theorem given_avoids {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    (given k).real (avoids S) = (pointLaw.real Sᶜ)^k := by
  have he : pack k ⁻¹' avoids S = univ.pi (fun _ : Fin k => Sᶜ) := by
    ext v
    change (∀ j, j < k → (if h : j < k then v ⟨j,h⟩ else 0) ∉ S) ↔ ∀ i ∈ univ, v i ∈ Sᶜ
    constructor
    · intro h i _
      simpa only [dite_eq_left i.isLt,mem_compl_iff] using h i.val i.isLt
    · intro h j hj
      rw [dite_eq_left hj]
      exact h ⟨j,hj⟩ (mem_univ _)
  rw [Measure.real,given,Measure.map_apply (pack_meas _) (avoids_meas hS),he,Measure.pi_pi]
  simp [Measure.real]

theorem clock_average {E : Set Clock} (hE : MeasurableSet E) :
    clockLaw.real E = ∫ k, (given k).real E ∂poissonMeasure rate := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (measurable_of_countable _).aestronglyMeasurable,Measure.real,clockLaw,
    Measure.bind_apply hE (measurable_of_countable given).aemeasurable]
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem generating {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    (∫ k : ℕ, p^k ∂poissonMeasure rate) = Real.exp (-(1-p)*mass) := by
  have hi : Integrable (fun k : ℕ => p^k) (poissonMeasure rate) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_of_nonneg (pow_nonneg hp.1 k)]
      exact pow_le_one₀ hp.1 hp.2
  rw [integral_poissonMeasure' hi]
  let q : ℝ≥0 := ⟨mass * p,mul_nonneg mass_pos.le hp.1⟩
  have he := (hasSum_one_poissonMeasure q).mul_left (Real.exp (-(1-p)*mass))
  rw [mul_one] at he
  apply HasSum.tsum_eq
  apply he.congr_fun
  intro k
  symm
  change Real.exp (-(1-p)*mass) * (Real.exp (-(mass*p)) * (mass*p)^k / (k.factorial:ℝ)) =
    (Real.exp (-mass) * mass^k / (k.factorial:ℝ)) * p^k
  rw [← mul_div_assoc,← mul_assoc,← Real.exp_add,show -(1-p)*mass + -(mass*p) = -mass by ring,
    mul_pow]
  ring

theorem clock_avoids {S : Set ℝ} (hS : MeasurableSet S) :
    clockLaw.real (avoids S) = Real.exp (-(pointLaw.real S * mass)) := by
  rw [clock_average (avoids_meas hS)]
  simp only [given_avoids hS]
  rw [generating ⟨measureReal_nonneg,measureReal_le_one⟩,measureReal_compl hS,
    probReal_univ,sub_sub_cancel,neg_mul]

theorem no_visible_ring (b : ℝ) (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    clockLaw.real (avoids (active b s u)) = survival s u b := by
  rw [clock_avoids (active_meas b s u),active_rate b hs hsu hu,survival]

end
end Secretary.General.Forecast.Rings
