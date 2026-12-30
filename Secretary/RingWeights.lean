import Secretary.RingTriangle

/-! Finite expansion of an arbitrary height integral, so the outer
integration order can be changed without a uniform continuity assumption. -/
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

variable (d : Fin n → ℝ)

def selectBand (b a : Bands n) : ℝ := if a = b then (if a = blank then 0 else 1) else 0

def weightOf (b : Bands n) := ∫ v, selectBand b (bands f d v)

def aggregate (g : Bands n → ℝ) := ∑ b, weightOf f d b * g b

theorem weight_nonneg (b : Bands n) : 0 ≤ weightOf f d b := by
  apply integral_nonneg
  intro v
  dsimp only [selectBand,Pi.zero_apply]
  split_ifs <;> norm_num

theorem aggregate_eq (hd : ∀ i, 0 ≤ d i) (g : Bands n → ℝ) (hg : g blank = 0) :
    (∫ v, g (bands f d v)) = aggregate f d g := by
  have hi (b : Bands n) : Integrable (fun v => selectBand b (bands f d v) * g b) volume :=
    (band_int f d hd (g:=selectBand b) (by simp [selectBand])).mul_const _
  have he : (fun v => g (bands f d v)) =
      fun v => ∑ b, selectBand b (bands f d v) * g b := by
    funext v
    by_cases hb : bands f d v = blank
    · simp [selectBand,hb,hg]
    simp [selectBand,hb,ite_mul]
  rw [he,integral_finsetSum _ (fun b _ => hi b)]
  exact Finset.sum_congr rfl fun _ _ => integral_mul_const _ _

def grouped (g : Bands n → ℝ → ℝ) (s : ℝ) := aggregate f d (fun b => g b s)

theorem grouped_int {a b : ℝ} {g : Bands n → ℝ → ℝ}
    (hi : ∀ B, IntervalIntegrable (g B) volume a b) :
    IntervalIntegrable (grouped f d g) volume a b ∧
      (∫ s in a..b, grouped f d g s) = aggregate f d (fun B => ∫ s in a..b, g B s) := by
  let y := fun B s => weightOf f d B * g B s
  have hy (B) : IntervalIntegrable (y B) volume a b := (hi B).const_mul _
  constructor
  · rw [show grouped f d g = ∑ B, y B from by ext s; simp [grouped,aggregate,y]]
    exact IntervalIntegrable.sum _ fun B _ => hy B
  unfold grouped aggregate
  rw [intervalIntegral.integral_finsetSum (f:=y) (fun B _ => hy B)]
  exact Finset.sum_congr rfl fun _ _ => intervalIntegral.integral_const_mul _ _

def outerPayment (u : ℝ) := grouped f d (fun B => outer M f B.1 B.2 u)

theorem outer_integral (hd : ∀ i, 0 ≤ d i) {u L : ℝ}
    (hu : start ≤ u) (h : start ≤ L) (hL : L ≤ 1) :
    IntervalIntegrable (outerPayment M f d u) volume start L ∧
      (∫ s in start..L, rankPayment M f d L u s) = ∫ t in start..L, outerPayment M f d u t := by
  have ht (B : Bands n) := time_swap M f B.1 B.2 hu h hL
  have ho := grouped_int f d (g:=fun B => outer M f B.1 B.2 u) (fun B => (ht B).1)
  have hi := grouped_int f d (g:=fun B => inner M f B.1 B.2 L u) (fun B => (ht B).2.1)
  have he : rankPayment M f d L u = grouped f d (fun B => inner M f B.1 B.2 L u) := by
    funext s
    rw [rankPayment,← integral_const_mul]
    exact aggregate_eq f d hd (fun B => inner M f B.1 B.2 L u s)
      (by rw [inner,blank_contribution,mul_zero])
  refine ⟨ho.1,?_⟩
  rw [he,hi.2,outerPayment,ho.2]
  exact congrArg (aggregate f d) (funext fun B => (ht B).2.2)

/-- Fixed-horizon comparison with the expected high nominee rate. -/
def PerHorizon : Prop :=
  ∀ u t, start ≤ u → start ≤ t → t ≤ 3/4 →
    outerPayment M f d u t ≤ nomineeRate M f 0 t - speed t * balance M f d t t +
      speed t * invFactor t * ∫ s in start..t, speed s * factor s * balance M f d s t

variable {f d} {O : Items n}

theorem payments_of_horizon (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hb : PerHorizon M f d) :
    PaymentsBound M f d := by
  intro c hc
  obtain ⟨hu,hul,hl⟩ := checkpoint_range hc
  have h := hu.trans hul
  have hL : day c.last ≤ 1 := hl.trans (by norm_num)
  obtain ⟨hi,he⟩ := outer_integral M f d hd.nonneg hu h hL
  obtain ⟨hj,he'⟩ := income_integral M hn hp hf hd ho h hL
  rw [he,← he']
  apply intervalIntegral.integral_mono_ae_restrict h hi hj
  have hh : volume.restrict (Icc start (day c.last)) ≤ window :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl hL) le_rfl
  filter_upwards [ae_mono hh (gains M f d hn hf hd.nonneg),
    ae_restrict_mem measurableSet_Icc] with t ht hs
  rw [income,ht.1]
  exact hb _ _ hu hs.1 (hs.2.trans hl)

theorem comparisons_of_horizon (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hb : PerHorizon M f d) :
    Comparisons (profile M f O d) (f O) :=
  comparisons_of_payments M hn hp hf hd ho (payments_of_horizon M hn hp hf hd ho hb)

end
end Secretary.General.Forecast.Rings
