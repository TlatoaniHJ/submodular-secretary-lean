import Secretary.RingSampleFee

/-! Joint integrability of sample decay along the replay and the
two endpoint estimates needed for the expected comparison. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t : ℝ)

def decayField (z : Seeds n) (s : ℝ) :=
  sampleDecay f O d u z (stateAt M f z s) (options O s t z) s

def decayMean (s : ℝ) := ∫ z, decayField M f O d u t z s ∂joint n

def riseRate (s : ℝ) := ∑ c, feeRate (sampleFee M f O d u t) c s

theorem decayField_meas : Measurable (Function.uncurry (decayField M f O d u t)) := by
  let B := fun c (x : Seeds n × ℝ) =>
    unsampled f O d (options O x.2 t x.1) (stateAt M f x.1 x.2).2 (thinProb x.2 u 0 ∘ x.1) c
  have hb (c) : Measurable (B c) := by
    have hw := (measurable_pi_apply c).comp
      (earlyWeight_meas f O d u 0 (stateAt_meas M f) (options_joint O t))
    have hp := (measurable_pi_apply c).comp (earlyProb_meas (n:=n) u 0)
    exact (measurable_const.sub hp).mul hw
  exact (speed_meas.comp measurable_snd).mul (varying_sum_meas (b:=B) shown_joint hb)

theorem sampleAt_terminal (z : Seeds n) : sampleAt M f O d u u t z ≤ reward M f u z := by
  have he : thinProb u u 0 ∘ z = fun _ => 0 := by
    ext i
    simp [thinProb,survival]
  rw [sampleAt_fixed,sampleWorth,he,coinMean_uniform,select_zero]
  exact empty_le ..

variable {u}

theorem sampleAt_start_int (hu : u ∈ Icc start 1) :
    Integrable (sampleAt M f O d u start t) (joint n) := by
  unfold sampleAt
  simp only [replay,schedule_start,List.foldl_nil,Finset.sdiff_empty]
  exact coinMean_int (thinProb_meas le_rfl hu 0)
    (thinProb_range le_rfl hu.1 (left_mem_Icc.mpr zero_le_one))
    (firstEnvelope_int f O d t) _ _

variable {f O d}

theorem unsampled_range (hf : Submodular f) (hd : Caps f O d) (U A : Items n)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (i : Fin n) :
    unsampled f O d U A p i ∈ Icc 0 (d i) := by
  have h := thin_range hf hd U A hp i
  exact ⟨mul_nonneg (sub_nonneg.mpr (hp i).2) h.1,
    (mul_le_of_le_one_left h.1 (sub_le_self _ (hp i).1)).trans (h.2.trans (min_le_left _ _))⟩

theorem decayField_bound (hf : Submodular f) (hd : Caps f O d)
    {s : ℝ} (hs : s ∈ Icc start u) (z : Seeds n) :
    ‖decayField M f O d u t z s‖ ≤ start⁻¹ * ∑ i, d i := by
  have h := unsampled_range hf hd (options O s t z) (stateAt M f z s).2 (p:=thinProb s u 0 ∘ z)
    (fun i => thinProb_range hs.1 (hs.1.trans hs.2) ⟨le_rfl,zero_le_one⟩ (z i))
  have h₀ := (speed_bound hs.1).1
  have h₁ := Finset.sum_nonneg (s:=shown z s) (fun i _ => (h i).1)
  rw [Real.norm_of_nonneg (show 0 ≤ decayField M f O d u t z s from mul_nonneg h₀ h₁)]
  exact mul_le_mul (speed_bound hs.1).2
    ((Finset.sum_le_sum fun i _ => (h i).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hd.nonneg i)))
    h₁ (inv_nonneg.mpr start_lt.1.le)

theorem decayField_int (hf : Submodular f) (hd : Caps f O d) {s : ℝ} (hs : s ∈ Icc start u) :
    Integrable (fun z => decayField M f O d u t z s) (joint n) := by
  apply Integrable.of_bound ((decayField_meas M f O d u t).comp
    (measurable_id.prodMk (measurable_const (a:=s)))).aestronglyMeasurable
    (start⁻¹ * ∑ i, d i)
  exact Filter.Eventually.of_forall fun z => decayField_bound M t hf hd hs z

theorem decayField_prod (hf : Submodular f) (hd : Caps f O d) (u : ℝ) :
    Integrable (Function.uncurry (decayField M f O d u t))
      ((joint n).prod (volume.restrict (Ioc start u))) := by
  apply Integrable.of_bound (decayField_meas M f O d u t).aestronglyMeasurable
    (start⁻¹ * ∑ i, d i)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with x hx
  exact decayField_bound M t hf hd (Ioc_subset_Icc_self hx) x.1

end
end Secretary.General.Forecast.Rings
