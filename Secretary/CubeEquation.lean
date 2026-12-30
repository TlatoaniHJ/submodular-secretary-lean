import Secretary.Refresh
import Secretary.CubeGrowth

/-! Normalize the growing cube by its volume. The resulting drift resets each coordinate to the endpoint at rate 1/t. -/
open MeasureTheory Finset
namespace Secretary.Master.History.Cube
open Residual
noncomputable section
variable {n : ℕ} {s t B : ℝ} {F : (Fin n → ℝ) → ℝ}

def normal (F : (Fin n → ℝ) → ℝ) (v : ℝ) :=
  ∫ b, ∑ i, (F (Function.update (stretch univ v b) i v) - F (stretch univ v b)) / v
    ∂birthLaw n

def speed (n : ℕ) (v : ℝ) := (n:ℝ) * (1/v)

theorem surface_sub (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    surface F t - speed n t * (t^n * average F t) = t^n * normal F t := by
  have hh : Measurable (stretch (univ : Finset (Fin n)) t) :=
    stretch_meas _ measurable_const measurable_id
  have h0 : Integrable (fun b => F (stretch univ t b)) (birthLaw n) :=
    bounded (hm.comp hh) fun b => hb _
  have h1 (i : Fin n) :
      Integrable (fun b => F (Function.update (stretch univ t b) i t)) (birthLaw n) :=
    bounded (hm.comp (update_meas hh i measurable_const)) fun b => hb _
  have h2 (i : Fin n) : Integrable (fun b =>
      (F (Function.update (stretch univ t b) i t) - F (stretch univ t b)) / t) (birthLaw n) :=
    ((h1 i).sub h0).div_const t
  unfold surface speed normal average
  rw [integral_finsetSum _ (fun i _ => h2 i),mul_sum]
  simp only [integral_div,fun i => integral_sub (h1 i) h0,fun i => face_eq i ht hm hb]
  simp only [sub_div,mul_sub,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [mul_div_assoc]
  ring

theorem survival (n : ℕ) (hs : 0 < s) (ht : 0 < t) :
    discount s (speed n) t * t ^ n = s ^ n := by
  unfold discount speed
  rw [intervalIntegral.integral_const_mul,← mul_neg,Real.exp_nat_mul,Arrival.no_ring hs ht,
    ← mul_pow,div_mul_cancel₀ _ ht.ne']

theorem equation (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1)
    (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    IntervalIntegrable (normal F) volume s t ∧
    average F t - average F s = ∫ v in s..t, normal F v := by
  have hr : IntervalIntegrable (speed n) volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hst]
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun _ hv => (hs.trans_le hv.1).ne'))
  obtain ⟨hi,he⟩ := discounted hst (F := fun v => v^n * average F v)
    (a := s^n * average F s) (H := fun v => v^n * normal F v)
    hr (surface_int s t hm hb) (fun v hv => growing hs hv.1 (hv.2.trans ht) hm hb)
    (fun v hv => surface_sub ⟨hs.trans_le hv.1,hv.2.trans ht⟩ hm hb)
  have hh : (fun v => discount s (speed n) v * (v^n * normal F v)) =ᵐ[volume.restrict (Set.uIoc s t)]
      fun v => s^n * normal F v := by
    rw [Set.uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [← mul_assoc,survival n hs (hs.trans hv.1)]
  have hn := pow_ne_zero n hs.ne'
  constructor
  · have h := (hi.congr_ae hh).const_mul (s^n)⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hn,one_mul] using h
  · rw [← mul_assoc,survival n hs (hs.trans_le hst),
      intervalIntegral.integral_congr_ae_restrict hh,intervalIntegral.integral_const_mul] at he
    apply mul_left_cancel₀ hn
    rw [mul_sub,he]
    ring

end
end Secretary.Master.History.Cube
