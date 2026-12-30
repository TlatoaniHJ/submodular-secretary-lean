import Secretary.Master
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Integration in the physical time coordinate of a master ring. -/
open MeasureTheory Set
namespace Secretary.Master
open Arrival Residual
noncomputable section

theorem time_integral (s : ℝ) (hs : s ∈ Icc cutoff 1) (G : ℝ → ℝ) :
    (∫ a, if time a ≤ s then G (time a) else 0 ∂unitBirth) =
      ∫ t in cutoff..s, G t / t := by
  let d := Real.log s + 1
  have hd : d ∈ Icc (0:ℝ) 1 := log_mem hs
  have he : Iic d ∩ Icc (0:ℝ) 1 = Icc 0 d := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hd.2⟩⟩
  have h0 : time 0 = cutoff := by simp [time,cutoff,Real.exp_neg,one_div]
  have h1 : time d = s := by simp [time,d,Real.exp_log (Payments.cutoff_bounds.1.trans_le hs.1)]
  have hc : Continuous time := by unfold time; fun_prop
  have hder (a : ℝ) : HasDerivAt time (time a) a := by
    simpa [time] using! ((hasDerivAt_id' a).sub_const (1:ℝ)).exp
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := d) (g := fun t => G t / t) hc.continuousOn (fun x _ => hder x)
      (fun x _ => (Real.exp_pos _).le)
  have ht (a : ℝ) : G (time a) / time a * time a = G (time a) :=
    div_mul_cancel₀ _ (Real.exp_pos _).ne'
  simp only [Function.comp_def,ht,h0,h1] at h
  rw [← h,intervalIntegral.integral_of_le hd.1]
  simp only [time_before hs]
  change (∫ a, (Iic d).indicator (fun a => G (time a)) a ∂unitBirth) = _
  rw [integral_indicator measurableSet_Iic,unitBirth,Measure.restrict_restrict
    measurableSet_Iic,he,integral_Icc_eq_integral_Ioc]

end
end Secretary.Master
