import Secretary.StopRowRate

/-! At every time, taking the expectation of the instantaneous
rate gives the same operator applied to the mean state. -/
open MeasureTheory
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def rateForm (r : Row k → ℕ) (t : ℝ) (i : Slot k) : (Slot k → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun x => changeRate r t x i
  map_add' := by
    intro x y
    simp only [changeRate,rowAt,inflow,countDrift,Pi.add_apply]
    split_ifs <;> simp only [mul_add,add_div] <;> abel
  map_smul' := by
    intro a x
    simp only [changeRate,rowAt,inflow,countDrift,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {Y : Ω → Slot k → ℝ}

theorem state_integral (h : ∀ i, Integrable (fun ω => Y ω i) μ) :
    (∫ ω, Y ω ∂μ) = fun i => ∫ ω, Y ω i ∂μ := by
  ext i
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Slot k => ℝ) i).integral_comp_comm
    (integrable_pi_iff.mpr h)).symm

theorem rate_integral (h : ∀ i, Integrable (fun ω => Y ω i) μ)
    (r : Row k → ℕ) (t : ℝ) (i : Slot k) :
    (∫ ω, changeRate r t (Y ω) i ∂μ) =
      changeRate r t (fun j => ∫ ω, Y ω j ∂μ) i := by
  rw [← state_integral h]
  exact (rateForm r t i).toContinuousLinearMap.integral_comp_comm (integrable_pi_iff.mpr h)


end
end Secretary.RankStop
