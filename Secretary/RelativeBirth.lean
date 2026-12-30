import Secretary.LateBirth
import Secretary.DelayedBirth

/-! A relative version of the postponed-birth bound. Only monotonicity
up to the later sampling horizon is needed. Freeze the coordinate at the
earlier time and center the signed indicator there. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (i : Fin n) (t s : ℝ)

theorem relative (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (g : (Fin n → ℝ) → ℝ) (hg : Integrable g (birthLaw n))
    (hf : Integrable (fun b => g (Function.update b i s)) (birthLaw n))
    (hm : ∀ b, MonotoneOn (fun r => g (Function.update b i r)) (Set.Iic t)) :
    t * (∫ b, (if b i ≤ s then g b else 0) ∂birthLaw n) ≤
      s * ∫ b, (if b i ≤ t then g b else 0) ∂birthLaw n := by
  let G := fun b => g (Function.update b i s)
  have he (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :=
    separate i G a ha (fun b r => by simp [G])
  have hi (a : ℝ) (k : (Fin n → ℝ) → ℝ) (hk : Integrable k (birthLaw n)) :
      Integrable (fun b => if b i ≤ a then k b else 0) (birthLaw n) :=
    hk.indicator (measurableSet_le (measurable_pi_apply i) measurable_const)
  have heq : t * (∫ b, (if b i ≤ s then G b else 0) ∂birthLaw n) =
      s * ∫ b, (if b i ≤ t then G b else 0) ∂birthLaw n := by
    rw [he s ⟨hs,hst.trans ht⟩,he t ⟨hs.trans hst,ht⟩,mul_left_comm]
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr heq.le)
  simp only [← integral_const_mul]
  have H (k : (Fin n → ℝ) → ℝ) (hk : Integrable k (birthLaw n)) :=
    ((hi s k hk).const_mul t).sub ((hi t k hk).const_mul s)
  rw [← integral_sub ((hi s g hg).const_mul t) ((hi t g hg).const_mul s),
      ← integral_sub ((hi s G hf).const_mul t) ((hi t G hf).const_mul s)]
  apply integral_mono (H g hg) (H G hf)
  intro b
  simp only [Pi.sub_apply]
  by_cases hb : b i ≤ s
  · have h : g b ≤ G b := by simpa [G] using hm b (hb.trans hst) hst hb
    simp only [hb,hb.trans hst,ite_true,← sub_mul]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hst)
  · by_cases hx : b i ≤ t
    · have h : G b ≤ g b := by simpa [G] using hm b hst hx (le_of_not_ge hb)
      simp only [hb,hx,ite_false,ite_true]
      exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hs)
    · simp [hb,hx]

end
end Secretary.Master.Posterior
