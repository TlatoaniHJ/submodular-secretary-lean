import Secretary.Residual
import Mathlib.MeasureTheory.Integral.Pi

/-! Independent uniform birth coordinates. A statistic independent of
one label can be averaged without conditioning on its birth. -/
open MeasureTheory Set
namespace Secretary.Residual
noncomputable section

def unitBirth := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure unitBirth := ⟨by simp [unitBirth]⟩

def birthLaw (n : ℕ) := Measure.pi (fun _ : Fin n => unitBirth)

instance (n : ℕ) : IsProbabilityMeasure (birthLaw n) := by unfold birthLaw; infer_instance

theorem born_time (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ t, (if t ≤ s then (1:ℝ) else 0) ∂unitBirth) = s := by
  change (∫ t, (Iic s).indicator (fun _ => (1:ℝ)) t ∂unitBirth) = _
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_one]
  have he : Iic s ∩ Icc (0:ℝ) 1 = Icc 0 s := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hs.2⟩⟩
  rw [unitBirth,measureReal_restrict_apply measurableSet_Iic,he]
  simp [Measure.real,hs.1]

theorem separate {n : ℕ} (x : Fin n) (g : (Fin n → ℝ) → ℝ) (s : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) (hg : ∀ b r, g (Function.update b x r) = g b) :
    (∫ b, (if b x ≤ s then g b else 0) ∂birthLaw n) = s * ∫ b, g b ∂birthLaw n := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) x).symm
    let h := fun b : Fin n → ℝ => g (e (0,b))
    have h1 (z : ℝ × (Fin n → ℝ)) : e z x = z.1 := by
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) x z.1 z.2
    have h2 (z : ℝ × (Fin n → ℝ)) : g (e z) = h z.2 := by
      have he : Function.update (e (0,z.2)) x z.1 = e z :=
        Fin.update_insertNth x _ _ _
      rw [← he,hg]
    have hm : MeasurePreserving e (unitBirth.prod (birthLaw n)) (birthLaw (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitBirth) x).symm
    rw [← hm.integral_comp' (fun b => if b x ≤ s then g b else 0),← hm.integral_comp' g]
    have hi (z : ℝ × (Fin n → ℝ)) :
        (if e z x ≤ s then g (e z) else 0) =
        (if z.1 ≤ s then (1:ℝ) else 0) * h z.2 := by
      simp [h1,h2,ite_mul]
    simp only [hi]
    simp only [h2]
    rw [integral_prod_mul (fun t => if t ≤ s then (1:ℝ) else 0) h,
      born_time s hs,integral_fun_snd h,probReal_univ,one_smul]

end
end Secretary.Residual
