import Secretary.ProbeLinear

/-! Postponing an unpurchased birth. Freeze that coordinate at the
sampling horizon. The signed difference between the indicator of an
early birth and its mean has the opposite sign to the resulting change. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem birth_bound (i : Fin n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (g : (Fin n → ℝ) → ℝ) (hg : Integrable g (birthLaw n))
    (hf : Integrable (fun b => g (Function.update b i t)) (birthLaw n))
    (hm : ∀ b, Monotone (fun r => g (Function.update b i r))) :
    (∫ b, (if b i ≤ t then g b else 0) ∂birthLaw n) ≤ t * ∫ b, g b ∂birthLaw n := by
  let G := fun b => g (Function.update b i t)
  have he := separate i G t ht (fun b r => by simp [G])
  have hi (k : (Fin n → ℝ) → ℝ) (hk : Integrable k (birthLaw n)) :
      Integrable (fun b => if b i ≤ t then k b else 0) (birthLaw n) :=
    hk.indicator (measurableSet_le (measurable_pi_apply i) measurable_const)
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr he.le)
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi g hg) (hg.const_mul _),← integral_sub (hi G hf) (hf.const_mul _)]
  apply integral_mono ((hi g hg).sub (hg.const_mul t)) ((hi G hf).sub (hf.const_mul t))
  intro b
  simp only [Pi.sub_apply]
  by_cases hb : b i ≤ t
  · have h : g b ≤ G b := by simpa [G] using hm b hb
    simp only [hb,ite_true]
    nlinarith [ht.2]
  · have h : G b ≤ g b := by simpa [G] using hm b (le_of_not_ge hb)
    simp only [hb,ite_false]
    nlinarith [ht.1]

theorem update_visible {b c : Fin n → ℝ} {s : ℝ} (i : Fin n) (r : ℝ)
    (h : visible b s = visible c s) :
    visible (Function.update b i r) s = visible (Function.update c i r) s := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  simpa [hj] using (show j ∈ visible b s ↔ j ∈ visible c s by rw [h])

theorem frozen (g : Probe n) (i : Fin n) (t s : ℝ) (l : List ℝ) :
    Integrable (fun b => avg M f g t s l (Function.update b i t)) (birthLaw n) := by
  apply observable s (t :: l)
  intro b c hs hl
  have h : ∀ a ∈ l, visible (Function.update b i t) a = visible (Function.update c i t) a :=
    fun a ha => update_visible i t (hl a (List.mem_cons_of_mem _ ha))
  simp only [avg,evalMark,update_visible i t hs,update_visible i t (hl t (List.mem_cons_self ..)),
    run_eq M f l h]

end
end Secretary.Master.Probe
