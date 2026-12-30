import Secretary.CubeEquation
import Secretary.HistoryUniqueness

/-! A full row of uniform refresh draws. The observation may depend jointly on all the updated times. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable (G : Items n) (s v : ℝ)

def replaceAfter (w : Fin n → ℝ) (i : Fin n) :=
  if i ∈ G ∧ s < w i then w i else b i

def batch (u : Fin n → ℝ) :=
  replaceAfter b G s (Cube.stretch univ v u)

theorem batch_apply (u : Fin n → ℝ) (i : Fin n) :
    batch b G s v u i = if i ∈ G ∧ s < v*u i then v*u i else b i := by
  simp [batch,replaceAfter,Cube.stretch]

theorem batch_refresh (m : Memory n) (e : Fin n) (u : Fin n → ℝ) :
    refresh (resetRow m e u) e v G = batch m.birth G m.lastTime v u := by
  ext i
  simp [batch_apply,refresh,resetRow]

variable {Ω : Type} [MeasurableSpace Ω] {c w : Ω → Fin n → ℝ} {p t : Ω → ℝ}

theorem replace_meas (hc : Measurable c) (hp : Measurable p) (hw : Measurable w) :
    Measurable (fun x => replaceAfter (c x) G (p x) (w x)) := by
  apply Measurable.of_eval
  intro i
  have hi := (measurable_pi_apply i).comp hw
  by_cases h : i ∈ G
  · simp only [replaceAfter,h,true_and]
    exact Measurable.ite (measurableSet_lt hp hi) hi ((measurable_pi_apply i).comp hc)
  · simp only [replaceAfter,h,false_and,ite_false]
    exact (measurable_pi_apply i).comp hc

theorem batch_meas (hc : Measurable c) (hp : Measurable p) (ht : Measurable t)
    (hw : Measurable w) :
    Measurable (fun x => batch (c x) G (p x) (t x) (w x)) :=
  replace_meas G hc hp (Cube.stretch_meas _ ht hw)

theorem unit_draws (n : ℕ) : ∀ᵐ u ∂birthLaw n, ∀ i, u i ∈ Set.Icc (0:ℝ) 1 := by
  have h : ∀ᵐ u ∂unitBirth, u ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => unitBirth) i).quasiMeasurePreserving.ae h

theorem batch_start (hs : 0 < s) {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    batch b G s s u = b := by
  ext i
  have h := mul_le_of_le_one_right hs.le (hu i).2
  simp [batch_apply,h.not_gt]

theorem replace_one (u : Fin n → ℝ) (i : Fin n) (h : s < v) :
    replaceAfter b G s (Function.update (Cube.stretch univ v u) i v) =
      if i ∈ G then Function.update (batch b G s v u) i v else batch b G s v u := by
  ext j
  by_cases hj : j = i <;> by_cases hi : i ∈ G <;>
    simp [hi,hj,h,batch,replaceAfter]

end
end Secretary.Master.History
