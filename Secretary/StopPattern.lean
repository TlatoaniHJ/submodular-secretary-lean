import Secretary.StopBinomial

/-! Project the continuous birth law to the finite observations
at a fixed schedule. A representative always has monotone prefixes,
including for bit patterns of zero probability. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (l : List Stop)

abbrev Pattern (n : ℕ) := (l.map Stop.time).toFinset × Fin n → Bool

def bitsAt (b : Fin n → ℝ) : Pattern l n := fun j => decide (b j.2 ≤ j.1.val)

def representative (ω : Pattern l n) := Function.invFun (bitsAt l) ω

def history (ω : Pattern l n) := visible (representative l ω)

def frequency (ω : Pattern l n) := ((birthLaw n).map (bitsAt l)).real {ω}

theorem bitsAt_meas : Measurable (bitsAt (n:=n) l) := by
  apply Measurable.of_eval
  intro j
  exact Arrival.measurable_decision (measurableSet_le (measurable_pi_apply _) measurable_const)

theorem history_agrees (b : Fin n → ℝ) (e : Stop) (he : e ∈ l) :
    history l (bitsAt l b) e.time = visible b e.time := by
  have heq : bitsAt l (representative l (bitsAt l b)) = bitsAt l b :=
    Function.invFun_eq ⟨b,rfl⟩
  ext i
  simpa [history,bitsAt] using congrFun heq (⟨e.time,List.mem_toFinset.mpr
    (List.mem_map_of_mem he)⟩,i)

theorem frequency_mean (g : (ℝ → Items n) → ℝ)
    (hg : ∀ P Q, (∀ e ∈ l, P e.time = Q e.time) → g P = g Q) :
    ∑ ω, frequency l ω * g (history l ω) = ∫ b, g (visible b) ∂birthLaw n := by
  have hi : Integrable (fun ω => g (history l ω)) ((birthLaw n).map (bitsAt l)) :=
    Integrable.of_finite
  have h := (integral_fintype hi).symm.trans (integral_map (bitsAt_meas l).aemeasurable
    hi.aestronglyMeasurable)
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun b => hg _ _ (history_agrees l b))

theorem frequency_nonneg (ω : Pattern l n) : 0 ≤ frequency l ω := measureReal_nonneg

theorem frequency_mass : ∑ ω : Pattern l n, frequency l ω = 1 := by
  simpa using frequency_mean (n:=n) l (fun _ => 1) (by intros; rfl)

theorem uniform_history (O : Items n) :
    UniformOutside O l (frequency l) (history l) := by
  intro e he i _
  have h := frequency_mean (n:=n) l (fun P => if i ∈ P e.time then 1 else 0)
    (fun P Q h => by rw [h e he])
  have h' := Residual.separate i (fun _ => 1) e.time ⟨e.lo,e.hi⟩ (by intros; rfl)
  simpa [mul_ite] using h.trans (by simpa using h' :
    (∫ b, if i ∈ visible b e.time then (1:ℝ) else 0 ∂birthLaw n) = e.time)

theorem binomial_history (O : Items n) (e : Stop) (he : e ∈ l) :
    BinOutside O e (frequency l) (history l) := by
  intro V _ g
  exact (frequency_mean l (fun P => g (V ∩ P e.time).card)
    (fun P Q h => by rw [h e he])).trans (visible_binomial e.time V ⟨e.lo,e.hi⟩ g)

end
end Secretary.RankStop
