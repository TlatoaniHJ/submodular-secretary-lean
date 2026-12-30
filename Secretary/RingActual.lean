import Secretary.RingHorizon

/-! Actual residual rank at a future sampling horizon, integrated over thresholds.
This is the two-time bound in mg:lem:debits (a). -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def actual (s t : ℝ) :=
  N M f d s + ∫ z, area M f d (shown z t) (replay M f s z) ∂joint n

theorem actual_int (s t : ℝ) :
    Integrable (fun z => area M f d (shown z t) (replay M f s z)) (joint n) :=
  finite_int (a:=fun z => (shown z t,replay M f s z))
    (fun p : Items n × State n => area M f d p.1 p.2)
    ((shown_meas (t:=fun _ => t) measurable_const).prodMk (replay_meas M f s))

theorem actual_diagonal (s : ℝ) :
    actual M f d s s = N M f d s + R M f d s := rfl

variable {f d} {O : Items n} {s t : ℝ}

theorem actual_growth (hd : ∀ i, 0 ≤ d i) (hs : start ≤ s) (hst : s ≤ t) :
    actual M f d s t ≤ N M f d s + R M f d s +
      (horizon t - horizon s) * budget M f d s := by
  have hi := area_int M f d s
  have hp := totalPivot_int M f d s
  have he := integral_mono_ae (actual_int M f d s t) (hi.add ((hp t).sub (hp s)))
    (fresh.mono fun _ hz => totalPivot_growth M hd hz hst)
  have hu := integral_add hi ((hp t).sub (hp s))
  simp only [Pi.sub_apply,Pi.add_apply] at he hu
  rw [integral_sub (hp _) (hp _),totalPivot_mean M f d s t (hs.trans hst),
    totalPivot_mean M f d s s hs,← sub_mul] at hu
  rw [actual,R,add_assoc]
  exact add_le_add le_rfl (he.trans_eq hu)

theorem actual_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hs : start ≤ s) (hst : s ≤ t) :
    actual M f d s t ≤ horizon t * Phi M f d s := by
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs).1
  have hb := budget_bound M hn hf hd hs
  have hu := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (horizon_mono hst))
  apply (actual_growth M hd.nonneg hs hst).trans
  rw [Phi,speed,← div_eq_inv_mul,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [hu]

end
end Secretary.General.Forecast.Rings
