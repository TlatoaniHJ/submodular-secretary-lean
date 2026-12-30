import Secretary.AffineSweep
import Secretary.GeneralComparison

/-! From a checked right-to-left computation to the analytic certificate.
The state may carry further tail integrals used to compute the input rows. -/

open Set
namespace Secretary.General.Enclosure
open Combination Forecast

noncomputable def tick (i : ℕ) : ℝ := (i:ℝ)/10000

theorem tick_succ (i : ℕ) : tick (i+1) = edge (tick i) := by
  unfold tick edge
  push_cast
  ring

theorem tick_start : tick 4050 = start := by norm_num [tick,start]
theorem tick_end : tick (4050+5950) = 1 := by norm_num [tick]

structure Output (σ : Type) where
  state : σ
  row : Row
  ok : Bool

variable {σ : Type} (step : ℕ → σ → Output σ)

def run : ℕ → σ → Sweep → Bool
  | 0, _, r => r.accept
  | i+1, s, r =>
    let y := step (4050+i) s
    if y.ok then run i y.state (r.step y.row) else false

structure Sound (D : Direct) (s : σ) : Prop where
  base : ∀ t ∈ Icc start 1, D.base t = 1 - prob t
  invariant : ∃ good : ℕ → σ → Prop, good 10000 s ∧
    ∀ i, 4050 ≤ i → i < 10000 → ∀ x, good (i+1) x → (step i x).ok = true →
      good i (step i x).state ∧ (step i x).row.Covers (tick i) D

theorem run_valid {D : Direct} {s : σ} (h : Sound step D s) (ok : run step 5950 s Sweep.zero = true) :
    ∃ r : Sweep, r.Valid start 1 D ∧ r.accept = true := by
  obtain ⟨good,hg,hs⟩ := h.invariant
  suffices ∀ j ≤ 5950, ∀ x r, good (4050+j) x → Sweep.Valid r (tick (4050+j)) 1 D →
      run step j x r = true → ∃ u : Sweep, u.Valid start 1 D ∧ u.accept = true by
    exact this 5950 le_rfl s Sweep.zero hg (by rw [tick_end]; exact Sweep.zero_valid 1 D) ok
  intro j
  induction j with
  | zero =>
    intro _ x r _ hv hr
    rw [Nat.add_zero,tick_start] at hv
    exact ⟨r,hv,hr⟩
  | succ i ih =>
    intro hj x r hx hv hr
    rw [run] at hr
    have he : (step (4050+i) x).ok = true := by
      split at hr
      · assumption
      · contradiction
    obtain ⟨hx',hu⟩ := hs (4050+i) (by omega) (by omega) x hx he
    rw [Nat.add_succ,tick_succ] at hv
    exact ih (by omega) _ _ hx' (hv.step hu) (by simpa only [he,ite_true] using hr)

theorem certificate_of_run {D : Direct} {s : σ} (h : Sound step D s)
    (ok : run step 5950 s Sweep.zero = true) : Nonempty (Certificate D) := by
  obtain ⟨r,hr,ho⟩ := run_valid step h ok
  exact ⟨⟨hr.control,h.base,(hr.numeric ho).1,(hr.numeric ho).2⟩⟩

end Secretary.General.Enclosure
