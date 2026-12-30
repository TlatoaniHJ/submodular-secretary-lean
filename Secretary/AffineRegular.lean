import Secretary.AffineProof

/-! Integrability of the direct coefficients and their products with
integrable profiles. This reuses the finite cell bounds. -/
open MeasureTheory Set
namespace Secretary.General.Enclosure
open Combination

theorem Cell.mul_left {l : ℝ} {f w : ℝ → ℝ} {p : Aff}
    (h : Cell l p w) (hi : IntervalIntegrable f volume l (edge l)) :
    IntervalIntegrable (fun t => f t * w t) volume l (edge l) := by
  let B := (|(p.a:ℝ)| + p.spread)/unit
  have hb := hi.abs.mul_const B
  have hw := h.int
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (edge_le l),
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi hb hw ⊢
  apply Integrable.mono' hb (hi.aestronglyMeasurable.mul hw.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := (h.valid t ht).norm (coord_bound (Ioo_subset_Icc_self ht))
  rw [abs_mul,abs_of_pos scale_pos] at hh
  exact (le_div_iff₀' scale_pos).mpr hh

theorem Sound.at_cell {σ : Type} {step : ℕ → σ → Output σ} {D : Direct} {s : σ}
    (h : Sound step D s) (ok : run step 5950 s Sweep.zero = true)
    {k : ℕ} (hl : 4050 ≤ k) (hu : k < 10000) : ∃ row : Row, row.Covers (tick k) D := by
  obtain ⟨good,hg,hs⟩ := h.invariant
  suffices ∀ j ≤ 5950, k < 4050+j → ∀ x r, good (4050+j) x → run step j x r = true →
      ∃ row : Row, row.Covers (tick k) D from this 5950 le_rfl hu s _ hg ok
  intro j
  induction j with
  | zero => omega
  | succ i ih =>
    intro hj hk x r hx hr
    rw [run] at hr
    have he : (step (4050+i) x).ok = true := by
      split at hr
      · assumption
      · contradiction
    obtain ⟨hx',hc⟩ := hs (4050+i) (by omega) (by omega) x hx he
    by_cases heq : k = 4050+i
    · rw [heq]
      exact ⟨_,hc⟩
    exact ih (by omega) (by omega) _ _ hx' (by simpa only [he,ite_true] using hr)

theorem grid_int {f : ℝ → ℝ}
    (h : ∀ k, 4050 ≤ k → k < 10000 → IntervalIntegrable f volume (tick k) (edge (tick k))) :
    IntervalIntegrable f volume start 1 := by
  suffices ∀ n ≤ 5950, IntervalIntegrable f volume start (tick (4050+n)) by
    simpa only [tick_end] using this 5950 le_rfl
  intro n
  induction n with
  | zero => simp [tick_start]
  | succ n ih =>
    intro hn
    rw [Nat.add_succ,tick_succ]
    exact (ih (by omega)).trans (h _ (by omega) (by omega))

theorem grid_mul {f w : ℝ → ℝ} (hi : IntervalIntegrable f volume start 1)
    (h : ∀ k, 4050 ≤ k → k < 10000 → ∃ p, Cell (tick k) p w) :
    IntervalIntegrable (fun t => f t * w t) volume start 1 := by
  apply grid_int
  intro k hl hu
  obtain ⟨p,hp⟩ := h k hl hu
  apply hp.mul_left
  apply hi.mono_set
  rw [uIcc_of_le (edge_le _),uIcc_of_le span]
  apply Icc_subset_Icc
  · unfold start tick
    linarith [show (4050:ℝ) ≤ k by exact_mod_cast hl]
  · unfold edge tick
    linarith [show (k:ℝ) ≤ 9999 by exact_mod_cast (show k ≤ 9999 by omega)]

theorem regular_of_rows {D : Direct} {X : Profile}
    (h : ∀ k, 4050 ≤ k → k < 10000 → ∃ w : Row, w.Covers (tick k) D)
    (hg : IntervalIntegrable X.g volume start 1)
    (hn : IntervalIntegrable X.n volume start 1)
    (hv : IntervalIntegrable X.v volume start 1)
    (hr : IntervalIntegrable X.phi volume start 1)
    (hj : IntervalIntegrable X.j volume start 1) : Regular start 1 D X := by
  have hq : IntervalIntegrable D.Q volume start 1 :=
    grid_int fun k hl hu => (h k hl hu).elim fun _ hc => hc.Q.int
  have hN : IntervalIntegrable D.N volume start 1 :=
    grid_int fun k hl hu => (h k hl hu).elim fun _ hc => hc.N.int
  refine ⟨hg,hn,hq,hN,grid_int (fun k hl hu => (h k hl hu).elim fun _ hc => hc.z.int),
    grid_int (fun k hl hu => (h k hl hu).elim fun _ hc => hc.rhs.int),?_,
    grid_mul hv (fun k hl hu => (h k hl hu).elim fun _ hc => ⟨_,hc.v⟩),
    grid_mul hr (fun k hl hu => (h k hl hu).elim fun _ hc => ⟨_,hc.phi⟩),
    grid_mul hj (fun k hl hu => (h k hl hu).elim fun _ hc => ⟨_,hc.j⟩)⟩
  have h₁ : IntervalIntegrable (fun t => X.g t * D.g t) volume start 1 :=
    grid_mul hg fun k hl hu => (h k hl hu).elim fun _ hc => ⟨_,hc.g⟩
  have h₂ : IntervalIntegrable (fun t => X.n t * D.n t) volume start 1 :=
    grid_mul hn fun k hl hu => (h k hl hu).elim fun _ hc => ⟨_,hc.n⟩
  unfold rates
  simp only [effective,mul_add]
  exact (h₁.add (reverse_price span hq hg).2.1).add
    (h₂.add (reverse_price span (hN.sub hq) hn).2.1)

namespace Program

theorem regular {X : Profile} (hg : IntervalIntegrable X.g volume start 1)
    (hn : IntervalIntegrable X.n volume start 1)
    (hv : IntervalIntegrable X.v volume start 1)
    (hr : IntervalIntegrable X.phi volume start 1)
    (hj : IntervalIntegrable X.j volume start 1) : Regular start 1 coefficients X :=
  regular_of_rows (fun _ hl hu => table_sound.at_cell coefficient_check hl hu) hg hn hv hr hj

end Program
end Secretary.General.Enclosure
