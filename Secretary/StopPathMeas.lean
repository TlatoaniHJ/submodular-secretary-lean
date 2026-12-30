import Secretary.StopPath

/-! Measurability of the calendar and the deterministic start and
terminal conditions of its evolution equation. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)

variable (p : Plan k) {Ω : Type} [MeasurableSpace Ω]
variable {v : Ω → List Stop} {t : Ω → ℝ}

theorem cellIndex_meas (ht : Measurable t) :
    Measurable (fun ω => cellIndex p (t ω)) :=
  (ht.mul_const (p.den:ℝ)).nat_ceil.sub_const 1

theorem stopRank_meas (hv : Measurable v) (ht : Measurable t) :
    Measurable (fun ω => stopRank p (v ω) (t ω)) := by
  let g := fun z : ℕ × ℕ =>
    if h : z.2 ≤ k then p.row z.1 ⟨z.2,Nat.lt_succ_of_le h⟩ else 0
  exact (measurable_of_countable g).comp ((cellIndex_meas p ht).prodMk (length_meas hv))

theorem offered_meas (hv : Measurable v) (ht : Measurable t) :
    Measurable (fun ω => offered p (v ω) (t ω)) :=
  stopCode_iff.mpr ((measurable_const.max (ht.min measurable_const)).prodMk
    (measurable_const.max (stopRank_meas p hv ht)))

theorem visit_meas (hv : Measurable v) {a : Ω → ℝ × ℝ} (ha : Measurable a) :
    Measurable (fun ω => visit p (v ω) (a ω)) := by
  have hr := stopRank_meas p hv ha.fst
  have he : MeasurableSet {ω | eligible p (v ω) (a ω).1} :=
    (measurableSet_lt measurable_const ha.fst).inter
      ((measurableSet_le ha.fst measurable_const).inter (measurableSet_lt measurable_const hr))
  have hp : Measurable (fun ω => keepProb p (v ω) (a ω).1) :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp hr).div (ha.fst.const_mul _)
  exact Measurable.ite (he.inter (measurableSet_le ha.snd hp))
    (append_meas hv (cons_meas (offered_meas p hv ha.fst) measurable_const)) hv

theorem picks_meas {w : Ω → Events ℝ} (hw : Measurable w) :
    Measurable (fun ω => picks p (w ω)) :=
  fold_meas hw measurable_const (fun _ => visit p) (fun _ _ hv ha => visit_meas p hv ha)

theorem pathAt_meas (ht : Measurable t) {w : Ω → Events ℝ} (hw : Measurable w) :
    Measurable (fun ω => pathAt p (t ω) (w ω)) :=
  picks_meas p (select_meas (timeSort_meas hw) (fun ω e => e.1 ≤ t ω)
    (fun _ he => measurableSet_le he.fst ht))

theorem pathAt_times (t : ℝ) (w : Events ℝ) (e : Stop) (he : e ∈ pathAt p t w) :
    cutoffTime p < e.time ∧ e.time ≤ t := by
  obtain ⟨hc,a,ha,h⟩ := picks_times p _ _ he
  rw [h]
  exact ⟨h ▸ hc,of_decide_eq_true (List.mem_filter.mp ha).2⟩

theorem pathAt_start (w : Events ℝ) : pathAt p (cutoffTime p) w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨h,h'⟩ := pathAt_times p _ _ _ he
  exact h.not_ge h'

theorem pathAt_valid (t : ℝ) (w : Events ℝ) :
    (pathAt p t w).length ≤ k ∧ Chronological (pathAt p t w) :=
  ⟨picks_len p _,picks_order p _ ((List.pairwise_insertionSort dated w).filter _)⟩


end
end Secretary.RankStop
