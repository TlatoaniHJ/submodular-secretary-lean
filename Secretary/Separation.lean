import SubmodularSecretary.Beyond
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Reduction of the separation to the uniform cardinality algorithm
and the timed partition upper bound. -/
namespace Secretary
open SubmodularSecretary MeasureTheory

theorem Partition.bound_range : 0 < Partition.bound ∧ Partition.bound < 0.32337 := by
  have he := Real.exp_pos 1
  have he' := Real.exp_one_gt_d9
  unfold Partition.bound
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith [sq_nonneg (Real.exp 1 - 2.7)]

theorem Partition.ratio_le (h : Partition.UpperBound) :
    Partition.optimalRatio ≤ Partition.bound := by
  unfold optimalRatio
  by_cases hn : {r | Achievable r}.Nonempty
  · refine csSup_le hn ?_
    intro r hr
    by_contra! hlt
    obtain ⟨n,c,F,hF,hbad⟩ := h ((r-bound)/2) (by linarith)
    obtain ⟨Ω,ms,law,P,prob,ha,hl,hv⟩ := (show Achievable r from hr) n c
    obtain ⟨f,hf,O,hO,ho,hu⟩ := hbad Ω ms law prob P ha hl
    have hw := hv f (hF f hf).2.1 (hF f hf).2.2.1 O hO.1
    have := (mul_le_mul_iff_left₀ ho).mp (hw.trans hu)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
    exact bound_range.1.le

open BeyondMain in
theorem everyK_infimum (h : EveryKGuarantee) :
    0.32337 ≤ sInf (optimalRatio '' {k : ℕ | 1 ≤ k}) := by
  obtain ⟨Ω,ms,law,A,ha,hv,_⟩ := h
  refine le_csInf ⟨_,1,by simp,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  apply le_csSup (achievableRatio_bddAbove k)
  exact ⟨fun n => Ω n k,fun n => ms n k,fun n => law n k,fun n => (A n k).toPolicy,
    fun n => (ha n k).1, fun n => (ha n k).2.1,fun n => hv k n hk⟩

end Secretary
