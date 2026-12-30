import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A single distribution on finitely many tests, from pointwise hardness on a compact convex family of score vectors. -/
open Finset
namespace Secretary.Partition.Row
noncomputable section

theorem finite_separator {ι : Type} [Fintype ι] (S : Set (ι → ℝ))
    (hc : IsCompact S) (hv : Convex ℝ S) (hz : 0 ∈ S) {a : ℝ} (ha : 0 < a)
    (h : ∀ x ∈ S, ∃ i, x i < a) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ x ∈ S, ∑ i, w i * x i < a := by
  classical
  let c : ι → ℝ := fun _ => a
  have hd : Disjoint S (Set.Ici c) := by
    apply Set.disjoint_left.mpr
    intro x hx hcx
    obtain ⟨i,hi⟩ := h x hx
    exact hi.not_ge (hcx i)
  obtain ⟨L,u,v,h₁,h₂,h₃⟩ := geometric_hahn_banach_compact_closed hv hc
    (convex_Ici c) isClosed_Ici hd
  have hu : 0 < u := by simpa using h₁ 0 hz
  have hl := h₃ c Set.self_mem_Ici
  let e := fun i j : ι => if i = j then (1 : ℝ) else 0
  let q := fun i => L (e i)
  have hn (i : ι) : 0 ≤ q i := by
    by_contra! hi
    let b := L c / (-q i)
    have hb : 0 ≤ b := div_nonneg (hu.trans (h₂.trans hl)).le (neg_nonneg.mpr hi.le)
    have he : c ≤ c + b • e i := by
      intro j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact le_add_of_nonneg_right (mul_nonneg hb (by unfold e; split <;> simp))
    have H := h₃ _ (Set.mem_Ici.mpr he)
    rw [map_add,map_smul,smul_eq_mul] at H
    have hf : b * -q i = L c := div_mul_cancel₀ _ (neg_ne_zero.mpr hi.ne)
    change v < L c + b * q i at H
    rw [mul_neg] at hf
    linarith
  have he (x : ι → ℝ) : L x = ∑ i, q i * x i := by
    have hx : x = ∑ i, x i • e i := by
      ext i
      simp [Finset.sum_apply,e]
    conv => lhs; rw [hx]
    simp only [map_sum,map_smul,smul_eq_mul,q,mul_comm]
  have hec : L c = (∑ i, q i) * a := by rw [he,sum_mul]
  have hp : 0 < ∑ i, q i := pos_of_mul_pos_left (hec ▸ hu.trans (h₂.trans hl)) ha.le
  refine ⟨fun i => q i / ∑ j, q j,fun i => div_nonneg (hn i) hp.le,?_,?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ hp.ne']
  · intro x hx
    simp only [div_eq_mul_inv, mul_right_comm _ (∑ j, q j)⁻¹,← sum_mul]
    rw [← he,← div_eq_mul_inv]
    apply (div_lt_iff₀ hp).mpr
    rw [mul_comm,← hec]
    exact (h₁ _ hx).trans (h₂.trans hl)

end
end Secretary.Partition.Row
