import Secretary.StopColumn

/-! Compare the exact time-dependent coefficients with the frozen
ones. Only the incoming survival coordinate uses the right endpoint. -/
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def rowAt (x : Slot k → ℝ) (j : Row k) (z : Column k) := x (j,z)

def changeRate (l : Row k → ℕ) (t : ℝ) (x : Slot k → ℝ) (i : Slot k) : ℝ :=
  countDrift (rowAt x i.1) i.2 - l i.1 * x i +
    inflow (incoming l i.1) t (rowAt x (before i.1)) i.2

theorem freeze_survival {B D : ℕ} (h : B ≤ D) (hD : 0 < D)
    {t x : ℝ} (ht : t ≤ tick D B) (hx : 0 ≤ x) :
    x * (D-B:ℕ) / D ≤ (1-t) * x := by
  rw [Nat.cast_sub h,mul_div_assoc,mul_comm x,sub_div,div_self (by positivity : (D:ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) hx

theorem shifted_rate_le (l : Row k → ℕ) (hl : ∀ j, l j ≤ k)
    {B D : ℕ} (h : B ≤ D) (hD : 0 < D) {t : ℝ} (ht : t ≤ tick D B)
    {x : Slot k → ℝ} (hx : 0 ≤ x) (i : Slot k) :
    ordinaryMatrix l B D x i ≤ changeRate l t x i + (2*k:ℕ) * x i := by
  have hb := hl i.1
  have hc : i.2.val - 1 ≤ k := by have := i.2.isLt; omega
  change ordinaryRate l B D x i ≤ _
  simp only [ordinaryRate,changeRate,rowAt,countDrift,inflow]
  rw [Nat.cast_sub (by omega : l i.1 ≤ 2*k)]
  split_ifs with hz ho hL
  · rw [hz]
    norm_num
    exact le_of_eq (by ring)
  · rw [ho]
    norm_num
    exact le_of_eq (by ring)
  · rw [ho]
    norm_num
    linarith only [freeze_survival h hD ht (hx (before i.1,0))]
  · rw [Nat.cast_sub (by omega : i.2.val - 1 ≤ 2*k-l i.1),
      Nat.cast_sub (by omega : l i.1 ≤ 2*k)]
    exact le_of_eq (by ring)

open Set

theorem flowCell_of_rate (l : Row k → ℕ) (hl : ∀ j, l j ≤ k)
    {B D : ℕ} (hb : B < D) (hB : 0 < B) (X : ℝ → Slot k → ℝ)
    (hn : ∀ t ∈ Icc (tick D B) (tick D (B+1)), 0 ≤ X t)
    (hc : ∀ i, ContinuousOn (fun t => X t i) (Icc (tick D B) (tick D (B+1))))
    (hr : ∀ t ∈ Ioo (tick D B) (tick D (B+1)), ∀ i,
      HasDerivAt (fun u => X u i) (changeRate l t (X t) i / t) t) :
    FlowCell (ordinaryMatrix l (B+1) D) (2*k) (tick D B) (tick D (B+1)) X := by
  refine ⟨hn,hc,fun t ht i => ⟨_,hr t ht i,?_⟩⟩
  have hD := hB.trans hb
  have ht' : 0 < t := lt_trans (by unfold tick; positivity) ht.1
  rw [mul_div_cancel₀ _ ht'.ne']
  exact shifted_rate_le l hl hb hD ht.2.le (hn t (Ioo_subset_Icc_self ht)) i


end
end Secretary.RankStop
