import Secretary.StopStep

/-! Traverse a uniform grid of ordinary cells. A lower bound on the
initial vector and the differential inequalities on the open cells
suffice, including at schedule changes. -/
namespace Secretary.RankStop

section
variable {k : ℕ}

variable (S D a : ℕ) (l : ℕ → Row k → ℕ) (r : ℕ → ℕ)

def ordinaryGrid : ℕ → Slot k → ℕ
  | 0 => gridStart S
  | n+1 => ordinaryCell (l (a+n)) S (a+n) D (r (a+n)) (ordinaryGrid n)

noncomputable def tick (D i : ℕ) : ℝ := (i:ℝ) / D

structure OrdinaryFlow (X : ℝ → Slot k → ℝ) : Prop where
  start : vector S (gridStart S) ≤ X (tick D a)
  cell : ∀ i, a ≤ i → i < D →
    FlowCell (ordinaryMatrix (l i) (i+1) D) (2*k) (tick D i) (tick D (i+1)) X

theorem ordinaryGrid_lower (hS : 0 < S) (ha : 0 < a)
    {X : ℝ → Slot k → ℝ} (h : OrdinaryFlow S D a l X) (n : ℕ) (hn : a+n ≤ D) :
    vector S (ordinaryGrid S D a l r n) ≤ X (tick D (a+n)) := by
  induction n with
  | zero => exact h.start
  | succ n ih =>
    rw [ordinaryGrid,← Nat.add_assoc]
    exact ordinaryCell_lower _ hS (by omega) (by omega) (h.cell (a+n) (by omega) (by omega))
      (ih (by omega)) _

def gridSum : ℕ :=
  let v := ordinaryGrid S D a l r (D-a)
  ∑ j : Row k, v (j,lastColumn k)

theorem gridSum_lower (hS : 0 < S) (ha : 0 < a) (haD : a ≤ D)
    {X : ℝ → Slot k → ℝ} (h : OrdinaryFlow S D a l X) :
    units S (gridSum S D a l r) ≤ ∑ j : Row k, X 1 (j,lastColumn k) := by
  have hD : (0:ℝ) < D := by exact_mod_cast ha.trans_le haD
  have hv := ordinaryGrid_lower S D a l r hS ha h (D-a) (by omega)
  rw [Nat.add_sub_of_le haD, tick, div_self hD.ne'] at hv
  simp only [gridSum,units,Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => hv (j,lastColumn k)


end
end Secretary.RankStop
