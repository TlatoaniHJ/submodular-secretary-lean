import Secretary.StopAverageRate

/-! Pass from integrated rates to strong derivatives in the interior
of each cell. Continuity on the closed cell follows from the same
integral equation, including at the boundary between two cells. -/
open MeasureTheory Set
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

def cellRate (r : Row k → ℕ) (X : ℝ → Slot k → ℝ) (i : Slot k) (t : ℝ) :=
  changeRate r t (X t) i / t

structure RateEquation (r : Row k → ℕ) (a b : ℝ) (X : ℝ → Slot k → ℝ) : Prop where
  integrable : ∀ i, IntervalIntegrable (cellRate r X i) volume a b
  equation : ∀ i, ∀ t ∈ Icc a b, X t i = X a i + ∫ s in a..t, cellRate r X i s

variable {a b : ℝ} {r : Row k → ℕ} {X : ℝ → Slot k → ℝ}

theorem rate_continuous (h : RateEquation r a b X) (hab : a ≤ b) (i : Slot k) :
    ContinuousOn (fun t => X t i) (Icc a b) := by
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (h.integrable i)
  rw [← uIcc_of_le hab] at hi
  have hh := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab] at hh
  exact (continuousOn_const.add hh).congr (fun t ht => h.equation i t ht)

theorem rate_rhs_continuous (h : RateEquation r a b X) (ha : 0 < a) (hab : a ≤ b)
    (i : Slot k) : ContinuousOn (cellRate r X i) (Ioo a b) := by
  have hc (j : Slot k) : ContinuousOn (fun t => X t j) (Ioo a b) :=
    (rate_continuous h hab j).mono Ioo_subset_Icc_self
  apply ContinuousOn.div _ continuousOn_id (fun t ht => (ha.trans ht.1).ne')
  simp only [changeRate,countDrift,inflow,rowAt]
  split_ifs <;> fun_prop

theorem rate_hasDeriv (h : RateEquation r a b X) (ha : 0 < a) (t : ℝ)
    (ht : t ∈ Ioo a b) (i : Slot k) :
    HasDerivAt (fun s => X s i) (changeRate r t (X t) i / t) t := by
  have hab := (ht.1.trans ht.2).le
  have hc := rate_rhs_continuous h ha hab i
  have hi : IntervalIntegrable (cellRate r X i) volume a t := by
    apply (h.integrable i).mono_set
    rw [uIcc_of_le ht.1.le,uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact (hd.const_add (X a i)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (fun u hu => h.equation i u hu))

theorem equation_cell (l : Row k → ℕ) (hl : ∀ j, l j ≤ k) {B D : ℕ}
    (hb : B < D) (hB : 0 < B)
    (h : RateEquation l (tick D B) (tick D (B+1)) X)
    (hn : ∀ t ∈ Icc (tick D B) (tick D (B+1)), 0 ≤ X t) :
    FlowCell (ordinaryMatrix l (B+1) D) (2*k) (tick D B) (tick D (B+1)) X := by
  have hD := hB.trans hb
  exact flowCell_of_rate l hl hb hB X hn
    (rate_continuous h (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ B)
      (Nat.cast_nonneg _))) (rate_hasDeriv h (by unfold tick; positivity))


end
end Secretary.RankStop
