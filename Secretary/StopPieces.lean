import Secretary.StopDriftBound

/-! Appending the last event to a strictly ordered clock. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


theorem fees_append (F : Events ℝ → ℝ × ℝ → ℝ) (w : Events ℝ) (e : ℝ × ℝ)
    (hw : ∀ y ∈ w, y.1 < e.1) :
    feesInOrder F (w ++ [e]) = feesInOrder F w + F w e := by
  have he : w.filter (fun y => y.1 < e.1) = w :=
    List.filter_eq_self.mpr fun y hy => decide_eq_true (hw _ hy)
  unfold feesInOrder
  rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
    List.filter_append,he]
  simp only [lt_self_iff_false,decide_false,List.filter_cons_of_neg,
    Bool.false_eq_true,not_false_eq_true,List.filter_nil,List.append_nil]
  refine congrArg (· + F w e) (congrArg List.sum (List.map_congr_left ?_))
  intro y hy
  simp [List.filter_append,not_lt.mpr (hw y hy).le]

variable (p : Plan k) (i : Observation k) (w : Events ℝ) {a b : ℝ}

theorem upto_eq (hw : ∀ y ∈ w, y.1 ≤ a) :
    upto p w a = picks p w := by
  rw [upto,List.filter_eq_self.mpr (fun y hy => decide_eq_true (hw y hy))]

theorem upto_append (e : ℝ × ℝ) (ha : a < e.1) : upto p (w ++ [e]) a = upto p w a := by
  simp [upto,List.filter_append,ha.not_ge]

theorem drift_after (ha : 0 < a) (hab : a ≤ b) (hw : ∀ y ∈ w, y.1 ≤ a) :
    (∫ t in a..b, drift p i w t) =
      i.read (picks p w) b - i.read (picks p w) a := by
  have hl : ∀ e ∈ picks p w, e.time ≤ a := by
    intro e he
    obtain ⟨_,y,hy,ht⟩ := picks_times p w e he
    exact ht ▸ hw y hy
  rw [← i.integral _ ha hab hl]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro t ht
  rw [drift,upto_eq p w (fun y hy => (hw y hy).trans ht.1)]

theorem drift_before (e : ℝ × ℝ) (hab : a ≤ b) (he : b ≤ e.1) :
    (∫ t in a..b, drift p i (w ++ [e]) t) = ∫ t in a..b, drift p i w t := by
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hab]
  intro t ht
  rw [drift,upto_append p w e (ht.2.trans_le he)]
  rfl

theorem fees_past (b : ℝ) (hw : ∀ y ∈ w, y.1 ≤ a) :
    feesInOrder (charge p i a b) w = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp [charge,mem_Ioc,(hw y hy).not_gt]

theorem balance_past (ha : 0 < a) (hab : a ≤ b) (hw : ∀ y ∈ w, y.1 ≤ a) :
    i.read (upto p w b) b - i.read (upto p w a) a =
      (∫ t in a..b, drift p i w t) + feesInOrder (charge p i a b) w := by
  rw [fees_past p i w b hw,add_zero,drift_after p i w ha hab hw,upto_eq p w hw,
    upto_eq p w (fun y hy => (hw y hy).trans hab)]

end
end Secretary.RankStop
