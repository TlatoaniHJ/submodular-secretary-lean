import Secretary.Regular

/-! Measurability of the two retrospective computations. Neither argument
requires distinct timestamps. -/
open Finset MeasureTheory
namespace Secretary.Arrival
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
variable {m : Ω → Memory n} {t : Ω → ℝ} {b : Ω → Fin n → ℝ}
variable (M : Constraint n) (S : Items n) (e : Fin n)

/-- Freeze the order of the visible births. The spanning time is then
either a coordinate of the calendar or the current time. -/
theorem span_fixed (hb : ∀ i, Measurable (fun u => b u i)) (ht : Measurable t)
    (l : List (Fin n)) (B : Items n) :
    Measurable (fun u => ((spanTime e (b u) (t u) l B).run M S).1) := by
  induction l generalizing B with
  | nil => exact ht
  | cons x l ih =>
    simp only [spanTime, Test.run]
    split <;> split <;> first | exact ih _ | exact hb x

theorem span_measurable (hb : ∀ i, Measurable (fun u => b u i)) (ht : Measurable t) :
    Measurable (fun u => ((spanTime e (b u) (t u)
      (ordered (S.erase e) (-b u)) ∅).run M S).1) := by
  let cmp := fun (u : Ω) (ij : Fin n × Fin n) => decide
    (-b u ij.2 < -b u ij.1 ∨ (-b u ij.1 = -b u ij.2 ∧ ij.1 ≤ ij.2))
  have hc : Measurable cmp := by
    apply Measurable.of_eval
    intro ij
    apply measurable_decision
    have h1 := measurableSet_lt (hb ij.2).neg (hb ij.1).neg
    have h2 := measurableSet_eq_fun (hb ij.1).neg (hb ij.2).neg
    by_cases h : ij.1 ≤ ij.2
    · simpa only [h, and_true, Set.ofPred_or,Pi.neg_apply] using h1.union h2
    · simpa only [h, and_false, or_false,Pi.neg_apply] using h1
  exact select_real cmp hc (fun d u => ((spanTime e (b u) (t u)
    ((S.erase e).toList.mergeSort (fun i j => d (i,j))) ∅).run M S).1)
    (fun _ => span_fixed M S e hb ht _ ∅)

theorem check_measurable [Nonempty Ω] (hm : Regular m) (hb : ∀ i, Measurable (fun u => b u i))
    (ans : Fin n → ℝ) (l : List (Fin n)) :
    Measurable (fun u => ((checkRows (extend (m u) e ans) S (b u) l).run M S).1) := by
  classical
  let u₀ := Classical.arbitrary Ω
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    let vis := fun (u : Ω) x => decide (b u x ≤ ((m u).rows i).time)
    have hv : Measurable vis := Measurable.of_eval fun _ =>
      measurable_decision (measurableSet_le (hb _) (hm.time i))
    let ok := fun (d : Fin n → Bool) => i ∈ ((nominees ((m u₀).rows i).base
      (S.filter fun x => d x) (Function.update ((m u₀).rows i).scores e (ans i))).run M S).1
    have ho : MeasurableSet {u | ok (vis u)} :=
      hv (Set.to_countable {d | ok d}).measurableSet
    have eq (u : Ω) : ((checkRows (extend (m u) e ans) S (b u) (i::l)).run M S).1 =
        if ok (vis u) then ((checkRows (extend (m u) e ans) S (b u) l).run M S).1
        else false := by
      rw [checkRows, Test.run_bind]
      dsimp only [extend,ok,vis]
      simp only [decide_eq_true_eq,hm.base i u u₀,hm.scores i u u₀]
      split <;> split <;> first | rfl | contradiction
    simp only [eq]
    exact Measurable.ite ho ih measurable_const

end
end Secretary.Arrival
