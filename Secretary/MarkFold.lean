import Secretary.MarkTime

/-! Measurability of list operations on marked events. The predicates
and the initial state of the fold may depend on external randomness. -/
open MeasureTheory
namespace Secretary.RankStop
noncomputable section
variable {α β Ω : Type} [MeasurableSpace α] [Inhabited α] [MeasurableSpace β] [MeasurableSpace Ω]

variable {l : Ω → List α}

theorem append_meas {v : Ω → List α} (hl : Measurable l) (hv : Measurable v) :
    Measurable (fun ω => l ω ++ v ω) := by
  refine list_recursion hl (fun ω u => u ++ v ω)
    (fun u => Measurable (fun ω => u ω ++ v ω)) ?_ ?_ (fun _ h => h)
  · exact hv
  · exact fun _ _ ha _ ih => cons_meas ha ih

theorem reverse_meas (hl : Measurable l) : Measurable (fun ω => (l ω).reverse) := by
  refine list_recursion hl (fun _ u => u.reverse)
    (fun u => Measurable (fun ω => (u ω).reverse)) measurable_const ?_ (fun _ h => h)
  intro a v ha _ ih
  simp only [List.reverse_cons]
  exact append_meas ih (cons_meas ha measurable_const)

theorem fold_meas (hl : Measurable l) {s : Ω → β} (hs : Measurable s)
    (step : Ω → β → α → β)
    (hstep : ∀ (v : Ω → β) (a : Ω → α), Measurable v → Measurable a →
      Measurable (fun ω => step ω (v ω) (a ω))) :
    Measurable (fun ω => (l ω).foldl (step ω) (s ω)) := by
  refine list_recursion hl (fun ω u => u.foldl (step ω) (s ω))
    (fun u => ∀ v : Ω → β, Measurable v →
      Measurable (fun ω => (u ω).foldl (step ω) (v ω))) ?_ ?_ (fun _ h => h _ hs)
  · exact fun _ h => h
  · exact fun a _ ha _ ih v hv => ih _ (hstep v a hv ha)

theorem select_meas (hl : Measurable l) (p : Ω → α → Prop) [∀ ω, DecidablePred (p ω)]
    (hp : ∀ a : Ω → α, Measurable a → MeasurableSet {ω | p ω (a ω)}) :
    Measurable (fun ω => (l ω).filter (fun e => decide (p ω e))) := by
  let f := fun (ω : Ω) (u : List α) => u.filter (fun e => decide (p ω e))
  refine list_recursion hl f (fun u => Measurable (fun ω => f ω (u ω)))
    measurable_const ?_ (fun _ h => h)
  intro a v ha _ ih
  simp only [f,List.filter_cons,decide_eq_true_eq]
  exact Measurable.ite (hp a ha) (cons_meas ha ih) ih


end
end Secretary.RankStop
