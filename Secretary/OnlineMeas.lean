import Secretary.OnlineOrder

/-! Joint measurability of the stored state at a variable time. Freeze the finite visible set and all pairwise order comparisons. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable {Ω : Type} [MeasurableSpace Ω] {b : Ω → Fin n → ℝ} {r : Ω → Rows n} {t : Ω → ℝ}

theorem events_meas (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun w => events (b w) cutoff (t w)) := by
  apply measurable_finset_iff.mpr
  intro i
  have hi := (measurable_pi_apply i).comp hb
  simp only [mem_events]
  exact measurableSet_setOfPred.mp ((measurableSet_lt measurable_const hi).inter
    (measurableSet_le hi ht))

theorem played_tracks (hb : Measurable b) (hr : Measurable r) (ht : Measurable t) :
    Tracks (fun w => played M f (b w) (r w) (t w)) := by
  intro g hg
  let cmp := fun (w : Ω) (ij : Fin n × Fin n) => decide
    (-b w ij.2 < -b w ij.1 ∨ (-b w ij.1 = -b w ij.2 ∧ ij.1 ≤ ij.2))
  have hc : Measurable cmp := by
    apply Measurable.of_eval
    intro ij
    apply measurable_decision
    have hj (j : Fin n) : Measurable (fun w => -b w j) := ((measurable_pi_apply j).comp hb).neg
    have h1 := measurableSet_lt (hj ij.2) (hj ij.1)
    have h2 := measurableSet_eq_fun (hj ij.1) (hj ij.2)
    by_cases h : ij.1 ≤ ij.2
    · simpa only [h,and_true,Set.ofPred_or,Pi.neg_apply] using h1.union h2
    · simpa only [h,and_false,or_false,Pi.neg_apply] using h1
  let F := fun l w => g w (runList M f (b w) (r w) l (initial (b w)))
  apply select_real _ (events_meas hb ht) (fun S w => F (ordered S (-b w)) w)
  intro S
  exact select_real cmp hc (fun d => F (S.toList.mergeSort (fun i j => d (i,j))))
    (fun _ => track_list M f (track_begin hb) hb hr _ g hg)

end
end Secretary.Master.History.Online
