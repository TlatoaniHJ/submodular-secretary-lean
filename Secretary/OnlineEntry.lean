import Secretary.RowMean

/-! Exchange each hidden label at rate 1/(1−t) for an actual arrival at that time. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (e : Fin n) {s t B : ℝ} {X : StateTest n}

theorem entry_meas (h : Observes B X) {Ω : Type} [MeasurableSpace Ω]
    {c : Ω → Fin n → ℝ} {v : Ω → ℝ} (hc : Measurable c) (hv : Measurable v) :
    Measurable (fun w => entry M f (c w) e X (v w)) := by
  apply row_meas (F := fun w r => missing M f (c w) e r X (v w))
  exact frame_joint M f (update_meas (hc.comp measurable_fst) e measurable_const)
    measurable_snd (hv.comp measurable_fst) (fun t => enter M f e t X)
    (fun ht hd hl => enter_joint M f e h ht hd hl)

theorem entry_bound (h : Observes B X) (s : ℝ) :
    ‖entry M f b e X s‖ ≤ 4*B :=
  mean_norm fun r => frame_bound M f _ r s (enter_obs M f e s h)

theorem entry_update (X : StateTest n) (s v : ℝ) :
    entry M f (Function.update b e v) e X s = entry M f b e X s := by
  simp only [entry,missing,Function.update_idem]

theorem entry_int (h : Observes B X) (t : ℝ) :
    Integrable (fun b => if cutoff < b e ∧ b e ≤ t then entry M f b e X (b e) else 0)
      (birthLaw n) := by
  have hi : Integrable (fun b => entry M f b e X (b e)) (birthLaw n) :=
    bounded (entry_meas M f e h measurable_id (measurable_pi_apply e))
      (B := 4*B) fun b => entry_bound M f b e h _
  apply (hi.indicator ((measurable_pi_apply e) (measurableSet_Ioc (a := cutoff) (b := t)))).congr
  filter_upwards with b
  simp [Set.indicator]

theorem conditional_enter (hb : Function.Injective b) (hs : s ∈ Set.Ico cutoff 1)
    (h : Observes B X) :
    conditional M f b s (enter M f e s X) =
      if s < b e then entry M f b e X s else 0 := by
  by_cases he : s < b e
  · simp only [conditional,he,ite_true,entry,missing,frame,
      fun r => hidden M f b r e hs.1 he 2 (by linarith [hs.2])]
  · rw [ite_eq_right he]
    apply integral_eq_zero_of_ae
    filter_upwards [rows_good n] with r hr
    obtain ⟨hz,hl,hv⟩ := prefix_valid M f b r hb hr ⟨hs.1,hs.2.le⟩
    have hi : e ∈ visible (played M f b r s).birth (played M f b r s).last := by
      rw [hv,mem_visible]
      exact le_of_not_gt he
    exact (waited_enter M f e hz ⟨hl,hs.2.le⟩ h).trans (ite_eq_left hi)

theorem arrival_rate (hs : s ∈ Set.Ico cutoff 1) (h : Observes B X) :
    (∫ b, entry M f b e X s ∂birthLaw n) =
      ∫ b, conditional M f b s (enter M f e s X) / (1-s) ∂birthLaw n := by
  have hi : Integrable (fun b => entry M f b e X s) (birthLaw n) :=
    bounded (entry_meas M f e h measurable_id measurable_const) fun b => entry_bound M f b e h s
  rw [← isolate e _ hi (fun b v => entry_update M f b e X s v)
    ⟨cutoff_bounds.1.le.trans hs.1,hs.2⟩]
  apply integral_congr_ae
  filter_upwards [no_ties n] with b hb
  rw [conditional_enter M f b e hb hs h]
  split <;> simp

theorem entry_average (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    IntervalIntegrable (fun v => ∫ b, entry M f b e X v ∂birthLaw n) volume cutoff t ∧
    (∫ b, if cutoff < b e ∧ b e ≤ t then entry M f b e X (b e) else 0 ∂birthLaw n) =
      ∫ v in cutoff..t, ∫ b, entry M f b e X v ∂birthLaw n := by
  let F := fun v b => entry M f b e X v
  have hm : Measurable (Function.uncurry F) := entry_meas M f e h measurable_snd measurable_fst
  have hi := box (t := t) (B := 4*B) hm fun v _ b => entry_bound M f b e h v
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht.1]
  exact ⟨hi.integral_prod_left,integrated_jump e F cutoff_bounds.1.le ht.1 ht.2.le
    (entry_int M f e h t) (fun v b w => entry_update M f b e X v w)⟩

end
end Secretary.Master.History.Online
