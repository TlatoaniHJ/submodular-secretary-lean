import Secretary.OnlineFlow

/-! The full weak equation of the replay model, averaged over independent external arrival times. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable {B t : ℝ} {X : StateTest n}

theorem drift_average (h : Observes B X) (ht : cutoff ≤ t) :
    IntervalIntegrable (fun v => law M f v (refreshPart M f v X)) volume cutoff t ∧
    Integrable (fun b => ∫ v in cutoff..t, driftMean M f b X v) (birthLaw n) ∧
    (∫ b, (∫ v in cutoff..t, driftMean M f b X v) ∂birthLaw n) =
      ∫ v in cutoff..t, law M f v (refreshPart M f v X) := by
  let F := fun v b => driftMean M f b X v
  have hm : Measurable (Function.uncurry F) :=
    row_meas (F := fun p : ℝ × (Fin n → ℝ) => fun r => rate M f p.2 r X p.1)
      (rate_meas M f h measurable_fst.snd measurable_snd measurable_fst.fst)
  have hi := box (t := t) (B := n*(2*B/cutoff)) hm fun v hv b =>
    conditional_bound M f b (refresh_obs M f v h hv.1.le) v
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  simp only [intervalIntegral.integral_of_le ht]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem full_equation (ht : t ∈ Set.Ico cutoff 1) (h : Observes B X) :
    IntervalIntegrable (flow M f X) volume cutoff t ∧
      law M f t X - law M f cutoff X = ∫ v in cutoff..t, flow M f X v := by
  obtain ⟨hi,hj,he⟩ := drift_average M f h ht.1
  have hk (i : Fin n) := (entry_average M f i ht h).1
  have hl (i : Fin n) := entry_int M f i h t
  have hp : IntervalIntegrable (fun v => ∑ i, ∫ b, entry M f b i X v ∂birthLaw n)
      volume cutoff t := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun i _ => intervalIntegrable_iff.mp (hk i)
  refine ⟨hp.add hi,?_⟩
  have hq : (fun b => conditional M f b t X - conditional M f b cutoff X) =ᵐ[birthLaw n]
      fun b => (∑ i, if cutoff < b i ∧ b i ≤ t then entry M f b i X (b i) else 0) +
        ∫ v in cutoff..t, driftMean M f b X v := by
    filter_upwards [no_ties n] with b hb
    simpa only [events,sum_filter] using conditional_equation M f b hb ⟨ht.1,ht.2.le⟩ h
  unfold flow
  rw [intervalIntegral.integral_add hp hi,intervalIntegral.integral_finsetSum (fun i _ => hk i)]
  unfold law
  rw [← integral_sub (conditional_int M f h t) (conditional_int M f h cutoff),integral_congr_ae hq,
    integral_add (integrable_finsetSum _ (fun i _ => hl i)) hj,he,integral_finsetSum _ (fun i _ => hl i)]
  exact congrArg (· + _) (sum_congr rfl fun i _ => (entry_average M f i ht h).2)

theorem initial_law (X : StateTest n) :
    law M f cutoff X = ∫ b, X (stored cutoff b) [] ∂birthLaw n := by
  apply integral_congr_ae
  filter_upwards with b
  have he : sequence b cutoff = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi,hj⟩ := (sequence_mem _ _ _).mp hi
    exact hi.not_ge hj
  have hf (r : Rows n) : frame M f b r cutoff X = X (stored cutoff b) [] := by
    simp only [frame,played,he,runList,List.foldl_nil,initial]
    exact refreshed_start M f _ cutoff_bounds.1 _ _
  simp [conditional,hf]

theorem solves : Solves M f (law M f) := by
  refine ⟨fun _ => initial_law M f _,?_,?_⟩
  · intro s B X _ h
    exact mean_norm fun b => conditional_bound M f b h s
  · intro s B X hs h
    have he : flow M f X =ᵐ[volume.restrict (Set.uIoc cutoff s)]
        fun v => law M f v (generator M f v X) := by
      rw [Set.uIoc_of_le hs.1]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact flow_eq M f h ⟨hv.1.le,hv.2.trans_lt hs.2⟩
    obtain ⟨hi,hh⟩ := full_equation M f hs h
    exact ⟨hi.congr_ae he,hh.trans (intervalIntegral.integral_congr_ae_restrict he)⟩

end
end Secretary.Master.History.Online
