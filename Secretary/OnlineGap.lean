import Secretary.OnlinePrefix
import Secretary.OnlineFrame

/-! The conditional weak equation on a fixed external calendar and table of draws, with jumps at the realized post-sample arrival times. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (r : Rows n) {a t B : ℝ} {X : StateTest n}

def rate (X : StateTest n) (v : ℝ) := frame M f b r v (refreshPart M f v X)

def changeAt (X : StateTest n) (e : Fin n) :=
  frame M f b r (b e) X - frame M f (Function.update b e 2) r (b e) X

theorem rate_meas (h : Observes B X)
    {Ω : Type} [MeasurableSpace Ω] {c : Ω → Fin n → ℝ} {q : Ω → Rows n} {s : Ω → ℝ}
    (hc : Measurable c) (hq : Measurable q) (hs : Measurable s) :
    Measurable (fun w => rate M f (c w) (q w) X (s w)) :=
  frame_joint M f hc hq hs (fun v => refreshPart M f v X) (fun ht hd hl =>
    refresh_joint M f h ht hd hl)

theorem rate_bound (h : Observes B X) (v : ℝ) (hv : cutoff ≤ v) :
    ‖rate M f b r X v‖ ≤ n * (2*B/cutoff) :=
  frame_bound M f b r v (refresh_obs M f v h hv)

theorem rate_int (h : Observes B X) (ht : cutoff ≤ t) :
    IntervalIntegrable (rate M f b r X) volume cutoff t := by
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  apply (integrable_const (n * (2*B/cutoff))).mono'
    (rate_meas M f h measurable_const measurable_const measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  exact rate_bound M f b r h v hv.1.le

theorem drift_gap (hb : Function.Injective b) (hr : ∀ i, Good (r i))
    (ha : cutoff ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (h : Observes B X)
    (hf : ∀ i, ¬ (a < b i ∧ b i < t)) :
    let z := played M f b r a
    refreshed M f z.last t X z.birth z.log - frame M f b r a X =
      ∫ v in a..t, rate M f b r X v := by
  let z := played M f b r a
  obtain ⟨hz,hl,_⟩ := prefix_valid M f b r hb hr ⟨ha,hat.trans ht⟩
  have hs := cutoff_bounds.1.trans_le hz.time.1
  obtain ⟨hi,he⟩ := refresh_equation M f z.birth hs (hl.trans hat) ht hz.hidden hz.subset hz.indep h
  obtain ⟨hj,hd⟩ := refresh_equation M f z.birth hs hl (hat.trans ht) hz.hidden hz.subset hz.indep h
  have hk : Set.uIcc a t ⊆ Set.uIcc z.last t := by
    rw [Set.uIcc_of_le hat,Set.uIcc_of_le (hl.trans hat)]
    exact Set.Icc_subset_Icc hl le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hj (hi.mono_set hk)] at he
  have heq : (∫ v in a..t, rate M f b r X v) =
      ∫ v in a..t, refreshed M f z.last v (refreshPart M f v X) z.birth z.log := by
    apply intervalIntegral.integral_congr_uIoo
    rw [Set.uIoo_of_le hat]
    intro v hv
    have h0 := gap M f b r hv.1.le (fun i hi => hf i ⟨hi.1,hi.2.trans_lt hv.2⟩)
    simp only [rate,frame,h0,z]
  rw [heq]
  change refreshed M f z.last t X z.birth z.log - refreshed M f z.last a X z.birth z.log = _
  linarith only [he,hd]

theorem before_event (e : Fin n) (ha : cutoff ≤ a) (he : a < b e) (ht : b e ≤ 1)
    (hf : ∀ i, ¬ (a < b i ∧ b i < b e)) (hb : Function.Injective b) :
    played M f (Function.update b e 2) r (b e) = played M f b r a := by
  rw [gap M f _ _ he.le,hidden M f b r e ha he 2 (by linarith)]
  intro i hi
  by_cases hi' : i = e
  · simp [hi',show ¬ (2:ℝ) ≤ b e by linarith] at hi
  · simp only [Function.update_of_ne hi'] at hi
    exact hf i ⟨hi.1,lt_of_le_of_ne hi.2 (fun heq => hi' (hb heq))⟩

theorem path_equation (hb : Function.Injective b) (hr : ∀ i, Good (r i))
    (ht : t ∈ Set.Icc cutoff 1) (h : Observes B X) :
    frame M f b r t X - frame M f b r cutoff X =
      (∑ e ∈ events b cutoff t, changeAt M f b r X e) + ∫ v in cutoff..t, rate M f b r X v := by
  apply calendar_sum b (fun v => frame M f b r v X) _ _ ht.1 hb (rate_int M f b r h ht.1)
  · intro a ha hat hf
    have hd := drift_gap M f b r hb hr ha hat ht.2 h (fun i h => hf i ⟨h.1,h.2.le⟩)
    unfold frame
    rw [gap M f b r hat hf]
    exact hd
  · intro a ha e he het hf
    have hh := before_event M f b r e ha he (het.trans ht.2) hf hb
    have hd := drift_gap M f b r hb hr ha he.le (het.trans ht.2) h hf
    have hx : frame M f (Function.update b e 2) r (b e) X - frame M f b r a X =
        ∫ v in a..b e, rate M f b r X v := by
      unfold frame
      rw [hh]
      exact hd
    rw [changeAt,← hx]
    ring

end
end Secretary.Master.History.Online
