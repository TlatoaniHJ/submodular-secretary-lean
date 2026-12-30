import Secretary.RowIntegral

/-! The mean jump at a realized arrival is the mean of its entry increment on the calendar with that label hidden. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

variable (b : Fin n → ℝ) (e : Fin n) {B t : ℝ} {X : StateTest n} {z : Snapshot n}

theorem wait_int (t : ℝ) (h : Observes B X) (z : Snapshot n) :
    Integrable (fun u => observe X (waitFor M f z t u)) (birthLaw n) :=
  bounded (observe_meas (track_wait M f (track_const z) measurable_const measurable_id) h)
    (B := B) fun _ => h.2 _ _

theorem waited_enter (hz : Valid M z) (ht : t ∈ Set.Icc z.last 1) (h : Observes B X) :
    refreshed M f z.last t (enter M f e t X) z.birth z.log =
      if e ∈ visible z.birth z.last then 0 else
        refreshed M f z.last t (fun c => incoming M f c e t X) z.birth z.log -
          refreshed M f z.last t X z.birth z.log := by
  split
  next he =>
    apply integral_eq_zero_of_ae
    filter_upwards [unit_draws n] with u hu
    obtain ⟨_,hv⟩ := wait_valid M f hz ht hu
    have he' : (waitFor M f z t u).birth e ≤ t :=
      (mem_visible _ _ _).mp (hv.symm ▸ he)
    exact ite_eq_right he'.not_gt
  next he =>
    have h1 := wait_int M f t (incoming_obs M f e t h) z
    have h2 := wait_int M f t h z
    change _ = (∫ u, observe (fun c => incoming M f c e t X) (waitFor M f z t u) ∂birthLaw n) -
      ∫ u, observe X (waitFor M f z t u) ∂birthLaw n
    rw [← integral_sub h1 h2]
    apply integral_congr_ae
    filter_upwards [unit_draws n] with u hu
    obtain ⟨hw,hv⟩ := wait_valid M f hz ht hu
    let y := waitFor M f z t u
    have he' : t < y.birth e := lt_of_not_ge fun h =>
      he (hv ▸ (show e ∈ visible (waitFor M f z t u).birth t from (mem_visible _ _ _).mpr h))
    have hc : stored t y.birth = y.birth := hw.hidden
    change enter M f e t X y.birth y.log = incoming M f y.birth e t X y.log - X y.birth y.log
    rw [enter,ite_eq_left he',stay,hc]

def missing (r : Rows n) (X : StateTest n) (t : ℝ) :=
  frame M f (Function.update b e 2) r t (enter M f e t X)

theorem change_row (hb : Function.Injective b) (ht : b e ∈ Set.Ioc cutoff 1)
    (h : Observes B X) {r : Rows n} (hr : ∀ i, Good (r i)) :
    (∫ d, changeAt M f b (Function.update r e d) X e ∂drawLaw n) =
      missing M f b e r X (b e) := by
  obtain ⟨a,ha,he,hf⟩ := last_before b e ht.1
  let z := played M f b r a
  obtain ⟨hz,hl,hv⟩ := prefix_valid M f b r hb hr ⟨ha,he.le.trans ht.2⟩
  have ht' : b e ∈ Set.Icc z.last 1 := ⟨hl.trans he.le,ht.2⟩
  have hn : e ∉ visible z.birth z.last := by rw [hv,mem_visible]; exact he.not_ge
  have hx (d : Draw n) : changeAt M f b (Function.update r e d) X e =
      observe X (advance M f z e (b e) d) - refreshed M f z.last (b e) X z.birth z.log := by
    unfold changeAt frame
    rw [before_event M f b _ e ha he ht.2 hf hb,played_next M f b _ e hb ha he hf,
      fresh M f b r e he,Function.update_self]
    have hlast : (advance M f z e (b e) d).last = b e := by
      unfold advance commit
      split <;> rfl
    dsimp only
    rw [hlast,refreshed_start M f _ (cutoff_bounds.1.trans ht.1)]
    rfl
  have hi : Integrable (fun d => observe X (advance M f z e (b e) d)) (drawLaw n) :=
    bounded (observe_meas (track_advance M f e (track_const z) measurable_const measurable_id) h)
      (B := B) fun _ => h.2 _ _
  simp only [hx]
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,
    advance_mean M f e hz ht' h,missing,frame,before_event M f b r e ha he ht.2 hf hb]
  exact ((waited_enter M f e hz ht' h).trans (ite_eq_right hn)).symm

theorem change_mean (hb : Function.Injective b) (ht : b e ∈ Set.Ioc cutoff 1)
    (h : Observes B X) :
    (∫ r, changeAt M f b r X e ∂rowLaw n) =
      ∫ r, missing M f b e r X (b e) ∂rowLaw n := by
  have hi : Integrable (fun r => changeAt M f b r X e) (rowLaw n) :=
    bounded (change_meas M f e h measurable_const measurable_id) (change_bound M f b e h)
  rw [resample_row e _ hi]
  apply integral_congr_ae
  filter_upwards [rows_good n] with r hr
  exact change_row M f b e hb ht h hr

end
end Secretary.Master.History.Online
