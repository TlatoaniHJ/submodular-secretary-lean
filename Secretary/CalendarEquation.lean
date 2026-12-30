import Secretary.BirthIntervals
import Secretary.PastCalendar
import Secretary.HistoryJoint

/-! The change in a state observation, conditional on the birth calendar, is the sum of the birth jumps and integrated purchase rate. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {B : ℝ} {X : StateTest n}

def atTime (X : StateTest n) (s : ℝ) := mean M f b (stay s X b) s

theorem between (hn : 0 < n) (h : Observes B X) {a t : ℝ} (ha : cutoff ≤ a)
    (hat : a ≤ t) (ht : t ≤ 1) (hfree : ∀ i, ¬ (a < b i ∧ b i < t)) :
    mean M f b (stay a X b) t - atTime M f b X a =
      ∫ s in a..t, clockRate M f b X s := by
  have hi := drift_integrable M f b ((stay_obs a h).test b)
  have sub {u v : ℝ} (hu : cutoff ≤ u) (hv : v ≤ 1) (huv : u ≤ v) :
      Set.uIcc u v ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le huv,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc hu hv
  rw [atTime,equation M f b hn ((stay_obs a h).test b) t ⟨ha.trans hat,ht⟩,
    equation M f b hn ((stay_obs a h).test b) a ⟨ha,hat.trans ht⟩,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (sub le_rfl (hat.trans ht) ha)) (hi.mono_set (sub ha ht hat)),
    add_sub_cancel_left]
  apply intervalIntegral.integral_congr_uIoo
  rw [Set.uIoo_of_le hat]
  intro v hv
  have eq : stored v b = stored a b := by
    funext i
    have hh : b i ≤ v ↔ b i ≤ a :=
      ⟨fun hi => le_of_not_gt fun hn => hfree i ⟨hn,hi.trans_lt hv.2⟩,fun hi => hi.trans hv.1.le⟩
    simp [stored,hh]
  simp only [clockRate,stay,eq]

theorem calendar_equation (hn : 0 < n) (h : Observes B X) {t : ℝ}
    (ht : t ∈ Set.Icc cutoff 1) (hb : Function.Injective b) :
    atTime M f b X t - atTime M f b X cutoff =
      (∑ e ∈ events b cutoff t, jumpAt M f b e X (b e)) +
        ∫ s in cutoff..t, clockRate M f b X s := by
  apply calendar_sum b _ _ _ ht.1 hb (clock_int M f b h ht.1)
  · intro a ha hat hfree
    have eq : stored t b = stored a b := by
      funext i
      have hh : b i ≤ t ↔ b i ≤ a :=
        ⟨fun hi => le_of_not_gt fun hn => hfree i ⟨hn,hi⟩,fun hi => hi.trans hat⟩
      simp [stored,hh]
    have hh := between M f b hn h ha hat ht.2 (fun i H => hfree i ⟨H.1,H.2.le⟩)
    simpa only [atTime,stay,eq] using hh
  · intro a ha e hae het hfree
    have hs : b e ∈ Set.Icc cutoff 1 := ⟨ha.trans hae.le,het.trans ht.2⟩
    have hw : Function.update (stored (b e) b) e 2 = stored a b := by
      funext i
      by_cases hi : i = e
      · simp [hi,stored,hae.not_ge]
      have hh : b i ≤ b e ↔ b i ≤ a :=
        ⟨fun hx => le_of_not_gt fun hn =>
          hfree i ⟨hn,lt_of_le_of_ne hx (fun h' => hi (hb h'))⟩,
          fun hx => hx.trans hae.le⟩
      simp [stored,hi,hh]
    have hm : move e (b e) X b = stay (b e) X b := by
      have hx : stored (b e) b e = b e := by simp [stored]
      rw [move,stay,Function.update_eq_self_iff.mpr hx.symm]
    rw [jump_visible M f b e hn hs le_rfl h,hm,hw,
      ← between M f b hn h ha hae.le hs.2 hfree]
    unfold atTime stay
    ring

end
end Secretary.Master.History
