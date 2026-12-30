import Secretary.VirtualMean

/-! Compare two statistics of the same marked histories even when
one records just the purchased set and the other the full tracking
record. In particular the rank drift and the owner terms are
evaluated on the identical trajectory. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Virtual
open Payments Payments.Track Calendar Arrival Residual Coupling Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

theorem cross {α β : Type} [Recorder n α] [Recorder n β]
    (g : Measurement n α) (h : Measurement n β) (t s : ℝ) (hst : s ≤ t)
    (hh : ∀ (L : Log n) U S, bought L ⊆ U → M.indep (bought L) = true → U ⊆ S →
      g (Recorder.save L) U S ≤ h (Recorder.save L) U S) :
    mean M f g t s ≤ mean M f h t s := by
  apply integral_mono (integrable_given M f g t s) (integrable_given M f h t s)
  intro m
  apply integral_mono (integrable_read M f g t s m) (integrable_read M f h t s m)
  intro u
  let l := rings (schedule u) s
  have ho : l.Pairwise (· ≤ ·) := (sorted u).sublist List.filter_sublist
  have hl : ∀ v ∈ l, v ≤ s := fun _ ha => of_decide_eq_true (List.mem_filter.mp ha).2
  apply integral_mono (integrable_avg M f g t s l) (integrable_avg M f h t s l)
  intro b
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro w _
  obtain ⟨ha,hi⟩ := state M f l s b w ho hl
  exact hh _ _ _ ha hi (visible_mono b hst)

def transferred : Measurement n (Snapshot M f O z) := fun r U S => gains M f r.data U S

theorem gain_bound (hm : MonotoneObjective f) (hf : Submodular f) (t s : ℝ)
    (hst : s ≤ t) : mean M f (transferred M f O z) t s ≤ rate M f O z (j M) t s := by
  apply cross M f _ _ t s hst
  intro L U S ha hi hs
  let V := f O.toFinset
  let d := Track.record M f V z O L
  have ha' : d.A ⊆ U := by unfold d; rwa [Track.selected]
  exact (drift_bounds M f V z O d U S hm hf (valid_record M f V z O L hm hf hi) ha' hs).1

theorem erasure_rate (hm : MonotoneObjective f) (hf : Submodular f) (t s : ℝ)
    (hst : s ≤ t) :
    rate M f O z (q M) t s + rate M f O z (j M) t s ≤
      mean M f (lostSample M f (f O.toFinset) z O) t s -
      mean M f (damage M f (f O.toFinset) z (population M f O z)) t s := by
  unfold rate
  rw [← mean_add,sub_eq_add_neg,← neg_one_mul,← mean_smul,← mean_add]
  apply cross M f _ _ t s hst
  intro L U S ha hi hs
  let V := f O.toFinset
  let d := Track.record M f V z O L
  have ha' : d.A ⊆ U := by unfold d; rwa [Track.selected]
  have hb := (drift_bounds M f V z O d U S hm hf (valid_record M f V z O L hm hf hi) ha' hs).2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,← sub_eq_add_neg]
  change _ ≤ lostSample M f V z O (bought L) U S -
    damage M f V z (population M f O z) (bought L) U S
  rw [← Track.selected M f V z O L]
  exact hb

end
end Secretary.Master.Virtual
