import Secretary.LateIntegral
import Secretary.VirtualCompare

/-! Late-born exteriors in the two-time master clock, ms:lem:joint-pivot. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Late
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
variable (t s : ℝ) (l : List ℝ)

def seen : Measurement n (Snapshot M f O z) := fun r U S => visibleRank M r.data U S

theorem read_smul {α : Type} [Recorder n α] (g : Measurement n α) (c : ℝ) :
    read M f (c • g) t s l = c * read M f g t s l := by
  simp only [Probe.read,avg,evalMark,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc,
    integral_const_mul]

theorem scaled (hm : MonotoneObjective f) (hf : Submodular f)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    s * Virtual.value M f O z (q M) t s ≤
      t * mean M f (earlyRank M f O z) t s + (t-s) * mean M f (buyers M f O z) t s := by
  unfold Virtual.value
  rw [← mean_smul,← mean_smul,← mean_smul,← mean_add]
  apply mean_read_le
  intro l ho hl
  simp only [read_add,read_smul]
  exact schedule_bound M f O z t s l hm hf ho hl hs hst ht

theorem joint_pivot (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (hs : s ∈ Set.Icc cutoff 1) (hst : s ≤ t) (ht : t ≤ 1) :
    Virtual.value M f O z (q M) t s ≤
      t/s * mean M f (seen M f O z) t s +
        (t/s - 1) * N M f (exterior f (f O.toFinset) z M O) (f O.toFinset) z s := by
  have hp := cutoff_bounds.1.trans_le hs.1
  have hw : mean M f (earlyRank M f O z) t s ≤ mean M f (seen M f O z) t s := by
    apply cross M f _ _ t s hst
    intro L U S _ _ hu
    exact early_bound M (Track.record M f (f O.toFinset) z O L) U S hu
  have hb : mean M f (buyers M f O z) t s =
      N M f (exterior f (f O.toFinset) z M O) (f O.toFinset) z s :=
    buyer_mean M f (f O.toFinset) z O hn s hs
  have h := scaled M f O z t s hm hf hp.le hst ht
  rw [hb] at h
  apply le_of_mul_le_mul_left _ hp
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hw (hp.le.trans hst)) le_rfl).trans ?_)
  exact le_of_eq (by field_simp)

end
end Secretary.Master.Late
