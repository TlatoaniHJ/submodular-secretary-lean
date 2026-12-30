import Secretary.BasisMean

/-! Two estimates for the allocation. At a later horizon the rank
in excess of W is bounded by its value now. The rank of W in turn
is paid for by transfers plus the missing nominations. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

def basisPart : Measurement n (Snapshot M f O z) := fun r U S =>
  extraRank M r.data S (basis M f (f O.toFinset) z O r.data U)

def leftover : Measurement n (Snapshot M f O z) := fun r U _ =>
  excess M r.data U (basis M f (f O.toFinset) z O r.data U)

def gap (s : ℝ) := mean M f (leftover M f O z) s s

def joint (t s : ℝ) :=
  mean M f (basisPart M f O z) t s + Virtual.value M f O z (j M) t s

theorem gap_nonneg (hm : MonotoneObjective f) (hf : Submodular f) (s : ℝ) :
    0 ≤ gap M f O z s := by
  rw [← mean_zero M f s s]
  apply cross M f _ _ s s le_rfl
  intro L U S ha hi _
  let V := f O.toFinset
  let d := Track.record M f V z O L
  have ha' : d.A ⊆ U := by unfold d; rwa [Track.selected]
  have hb := basis_bounds M f V z O d U (valid_record M f V z O L hm hf hi) ha'
  exact excess_nonneg M d U hb.2.1

theorem visible_bound (hm : MonotoneObjective f) (hf : Submodular f)
    (t s : ℝ) (hst : s ≤ t) :
    mean M f (Late.seen M f O z) t s ≤
      mean M f (basisPart M f O z) t s + gap M f O z s := by
  have he : gap M f O z s = mean M f (leftover M f O z) t s := rfl
  rw [he,← mean_add]
  apply cross M f _ _ t s hst
  intro L U S ha hi hs
  let V := f O.toFinset
  let d := Track.record M f V z O L
  have ha' : d.A ⊆ U := by unfold d; rwa [Track.selected]
  have hb := basis_bounds M f V z O d U (valid_record M f V z O L hm hf hi) ha'
  exact excess_bound M d U S hb.2.1 hs

theorem diagonal (t : ℝ) :
    joint M f O z t t + gap M f O z t =
      Virtual.value M f O z (q M) t t + Virtual.value M f O z (j M) t t := by
  have he : mean M f (basisPart M f O z) t t + gap M f O z t =
      Virtual.value M f O z (q M) t t := by
    unfold gap
    rw [← mean_add]
    simp only [Virtual.value,mean,given,Probe.read,avg,evalMark,Pi.add_apply,
      basisPart,leftover,excess,show ∀ x y : ℝ, x + (y - x) = y from fun x y => by ring,lift,Virtual.get]
  unfold joint
  linarith only [he]

end
end Secretary.Master.Allocation
