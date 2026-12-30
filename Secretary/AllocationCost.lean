import Secretary.BasisComparison
import Secretary.Saved

/-! At each pair of times the part of the purchases spent on the
visible basis covers its rank up to the nomination deficit R - K. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

def deficit (s : ℝ) := R M f (outside M f O z) (f O.toFinset) z s -
  K M f (outside M f O z) (f O.toFinset) z s

theorem transfer_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) (hst : s ≤ t) :
    mean M f (basisPart M f O z) t s ≤
      Virtual.rate M f O z (j M) t s + deficit M f O z s := by
  refine le_trans ?_ (add_le_add (gain_bound M f O z hm hf t s hst) le_rfl)
  unfold deficit
  rw [← width_mean M f O z hn t s hs,← bids_mean M f O z t s,sub_eq_add_neg,← neg_one_mul,
    ← mean_smul,← mean_add,← mean_add]
  apply cross M f _ _ t s hst
  intro L U S ha hi _
  let V := f O.toFinset
  let d := Track.record M f V z O L
  have ha' : d.A ⊆ U := by unfold d; rwa [Track.selected]
  have hb := basis_bounds M f V z O d U (valid_record M f V z O L hm hf hi) ha'
  have he := gains_bound M f d U S hb.2.1 hb.1 inter_subset_left
  rw [hb.2.2.1] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul,← sub_eq_add_neg]
  exact he

def historyCost (s : ℝ) := N M f (outside M f O z) (f O.toFinset) z s

def charge (t s : ℝ) :=
  weight t s * joint M f O z t s + (t/s) * gap M f O z s +
    (t/s - 1) * historyCost M f O z s + spent t s * deficit M f O z s

def credit (t s : ℝ) :=
  weight t s * Virtual.value M f O z (j M) t s +
    (1 - spent t s) * Virtual.rate M f O z (j M) t s

theorem charge_bound (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) (hst : s ≤ t) (ht : t ≤ 1) :
    Virtual.value M f O z (q M) t s - Virtual.rate M f O z (j M) t s + credit M f O z t s ≤
      charge M f O z t s := by
  have hp := cutoff_bounds.1.trans_le hs.1
  have h1 := Late.joint_pivot M f O z t s hn hm hf hs hst ht
  have h2 := mul_le_mul_of_nonneg_left (visible_bound M f O z hm hf t s hst)
    (div_nonneg (hp.le.trans hst) hp.le)
  have h3 := mul_le_mul_of_nonneg_left (transfer_bound M f O z hn hm hf t s hs hst)
    (spent_nonneg hp hst)
  unfold charge historyCost outside joint credit spent
  unfold spent at h3
  linarith only [h1,h2,h3]

end
end Secretary.Master.Allocation
