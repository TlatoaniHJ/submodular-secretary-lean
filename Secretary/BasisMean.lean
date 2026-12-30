import Secretary.BasisRank
import Secretary.PaymentRate

/-! The width of the basis equals R in expectation. The number
of high exterior nominees has expectation K, under the same law. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Allocation
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

def outside := exterior f (f O.toFinset) z M O

def width : Measurement n (Snapshot M f O z) := fun r U _ =>
  (rank M r.data.A U (outside M f O z) f (f O.toFinset) z : ℝ)

def bids : Measurement n (Snapshot M f O z) := fun r U _ =>
  highCount M f (f O.toFinset) z (outside M f O z) r.data.A U ∅

theorem width_mean (hn : 0 < n) (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    mean M f (width M f O z) t s =
      R M f (outside M f O z) (f O.toFinset) z s := by
  let V := f O.toFinset
  let X := outside M f O z
  have h (l : List ℝ) :
      Probe.read M f (Late.buyers M f O z + width M f O z) t s l =
        potential M f X V z s l := by
    rw [← score_mean]
    apply integral_congr_ae
    filter_upwards with b
    unfold avg score
    congr 1
    apply sum_congr rfl
    intro w _
    let L := run M f (visible b) l ∅ w
    change (((Track.record M f V z O L).B.card : ℝ) +
      rank M (Track.record M f V z O L).A (visible b s) X f V z) = total M f X V z b s l w
    rw [buyers_eq,Track.selected]
    rfl
  have he : mean M f (Late.buyers M f O z + width M f O z) t s =
      (combined M f X V z).mean s := by
    unfold mean given
    simp only [h]
    rfl
  have hb : mean M f (Late.buyers M f O z) t s = N M f X V z s :=
    buyer_mean M f V z O hn s hs
  rw [mean_add,hb,← total_eq] at he
  exact add_left_cancel he

theorem bids_mean (t s : ℝ) :
    mean M f (bids M f O z) t s = K M f (outside M f O z) (f O.toFinset) z s := by
  let V := f O.toFinset
  let X := outside M f O z
  change _ = mean M f (highCount M f V z X) t s
  have h (L : Log n) (U S : Items n) :
      bids M f O z (Recorder.save L) U S = highCount M f V z X (bought L) U S := by
    change highCount M f V z X (Track.record M f V z O L).A U ∅ = _
    rw [Track.selected]
    rfl
  simp only [mean,given,Probe.read,avg,evalMark,h,save_bought]

end
end Secretary.Master.Allocation
