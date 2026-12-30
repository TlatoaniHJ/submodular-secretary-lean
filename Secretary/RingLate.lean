import Secretary.RingMissing

/-! The two loss estimates of mg:lem:late-owners, in expectation. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (P : Snapshot n → Items n) (D : Snapshot n → Items n → Items n)

def atTime (s : ℝ) (z : Seeds n) := trace M f (record s z)

theorem atTime_meas (s : ℝ) : Measurable (atTime M f s) :=
  (measurable_of_countable (trace M f)).comp (record_meas s)

theorem measured {α : Type} [MeasurableSpace α] (g : Snapshot n → Items n → Items n → α)
    (s t : ℝ) : Measurable (fun z => g (atTime M f s z) (shown z s) (shown z t)) :=
  along (f:=fun z T => g (atTime M f s z) (shown z s) T)
    (shown_meas (t:=fun _ => t) measurable_const) fun T =>
      along (f:=fun z S => g (atTime M f s z) S T)
        (shown_meas (t:=fun _ => s) measurable_const) fun S =>
          (measurable_of_countable (fun q => g q S T)).comp (atTime_meas M f s)

theorem obs_int (s t : ℝ) : Integrable (observedLoss M f P D s t) (joint n) :=
  finite_int (fun S : Items n => (S.card : ℝ)) (measured M f (missing M P D) s t)

theorem total_int (s : ℝ) : Integrable (totalLoss M f P D s) (joint n) :=
  finite_int (fun S : Items n => (S.card : ℝ))
    (measured M f (fun q S _ => missing M P D q S univ) s s)

def xi (s t : ℝ) := ∫ z, observedLoss M f P D s t z ∂joint n

theorem xi_growth (hd : Stable P D) {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    horizon t * xi M f P D s s ≤ horizon s * xi M f P D s t := by
  have hi (x : Fin n) (u : ℝ) := included_int x (fee_int M f P D x false s) u
  have hh := integral_mono (integrable_finsetSum univ (fun i _ => hi i t))
    (obs_int M f P D s t) (fun z => (sum_sandwich M f P D hd hst z).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (hor_mem hs).1)
  unfold xi
  simp_rw [sum_seen M f P D hd]
  rw [integral_finsetSum _ (fun i _ => hi i s),integral_finsetSum _ (fun i _ => hi i t),
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => posterior_growth M f i (markLoss_bound M P D i false)
    (markLoss_free M P D i false) hs hst

theorem xi_bound (hd : Stable P D) {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    xi M f P D s t ≤ horizon t * ∫ z, totalLoss M f P D s z ∂joint n := by
  have hi (x : Fin n) := fee_int M f P D x true s
  have hh := integral_mono (obs_int M f P D s t)
    (integrable_finsetSum univ (fun i _ => included_int i (hi i) t))
    (fun z => (sum_sandwich M f P D hd hst z).2)
  refine hh.trans ?_
  simp_rw [sum_all M f P D hd]
  rw [integral_finsetSum _ (fun i _ => included_int i (hi i) t),
    integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => included_later M f i (markLoss_bound M P D i true)
    (markLoss_free M P D i true) hs hst

def width (s : ℝ) (z : Seeds n) : ℝ := (D (atTime M f s z) (shown z s)).card

def residualRank (s t : ℝ) (z : Seeds n) :=
  contracted M (P (atTime M f s z)) (D (atTime M f s z) (shown z s)) (shown z t)

theorem width_int (s : ℝ) : Integrable (width M f D s) (joint n) :=
  finite_int (fun S : Items n => (S.card : ℝ)) (measured M f (fun q S _ => D q S) s s)

theorem residualRank_int (s t : ℝ) : Integrable (residualRank M f P D s t) (joint n) :=
  finite_int (a:=fun z => (P (atTime M f s z),D (atTime M f s z) (shown z s),shown z t))
    (fun p : Items n × Items n × Items n => contracted M p.1 p.2.1 p.2.2)
    (measured M f (fun q S T => (P q,D q S,T)) s t)

def Admissible (s : ℝ) : Prop :=
  ∀ᵐ z ∂joint n, let q := atTime M f s z
                 let B := P q ∩ q.1.1
                 let W := D q (shown z s)
                 M.indep (P q) = true ∧ M.indep (B ∪ W) = true ∧ Disjoint B W

theorem atTime_visible (s : ℝ) {z : Seeds n} (hz : Fresh z) :
    (atTime M f s z).1.1 ⊆ shown z s := by
  rw [atTime,trace,replay_record M f hz]
  exact (replay_valid M f s z).2

theorem residualRank_eq {s t : ℝ} (ha : Admissible M f P D s) (hst : s ≤ t) :
    (∫ z, residualRank M f P D s t z ∂joint n) + xi M f P D s t =
      ∫ z, width M f D s z ∂joint n := by
  rw [xi,← integral_add (residualRank_int M f P D s t) (obs_int M f P D s t)]
  apply integral_congr_ae
  filter_upwards [ha,fresh] with z hh hz
  exact losses_rank M hh.1 hh.2.1 hh.2.2
    ((atTime_visible M f s hz).trans (shown_mono z hst))

theorem late_owners (hd : Stable P D) {s t : ℝ} (ha : Admissible M f P D s)
    (hs : start ≤ s) (hst : s ≤ t) :
    (1 - horizon t) * (∫ z, width M f D s z ∂joint n) ≤
      ∫ z, residualRank M f P D s t z ∂joint n := by
  have hh : (∫ z, totalLoss M f P D s z ∂joint n) ≤
      ∫ z, width M f D s z ∂joint n := by
    apply integral_mono_ae (total_int M f P D s) (width_int M f D s)
    filter_upwards [ha] with z h
    exact losses_le M h.1 h.2.1 h.2.2
  have hx := (xi_bound M f P D hd hs hst).trans
    (mul_le_mul_of_nonneg_left hh (hor_mem (hs.trans hst)).1)
  linarith only [hx,residualRank_eq M f P D ha hst]

end
end Secretary.General.Forecast.Rings
