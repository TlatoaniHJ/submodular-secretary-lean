import Secretary.RingLayer
import Secretary.RingFreeze

/-! Integrating the checkpoint rank bound over all heights. -/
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

variable (d : Fin n → ℝ)

theorem scanned_rank (q : State n) (S : Items n) (v : ℝ) (hi : M.indep q.1 = true) :
    (scanned M (exteriors f d v) q S).card = rank M f d S q v := by
  have he : eligible (exteriors f d v) q S = high f d q.2 (S \ q.1) v := by
    ext i
    simp [eligible,high,exteriors]
    tauto
  have hh := scanned_size M (exteriors f d v) q S
  rw [Payments.independent_rank M _ hi,he] at hh
  rw [rank,← hh,Nat.add_sub_cancel]

theorem observed_height (hd : ∀ i, 0 ≤ d i) (s : ℝ) {z : Seeds n} (hz : Fresh z) :
    (∫ v, observed M f (exteriors f d v) (record s z) (shown z s)) =
      excess M f d s z + area M f d (shown z s) (replay M f s z) := by
  have hv := replay_valid M f s z
  simp only [observed,replay_record M f hz,scanned_rank M f d _ _ _ hv.1.2]
  rw [integral_add (peaks_int M f d hd _) (rank_int M f d hv.1 hv.2 hd),
    ← peakIntegral_eq M f d hd s hz]
  rfl

theorem blank_observed (l : Record n) (S : Items n) : observed M f blank.1 l S = 0 := by
  rw [observed,blank_peaks]
  simp [scanned,Payments.Track.counted,eligible,blank]

theorem blank_level (s t : ℝ) : level M f blank.1 s t = 0 := by
  simp [level,blank_observed]

theorem blank_paid (s : ℝ) : paid M f blank.1 s = 0 := by
  simp [paid,atTime,buyers_eq,blank_peaks]

theorem blank_joint (s t : ℝ) : jointMean M f blank.1 blank.2 s t t = 0 := by
  have hb (q : Snapshot n) : buyers blank.1 q = ∅ := by ext i; simp [buyers,blank]
  have hr (q : Snapshot n) : retained M blank.1 q = ∅ := by simp [retained,blank]
  simp [jointMean,jointRank,contracted,barred,hb,hr]

theorem blank_contribution (L u s : ℝ) : rankContribution M f blank.1 blank.2 L u s = 0 := by
  simp [rankContribution,mixture,debit,blank_joint,blank_level]

theorem level_height {O : Items n} (hn : Normalized f) (hf : Submodular f)
    (hd : Caps f O d) (s : ℝ) :
    (∫ v, level M f (exteriors f d v) s s) = N M f d s + R M f d s := by
  have he := band_swap f d hd.nonneg
    (g:=fun b z => observed M f b.1 (record s z) (shown z s))
    (fun z => blank_observed M f _ _) (fun b => observed_int M f b.1 s s)
  rw [N,R,← integral_add (excess_int M hn hf hd s) (area_int M f d s)]
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [fresh] with z hz
  exact observed_height M f d hd.nonneg s hz

def rankPayment (L u s : ℝ) := speed s * ∫ v,
  rankContribution M f (exteriors f d v) (owners f d v) L u s

theorem rank_height {O : Items n} {s L u : ℝ} (hn : Normalized f) (hf : Submodular f)
    (hd : Caps f O d) (ho : M.indep O = true)
    (hu : start ≤ u) (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 3/4) :
    alphaRank s L (switchMix u s) (switchWeight u s) * Phi M f d s -
      speed s * nuRank s L (switchMix u s) * N M f d s ≤ rankPayment M f d L u s := by
  let a := alphaRank s L (switchMix u s) (switchWeight u s)
  let b := nuRank s L (switchMix u s)
  have hi : Integrable (fun v => level M f (exteriors f d v) s s) volume :=
    band_int f d hd.nonneg (g:=fun B => level M f B.1 s s) (blank_level M f _ _)
  have hj : Integrable (fun v => paid M f (exteriors f d v) s) volume :=
    band_int f d hd.nonneg (g:=fun B => paid M f B.1 s) (blank_paid M f _)
  have hk := band_int f d hd.nonneg
    (g:=fun B => rankContribution M f B.1 B.2 L u s) (blank_contribution M f L u s)
  have hb := integral_mono ((hi.const_mul a).sub (hj.const_mul b)) hk
    (fun v => checkpoint_rank M f hf hd ho hu hs h hL v)
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (hi.const_mul a) (hj.const_mul b),integral_const_mul,integral_const_mul,
    level_height M f d hn hf hd,paid_height M f d hd.nonneg] at hb
  have hp : 0 ≤ speed s := inv_nonneg.mpr (hor_mem hs).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hp)
  unfold Phi a b
  exact le_of_eq (by ring)

end
end Secretary.General.Forecast.Rings
