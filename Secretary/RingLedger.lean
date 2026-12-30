import Secretary.RingInterpolation

/-! Recovering the owner contribution from all heights. A high
purchase is either under the cap or exterior, with an exact partition
also when the height equals the cap. -/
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

theorem peaks_partition (hd : ∀ i, 0 ≤ d i) (v : ℝ) (l : Record n) :
    (peaks M f (owners f d v) l).card + (peaks M f (exteriors f d v) l).card =
      (peaks M f (exteriors f 0 v) l).card := by
  induction l using List.reverseRecOn with
  | nil => simp [peaks]
  | append_singleton l a ih =>
    have he : newPeaks M f (owners f d v) l a ∪ newPeaks M f (exteriors f d v) l a =
        newPeaks M f (exteriors f 0 v) l a := by
      ext i
      simp only [newPeaks,owners,exteriors,Finset.mem_union,Finset.mem_inter,Finset.mem_filter,
        Finset.mem_univ,Set.mem_Ioc,Pi.zero_apply,le_min_iff,true_and]
      rcases lt_or_ge (d i) v with h|h
      · simp [h,h.not_ge,(hd i).trans_lt h]
      simp [h,h.not_gt]
    have hj : Disjoint (newPeaks M f (owners f d v) l a)
        (newPeaks M f (exteriors f d v) l a) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      have ho := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2.2
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2.1.not_ge
        (ho.trans (min_le_left _ _))
    simp only [newPeaks_count,← he,Finset.card_union_of_disjoint hj]
    omega

theorem live_height (hd : ∀ i, 0 ≤ d i) (s t : ℝ) {z : Seeds n} (hz : Fresh z) :
    (∫ v, ((live M f (owners f d v) (record s z) (shown z t)).card : ℝ)) =
      ∑ i, contribution M f d s (horizon t) i z := by
  let a := fun i => score M f d s i z
  have hi (i : Fin n) : Integrable ((Ioc 0 (a i)).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have he (v : ℝ) : ((live M f (owners f d v) (record s z) (shown z t)).card : ℝ) =
      ∑ i ∈ shown z t, (Ioc 0 (a i)).indicator (fun _ => (1:ℝ)) v := by
    simp only [Set.indicator,Finset.sum_boole]
    congr 2
    ext i
    simp [live,owners,replay_record M f hz,a,score,and_comm]
  rw [funext he,integral_finsetSum _ (fun i _ => hi i)]
  have hi' : shown z t = Finset.univ.filter fun i => (z i).1 ≤ horizon t := by
    ext i
    simp [shown_mem]
  rw [hi',Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : 0 ≤ a i := le_min (hd i) (le_max_left _ _)
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,Real.volume_real_Ioc,
    sub_zero,max_eq_left ha]
  rfl

theorem owner_peaks (hd : ∀ i, 0 ≤ d i) (l : Record n) :
    (∫ v, ((peaks M f (owners f d v) l).card : ℝ)) =
      peakIntegral M f 0 l - peakIntegral M f d l := by
  unfold peakIntegral
  rw [← integral_sub (peaks_int M f 0 (fun _ => le_rfl) l) (peaks_int M f d hd l)]
  apply integral_congr_ae
  filter_upwards with v
  exact eq_sub_of_add_eq (by exact_mod_cast peaks_partition M f d hd v l)

theorem blank_owner (s t : ℝ) : ownerMean M f blank.2 s t = 0 := by
  have he (l : Record n) (T : Items n) : live M f blank.2 l T = ∅ := by simp [live,blank]
  have hp : ∀ l, peaks M f blank.2 l = ∅ := blank_peaks M f
  simp [ownerMean,he,hp]

theorem owner_height_path (hd : ∀ i, 0 ≤ d i) (hn : Normalized f) (s t : ℝ)
    {z : Seeds n} (hz : Fresh z) :
    (∫ v, ((live M f (owners f d v) (record s z) (shown z t)).card : ℝ) +
      (peaks M f (owners f d v) (record s z)).card) =
        reward M f s z + (∑ i, contribution M f d s (horizon t) i z) - excess M f d s z := by
  have hi := band_int f d hd
    (g:=fun B => ((live M f B.2 (record s z) (shown z t)).card : ℝ)) (by simp [live,blank])
  have hj := band_int f d hd (g:=fun B => ((peaks M f B.2 (record s z)).card : ℝ))
    (by rw [show (blank : Bands n).2 = blank.1 from rfl,blank_peaks]; simp)
  change Integrable (fun v => ((live M f (owners f d v) (record s z) (shown z t)).card : ℝ))
    volume at hi
  change Integrable (fun v => ((peaks M f (owners f d v) (record s z)).card : ℝ)) volume at hj
  rw [integral_add hi hj,live_height M f d hd s t hz,owner_peaks M f d hd,
    peakIntegral_eq M f d hd _ hz,peakIntegral_eq M f 0 (fun _ => le_rfl) _ hz]
  have he : excess M f 0 s z = reward M f s z := by
    rw [excess,accumulated_zero,show f ((∅,∅) : State n).2 = 0 from hn,sub_zero]
    rfl
  rw [he]
  ring

variable {f d} {s t : ℝ} {O : Items n}

theorem owner_height (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hs : start ≤ s) (h : s ≤ t) :
    aggregate f d (fun B => ownerMean M f B.2 s t) = balance M f d s t := by
  have he := band_swap f d hd.nonneg (g:=fun B z =>
    ((live M f B.2 (record s z) (shown z t)).card : ℝ) +
      (peaks M f B.2 (record s z)).card)
    (fun z => by
      rw [show (blank : Bands n).2 = blank.1 from rfl,blank_peaks]
      simp [live,blank])
    (fun b => ownerMean_int M f b.2 s t)
  have hi := integrable_finsetSum Finset.univ (fun i _ => contribution_int M f d s (horizon t) i)
  rw [← aggregate_eq f d hd.nonneg _ (blank_owner M f s t),balance_eq M f d hs h,G,N,
    ← integral_add (reward_int M f s) hi,
    ← integral_sub ((reward_int M f s).fun_add hi) (excess_int M hn hf hd s)]
  exact he.trans (integral_congr_ae (fresh.mono fun _ hz =>
    owner_height_path M f d hd.nonneg hn s t hz))

end
end Secretary.General.Forecast.Rings
