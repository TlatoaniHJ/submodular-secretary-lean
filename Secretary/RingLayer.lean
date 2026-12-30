import Secretary.RingBands

/-! The integral over heights of high exterior purchases is exactly
the cumulative excess over the caps along the clock trajectory. -/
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

theorem blank_peaks (l : Record n) : peaks M f blank.1 l = ∅ :=
  Finset.subset_empty.mp (peaks_high M f blank.1 (fun _ _ _ => Finset.Subset.rfl) l)

theorem peaks_int (hd : ∀ i, 0 ≤ d i) (l : Record n) :
    Integrable (fun v => ((peaks M f (exteriors f d v) l).card : ℝ)) volume :=
  band_int f d hd (g:=fun b => ((peaks M f b.1 l).card : ℝ)) (by simp [blank_peaks])

def peakIntegral (l : Record n) := ∫ v, ((peaks M f (exteriors f d v) l).card : ℝ)

variable {l : Record n} {S : Items n} {i : Fin n}

theorem peaks_same (l : Record n) (a : Items n × Fin n)
    (he : runList M f (l ++ [a]) = runList M f l) :
    peakIntegral M f d (l ++ [a]) = peakIntegral M f d l := by
  simp [peakIntegral,peaks_snoc,he]

theorem peaks_insert (hn : i ∉ (runList M f l).1)
    (he : (runList M f (l ++ [(S,i)])).1 = insert i (runList M f l).1) (v : ℝ) :
    ((peaks M f (exteriors f d v) (l ++ [(S,i)])).card : ℝ) =
      (peaks M f (exteriors f d v) l).card +
        (Ioc (d i) (gain f (runList M f l).2 i)).indicator (fun _ => (1:ℝ)) v := by
  rw [peaks_snoc,he,Finset.insert_sdiff_of_notMem _ hn,Finset.sdiff_self,show insert i (∅ : Items n) = {i} by rfl]
  have hp : i ∉ peaks M f (exteriors f d v) l :=
    fun h => hn (peaks_bought M f _ l h)
  by_cases h : v ∈ Ioc (d i) (gain f (runList M f l).2 i)
  · have hi : i ∈ exteriors f d v (runList M f l).2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [Finset.singleton_inter_of_mem hi,Finset.union_singleton,Finset.card_insert_of_notMem hp,
      Set.indicator_of_mem h,Nat.cast_add,Nat.cast_one]
  have hi : i ∉ exteriors f d v (runList M f l).2 := fun hx => h (Finset.mem_filter.mp hx).2
  rw [Finset.singleton_inter_of_notMem hi,Finset.union_empty,Set.indicator_of_notMem h,add_zero]

theorem peakIntegral_insert (hd : ∀ i, 0 ≤ d i) (hn : i ∉ (runList M f l).1)
    (he : (runList M f (l ++ [(S,i)])).1 = insert i (runList M f l).1) :
    peakIntegral M f d (l ++ [(S,i)]) = peakIntegral M f d l +
      max 0 (gain f (runList M f l).2 i - d i) := by
  have hi : Integrable ((Ioc (d i) (gain f (runList M f l).2 i)).indicator
      (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  unfold peakIntegral
  simp_rw [peaks_insert M f d hn he]
  rw [integral_add (peaks_int M f d hd l) hi,integral_indicator_const _ measurableSet_Ioc,
    smul_eq_mul,mul_one,Real.volume_real_Ioc,max_comm]

theorem peakIntegral_step (hd : ∀ i, 0 ≤ d i) (hi : i ∈ S) (hl : Growing (l ++ [(S,i)])) :
    peakIntegral M f d (l ++ [(S,i)]) = peakIntegral M f d l +
      extra f d (runList M f l) (purchase M f S i (runList M f l)) i := by
  have he : runList M f (l ++ [(S,i)]) = purchase M f S i (runList M f l) := by
    rw [run_snoc]
    simp [serve,hi]
  by_cases hc : i ∈ choices M f S (runList M f l)
  · have hv := run_valid M f hl.snoc.1 hl.snoc.2
    have hn := (Finset.mem_sdiff.mp ((Arrival.nominee_basis M S (runList M f l).1 S
      (fun j => f (insert j (runList M f l).2)) hv.2 Finset.Subset.rfl hv.1.2).1 hc)).2
    rw [peakIntegral_insert M f d hd hn (by rw [he,purchase,ite_eq_left hc])]
    simp only [extra,purchase,hc,↓reduceIte,gain]
    split
    next h => rw [max_eq_right (sub_nonneg.mpr h.le)]
    next h => rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),sub_self]
  rw [purchase,ite_eq_right hc] at he ⊢
  rw [peaks_same M f d _ _ he,extra,sub_self,max_eq_left (sub_nonpos.mpr (hd _)),add_zero]

theorem peakIntegral_plan (hd : ∀ i, 0 ≤ d i) (z : Seeds n) (r : List (Slot n))
    (hr : r.Pairwise (earlier z)) :
    peakIntegral M f d (marks z r) =
      accumulated M f d z (∅,∅) (r.filter (keep z z)) := by
  induction r using List.reverseRecOn with
  | nil => simp [peakIntegral,peaks,marks,accumulated]
  | append_singleton l a ih =>
    have hp := ih (List.pairwise_append.mp hr).1
    have hl := growing_marks z _ hr
    have he : marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] :=
      List.map_append
    rw [he] at hl ⊢
    rw [List.filter_append]
    by_cases ha : a.1 ∈ shown z (time z a)
    · have hk : keep z z a = true := decide_eq_true ha
      have hq : runList M f (marks z l) = (l.filter (keep z z)).foldl (step M f z) (∅,∅) :=
        run_view M f (agrees_self z) l
      rw [peakIntegral_step M f d hd ha hl,hp,hq,split_extra]
      simp [hk,accumulated,step]
    have hk : ¬ keep z z a = true := fun h => ha (of_decide_eq_true h)
    have hu : runList M f (marks z l ++ [(shown z (time z a),a.1)]) =
        runList M f (marks z l) := by
      rw [run_snoc]
      simp [serve,ha]
    rw [peaks_same M f d _ _ hu,hp]
    simp [hk]

theorem peakIntegral_eq (hd : ∀ i, 0 ≤ d i) (s : ℝ) {z : Seeds n} (hz : Fresh z) :
    peakIntegral M f d (record s z) = excess M f d s z := by
  rw [record,peakIntegral_plan M f d hd z _ (plan_order s z),schedule_filter hz (agrees_self z)]
  rfl

theorem paid_height (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    (∫ v, paid M f (exteriors f d v) s) = N M f d s := by
  have he := band_swap f d hd
    (g:=fun b z => ((buyers b.1 (atTime M f s z)).card : ℝ))
    (fun z => by rw [atTime,buyers_eq,blank_peaks]; simp) (fun b => paid_int M f b.1 s)
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards [fresh] with z hz
  simp only [atTime,buyers_eq,bands]
  exact peakIntegral_eq M f d hd s hz

end
end Secretary.General.Forecast.Rings
