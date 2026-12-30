import Secretary.RingAugStep
import Secretary.RingActual

/-! Height integrability and the contraction budget for ordered forecasts. -/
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

variable (O : Items n) (d : Fin n → ℝ)

def augWorth (q : State n) (T U : Items n) :=
  ∫ v, poolRank M (exteriors f d v) (orderedLayer f O d U v) q T

def heightFee : Assessment n := fun c q S T U =>
  ∫ v, toll M f (exteriors f d v) (orderedLayer f O d U v) q S T c

def augCorr (b : Bool) (l : Record n) (T U : Items n) :=
  ∫ v, correction M f (exteriors f d v) (owners f d v) b l T
    (live M f (orderedLayer f O d U v) l T)

variable {f O d} {q : State n} {S : Items n}

theorem aug_int (hf : Submodular f) (hd : Caps f O d) (U : Items n)
    {g : Bands n → (Items n → Items n) → ℝ} (hg : g blank (fun _ => ∅) = 0) :
    Integrable (fun v => g (bands f d v) (orderedLayer f O d U v)) volume := by
  have hm : Measurable (orderedLayer f O d U) := by
    apply Measurable.of_eval
    intro A
    rw [measurable_finset_iff]
    intro i
    by_cases hi : i ∈ O
    · simp only [orderedLayer,above,Finset.mem_filter,hi,true_and]
      exact measurableSet_setOfPred.mp measurableSet_Ioc
    simp [orderedLayer,above,hi]
  have ht := (measurable_of_countable (Function.uncurry g)).comp
    ((bands_meas f d).prodMk hm)
  let K := ∑ B, ‖Function.uncurry g B‖
  have hi : IntegrableOn (fun _ => K) (Ioc 0 (ceiling f)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ((integrable_indicator_iff measurableSet_Ioc).mpr hi).mono' ht.aestronglyMeasurable ?_
  filter_upwards with v
  by_cases hv : v ∈ Ioc 0 (ceiling f)
  · rw [Set.indicator_of_mem hv]
    exact Finset.single_le_sum (f:=fun B => ‖Function.uncurry g B‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (bands f d v,orderedLayer f O d U v))
  have h := bands_off f d hd.nonneg hv
  have he : orderedLayer f O d U v = (fun _ => ∅) := by
    funext A
    have hs : orderedLayer f O d U v A ⊆ (bands f d v).2 A := orderedLayer_sub hf hd U v A
    rw [h] at hs
    exact Finset.subset_empty.mp hs
  simp [Set.indicator_of_notMem hv,h,he,hg]

theorem empty_pool (hq : Valid M q) (T : Items n) :
    poolRank M blank.1 blank.2 q T = 0 := by
  simp [poolRank,pool,blank,Payments.independent_rank M _ hq.2]

theorem augWorth_int (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q) (T U : Items n) :
    Integrable (fun v => poolRank M (exteriors f d v) (orderedLayer f O d U v) q T) volume :=
  aug_int hf hd U (g:=fun b J => poolRank M b.1 J q T) (empty_pool M hq T)

theorem augCorr_int (hf : Submodular f) (hd : Caps f O d) (b : Bool) (l : Record n)
    (T U : Items n) :
    Integrable (fun v => correction M f (exteriors f d v) (owners f d v) b l T
      (live M f (orderedLayer f O d U v) l T)) volume := by
  refine aug_int hf hd U (g:=fun B J => correction M f B.1 B.2 b l T (live M f J l T)) ?_
  cases b
  · exact blank_observed M f l T
  rw [correction,ite_eq_left rfl,barred_eq,unbought,blank_peaks]
  simp [held,locked,stored,live,retained,blank,Payments.independent_rank M _ M.empty]

variable (f) in
theorem toll_pos (H J : Items n → Items n) (q : State n) (S T : Items n) (c : Fin n) :
    0 ≤ toll M f H J q S T c := by
  unfold toll
  split <;> simp

theorem heightFee_int (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (T U : Items n) (c : Fin n) :
    Integrable (fun v => toll M f (exteriors f d v) (orderedLayer f O d U v) q S T c) volume := by
  refine aug_int hf hd U (g:=fun B J => toll M f B.1 J q S T c) ?_
  have h := toll_sum M f blank.1 blank.2 hq hs T
  rw [empty_pool M hq] at h
  exact le_antisymm ((Finset.single_le_sum (f:=toll M f blank.1 blank.2 q S T)
    (fun i _ => toll_pos M f _ _ _ _ _ i) (Finset.mem_univ c)).trans h) (toll_pos M f _ _ _ _ _ _)

theorem heightFee_sum (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ S) (T U : Items n) :
    ∑ i, heightFee M f O d i q S T U ≤ augWorth M f O d q T U := by
  have hi := fun i (_ : i ∈ Finset.univ) => heightFee_int M hf hd hq hs T U i
  unfold heightFee augWorth
  rw [← integral_finsetSum _ hi]
  exact integral_mono (integrable_finsetSum _ hi) (augWorth_int M hf hd hq T U)
    (fun v => toll_sum M f _ _ hq hs T)

theorem augWorth_le (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (T U : Items n) : augWorth M f O d q T U ≤ area M f 0 T q := by
  refine integral_mono (augWorth_int M hf hd hq T U)
    (rank_int_any M f 0 hq (fun _ => le_rfl) T) fun v => ?_
  simp only [← poolRank_eq M f d hd.nonneg v hq T,poolRank]
  refine sub_le_sub ?_ le_rfl
  exact Nat.cast_le.mpr (M.rank_mono
    (Finset.union_subset_union (Finset.Subset.refl q.1)
      (pool_sub _ _ _ (q:=q) (T:=T) (orderedLayer_sub hf hd U v q.2))))

theorem aug_initial (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (T U : Items n) :
    augWorth M f O d (∅,∅) T U - augCorr M f O d true [] T U =
      ∑ i ∈ O ∩ T, orderedWeight f O d U ∅ i := by
  have hq : Valid M (∅,∅) := ⟨Finset.Subset.rfl,M.empty⟩
  rw [augWorth,augCorr,← integral_sub (augWorth_int M hf hd hq T U)
    (augCorr_int M hf hd true [] T U),← (above_integral (O ∩ T) (orderedWeight f O d U ∅)
      (fun i => (ordered_range hf hd U ∅ i).1)).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have he : orderedLayer f O d U v ∅ ∩ T = above (O ∩ T) (orderedWeight f O d U ∅) v := by
    ext i
    simp [orderedLayer,above,and_right_comm]
  dsimp only
  rw [← he]
  simp only [poolRank,pool,Finset.empty_union,Finset.card_empty,Nat.cast_zero,sub_zero,
    Finset.union_inter_distrib_right,live,runList,List.foldl_nil]
  rw [Finset.union_comm]
  exact correction_initial M f _ _ (initial_owners M f hd ho v) T _

end
end Secretary.General.Forecast.Rings
