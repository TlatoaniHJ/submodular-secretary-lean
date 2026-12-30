import Secretary.RingLedger

/-! The fixed-horizon comparison and all sixteen checkpoint rows for
the Poisson replay. Only the actual bands of the objective receive
nonzero weight. -/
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

theorem pool_empty (s t : ℝ) (z : Seeds n) :
    poolRank M blank.1 blank.2 (runList M f (record s z)) (shown z t) = 0 := by
  have hl : Growing (record s z) := growing_marks z _ (plan_order s z)
  have hi := (run_valid M f hl (T:=univ) (fun _ _ => Finset.subset_univ _)).1.2
  simp [poolRank,pool,blank,Payments.independent_rank M _ hi]

theorem pool_blank (s t : ℝ) : poolMean M f blank.1 blank.2 s t = 0 := by
  simp [poolMean,pool_empty]

theorem pool_height (hd : ∀ i, 0 ≤ d i) (t : ℝ) :
    speed t * aggregate f d (fun B => poolMean M f B.1 B.2 t t) = nomineeRate M f 0 t := by
  have he := band_swap f d hd (g:=fun B z => poolRank M B.1 B.2
    (runList M f (record t z)) (shown z t)) (pool_empty M f t t)
    (fun b => sample_int M f (poolRank M b.1 b.2) t t)
  rw [← aggregate_eq f d hd _ (pool_blank M f t t),nomineeRate]
  refine congrArg (speed t * ·) (he.trans (integral_congr_ae ?_))
  filter_upwards [fresh] with z hz
  obtain ⟨hq,hs⟩ := replay_valid M f t z
  simp only [bands,replay_record M f hz,poolRank_eq M f d hd _ hq]
  have hb := area_bounds M f 0 hq hs (fun _ => le_rfl)
  exact le_antisymm hb.2 hb.1

theorem aggregate_mono (F K : Bands n → ℝ) (h : ∀ v, F (bands f d v) ≤ K (bands f d v)) :
    aggregate f d F ≤ aggregate f d K := by
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : ∃ v, bands f d v = b
  · obtain ⟨v,rfl⟩ := hb
    exact mul_le_mul_of_nonneg_left (h v) (weight_nonneg f d _)
  push Not at hb
  simp [weightOf,selectBand,hb]

variable {f d} {O : Items n} {t : ℝ}

theorem price_height (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (h : start ≤ t) (ht : t ≤ 1) :
    aggregate f d (fun B => ∫ s in start..t, ownerPrice M f B.2 t s) =
      ∫ s in start..t, speed s * factor s * balance M f d s t := by
  have hi := grouped_int f d (g:=fun B => ownerPrice M f B.2 t)
    (fun b => (ownerPrice_int M f b.2 t).mono_set (on_tail le_rfl h ht))
  rw [← hi.2]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le h] at hs
  dsimp only
  rw [← owner_height M hn hf hd hs.1 hs.2]
  simp only [grouped,aggregate,ownerPrice,slopeFactor,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem per_horizon (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (ho : M.indep O = true) : PerHorizon M f d := by
  intro u t hu h ht
  have ht' : t ≤ 1 := ht.trans (by norm_num)
  rw [← pool_height M f d hd.nonneg t,← owner_height M hn hf hd h le_rfl,
    ← price_height M hn hf hd h ht']
  refine (aggregate_mono f d (fun B => outer M f B.1 B.2 u t)
    (fun B => speed t * poolMean M f B.1 B.2 t t - speed t * ownerMean M f B.2 t t +
      speed t * invFactor t * ∫ s in start..t, ownerPrice M f B.2 t s)
    (fun v => band_horizon M f _ _ (band_conditions M hf hd ho v) hu h ht')).trans_eq ?_
  simp only [aggregate,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem payments_bound (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) : PaymentsBound M f d :=
  payments_of_horizon M hn hp hf hd ho (per_horizon M hn hf hd ho.1)

theorem comparisons (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    Comparisons (profile M f O d) (f O) :=
  comparisons_of_horizon M hn hp hf hd ho (per_horizon M hn hf hd ho.1)

theorem estimates_of_forecasts (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (hfc : ∀ᵐ t ∂window, Forecasts (profile M f O d) (f O) t) :
    Estimates M f O d :=
  ⟨comparisons M hn hp hf hd ho,hfc⟩

end
end Secretary.General.Forecast.Rings
