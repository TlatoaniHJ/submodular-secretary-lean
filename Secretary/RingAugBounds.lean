import Secretary.RingAugTerminal

/-! Mean inequalities for the two exterior corrections. The retained
correction is used from the start and the actual one on each final interval. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ} {s t : ℝ} {z : Seeds n}

theorem aug_actual (hd : ∀ i, 0 ≤ d i) (s t : ℝ) (hz : Fresh z) :
    augCorr M f O d false (record s z) (shown z t) (options O s t z) =
      excess M f d s z + area M f d (shown z t) (replay M f s z) := by
  have hv := replay_valid M f s z
  simp only [augCorr,correction,Bool.false_eq_true,↓reduceIte,observed,replay_record M f hz,
    scanned_rank M f d _ _ _ hv.1.2]
  rw [integral_add (peaks_int M f d hd _) (rank_int_any M f d hv.1 hd _),
    ← peakIntegral_eq M f d hd s hz]
  rfl

theorem aug_mean_aux (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) (b : Bool)
    {X Y : Seeds n → ℝ} (hx : Integrable X (joint n)) (hy : Integrable Y (joint n))
    (hl : ∀ z, Fresh z → X z ≤ augValue M f O d s t z -
      augCorr M f O d b (record s z) (shown z t) (options O s t z))
    (hr : ∀ z, Fresh z → Y z ≤ augCorr M f O d b (record t z) (shown z t) (options O t t z)) :
    (∫ z, X z ∂joint n) ≤ augMean M f O d t t - (∫ z, Y z ∂joint n) +
      (∫ y in s..t, speed y * augMean M f O d t y) + ∫ y in s..t, orderedLossRate M f O d y t := by
  have ht' : t ∈ Icc start 1 := ⟨hs.trans h,ht⟩
  have hi := augValue_int M f O d t t
  have hj := heightSpend_int M f O d (afterDate_weight s t)
  have hk := orderedSpend_int M f O d (afterDate_weight s t)
  have hv := height_losses M hf hd ht' (afterDate_weight s t)
  rw [afterDate_integral hs h] at hv
  rw [← afterDate_integral hs h (fun y => orderedLossRate M f O d y t),
    ← orderedSpend_mean M f O d ht' (afterDate_weight s t)]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl hv) le_rfl)
  unfold augMean
  rw [← integral_sub' hi hy,← integral_add (hi.sub hy) hj,← integral_add ((hi.sub hy).fun_add hj) hk]
  refine integral_mono_ae hx (((hi.sub hy).fun_add hj).fun_add hk) ?_
  filter_upwards [fresh] with z hz
  exact (hl z hz).trans ((aug_path M hf hd ho hz hs h ht b).trans
    (add_le_add (add_le_add (sub_le_sub le_rfl (hr z hz)) le_rfl) le_rfl))

theorem aug_final_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (ho : M.indep O = true) (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    augMean M f O d t s - horizon t * Phi M f d s ≤
      augMean M f O d t t - (N M f d t + R M f d t) +
      (∫ y in s..t, speed y * augMean M f O d t y) + ∫ y in s..t, orderedLossRate M f O d y t := by
  have hi := augValue_int M f O d s t
  have hj := excess_int M hn hf hd s
  have hk := actual_int M f d s t
  have hu := excess_int M hn hf hd t
  have hv := area_int M f d t
  apply le_trans (sub_le_sub le_rfl (actual_bound M hn hf hd hs h))
  rw [actual,augMean,augMean,N,N,R,← integral_add hj hk,← integral_add hu hv,
    ← integral_sub' hi (hj.fun_add hk)]
  apply aug_mean_aux M hf hd ho hs h ht false (hi.sub (hj.fun_add hk)) (hu.fun_add hv)
  · intro z hz
    rw [aug_actual M hd.nonneg s t hz]
    exact le_rfl
  intro z hz
  rw [aug_actual M hd.nonneg t t hz]

theorem aug_start_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (ho : M.indep O = true) (ht : t ∈ Icc start 1) :
    orderedMean M f O d t start ≤
      augMean M f O d t t - (1 - horizon t) * (N M f d t + R M f d t) +
      (∫ y in start..t, speed y * augMean M f O d t y) +
        ∫ y in start..t, orderedLossRate M f O d y t := by
  refine le_trans ?_ (add_le_add (add_le_add (sub_le_sub le_rfl
    (jointArea_bound M hn hf hd ho ht.1)) le_rfl) le_rfl)
  refine aug_mean_aux M hf hd ho le_rfl ht.1 ht.2 true
    (orderedValue_int M f O d start t) (jointArea_int M f d hd.nonneg t)
    (fun z _ => ?_) (fun z _ => aug_terminal M hf hd ho t z)
  rw [initial_value M hf hd ho]
  simp only [initialWeight,orderedAt,augValue,replay,record,plan,schedule_start,marks,
    List.map_nil,List.foldl_nil,aug_initial M hf hd ho,le_refl]

end
end Secretary.General.Forecast.Rings
