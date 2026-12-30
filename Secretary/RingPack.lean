import Secretary.RingCapped

/-! Comparison for arbitrary feasible weighted selections, including
random ones which may depend on the entire clock realization. -/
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

def capValue (q : State n) (T : Items n) :=
  ∫ v, ((scanned M (owners f d v) q T).card : ℝ)

theorem capValue_int (s t : ℝ) :
    Integrable (fun z => capValue M f d (runList M f (record s z)) (shown z t)) (joint n) :=
  sample_int M f (capValue M f d) s t

theorem capValue_mean (hd : ∀ i, 0 ≤ d i) (s t : ℝ) :
    capRank M f d s t =
      ∫ z, capValue M f d (runList M f (record s z)) (shown z t) ∂joint n :=
  band_swap f d hd
    (g:=fun B z => ((scanned M B.2 (runList M f (record s z)) (shown z t)).card : ℝ))
    (fun _ => by simp [scanned,Payments.Track.counted,eligible,blank])
    (fun b => sample_int M f (fun q T => ((scanned M b.2 q T).card : ℝ)) s t)

def capTest (q : State n) (K : Items n) (v : ℝ) :=
  K.filter fun i => v ∈ Ioc 0 (capped f d q i)

theorem capTest_sum (hd : ∀ i, 0 ≤ d i) (q : State n) (K : Items n) :
    Integrable (fun v => ((capTest f d q K v).card : ℝ)) volume ∧
      (∫ v, ((capTest f d q K v).card : ℝ)) = ∑ i ∈ K, capped f d q i := by
  have hi (i : Fin n) : Integrable ((Ioc 0 (capped f d q i)).indicator
      (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
  have he (v : ℝ) : ((capTest f d q K v).card : ℝ) =
      ∑ i ∈ K, (Ioc 0 (capped f d q i)).indicator (fun _ => (1:ℝ)) v := by
    simp only [Set.indicator,Finset.sum_boole,capTest]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha : 0 ≤ capped f d q i := le_min (hd i) (le_max_left _ _)
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,Real.volume_real_Ioc,
    sub_zero,max_eq_left ha]

variable {q : State n} {K T : Items n}

theorem capTest_le (hs : K ⊆ T \ q.1) (hi : M.indep (q.1 ∪ K) = true) (v : ℝ) :
    (capTest f d q K v).card ≤ (scanned M (owners f d v) q T).card := by
  have hh : capTest f d q K v ⊆ K := Finset.filter_subset _ _
  have ha : capTest f d q K v ⊆ eligible (owners f d v) q T := by
    intro i h
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp (hs (hh h))
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp h).2⟩,hn⟩,ht⟩
  have hd : Disjoint q.1 (capTest f d q K v) :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hs (hh hy))).2 hx
  have h0 := M.hereditary Finset.subset_union_left hi
  have h1 := M.hereditary (Finset.union_subset_union (Finset.Subset.refl q.1) hh) hi
  have h2 := M.rank_lower _ _ h1 (Finset.union_subset_union (Finset.Subset.refl q.1) ha)
  rw [Finset.card_union_of_disjoint hd,← scanned_size,Payments.independent_rank M _ h0] at h2
  omega

theorem capValue_bound (hd : ∀ i, 0 ≤ d i)
    (hs : K ⊆ T \ q.1) (hi : M.indep (q.1 ∪ K) = true) :
    ∑ i ∈ K, capped f d q i ≤ capValue M f d q T := by
  have he := capTest_sum f d hd q K
  have hb := band_int f d hd (g:=fun B => ((scanned M B.2 q T).card : ℝ))
    (by simp [scanned,Payments.Track.counted,eligible,blank])
  rw [← he.2]
  exact integral_mono he.1 hb (fun v => Nat.cast_le.mpr (capTest_le M f d hs hi v))

/-- The comparison permits any measurable choice of a feasible
extension, with weights dominated by the capped scores on that choice. -/
theorem selection_bound (hd : ∀ i, 0 ≤ d i) (s t : ℝ)
    (K : Seeds n → Items n) (w : Seeds n → Fin n → ℝ)
    (hw : Integrable (fun z => ∑ i ∈ K z, w z i) (joint n))
    (hk : ∀ᵐ z ∂joint n, K z ⊆ shown z t \ (replay M f s z).1 ∧
      M.indep ((replay M f s z).1 ∪ K z) = true ∧
      ∀ i ∈ K z, w z i ≤ score M f d s i z) :
    (∫ z, ∑ i ∈ K z, w z i ∂joint n) ≤ capRank M f d s t := by
  rw [capValue_mean M f d hd]
  apply integral_mono_ae hw (capValue_int M f d s t)
  filter_upwards [fresh,hk] with z hz h
  rw [replay_record M f hz]
  exact (Finset.sum_le_sum h.2.2).trans (capValue_bound M f d hd h.1 h.2.1)

variable {f}

/-- Includes the diagonal forecast comparison at t = s, and the
two-time estimate for the post-switch charge at parameter zero. -/
theorem forecast_selection (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) :
    ∀ᵐ s ∂window, ∀ t, s ≤ t →
      ∀ (K : Seeds n → Items n) (w : Seeds n → Fin n → ℝ),
      Integrable (fun z => ∑ i ∈ K z, w z i) (joint n) →
      (∀ᵐ z ∂joint n, K z ⊆ shown z t \ (replay M f s z).1 ∧
        M.indep ((replay M f s z).1 ∪ K z) = true ∧
        ∀ i ∈ K z, w z i ≤ score M f d s i z) →
      speed t * (∫ z, ∑ i ∈ K z, w z i ∂joint n) ≤
        deriv (G M f) s + (speed s - speed t) * (G M f s - N M f d s) := by
  filter_upwards [interior,gains M f d hn hf hd] with s hs hg
  intro t h K w hi hk
  rw [hg.1]
  exact (mul_le_mul_of_nonneg_left (selection_bound M f d hd s t K w hi hk)
    (speed_positive (hs.1.le.trans h)).le).trans (capped_growth M d hn hf hd hs.1.le h)

end
end Secretary.General.Forecast.Rings
