import Secretary.RingDiagonal
import Secretary.CheckpointCombine

/-! Integrability in the later horizon and the checkpoint bound on gamma. -/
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

variable (H G : Items n → Items n)

theorem level_mono (s : ℝ) : Monotone (level M f H s) := by
  intro t u ht
  apply integral_mono (observed_int M f H s t) (observed_int M f H s u)
  intro z
  refine add_le_add le_rfl (Nat.cast_le.mpr ?_)
  let q := runList M f (record s z)
  have hh : eligible H q (shown z t) ⊆ eligible H q (shown z u) :=
    Finset.inter_subset_inter Finset.Subset.rfl (shown_mono z ht)
  apply Nat.le_of_add_le_add_right (b:=M.rank q.1)
  rw [scanned_size,scanned_size]
  exact M.rank_mono (Finset.union_subset_union Finset.Subset.rfl hh)

def meanRank (F : Snapshot n → Items n → Items n) (s t : ℝ) :=
  ∫ z, (M.rank (F (atTime M f s z) (shown z t)) : ℝ) ∂joint n

theorem meanRank_int (F : Snapshot n → Items n → Items n) (s t : ℝ) :
    Integrable (fun z => (M.rank (F (atTime M f s z) (shown z t)) : ℝ)) (joint n) :=
  finite_int (fun S : Items n => (M.rank S : ℝ)) (measured M f (fun q _ T => F q T) s t)

theorem meanRank_mono (F : Snapshot n → Items n → Items n) (s : ℝ)
    (hm : ∀ q, Monotone (F q)) : Monotone (meanRank M f F s) := by
  intro t u ht
  exact integral_mono (meanRank_int M f F s t) (meanRank_int M f F s u)
    (fun z => Nat.cast_le.mpr (M.rank_mono (hm _ (shown_mono z ht))))

theorem retained_int (s L : ℝ) :
    IntervalIntegrable (fun t => jointMean M f H G s t t) volume s L := by
  let A := fun (q : Snapshot n) (T : Items n) => retained M G q ∩ T
  let B := fun (q : Snapshot n) (T : Items n) => A q T ∪ barred M H q T
  have ha (q : Snapshot n) : Monotone (A q) :=
    fun _ _ h => Finset.inter_subset_inter Finset.Subset.rfl h
  have hb (q : Snapshot n) : Monotone (B q) := fun _ _ h =>
    Finset.union_subset_union (ha q h) (Finset.union_subset_union Finset.Subset.rfl
      (Finset.inter_subset_inter Finset.Subset.rfl h))
  have he : (fun t => jointMean M f H G s t t) =
      fun t => meanRank M f B s t - meanRank M f A s t := by
    funext t
    rw [meanRank,meanRank,← integral_sub (meanRank_int M f B s t) (meanRank_int M f A s t)]
    rfl
  rw [he]
  exact (meanRank_mono M f B s hb).intervalIntegrable.sub
    (meanRank_mono M f A s ha).intervalIntegrable

theorem factor_increasing : Monotone factor := by
  intro s t h
  have ha := start_lt.1
  have hb := ha.trans start_lt.2.1
  unfold factor
  split
  next hs =>
    split
    · exact div_le_div_of_nonneg_right h ha.le
    next ht =>
      have he := Real.one_le_exp_iff.mpr
        (div_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) hb.le)
      exact (div_le_div_of_nonneg_right hs ha.le).trans
        (le_mul_of_one_le_right (div_nonneg hb.le ha.le) he)
  next hs =>
    rw [ite_eq_right (show ¬ t ≤ freeze from fun ht => hs (h.trans ht))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hb.le))
      (div_nonneg hb.le ha.le)

variable {s L : ℝ}

theorem on_tail (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) : uIcc s L ⊆ region := by
  rw [uIcc_of_le h,region,uIcc_of_le span]
  exact Icc_subset_Icc hs hL

theorem gamma_le (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 3/4) :
    speed s * gammaL L s ≤ 1 := by
  have hh : L ≤ 1 := by linarith
  have hi := (inv_cont.mono (on_tail hs h hh)).intervalIntegrable (μ:=volume)
  have he : gammaL L s ≤ L - s := by
    rw [gammaL,tail,← intervalIntegral.integral_const_mul]
    have ht := intervalIntegral.integral_mono_on h (hi.const_mul (factor s))
      (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht => by
        rw [invFactor,← div_eq_mul_inv]
        exact (div_le_one (factor_gt (hs.trans ht.1))).mpr (factor_increasing ht.1))
    simpa using ht
  have hp := start_lt.1.trans_le (hor_range hs).1
  rw [speed,inv_mul_le_iff₀ hp,mul_one]
  refine he.trans (le_trans ?_ (hor_range hs).1)
  unfold start at *
  linarith

end
end Secretary.General.Forecast.Rings
