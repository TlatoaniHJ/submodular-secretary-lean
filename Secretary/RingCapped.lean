import Secretary.RingClosure

/-! Integrate the capped debit over heights to control future owner
rank by the current nominee rate and the already purchased caps. -/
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

def freeMean (H : Items n → Items n) (s t : ℝ) :=
  ∫ z, ((scanned M H (runList M f (record s z)) (shown z t)).card : ℝ) ∂joint n

def capRank (s t : ℝ) := ∫ v, freeMean M f (owners f d v) s t

theorem level_split (H : Items n → Items n) (s t : ℝ) :
    level M f H s t = paid M f H s + freeMean M f H s t := by
  have hi : Integrable (fun z => ((peaks M f H (record s z)).card : ℝ)) (joint n) :=
    finite_int (a:=fun z => peaks M f H (record s z)) (fun T => (T.card : ℝ))
      ((measurable_of_countable (peaks M f H)).comp (record_meas s))
  have hj := sample_int M f (fun q T => ((scanned M H q T).card : ℝ)) s t
  simp only [level,observed,paid,atTime,buyers_eq,integral_add hi hj,freeMean]

theorem paid_partition (hd : ∀ i, 0 ≤ d i) (s v : ℝ) :
    paid M f (owners f d v) s = paid M f (exteriors f 0 v) s - paid M f (exteriors f d v) s := by
  rw [paid,paid,paid,← integral_sub (paid_int M f _ s) (paid_int M f _ s)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [atTime,buyers_eq]
  exact eq_sub_of_add_eq (by exact_mod_cast peaks_partition M f d hd v (record s z))

theorem free_blank (s t : ℝ) : freeMean M f blank.1 s t = 0 := by
  have h := level_split M f blank.1 s t
  rw [blank_level,blank_paid,zero_add] at h
  exact h.symm

theorem free_int (hd : ∀ i, 0 ≤ d i) (s t : ℝ) :
    Integrable (fun v => freeMean M f (owners f d v) s t) volume :=
  band_int f d hd (g:=fun B => freeMean M f B.2 s t) (free_blank M f s t)

theorem capped_level (hn : Normalized f) (hd : ∀ i, 0 ≤ d i) (s t : ℝ) :
    (∫ v, level M f (owners f d v) s t) = (G M f s - N M f d s) + capRank M f d s t := by
  have hi (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
      Integrable (fun v => paid M f (exteriors f c v) s) volume :=
    band_int f c hc (g:=fun b => paid M f b.1 s) (blank_paid M f s)
  have h0 : ∀ i, 0 ≤ (0 : Fin n → ℝ) i := fun _ => le_rfl
  simp_rw [level_split,paid_partition M f d hd]
  rw [integral_add ((hi 0 h0).sub' (hi d hd)) (free_int M f d hd s t),
    integral_sub (hi 0 h0) (hi d hd),paid_height M f 0 h0,paid_height M f d hd,G_as_N M f hn]
  rfl

theorem free_bound (H G : Items n → Items n) (s t : ℝ) :
    freeMean M f G s t ≤ poolMean M f H G s t := by
  refine integral_mono (sample_int M f (fun q T => ((scanned M G q T).card : ℝ)) s t)
    (sample_int M f (poolRank M H G) s t) ?_
  intro z
  have h : eligible G (runList M f (record s z)) (shown z t) ⊆
      pool H G (runList M f (record s z)) (shown z t) :=
    Finset.inter_subset_inter (Finset.sdiff_subset.trans Finset.subset_union_right) Finset.Subset.rfl
  have hl : Growing (record s z) := growing_marks z _ (plan_order s z)
  have hi := (run_valid M f hl (T:=univ) (fun _ _ => Finset.subset_univ _)).1.2
  change ((scanned M G (runList M f (record s z)) (shown z t)).card : ℝ) ≤
    poolRank M H G (runList M f (record s z)) (shown z t)
  rw [poolRank,le_sub_iff_add_le]
  have he := scanned_size M G (runList M f (record s z)) (shown z t)
  rw [Payments.independent_rank M _ hi] at he
  exact_mod_cast he.trans_le (M.rank_mono (Finset.union_subset_union Finset.Subset.rfl h))

variable {s t : ℝ}

theorem capped_diagonal (hd : ∀ i, 0 ≤ d i) (hs : start ≤ s) :
    speed s * capRank M f d s s ≤ nomineeRate M f 0 s := by
  rw [← pool_height M f d hd,capRank,← aggregate_eq f d hd _ (pool_blank M f s s)]
  have hi := band_int f d hd (g:=fun b => poolMean M f b.1 b.2 s s) (pool_blank M f s s)
  exact mul_le_mul_of_nonneg_left (integral_mono (free_int M f d hd s s) hi
    (fun _ => free_bound M f _ _ s s)) (speed_positive hs).le

variable {f}

theorem capped_growth (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hs : start ≤ s) (h : s ≤ t) :
    speed t * capRank M f d s t ≤
      nomineeRate M f 0 s + (speed s - speed t) * (G M f s - N M f d s) := by
  have hi (y : ℝ) : Integrable (fun v => level M f (owners f d v) s y) volume :=
    band_int f d hd (g:=fun b => level M f b.2 s y) (blank_level M f _ _)
  have he := integral_mono (hi t) ((hi s).const_mul (horizon t / horizon s))
    (fun v => capped_debit M d hf v hs h)
  rw [integral_const_mul,capped_level M f d hn hd,capped_level M f d hn hd] at he
  have hu := mul_le_mul_of_nonneg_left he (speed_positive (hs.trans h)).le
  have ht : 0 < horizon t := start_lt.1.trans_le (hor_range (hs.trans h)).1
  rw [← mul_assoc,show speed t * (horizon t / horizon s) = speed s by
    rw [speed,← mul_div_assoc,inv_mul_cancel₀ ht.ne',one_div]; rfl] at hu
  linarith only [hu,capped_diagonal M f d hd hs]

end
end Secretary.General.Forecast.Rings
