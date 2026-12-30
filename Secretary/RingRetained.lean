import Secretary.RingProbe

/-! The two-horizon debit estimate for retained rank, mg:lem:debits (b). -/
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

def paid (s : ℝ) := ∫ z, ((buyers H (atTime M f s z)).card : ℝ) ∂joint n

def jointMean (s u t : ℝ) :=
  ∫ z, jointRank M H G (atTime M f s z) (shown z u) (shown z t) ∂joint n

def paidRank (s t : ℝ) := ∫ z, buyerRank M H G (atTime M f s z) (shown z t) ∂joint n

theorem paid_int (s : ℝ) :
    Integrable (fun z => ((buyers H (atTime M f s z)).card : ℝ)) (joint n) :=
  width_int M f (fun q _ => buyers H q) s

theorem paidRank_int (s t : ℝ) :
    Integrable (fun z => buyerRank M H G (atTime M f s z) (shown z t)) (joint n) :=
  residualRank_int M f (retained M G) (fun q _ => buyers H q) s t

theorem jointMean_int (s u t : ℝ) :
    Integrable (fun z => jointRank M H G (atTime M f s z) (shown z u) (shown z t)) (joint n) := by
  let g := fun (q : Snapshot n) (S T : Items n) => (retained M G q,barred M H q S,T)
  have he : Measurable (fun z => g (atTime M f s z) (shown z u) (shown z t)) :=
    along (f:=fun z T => g (atTime M f s z) (shown z u) T)
      (shown_meas (t:=fun _ => t) measurable_const) fun T =>
        along (f:=fun z S => g (atTime M f s z) S T)
          (shown_meas (t:=fun _ => u) measurable_const) fun S =>
            (measurable_of_countable (fun q => g q S T)).comp (atTime_meas M f s)
  exact finite_int (a:=fun z => g (atTime M f s z) (shown z u) (shown z t))
    (fun p : Items n × Items n × Items n => contracted M p.1 p.2.1 p.2.2) he

theorem buyers_admissible (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (s : ℝ) :
    Admissible M f (retained M G) (fun q _ => buyers H q) s := by
  filter_upwards with z
  have hl : Growing (record s z) := growing_marks z _ (plan_order s z)
  have hv := (run_valid M f hl (T:=univ) (fun _ _ => Finset.subset_univ _)).1.2
  have hp : retained M G (atTime M f s z) ⊆ G ∅ := Finset.filter_subset _ _
  have hb : buyers H (atTime M f s z) = peaks M f H (record s z) := buyers_eq M f H _
  refine ⟨M.hereditary hp hg,M.hereditary (Finset.union_subset Finset.inter_subset_right ?_) hv,
    hd.mono (Finset.inter_subset_left.trans hp) ?_⟩
  · rw [hb]
    exact peaks_bought M f H _
  rw [hb]
  exact peaks_high M f H hh _

variable {s t : ℝ}

theorem paidRank_bound (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hs : start ≤ s) (hst : s ≤ t) :
    (1 - horizon t) * paid M f H s ≤ paidRank M f H G s t :=
  late_owners M f (retained M G) (fun q _ => buyers H q) (fun _ _ _ _ => rfl)
    (buyers_admissible M f H G hh hg hd s) hs hst

theorem pivot_early_mean (hs : start ≤ s) (hst : s ≤ t) :
    horizon s * pivotSum M f H G s t + paidRank M f H G s t ≤
      jointMean M f H G s s t + paid M f H s := by
  have hi := probeCount_int M f H G s t s
  have hj := paidRank_int M f H G s t
  have hu := jointMean_int M f H G s s t
  have hv := paid_int M f H s
  rw [← probeCount_mean M f H G s t s hs,paidRank,jointMean,paid,
    ← integral_add hi hj,← integral_add hu hv]
  apply integral_mono (hi.add hj) (hu.add hv)
  intro z
  exact probed_bound M f H G (l:=record s z)
    (growing_marks z _ (plan_order s z)) (shown_mono z hst)

theorem pivot_growth_mean (hs : start ≤ s) (hst : s ≤ t) :
    jointMean M f H G s t t + horizon s * pivotSum M f H G s t ≤
      jointMean M f H G s s t + horizon t * pivotSum M f H G s t := by
  have hi := jointMean_int M f H G s
  have hj := probeCount_int M f H G s t
  rw [← probeCount_mean M f H G s t s hs,← probeCount_mean M f H G s t t (hs.trans hst),
    jointMean,jointMean,← integral_add (hi t t) (hj s),← integral_add (hi s t) (hj t)]
  apply integral_mono_ae ((hi t t).add (hj s)) ((hi s t).add (hj t))
  filter_upwards [fresh] with z hz
  exact probed_growth M f H G (l:=record s z)
    (growing_marks z _ (plan_order s z)) (shown_mono z hst) (atTime_visible M f s hz)

/-- The retained-rank estimate at any pair of nested horizons. -/
theorem joint_debit (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hs : start ≤ s) (hst : s ≤ t) :
    jointMean M f H G s t t ≤ horizon t / horizon s * jointMean M f H G s s t +
      (horizon t / horizon s - 1) * horizon t * paid M f H s := by
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs).1
  have hb := pivot_early_mean M f H G hs hst
  have hc := paidRank_bound M f H G hh hg hd hs hst
  have he : horizon s * pivotSum M f H G s t ≤ jointMean M f H G s s t +
      horizon t * paid M f H s := by linarith only [hb,hc]
  have hu := pivot_growth_mean M f H G hs hst
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hp.le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (horizon_mono hst))]

/-- mg:lem:debits (b) for capped owners and exterior scores. -/
theorem retained_debit (d : Fin n → ℝ) (u : ℝ) (hf : Submodular f)
    (hg : M.indep (owners f d u ∅) = true) (hs : start ≤ s) (hst : s ≤ t) :
    jointMean M f (exteriors f d u) (owners f d u) s t t ≤
      horizon t / horizon s * jointMean M f (exteriors f d u) (owners f d u) s s t +
      (horizon t / horizon s - 1) * horizon t * paid M f (exteriors f d u) s := by
  refine joint_debit M f _ _ ?_ hg ?_ hs hst
  · intro A B h i hi
    obtain ⟨hm,hl,hu⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,hl,hu.trans (gain_mono hf h i)⟩
  apply Finset.disjoint_left.mpr
  intro i hi he
  exact (Finset.mem_filter.mp he).2.1.not_ge
    ((Finset.mem_filter.mp hi).2.2.trans (min_le_left _ _))

end
end Secretary.General.Forecast.Rings
