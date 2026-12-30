import Secretary.DetailBalance

/-! Differentiate the balance identity in the interior of each
time cell. All entries used in the first-stop update are polynomials
in time with constant denominators. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop
noncomputable section
variable {k : ℕ}
open Residual (unitBirth)

variable (d : Detail k) (p : Plan k)

theorem massPart_cont (j : Row k) (L : ℕ) (z : Entry k) :
    Continuous (fun t => massPart d j L t t z) := by
  have h (i : ℕ) : Continuous (fun t : ℝ => if d.v = 0 ∧ L ≤ i then (L:ℝ) else L - t) := by
    split <;> fun_prop
  cases z <;> unfold massPart <;> split_ifs <;>
    (try simp only [openingRate,protect,fill,hyp,binomial]) <;> fun_prop

variable {B : ℕ}

theorem detail_continuous (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    (i : Address k) :
    ContinuousOn (fun t => detailMean d p t i) (Icc (tick p.den B) (tick p.den (B+1))) := by
  have hab := (tick_bounds p ha hb).2.1
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
    (detail_regular d p i hk ha hb)
  rw [← uIcc_of_le hab] at hi
  have hh := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_le hab] at hh
  exact (continuousOn_const.add hh).congr (detail_balance d p i hk ha hb)

theorem detail_rhs_cont (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    (i : Address k) : ContinuousOn (detailRhs d p (p.row B) i)
      (Ioo (tick p.den B) (tick p.den (B+1))) := by
  have h0 := (cutoffTime_pos p).trans_le (tick_bounds p ha hb).1
  have hc (j : Address k) := (detail_continuous d p hk ha hb j).mono Ioo_subset_Icc_self
  apply ContinuousOn.div _ continuousOn_id (fun t ht => (h0.trans ht.1).ne')
  simp only [detailRate,detailDrift,detailIn,feed]
  have hm := (massPart_cont d (before i.1) (incoming (p.row B) i.1) i.2).continuousOn
    (s := Ioo (tick p.den B) (tick p.den (B+1)))
  fun_prop

theorem detail_derivative (hk : 0 < k) (ha : p.first ≤ B) (hb : B < p.den)
    (t : ℝ) (ht : t ∈ Ioo (tick p.den B) (tick p.den (B+1))) (i : Address k) :
    HasDerivAt (fun s => detailMean d p s i) (detailRhs d p (p.row B) i t) t := by
  have hab := (ht.1.trans ht.2).le
  have hc := detail_rhs_cont d p hk ha hb i
  have hi : IntervalIntegrable (detailRhs d p (p.row B) i) volume (tick p.den B) t := by
    apply (detail_regular d p i hk ha hb).mono_set
    rw [uIcc_of_le ht.1.le,uIcc_of_le hab]
    exact Icc_subset_Icc_right ht.2.le
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  exact (hd.const_add (detailMean d p (tick p.den B) i)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) (detail_balance d p i hk ha hb))

theorem detail_terminal (l : List Stop) (hl : l.length ≤ k) :
    (∑ j : Row k, detailRow d l 1 (j,finalGain k)) = scheduleRate l k d.u d.a d.v := by
  let j : Row k := ⟨l.length,Nat.lt_succ_of_le hl⟩
  rw [Finset.sum_eq_single j]
  · simp [detailRow,j,finalGain,detailColumn,Detail.start,refined_terminal]
  · intro z _ hz
    simp [detailRow,show z.val ≠ l.length from fun e => hz (Fin.ext e)]
  · simp

theorem planRate_eq :
    planRate p d.u d.a d.v = ∑ j : Row k, detailMean d p 1 (j,finalGain k) := by
  unfold planRate detailMean
  rw [← integral_finsetSum _ (fun j _ => detailMean_integrable d p 1 (j,finalGain k))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w =>
    (detail_terminal d _ (pathAt_valid p 1 w).1).symm

theorem detail_start {Q : ℕ} (hQ : 0 < Q) :
    detailMean d p (tick p.den p.first) = vector Q (detailStart Q) := by
  have hp : (0:ℝ) < Q := by exact_mod_cast hQ
  ext i
  change detailMean d p (cutoffTime p) i = _
  unfold detailMean
  simp only [pathAt_start]
  rcases i with ⟨j,z⟩
  cases z <;> by_cases h : j.val = 0 <;>
    simp [detailRow,h,detailColumn,moments_nil,detailStart,vector,units,hp.ne']


end
end Secretary.RankStop
