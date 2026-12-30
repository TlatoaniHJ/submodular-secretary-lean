import Secretary.StopIncrement

/-! The conditional intensity of the retained event is rank / time.
The resulting generator includes both the inflow and the departure row. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)


variable (p : Plan k) (i : Observation k)

theorem retain_indicator {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (x : ℝ) :
    (∫ u, (Iic v).indicator (fun _ => x) u ∂unitBirth) = v * x := by
  have hs : Iic v ∩ Icc (0:ℝ) 1 = Icc 0 v := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hv.2⟩⟩
  rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,Measure.real_def,unitBirth,
    Measure.restrict_apply measurableSet_Iic,hs,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hv.1]

theorem jump_rate (hk : 0 < k) (l : List Stop) {t : ℝ} (he : eligible p l t) :
    (intensityCap p:ℝ) * (∫ u, jump p i l (t,u) ∂unitBirth) =
      (stopRank p l t:ℝ) / t *
        (i.read (l ++ [offered p l t]) t - i.read l t) := by
  let x := i.read (l ++ [offered p l t]) t - i.read l t
  have h : (fun u => jump p i l (t,u)) = (Iic (keepProb p l t)).indicator (fun _ => x) := by
    ext u
    by_cases hu : u ≤ keepProb p l t <;> simp [jump,visit,he,hu,Set.indicator,x]
  rw [h,retain_indicator (keepProb_bounds p hk l he.1),← mul_assoc,keepProb_rate p hk]

variable (j : Slot k)

theorem conditional_rate (hk : 0 < k) (l : List Stop) {t : ℝ}
    (ht : cutoffTime p < t) (ht' : t ≤ 1) :
    changeRate (p.row (cellIndex p t)) t (sampleRow k l t) j / t =
      aging (sampleRow k l t) j / t +
        (intensityCap p:ℝ) * ∫ u, jump p (ordinaryObservation j) l (t,u) ∂unitBirth := by
  by_cases hr : 0 < stopRank p l t
  · have he : eligible p l t := ⟨ht,ht',hr⟩
    obtain ⟨htm,hra⟩ := offered_eq p he
    have heq := sampleRate_jump hk (p.row (cellIndex p t)) l (offered p l t)
      (by rw [htm]; exact (cutoffTime_pos p).trans ht) hra.symm j
    rw [htm,hra] at heq
    rw [heq,jump_rate p (ordinaryObservation j) hk l he,add_div,div_mul_eq_mul_div]
    rfl
  · have he : ¬eligible p l t := fun h => hr h.2.2
    rw [sampleRate_idle _ _ _ (Nat.eq_zero_of_not_pos hr)]
    simp [jump,visit,he]

end
end Secretary.RankStop
