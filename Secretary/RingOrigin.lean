import Secretary.RingOrdered

/-! Expected weight of all visible owners at the initial state.
The birth of an owner does not affect its ordered envelope increment. -/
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

theorem options_update {i : Fin n} (hi : i ∈ O) (s t : ℝ) (z : Seeds n) (r : Seed) :
    options O s t (Function.update z i r) = options O s t z := by
  ext j
  by_cases hj : j = i
  · simp [options,hj,hi]
  simp [options,Function.update_of_ne hj]

theorem ordered_update (i : Fin n) (t : ℝ) (z : Seeds n) (r : Seed) :
    orderedAt M f O d start t (Function.update z i r) i = orderedAt M f O d start t z i := by
  by_cases hi : i ∈ O
  · simp [orderedAt,replay,schedule_start,options_update O hi]
  simp [orderedAt,orderedWeight,ordered,hi]

variable {t : ℝ}

theorem shown_mean (ht : start ≤ t) {w : Seeds n → Fin n → ℝ}
    (hi : ∀ i, Integrable (fun z => w z i) (joint n))
    (hw : ∀ i z r, w (Function.update z i r) i = w z i) :
    speed t * (∫ z, ∑ i ∈ shown z t, w z i ∂joint n) =
      ∫ z, ∑ i, w z i ∂joint n := by
  let F := fun (i : Fin n) (z : Seeds n) =>
    (born (horizon t)).indicator (fun _ => (1:ℝ)) (z i) * w z i
  have he (z : Seeds n) : ∑ i ∈ shown z t, w z i = ∑ i, F i z := by
    rw [shown,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [F]
    by_cases h : (z i).1 ≤ horizon t
    · rw [ite_eq_left h,Set.indicator_of_mem (show z i ∈ born (horizon t) from h),one_mul]
    rw [ite_eq_right h,Set.indicator_of_notMem (show z i ∉ born (horizon t) from h),zero_mul]
  have hf (i) : Integrable (F i) (joint n) := by
    have he' : F i = {z : Seeds n | z i ∈ born (horizon t)}.indicator (fun z => w z i) := by
      ext z
      simp [F,Set.indicator,ite_mul]
    rw [he']
    exact (hi i).indicator ((born_meas _).preimage (measurable_pi_apply i))
  have hj (i) : (∫ z, F i z ∂joint n) = horizon t * ∫ z, w z i ∂joint n :=
    (separate i (born_meas _) (g:=fun z => w z i) (hw i)).trans
      (by rw [born_probability (hor_mem ht)])
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i),integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hj,← Finset.mul_sum]
  rw [speed,inv_mul_cancel_left₀ (start_lt.1.trans_le (hor_range ht).1).ne']

def initialWeight (t : ℝ) (z : Seeds n) :=
  ∑ i ∈ O ∩ shown z t, orderedAt M f O d start t z i

theorem initialWeight_eq (t : ℝ) (z : Seeds n) :
    initialWeight M f O d t z = ∑ i ∈ shown z t, orderedAt M f O d start t z i := by
  refine Finset.sum_subset Finset.inter_subset_right ?_
  intro i hi hn
  have h : i ∉ O := fun hx => hn (Finset.mem_inter.mpr ⟨hx,hi⟩)
  simp [orderedAt,orderedWeight,ordered,h]

variable {f O d}

theorem ordered_start (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (hs : start ≤ t) (ht : t ≤ 1) :
    (1 - prob t) * f O ≤ speed t * ∫ z, initialWeight M f O d t z ∂joint n := by
  simp_rw [initialWeight_eq]
  rw [shown_mean hs (orderedAt_int M f O d start t) (ordered_update M f O d · t)]
  refine (scalar_lower hn hp hf hd hs (full_envelope M hd le_rfl hs ht)).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with z
  rw [orderedAt_sum]
  have he := empty_le f d (options O start t z) (replay M f start z).2
  rw [replay,schedule_start,List.foldl_nil,show f ∅ = 0 from hn] at he
  have hc := capped_nonneg hp hd.nonneg (options O start t z) (∅ : Items n) ∅
  simp only [replay,schedule_start,List.foldl_nil,le_antisymm he hc,sub_zero]

end
end Secretary.General.Forecast.Rings
