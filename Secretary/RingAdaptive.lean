import Secretary.RingRecord

/-! Predictable permutations of the marks preserve the law of the entire
record, jointly with statistics of the births and the later clocks. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}

variable {F : Seeds n → Record n → ℝ≥0∞} {s : ℝ}

theorem slice_meas (s : ℝ) (h : Readout s F) (u : ℝ) (k : ℕ) : Measurable (slice s u k F) := by
  have hc : MeasurableSet {z : Seeds n | closedAt s u z} :=
    (closedAt_meas s).preimage (measurable_prodMk_right (y:=u))
  exact Measurable.ite (hc.inter (measurableSet_eq_fun
    ((measurable_of_countable List.length).comp (plan_meas s)) measurable_const))
    (along (record_meas s) h.meas) measurable_const

theorem slice_mean (s : ℝ) (h : Readout s F) (u : ℝ) (k : ℕ) :
    (∫⁻ z, slice s u (k+1) F z ∂joint n) =
      ENNReal.ofReal mass * ∫⁻ y, ∫⁻ z, ∑ i, lastMark s u k F i z y ∂joint n ∂pointLaw := by
  have hm (i : Fin n) := lastMark_meas s h u k i
  trans ∫⁻ z, ∑ i, markedSum i (lastMark s u k F i) z ∂joint n
  · exact lintegral_congr_ae (fresh.mono fun _ hz => lastMark_sum s h hz u k)
  rw [lintegral_finsetSum _ (fun i _ => marked_meas i (hm i))]
  simp_rw [fun i => marked_average i (hm i),← Finset.mul_sum]
  congr 1
  have he (i : Fin n) := lintegral_lintegral_swap (μ:=joint n) (ν:=pointLaw)
    (hm i).aemeasurable
  simp_rw [he]
  rw [← lintegral_finsetSum _ (fun i _ => (hm i).lintegral_prod_left)]
  exact lintegral_congr fun y => (lintegral_finsetSum _
    (fun i _ => (hm i).of_uncurry_right (y:=y))).symm

structure Adaptive (P : Record n → Record n) : Prop where
  empty : P [] = []
  next : ∀ l S, ∃ σ : Equiv.Perm (Fin n), ∀ i,
    P (l ++ [(S,i)]) = P l ++ [(S,σ i)]

theorem Readout.map (h : Readout s F) (P : Record n → Record n) :
    Readout s (fun z l => F z (P l)) :=
  ⟨fun l => h.meas _, fun z a ha ht => by rw [h.stable z a ha ht]⟩

def extendSum (F : Seeds n → Record n → ℝ≥0∞) (y : ℝ) (z : Seeds n) (l : Record n) :=
  ∑ i, F z (l ++ [(shown z y,i)])

theorem Readout.extendSum (h : Readout s F) (y : ℝ) : Readout s (extendSum F y) := by
  constructor
  · intro l
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact along (f:=fun z S => F z (l ++ [(S,i)]))
      (shown_meas (t:=fun _ => y) measurable_const) (fun _ => h.meas _)
  · intro z a ha ht
    have he : shown (remove a.1 a.2 z) y = shown z y := by
      ext j
      rw [shown_mem,shown_mem,remove_birth]
    funext l
    simp only [Rings.extendSum,h.stable z a ha ht,he]

variable {P : Record n → Record n}

theorem lastMark_adaptive (hp : Adaptive P) (s u : ℝ) (k : ℕ) (z : Seeds n) (y : ℝ) :
    (∑ i, lastMark s u k (fun w l => F w (P l)) i z y) =
      if y ∈ Ioc start s ∧ y ≤ u then slice s y k (fun w l => extendSum F y w (P l)) z else 0 := by
  by_cases ht : y ∈ Ioc start s ∧ y ≤ u
  · by_cases hc : closedAt s y z ∧ (plan s z).length = k
    · obtain ⟨σ,hσ⟩ := hp.next (record s z) (shown z y)
      simp only [lastMark,ht,slice,hc,true_and,↓reduceIte,extendSum]
      exact Fintype.sum_equiv σ _ _ fun i => by rw [hσ]
    simp only [lastMark,ht,slice,hc,true_and,↓reduceIte,Finset.sum_const_zero]
  simp only [lastMark,ht,↓reduceIte,Finset.sum_const_zero]

theorem slice_adaptive (hp : Adaptive P) (s : ℝ) (h : Readout s F) (u : ℝ) (k : ℕ) :
    (∫⁻ z, slice s u k (fun w l => F w (P l)) z ∂joint n) =
      ∫⁻ z, slice s u k F z ∂joint n := by
  induction k generalizing u F with
  | zero =>
    apply lintegral_congr
    intro z
    unfold slice
    split
    next hc => simp [record,marks,List.length_eq_zero_iff.mp hc.2,hp.empty]
    rfl
  | succ k ih =>
    have hid : Adaptive (n:=n) id := ⟨rfl,fun _ _ => ⟨Equiv.refl _,fun _ => rfl⟩⟩
    rw [slice_mean s (h.map P),slice_mean s h]
    congr 1
    apply lintegral_congr
    intro y
    simp_rw [lastMark_adaptive (F:=F) hp,show ∀ z, (∑ i, lastMark s u k F i z y) = _
      from fun z => lastMark_adaptive (F:=F) hid s u k z y]
    by_cases ht : y ∈ Ioc start s ∧ y ≤ u
    · simp only [ht,true_and,↓reduceIte,id_eq]
      exact ih (h.extendSum y) y
    simp only [ht,↓reduceIte]

theorem all_slices (s : ℝ) (h : Readout s F) :
    (∫⁻ z, F z (record s z) ∂joint n) = ∑' k, ∫⁻ z, slice s s k F z ∂joint n := by
  rw [← lintegral_tsum (fun k => (slice_meas s h s k).aemeasurable)]
  apply lintegral_congr
  intro z
  have hc : closedAt s s z := fun _ ha => (mem_plan.mp ha).2.2
  rw [tsum_eq_single (plan s z).length]
  · simp [slice,hc]
  · intro k hk
    simp [slice,Ne.symm hk]

theorem adaptive_law (hp : Adaptive P) (s : ℝ) (h : Readout s F) :
    (∫⁻ z, F z (P (record s z)) ∂joint n) = ∫⁻ z, F z (record s z) ∂joint n := by
  rw [all_slices s (h.map P),all_slices s h]
  exact tsum_congr fun k => slice_adaptive hp s h s k

theorem adaptive_integral_through (hp : Adaptive P) (s : ℝ) {g : Seeds n → Record n → ℝ}
    (hm : ∀ l, Measurable (fun z => g z l))
    (hb : ∀ z (a : Slot n), validSlot z a → time z a ≤ s → g (remove a.1 a.2 z) = g z)
    (hn : ∀ z l, 0 ≤ g z l) :
    (∫ z, g z (P (record s z)) ∂joint n) = ∫ z, g z (record s z) ∂joint n := by
  have h : Readout s (fun z l => ENNReal.ofReal (g z l)) :=
    ⟨fun l => (hm l).ennreal_ofReal, fun z a ha ht => by rw [hb z a ha ht]⟩
  have hpm := (measurable_of_countable P).comp (record_meas s)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => hn z (P (record s z)))
      (along hpm hm).aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => hn z (record s z))
      (along (record_meas s) hm).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (adaptive_law hp s h)

theorem adaptive_integral (hp : Adaptive P) {g : Seeds n → Record n → ℝ}
    (hm : ∀ l, Measurable (fun z => g z l))
    (hb : ∀ z (a : Slot n), g (remove a.1 a.2 z) = g z)
    (hn : ∀ z l, 0 ≤ g z l) (s : ℝ) :
    (∫ z, g z (P (record s z)) ∂joint n) = ∫ z, g z (record s z) ∂joint n :=
  adaptive_integral_through hp s hm (fun z a _ _ => hb z a) hn

end
end Secretary.General.Forecast.Rings
