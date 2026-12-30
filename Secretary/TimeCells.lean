import SubmodularSecretary.FanConstruction
import Secretary.Dyadic

/-! An integrable bound on the sum of squared masses in a fixed time grid.
The selected weights can depend arbitrarily on all the clocks. -/
open MeasureTheory Finset SubmodularSecretary SubmodularSecretary.FanBound
namespace Secretary.Partition.Dyadic
noncomputable section
variable {n m : ℕ}

def cell (i : Fin m) : Set ℝ :=
  Set.Ico (i.val / (m:ℝ)) ((i.val + 1 : ℝ) / m)

theorem ordered_cells {i j : Fin m} (h : i < j) {x y : ℝ} (hx : x ∈ cell i)
    (hy : y ∈ cell j) : x < y :=
  hx.2.trans_le ((div_le_div_of_nonneg_right
    (show (i.val:ℝ) + 1 ≤ j.val by exact_mod_cast h) (Nat.cast_nonneg m)).trans hy.1)

theorem unique_cell (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x ∧ x < 1) :
    ∃! i : Fin m, x ∈ cell i := by
  have hm' : 0 < (m:ℝ) := by positivity
  have h : x*m < (m:ℝ) := by nlinarith [hx.2]
  let i : Fin m := ⟨⌊x*m⌋₊,(Nat.floor_lt (mul_nonneg hx.1 hm'.le)).mpr h⟩
  have hi : x ∈ cell i :=
    ⟨(div_le_iff₀ hm').mpr (Nat.floor_le (mul_nonneg hx.1 hm'.le)),
      (lt_div_iff₀ hm').mpr (Nat.lt_floor_add_one _)⟩
  refine ⟨i,hi,fun j hj => ?_⟩
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((ordered_cells h hi hj).false)
  · exact h.symm
  · exact False.elim ((ordered_cells h hj hi).false)

theorem clock_cell (i : Fin m) : clockLaw.real (cell i) = 1/(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hs : cell i ⊆ Set.Icc (0:ℝ) 1 := fun x hx =>
    ⟨le_trans (by positivity) hx.1,hx.2.le.trans ((div_le_one hm').mpr (by exact_mod_cast i.isLt))⟩
  change (volume.restrict (Set.Icc (0:ℝ) 1)).real (cell i) = _
  have hc : MeasurableSet (cell i) := measurableSet_Ico
  rw [Measure.real,Measure.restrict_apply hc,Set.inter_eq_left.mpr hs,
    cell,Real.volume_Ico,ENNReal.toReal_ofReal]
  · ring
  · apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (by linarith) hm'.le

theorem cell_measure (i : Fin m) (a : Fin n) :
    (uniformClocks n).real {t | t a ∈ cell i} = 1/(m:ℝ) := by
  have h := measurePreserving_eval (fun _ : Fin n => clockLaw) a
  exact (congrArg ENNReal.toReal (h.measure_preimage
    (s := cell i) measurableSet_Ico.nullMeasurableSet)).trans (clock_cell i)

theorem pair_measure (i : Fin m) {a b : Fin n} (hab : a ≠ b) :
    (uniformClocks n).real {t | t a ∈ cell i ∧ t b ∈ cell i} = (1/(m:ℝ))^2 := by
  let f : Fin 2 → Fin n := fun j => if j = 0 then a else b
  have hf : Function.Injective f := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp_all [f]
  have hselect : MeasurePreserving (fun t : Fin n → ℝ => fun j => t (f j))
      (uniformClocks n) (clockCube 2) := ⟨by fun_prop,clock_sampling_law f hf⟩
  have hpair : MeasurePreserving (fun t : Fin n → ℝ => (t a,t b))
      (uniformClocks n) (clockLaw.prod clockLaw) := by
    simpa [Function.comp_def,f] using
      (measurePreserving_piFinTwo (fun _ : Fin 2 => clockLaw)).comp hselect
  have he := congrArg ENNReal.toReal (hpair.measure_preimage
    (s := cell i ×ˢ cell i) (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet)
  change _ = (clockLaw.prod clockLaw).real (cell i ×ˢ cell i) at he
  rw [measureReal_prod_prod,clock_cell,← sq] at he
  exact he

def together (i : Fin m) (a b : Fin n) : Set (Fin n → ℝ) :=
  {t | t a ∈ cell i ∧ t b ∈ cell i}

theorem together_meas (i : Fin m) (a b : Fin n) : MeasurableSet (together i a b) :=
  (measurableSet_Ico.preimage (measurable_pi_apply a)).inter
    (measurableSet_Ico.preimage (measurable_pi_apply b))

def collide (m : ℕ) (a b : Fin n) (t : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, (together i a b).indicator (fun _ => (1:ℝ)) t

theorem collide_int (m : ℕ) (a b : Fin n) :
    Integrable (collide m a b) (uniformClocks n) :=
  integrable_finsetSum _ fun i _ => (integrable_const _).indicator (together_meas i a b)

theorem collide_mean (hm : 0 < m) (a b : Fin n) :
    (∫ t, collide m a b t ∂uniformClocks n) = if a = b then 1 else 1/(m:ℝ) := by
  unfold collide
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const _).indicator (together_meas i a b))]
  have he (i : Fin m) : (∫ t, (together i a b).indicator (fun _ => (1:ℝ)) t ∂uniformClocks n)
      = (uniformClocks n).real (together i a b) := integral_indicator_one (together_meas i a b)
  simp only [he]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  split
  · subst b
    simp only [together,and_self,cell_measure,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · rename_i hab
    simp only [together,pair_measure _ hab,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

end
end Secretary.Partition.Dyadic
