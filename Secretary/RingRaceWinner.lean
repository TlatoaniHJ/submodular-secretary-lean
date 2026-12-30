import Secretary.RingBatchRefresh

/-! Exact uniformity of the program's late winner, including the
clamped list index. The endpoints of the intervals are null. -/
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

variable (e : Fin n) (g : Fin n → ℝ) (G : Items n)

theorem race_list_sum (l : List (Fin n)) :
    ∑ k ∈ Finset.range l.length, g (l.getD k e) = (l.map g).sum := by
  rw [← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

def atIndex (w : ℝ) :=
  g (G.toList.getD (min ⌊w⌋₊ (G.card - 1)) e)

theorem index_ae {k : ℕ} (hk : k < G.card) :
    atIndex e g G =ᵐ[volume.restrict (Set.uIoc (k:ℝ) ((k+1:ℕ):ℝ))]
      fun _ => g (G.toList.getD k e) := by
  have h : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by norm_num
  rw [Set.uIoc_of_le h,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have hf : ⌊w⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hw.1.le)).mpr
    ⟨hw.1.le,by simpa using hw.2⟩
  rw [atIndex,hf,min_eq_left (show k ≤ G.card - 1 by omega)]

theorem racePick_uniform (hG : G.Nonempty) :
    (∫ v in (0:ℝ)..1, g (racePick G e v)) = (G.card : ℝ)⁻¹ * ∑ i ∈ G, g i := by
  have h₀ : (G.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hG).ne'
  have hi : ∀ k < G.card, IntervalIntegrable (atIndex e g G) volume (k:ℝ) ((k+1:ℕ):ℝ) :=
    fun _ hk => intervalIntegrable_const.congr_ae (index_ae e g G hk).symm
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun k : ℕ => (k:ℝ)) hi
  change (∫ v in (0:ℝ)..1, atIndex e g G (v * (G.card:ℝ))) = _
  rw [intervalIntegral.integral_comp_mul_right _ h₀,zero_mul,one_mul,smul_eq_mul]
  simp only [Nat.cast_zero] at he
  rw [← he,← Finset.sum_map_toList G g,← race_list_sum e g,Finset.length_toList]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_congr_ae_restrict (index_ae e g G (Finset.mem_range.mp hk)),
    intervalIntegral.integral_const]
  simp

end
end Secretary.General.Forecast.Rings
