import Secretary.RingPinnedLog

/-! Signed bounded observations of a marked Poisson point. Splitting
off a constant gives the same compensation formula as for positive fees. -/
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

variable {F : Fee n} {B t : ℝ}

theorem signedFees_mean (ht : t ∈ Icc start 1) (hp : 0 ≤ B)
    (hm : ∀ i, Measurable (Function.uncurry (F i))) (hb : ∀ i z y, ‖F i z y‖ ≤ B) :
    IntervalIntegrable (fun y => ∑ i, feeRate F i y) volume start t ∧
    (∫ z, fees (weightedFees F (fun _ => 1) t) z ∂joint n) =
      ∫ y in start..t, ∑ i, feeRate F i y := by
  let G : Fee n := fun i z y => F i z y + B
  let H : Fee n := fun _ _ _ => B
  have hg : BoundedFee G := by
    refine ⟨fun i => (hm i).add_const B,?_,B+B,?_⟩
    · intro i z y
      exact neg_le_iff_add_nonneg.mp (abs_le.mp (hb i z y)).1
    · exact fun i z y => add_le_add_left (abs_le.mp (hb i z y)).2 _
  have hh : BoundedFee H := ⟨fun _ => measurable_const,fun _ _ _ => hp,B,fun _ _ _ => le_rfl⟩
  have hw : TestWeight (fun _ => 1) t :=
    ⟨measurable_const,fun _ _ => zero_le_one,1,fun _ _ => le_rfl⟩
  have h₁ (z) : fees (weightedFees F (fun _ => 1) t) z =
      fees (weightedFees G (fun _ => 1) t) z - fees (weightedFees H (fun _ => 1) t) z := by
    simp only [fees_slots,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp only [posted,weightedFees,G,H,one_mul]
    split <;> simp
  have h₂ (y) : (∑ i, feeRate F i y) = (∑ i, feeRate G i y) - ∑ i, feeRate H i y := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [feeRate,feeRate,feeRate,← mul_sub,← integral_sub (hg.mark_int i y) (hh.mark_int i y)]
    simp only [G,H,add_sub_cancel_right]
  have hi {J : Fee n} (hj : BoundedFee J) :
      IntervalIntegrable (fun y => ∑ i, feeRate J i y) volume start t := by
    apply IntervalIntegrable.mono_set (b:=1) (a:=start)
    · rw [intervalIntegrable_iff]
      exact integrable_finsetSum _ fun i _ => intervalIntegrable_iff.mp (hj.rate_int i)
    rw [Set.uIcc_of_le ht.1,Set.uIcc_of_le span]
    exact Set.Icc_subset_Icc_right ht.2
  simp only [h₁,h₂]
  refine ⟨(hi hg).sub (hi hh),?_⟩
  rw [integral_sub (hg.weighted hw).fees_int (hh.weighted hw).fees_int,
    hg.weighted_mean hw ht,hh.weighted_mean hw ht,intervalIntegral.integral_sub (hi hg) (hi hh)]
  simp

end
end Secretary.General.Forecast.Rings
