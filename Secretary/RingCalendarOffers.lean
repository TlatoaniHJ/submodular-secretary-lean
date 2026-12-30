import Secretary.RingCalendarLinear

/-! For each unobserved label, holding it back and testing its arrival
at time t gives the generator contribution at rate 1/(1-t). -/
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

open Residual (birthLaw)
open Master.History (unit_draws isolate)
variable {X : FullTest n} {B t : ℝ} {b : RaceRow n}

def offerRate (t : ℝ) (X : FullTest n) (e : Fin n) :=
  (1-t)⁻¹ • (offer M f e t X - X)

theorem offerRate_reads (ht : t ≤ 1) (h : Reads B X) (e : Fin n) :
    Reads (‖(1-t)⁻¹‖ * ((B+(B+B))+‖(-1:ℝ)‖*B)) (offerRate M f t X e) := by
  rw [offerRate,sub_eq_add_neg _ X,← neg_one_smul ℝ X]
  exact ((offer_reads M f e ht h).add (h.smul _)).smul _

theorem generator_offers (t : ℝ) (X : FullTest n) :
    generator M f t X = (∑ e, offerRate M f t X e) + refreshRate M f t X := by
  funext S c l
  simp only [generator,Pi.add_apply,Finset.sum_apply,arrivalRate]
  rw [add_comm]
  congr 1
  rw [← Finset.sum_sdiff (s₁:=S) (Finset.subset_univ S)]
  have hz : (∑ e ∈ S, offerRate M f t X e S c l) = 0 := by
    apply Finset.sum_eq_zero
    intro e he
    simp only [offerRate,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,offer,ite_eq_left he,sub_self,Pi.zero_apply,mul_zero]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro e he
  simp only [offerRate,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,offer,
    ite_eq_right (Finset.mem_sdiff.mp he).2,entryDelta,mul_comm]

variable {f}
theorem calendarView_offerRate (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b) (e : Fin n)
    (ht : t < 1) (h : Reads B X) :
    calendarView M (zeroed f) b t (offerRate M (zeroed f) t X e) =
      if t < b e then calendarJump M (zeroed f) e t X b / (1-t) else 0 := by
  have ho := offer_reads M (zeroed f) e ht.le h
  have hh := ho.add (h.smul (-1))
  rw [neg_one_smul,← sub_eq_add_neg] at hh
  rw [offerRate,calendarView_smul M hn hf hb hd t _ hh,
    calendarView_sub M hn hf hb hd t ho h]
  split
  next he =>
    rw [calendarJump,calendar_hidden M _ hd he ht,calendar_hidden M _ hd he ht,
      div_eq_mul_inv,mul_comm]
  next he =>
    have hi : e ∈ arrived b t := arrived_iff.mpr (le_of_not_gt he)
    simp only [calendarView,offer,ite_eq_left hi,sub_self,mul_zero]

theorem mean_offerRate (hn : Nonnegative f) (hf : Submodular f)
    (e : Fin n) (ht : t ∈ Ico start 1) (h : Reads B X) :
    (∫ b, calendarJump M (zeroed f) e t X b ∂birthLaw n) =
      calendarLaw M (zeroed f) t (offerRate M (zeroed f) t X e) := by
  rw [← isolate e _ (calendarJump_int M e hn hf ht.2.le h)
    (fun b u => calendarJump_update M _ e t b u X) ⟨start_lt.1.le.trans ht.1,ht.2⟩]
  apply integral_congr_ae
  filter_upwards [unit_draws n,Master.no_ties n] with b hb hd
  exact (calendarView_offerRate M hn hf hb hd e ht.2 h).symm

end
end Secretary.General.Forecast.Rings
