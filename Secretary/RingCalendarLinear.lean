import Secretary.RingFinishLinear

/-! Bounded observations are closed under finite linear combinations.
Linearity of the calendar expectation follows from the representation
by a fixed prefix of the original execution. -/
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

open Master.History (Observes StateTest)
variable {f} {b : RaceRow n} {B C : ℝ} {X Y : FullTest n}

theorem Reads.add (hx : Reads B X) (hy : Reads C Y) : Reads (B+C) (X + Y) :=
  fun S => ⟨fun hc hl => ((hx S).1 hc hl).add ((hy S).1 hc hl),
    fun c l => (norm_add_le _ _).trans (add_le_add ((hx S).2 c l) ((hy S).2 c l))⟩

theorem Reads.smul (a : ℝ) (hx : Reads B X) : Reads (‖a‖*B) (a • X) :=
  fun S => ⟨fun hc hl => measurable_const.mul ((hx S).1 hc hl),
    fun c l => norm_mul_le_of_le le_rfl ((hx S).2 c l)⟩

theorem Reads.sum (s : Items n) {Z : Fin n → FullTest n} (h : ∀ i, Reads B (Z i)) :
    Reads (s.card * B) (∑ i ∈ s, Z i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
    exact fun _ => ⟨fun _ _ => measurable_const,fun _ _ => (norm_zero : ‖(0:ℝ)‖ = 0).le⟩
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      add_comm,Finset.sum_insert hi]
    exact (h i).add ih

variable (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b) (t : ℝ)

include hn hf hb hd

theorem calendarView_fixed (hx : Reads B X) :
    calendarView M (zeroed f) b t X =
      fixedMean M f b (agendaTo b t) (finish M (zeroed f) (arrived b t)
        (lastSeen b (agendaTo b t)) t (X (arrived b t))) :=
  (fixed_scheduled hn hf hb hd (agendaTo_nodup b t) (agendaTo_prefix b t)
    (finish_obs M (zeroed f) _ _ _ (hx _))).symm

theorem calendarView_add (hx : Reads B X) (hy : Reads C Y) :
    calendarView M (zeroed f) b t (X + Y) =
      calendarView M (zeroed f) b t X + calendarView M (zeroed f) b t Y := by
  rw [calendarView_fixed M hn hf hb hd t (hx.add hy),calendarView_fixed M hn hf hb hd t hx,
    calendarView_fixed M hn hf hb hd t hy,Pi.add_apply,finish_add _ _ _ _ _ (hx _) (hy _)]
  exact integral_add
    (atPrefix_int M f b _ (finish_obs M (zeroed f) _ _ _ (hx _)))
    (atPrefix_int M f b _ (finish_obs M (zeroed f) _ _ _ (hy _)))

theorem calendarView_smul (a : ℝ) (hx : Reads B X) :
    calendarView M (zeroed f) b t (a • X) = a * calendarView M (zeroed f) b t X := by
  rw [calendarView_fixed M hn hf hb hd t (hx.smul a),calendarView_fixed M hn hf hb hd t hx,
    Pi.smul_apply,finish_smul]
  simp only [fixedMean,atPrefix,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem calendarView_sub (hx : Reads B X) (hy : Reads C Y) :
    calendarView M (zeroed f) b t (X - Y) =
      calendarView M (zeroed f) b t X - calendarView M (zeroed f) b t Y := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ Y,calendarView_add M hn hf hb hd t hx (hy.smul _),
    calendarView_smul M hn hf hb hd t _ hy,neg_one_mul,sub_eq_add_neg]

theorem calendarView_sum (s : Items n) {Z : Fin n → FullTest n} (h : ∀ i, Reads B (Z i)) :
    calendarView M (zeroed f) b t (∑ i ∈ s, Z i) =
      ∑ i ∈ s, calendarView M (zeroed f) b t (Z i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz := calendarView_smul M hn hf hb hd t 0 (Reads.sum ∅ h)
    simpa using hz
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,calendarView_add M hn hf hb hd t (h i)
      (Reads.sum s h),ih]

end
end Secretary.General.Forecast.Rings
