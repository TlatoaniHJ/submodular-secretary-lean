import Secretary.RingGeneratorMean

/-! Uniqueness before time one by direct iteration on bounded history
tests. The two weak equations suffice for the counted-rule comparison. -/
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

open Filter Forward

abbrev HistoryLaw (n : ℕ) := ℝ → FullTest n → ℝ

def HistoryEquation (μ : HistoryLaw n) : Prop :=
  ∀ {T B X}, T ∈ Ico start 1 → Reads B X →
    μ T X - μ start X = ∫ s in start..T, μ s (generator M f s X)

variable {M f} {B T t : ℝ} {X : FullTest n}
variable (hn : Nonnegative f) (hf : Submodular f)
    (hc : HistoryEquation M (zeroed f) (calendarLaw M (zeroed f)))
    (hr : HistoryEquation M (zeroed f) (replayLaw M (zeroed f)))

include hn hf hc hr

theorem law_iteration (hT : T < 1) (j : ℕ) (ht : t ∈ Icc start T) (h : Reads B X) :
    ‖calendarLaw M (zeroed f) t X - replayLaw M (zeroed f) t X‖ ≤
      majorant (generatorBound n T) start B j t := by
  induction j generalizing t B X with
  | zero =>
    apply (norm_sub_le _ _).trans
    simpa [majorant,two_mul] using add_le_add (calendarLaw_bound M hn hf t h)
      (replayLaw_bound M (zeroed f) t h)
  | succ j ih =>
    have hu : t ∈ Ico start 1 := ⟨ht.1,ht.2.trans_lt hT⟩
    have im := calendarGenerator_int M hn hf hu h
    have ir := replayGenerator_int M (zeroed f) hu h
    have em := hc hu h
    rw [calendar_initial M (zeroed f) h] at em
    rw [← sub_sub_sub_cancel_right _ _ (replayLaw M (zeroed f) start X),em,hr hu h,
      ← intervalIntegral.integral_sub im ir,← step_integral]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall ?_) ?_
    · intro s hs
      have ha : s ∈ Icc start T := ⟨hs.1.le,hs.2.trans ht.2⟩
      exact ih ha (generator_reads M (zeroed f) ha hT h)
    · exact (show Continuous (majorant (generatorBound n T) start
        (generatorBound n T * B) j) by unfold majorant; fun_prop).intervalIntegrable _ _

theorem laws_equal (ht : t ∈ Ico start 1) (h : Reads B X) :
    calendarLaw M (zeroed f) t X = replayLaw M (zeroed f) t X := by
  have hlim : Tendsto (fun j => majorant (generatorBound n t) start B j t)
      atTop (nhds 0) := by
    have h' := (FloorSemiring.tendsto_pow_div_factorial_atTop
      (generatorBound n t * (t-start))).const_mul (2*B)
    rw [mul_zero] at h'
    refine h'.congr' (Eventually.of_forall fun j => ?_)
    rw [mul_pow]
    unfold majorant
    ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall fun j =>
    law_iteration hn hf hc hr ht.2 j ⟨ht.1,le_rfl⟩ h)))

theorem transfer_of_equations : G M (zeroed f) 1 = positiveExpected M f := by
  obtain ⟨_,h⟩ := terminal_reads (zeroed f)
  exact transfer_before_one M hn hf (fun _ ht => (laws_equal hn hf hc hr ht h).symm)

end
end Secretary.General.Forecast.Rings
