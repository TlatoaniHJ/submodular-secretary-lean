import Secretary.RingCalendarJump

/-! Average the fixed-calendar identity over the independent uniforms.
Resampling a single clock gives a Lebesgue integral of its delayed jump. -/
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

open Master.History (events unit_draws integrated_jump)
open Residual (birthLaw)
variable {f} {t B : ℝ} {X : FullTest n}

theorem calendarDrift_average (hn : Nonnegative f) (hf : Submodular f)
    (ht : start ≤ t) (h : Reads B X) :
    IntervalIntegrable (fun v => calendarLaw M (zeroed f) v (refreshRate M (zeroed f) v X))
        volume start t ∧
    Integrable (fun b => ∫ v in start..t, calendarDrift M (zeroed f) b X v) (birthLaw n) ∧
    (∫ b, (∫ v in start..t, calendarDrift M (zeroed f) b X v) ∂birthLaw n) =
      ∫ v in start..t, calendarLaw M (zeroed f) v (refreshRate M (zeroed f) v X) := by
  let F := fun v b => calendarDrift M (zeroed f) b X v
  have hm : Measurable (Function.uncurry F) :=
    calendarDrift_meas M measurable_snd measurable_fst h
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc start t)).prod (birthLaw n)) := by
    refine (integrable_const (n * ((B+B)*start⁻¹))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (unit_draws n),
      Measure.quasiMeasurePreserving_snd.ae (Master.no_ties n)] with p hp hb hd
    exact calendarDrift_bound M hn hf hb hd hp.1.le h
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  simp only [intervalIntegral.integral_of_le ht]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

theorem calendarJump_average (e : Fin n) (hn : Nonnegative f) (hf : Submodular f)
    (ht : t ∈ Ico start 1) (h : Reads B X) :
    IntervalIntegrable (fun v => ∫ b, calendarJump M (zeroed f) e v X b ∂birthLaw n)
      volume start t ∧
    (∫ b, if start < b e ∧ b e ≤ t then calendarJump M (zeroed f) e (b e) X b
      else 0 ∂birthLaw n) = ∫ v in start..t, ∫ b, calendarJump M (zeroed f) e v X b ∂birthLaw n := by
  let F := fun v => calendarJump M (zeroed f) e v X
  have hm : Measurable (Function.uncurry F) :=
    calendarJump_meas M (zeroed f) e measurable_snd measurable_fst h
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc start t)).prod (birthLaw n)) := by
    refine (integrable_const (B+(B+B)+B)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (calendarJump_bound M e hn hf h)] with p hp hb
    exact hb _ (hp.2.trans ht.2.le)
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht.1]
  exact ⟨hi.integral_prod_left,integrated_jump e F start_lt.1.le ht.1 ht.2.le
    (calendarJump_realized M e hn hf t h) (fun s b v => calendarJump_update M _ e s b v X)⟩

def calendarFlow (f : Objective n) (X : FullTest n) (v : ℝ) :=
  (∑ i, ∫ b, calendarJump M f i v X b ∂birthLaw n) +
    calendarLaw M f v (refreshRate M f v X)

theorem calendar_average (hn : Nonnegative f) (hf : Submodular f)
    (ht : t ∈ Ico start 1) (h : Reads B X) :
    calendarLaw M (zeroed f) t X - calendarLaw M (zeroed f) start X =
      ∫ v in start..t, calendarFlow M (zeroed f) X v := by
  obtain ⟨hi,hj,he⟩ := calendarDrift_average M hn hf ht.1 h
  have hk (i : Fin n) := (calendarJump_average M i hn hf ht h).1
  have hl (i : Fin n) := calendarJump_realized M i hn hf t h
  have hp : IntervalIntegrable (fun v => ∑ i, ∫ b, calendarJump M (zeroed f) i v X b
      ∂birthLaw n) volume start t := by
    rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ fun i _ => intervalIntegrable_iff.mp (hk i)
  have hq : (fun b => calendarView M (zeroed f) b t X -
      calendarView M (zeroed f) b start X) =ᵐ[birthLaw n]
      fun b => (∑ i, if start < b i ∧ b i ≤ t then calendarJump M (zeroed f) i (b i) X b else 0) +
        ∫ v in start..t, calendarDrift M (zeroed f) b X v := by
    filter_upwards [unit_draws n,Master.no_ties n] with b hb hd
    simpa only [events,Finset.sum_filter] using calendar_path M hn hf hb hd ht h
  unfold calendarFlow
  rw [intervalIntegral.integral_add hp hi,intervalIntegral.integral_finsetSum (fun i _ => hk i)]
  unfold calendarLaw
  rw [← integral_sub (calendarView_int M hn hf t h) (calendarView_int M hn hf start h),
    integral_congr_ae hq,integral_add (integrable_finsetSum _ (fun i _ => hl i)) hj,he,
    integral_finsetSum _ (fun i _ => hl i)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => (calendarJump_average M i hn hf ht h).2)

end
end Secretary.General.Forecast.Rings
