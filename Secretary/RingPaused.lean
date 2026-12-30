import Secretary.RingFinishForward

/-! Between arrivals we can observe the schedule with its list of
arrived labels held fixed. The drift then contains only refreshes. -/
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

variable (b : RaceRow n) (xs : List (Fin n)) (t : ℝ) (X : FullTest n)

def paused :=
  scheduleMean M f b xs (finish M f xs.toFinset (lastSeen b xs) t (X xs.toFinset))

theorem calendar_paused : calendarView M f b t X = paused M f b (agendaTo b t) t X := by
  simp only [paused,calendarView,agendaTo_set]

theorem lastSeen_ge : start ≤ lastSeen b xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [lastSeen]
  | append_singleton => rw [lastSeen,List.reverseRecOn_concat]; exact le_max_left _ _

theorem lastSeen_le (ht : start ≤ t) (hx : ∀ i ∈ xs, b i ≤ t) : lastSeen b xs ≤ t := by
  induction xs using List.reverseRecOn with
  | nil => simpa [lastSeen]
  | append_singleton ys i _ =>
    rw [lastSeen,List.reverseRecOn_concat]
    exact max_le ht (hx i (by simp))

variable {f b xs t X} {B a : ℝ}

theorem paused_forward (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b) (hx : xs.Nodup)
    (ha : xs.map b <+: orderedTimes b) (ht : lastSeen b xs ≤ t) (h : Reads B X) :
    paused M (zeroed f) b xs t X - scheduleMean M (zeroed f) b xs (X xs.toFinset) =
      ∫ v in lastSeen b xs..t, paused M (zeroed f) b xs v (refreshRate M (zeroed f) v X) := by
  have hs := lastSeen_ge b xs
  rw [paused,← fixed_scheduled hn hf hb hd hx ha
    (finish_obs M (zeroed f) _ _ _ (h _)),← fixed_scheduled hn hf hb hd hx ha (h _)]
  refine (fixed_finish hn hf hb hx (aligned_previous ha) hs ht h).trans ?_
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le ht]
  intro v hv
  exact fixed_scheduled hn hf hb hd hx ha
    (finish_obs M (zeroed f) _ _ _ (refreshRate_obs M (zeroed f) _ (hs.trans hv.1) h))

theorem paused_integrable (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b) (hx : xs.Nodup)
    (ha : xs.map b <+: orderedTimes b) (hs : start ≤ a) (ht : a ≤ t) (h : Reads B X) :
    IntervalIntegrable (fun v => paused M (zeroed f) b xs v (refreshRate M (zeroed f) v X))
      volume a t := by
  let Y := fun v => refreshRate M (zeroed f) v X xs.toFinset
  let Z := fun v => finish M (zeroed f) xs.toFinset (lastSeen b xs) v (Y v)
  have hm := scheduleMean_meas M (zeroed f) xs (X:=Z) (measurable_const (a:=b))
    (TestFamily.finishing M (zeroed f) xs.toFinset (X:=Y) (measurable_const (a:=lastSeen b xs))
      measurable_id (refreshRate_family M (zeroed f) _ measurable_id h))
  rw [intervalIntegrable_iff,Set.uIoc_of_le ht]
  refine (integrable_const (n * ((B+B)*start⁻¹))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have ho := finish_obs M (zeroed f) v xs.toFinset (lastSeen b xs)
    (refreshRate_obs M (zeroed f) xs.toFinset (hs.trans hv.1.le) h)
  exact (congrArg norm (fixed_scheduled (M:=M) hn hf hb hd hx ha ho).symm).trans_le
    (fixedMean_bound M f b xs ho)

end
end Secretary.General.Forecast.Rings
