import Secretary.CalendarEquation
import Secretary.JumpFubini
import Secretary.ClockSplit

/-! The full weak forward equation, including the initially hidden births, for the time-stamped auxiliary process. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {B t : ℝ} {X : StateTest n}

def births (X : StateTest n) (s : ℝ) :=
  ∑ e, ∫ b, born M f b e s X ∂birthLaw n

def realized (X : StateTest n) (t : ℝ) :=
  ∑ e ∈ events b cutoff t, jumpAt M f b e X (b e)

theorem sum_births (hn : 0 < n) (h : Observes B X) (ht : t ∈ Set.Ico cutoff 1) :
    IntervalIntegrable (births M f X) volume cutoff t ∧
    Integrable (fun b => realized M f b X t) (birthLaw n) ∧
    (∫ b, realized M f b X t ∂birthLaw n) = ∫ s in cutoff..t, births M f X s := by
  have hi (i : Fin n) := (birth_average M f i hn h ht).1
  have hj (i : Fin n) := jump_int M f i h t
  simp only [births,realized,events,sum_filter]
  refine ⟨?_,integrable_finsetSum _ (fun i _ => hj i),?_⟩
  · have he : births M f X = ∑ i, fun s => ∫ b, born M f b i s X ∂birthLaw n := by
      ext s
      simp only [births,Finset.sum_apply]
    rw [he]
    exact (IntervalIntegrable.sum univ (fun i _ => hi i))
  · rw [integral_finsetSum _ (fun i _ => hj i),
      intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    exact sum_congr rfl fun i _ => (birth_average M f i hn h ht).2

def auxiliaryRate (X : StateTest n) (t : ℝ) :=
  ∫ b, ∑ e, auxiliaryStep M f b e t X ∂birthLaw n

def onlineRate (X : StateTest n) (t : ℝ) :=
  ∫ b, ∑ e, onlineStep M f b e t X ∂birthLaw n

theorem auxiliary_forward (hn : 0 < n) (h : Observes B X) (ht : t ∈ Set.Ico cutoff 1) :
    IntervalIntegrable (auxiliaryRate M f X) volume cutoff t ∧
    expectation M f t X - expectation M f cutoff X =
      ∫ s in cutoff..t, auxiliaryRate M f X s := by
  have he : auxiliaryRate M f X = fun s =>
      births M f X s + ∫ b, clockRate M f b X s ∂birthLaw n :=
    funext (auxiliary_split M f h)
  obtain ⟨hi,hj,hj'⟩ := sum_births M f hn h ht
  obtain ⟨hk,hl,hl'⟩ := clock_average M f h ht.1
  rw [he]
  refine ⟨hi.add hk,?_⟩
  unfold expectation
  rw [intervalIntegral.integral_add hi hk,← hj',← hl',← integral_add hj hl,
    ← integral_sub (mean_integrable M f (stay_obs t h) t)
      (mean_integrable M f (stay_obs cutoff h) cutoff)]
  apply integral_congr_ae
  filter_upwards [no_ties n] with b hb
  exact calendar_equation M f b hn h ⟨ht.1,ht.2.le⟩ hb

/-- The master law solves the online forward equation. The left side
still integrates over auxiliary histories. -/
theorem master_forward (hn : 0 < n) (h : Observes B X) (ht : t ∈ Set.Ico cutoff 1) :
    IntervalIntegrable (onlineRate M f X) volume cutoff t ∧
    expectation M f t X - expectation M f cutoff X =
      ∫ s in cutoff..t, onlineRate M f X s := by
  have he : auxiliaryRate M f X =ᵐ[volume.restrict (Set.uIoc cutoff t)] onlineRate M f X := by
    rw [Set.uIoc_of_le ht.1]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (generator_identity M f s hn ⟨hs.1.le,hs.2.trans_lt ht.2⟩ h).symm
  obtain ⟨hi,hh⟩ := auxiliary_forward M f hn h ht
  exact ⟨hi.congr_ae he,hh.trans (intervalIntegral.integral_congr_ae_restrict he)⟩

end
end Secretary.Master.History
