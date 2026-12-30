import Secretary.RingCalendarBound
import Secretary.ReplayValue

/-! Both terminal payoffs are limits from below. Comparing the laws
strictly before time one is sufficient, even when the arrival intensity
is unbounded near the endpoint. -/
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

open Filter
open scoped Topology
open Residual (birthLaw)
variable {f}

theorem calendar_limit (hn : Nonnegative f) (hf : Submodular f) :
    Tendsto (fun t => calendarLaw M (zeroed f) t (terminal (zeroed f)))
      (𝓝[<] 1) (𝓝 (positiveExpected M f)) := by
  obtain ⟨B,h⟩ := terminal_reads (zeroed f)
  rw [← calendarLaw_payoff M hn hf]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall fun t => (calendarView_int M hn hf t h).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    filter_upwards [Master.History.unit_draws n,Master.no_ties n] with b hb hd
    exact calendarView_bound M hn hf hb hd t h
  · exact integrable_const _
  · filter_upwards [Master.History.Online.all_early n] with b hb
    have he : ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ i, b i ≤ t :=
      eventually_all.mpr fun i => by
        filter_upwards [Ico_mem_nhdsLT (hb i)] with t ht
        exact ht.1
    have h₁ : agendaTo b 1 = agenda b :=
      List.filter_eq_self.mpr (fun i _ => decide_eq_true (hb i).le)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with t ht
    have ht' : agendaTo b t = agenda b :=
      List.filter_eq_self.mpr (fun i _ => decide_eq_true (ht i))
    simp only [calendarView,terminal,finish_logPay,h₁,ht']

theorem replay_limit (hn : Nonnegative f) :
    Tendsto (fun t => replayLaw M f t (terminal f)) (𝓝[<] 1) (𝓝 (G M f 1)) := by
  let D := Finset.univ.filter (fun S => M.indep S = true)
  have hne : D.Nonempty :=
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,M.empty⟩⟩
  obtain ⟨O,hO,ho⟩ := D.exists_max_image f hne
  have h : Best M f O := ⟨(Finset.mem_filter.mp hO).2,
    fun S hi => ho S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)⟩
  have hc := (G_ac M hn h).continuousOn
  rw [Set.uIcc_of_le span] at hc
  simp only [replayLaw_terminal]
  apply (hc 1 (right_mem_Icc.mpr span)).tendsto.mono_left
  rw [nhdsWithin,nhdsWithin]
  refine le_inf inf_le_left (Filter.le_principal_iff.mpr ?_)
  change ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Icc start 1
  have hs := start_lt.2.1.trans freeze_lt
  filter_upwards [Ico_mem_nhdsLT hs] with t ht using ⟨ht.1,ht.2.le⟩

theorem transfer_before_one (hn : Nonnegative f) (hf : Submodular f)
    (h : ∀ t ∈ Ico start 1,
      replayLaw M (zeroed f) t (terminal (zeroed f)) =
        calendarLaw M (zeroed f) t (terminal (zeroed f))) :
    G M (zeroed f) 1 = positiveExpected M f := by
  have he : (fun t => replayLaw M (zeroed f) t (terminal (zeroed f))) =ᶠ[𝓝[<] (1:ℝ)]
      fun t => calendarLaw M (zeroed f) t (terminal (zeroed f)) := by
    filter_upwards [Ico_mem_nhdsLT (start_lt.2.1.trans freeze_lt)] with t ht using h t ht
  exact tendsto_nhds_unique ((replay_limit M (zeroed_nonneg hn)).congr' he) (calendar_limit M hn hf)

end
end Secretary.General.Forecast.Rings
