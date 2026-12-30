import Secretary.StopValue

/-! A statistic of the core counts has a law depending only on the
budget and the times. Rewrite its expectation on a finite pattern space. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable {k : ℕ} (O : Items n) (l : List Stop)

def restrictBirth (a : Fin k ≃ O) (b : Fin n → ℝ) (i : Fin k) := b (a i)

theorem restrictBirth_law (a : Fin k ≃ O) :
    MeasurePreserving (restrictBirth O a) (birthLaw n) (birthLaw k) := by
  let : Fintype ↥O := Subtype.fintype (· ∈ O)
  have h : MeasurePreserving (fun b : ↥O → ℝ => b ∘ a) (Measure.pi (fun _ : O => unitBirth))
      (birthLaw k) := by
    simpa only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',
      Equiv.symm_symm,Equiv.coe_fn_symm_mk,eq_rec_constant,birthLaw,Function.comp_def] using
      measurePreserving_piCongrLeft (fun _ : Fin k => unitBirth) a.symm
  exact h.comp (measurePreserving_fst.comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => unitBirth) (· ∈ O)))

theorem restrictBirth_count (a : Fin k ≃ O) (b : Fin n → ℝ) (t : ℝ) :
    (visible (restrictBirth O a b) t).card = (slotSet O b t).card := by
  simp only [visible,slotSet,card_filter]
  exact a.sum_comp (fun i : ↥O => if b i ≤ t then (1:ℕ) else 0)

def depends (g : (ℝ → ℕ) → ℝ) : Prop :=
  ∀ c d, (∀ e ∈ l, c e.time = d e.time) → g c = g d

def countMean (k : ℕ) (g : (ℝ → ℕ) → ℝ) :=
  ∑ ω : Pattern l k, frequency l ω * g (fun t => (history l ω t).card)

theorem countMean_eq (k : ℕ) (g : (ℝ → ℕ) → ℝ) (hg : depends l g) :
    countMean l k g = ∫ b, g (fun t => (visible b t).card) ∂birthLaw k :=
  frequency_mean l (fun P => g (fun t => (P t).card))
    (fun _ _ h => hg _ _ (fun e he => congrArg card (h e he)))

theorem schedule_lower (hk : O.card = k) (g : (ℝ → ℕ) → ℝ) (hg : depends l g)
    (hb : ∀ b, g (fun t => (slotSet O b t).card) ≤ slotValue f O l b) :
    countMean l k g ≤ scheduleValue f l := by
  let a : Fin k ≃ O := Fintype.equivOfCardEq (by simp [hk])
  let G := fun b : Fin k → ℝ => g (fun t => (visible b t).card)
  have hi : Integrable G (birthLaw k) := by
    apply Residual.observable 0 (l.map Stop.time)
    intro b c _ h
    apply hg
    exact fun e he => congrArg card (h _ (List.mem_map_of_mem he))
  have hm := restrictBirth_law O a
  have he := integral_map (μ:=birthLaw n) hm.measurable.aemeasurable
    (f:=G) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  rw [countMean_eq l k g hg,← (slotValue_mean f O l).2]
  refine he.trans_le (integral_mono (hm.integrable_comp_of_integrable hi)
    (slotValue_mean f O l).1 ?_)
  intro b
  simpa only [Function.comp_apply,G,restrictBirth_count] using hb b

end
end Secretary.RankStop
