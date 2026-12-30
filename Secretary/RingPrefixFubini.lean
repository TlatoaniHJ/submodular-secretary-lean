import Secretary.RingLawUniqueness

/-! Fubini for a variable observable of an actual program prefix
with the private clocks fixed. -/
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

open Master.History (Observes StateTest Path)
variable (c : RaceRow n) (xs : List (Fin n))

theorem programLog_family {Ω : Type} [MeasurableSpace Ω] {d : Ω → Draws n}
    (hd : Measurable d) (Y : Ω → Calendar.Log n → ℝ)
    (hy : ∀ l : Ω → Calendar.Log n, Path l → Measurable (fun w => Y w (l w))) :
    Measurable (fun w => Y w (programLog M f (d w) xs)) := by
  induction xs using List.reverseRecOn generalizing Y with
  | nil =>
    simp only [programLog,List.reverseRecOn_nil]
    exact hy _ .nil
  | append_singleton ys i ih =>
    have hh := ih (fun w l => Y w (l ++ [(prefixTime M f (d w) ys,i)]))
      (fun l hl => hy _ (hl.append i ((prefixTime_meas M f ys).comp hd)))
    simp only [programLog_snoc,apply_ite (Y _)]
    exact Measurable.ite ((prefixBuyer_meas M f (ys ++ [i]) i).preimage hd) hh (ih Y hy)

theorem atPrefix_family {Ω : Type} [MeasurableSpace Ω] {d : Ω → Draws n}
    (hd : Measurable d) {X : Ω → StateTest n} (h : TestFamily X) :
    Measurable (fun w => atPrefix M f xs (X w) (d w)) :=
  programLog_family M f xs hd
    (fun w => X w (projectBirths xs.toFinset (cacheAfter M f (d w) xs).birth))
    (fun _ hl => h measurable_id ((project_meas _).comp ((cacheBirth_meas M f xs).comp hd)) hl)

theorem fixedMean_swap {s t B : ℝ} {X : ℝ → StateTest n}
    (hst : s ≤ t) (hm : TestFamily X) (hb : ∀ v ∈ Ioc s t, Observes B (X v)) :
    (∫ d, ∫ v in s..t, atPrefix M f xs (X v) (retime c d) ∂volume ∂draws n) =
      ∫ v in s..t, fixedMean M f c xs (X v) := by
  let := draws_probability n
  have hh : TestFamily (fun p : Draws n × ℝ => X p.2) := fun hp hc hl => hm hp.snd hc hl
  have h := atPrefix_family M f xs ((retime_meas c).comp measurable_fst)
    (X:=fun p : Draws n × ℝ => X p.2) hh
  simp only [intervalIntegral.integral_of_le hst,fixedMean]
  apply integral_integral_swap
  refine (integrable_const B).mono' h.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp
  exact (hb _ hp).2 _ _

theorem refreshRate_obs (S : Items n) {B v : ℝ} {X : FullTest n}
    (hv : start ≤ v) (h : Reads B X) :
    Observes (n * ((B+B) * start⁻¹)) (refreshRate M f v X S) := by
  refine ⟨?_,refreshRate_bound M f S hv h⟩
  intro Ω _ b l hb hl
  exact refreshRate_family M f S (show Measurable (fun _ : Ω => v) from measurable_const)
    h measurable_id hb hl

end
end Secretary.General.Forecast.Rings
