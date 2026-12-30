import Secretary.RingRefreshLaw
import Secretary.GeneralValue

/-! Measurable observations of the time-stamped program history.
The observer is the same bounded history-test interface used by
the monotone forward equation. -/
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

open Master.History (Path constant_path StateTest Observes)
variable (xs : List (Fin n)) (e : Fin n)

theorem prefixTime_meas :
    Measurable (fun d => prefixTime M f d xs) :=
  run_measurable M f xs (fun m _ _ => m.clocks.headD 1) (fun _ _ _ h => h.core.head)

theorem prefixBirth_meas :
    Measurable (fun d => prefixBirth M f d xs e) := by
  apply Measurable.of_eval
  intro i
  let S := xs.toFinset
  apply run_measurable M f xs (fun m _ o =>
    beforeTests M m S e (m.clocks.headD 1) (reply f m S o e) i)
  intro m _ o h
  have ha (d) : reply f (m d) S o e = reply f (m 0) S o e :=
    batch_constant f h (insert e S) o e d
  simp only [ha]
  exact refresh_measurable M (insert e S) S e h h.core.head _ i

theorem prefixBuyer_meas :
    MeasurableSet {d | e ∈ (cacheAfter M f d xs).purchases} := by
  let g := fun m : Data n => if e ∈ m.purchases then (1:ℝ) else 0
  have hg : Measurable (fun d => g (cacheAfter M f d xs)) := by
    apply run_measurable M f xs (fun m _ _ => g m)
    intro m _ _ h
    have hh : (fun d => g (m d)) = fun _ : Draws n => g (m 0) := by
      funext d
      unfold g
      rw [h.buyers d]
    rw [hh]
    exact measurable_const
  simpa [g] using measurableSet_eq_fun hg (measurable_const (a:=(1:ℝ)))

theorem programLog_meas (Y : Draws n → Calendar.Log n → ℝ)
    (hy : ∀ l : Draws n → Calendar.Log n, Path l → Measurable (fun d => Y d (l d))) :
    Measurable (fun d => Y d (programLog M f d xs)) := by
  induction xs using List.reverseRecOn generalizing Y with
  | nil =>
    simp only [programLog,List.reverseRecOn_nil]
    exact hy _ (constant_path [])
  | append_singleton xs i ih =>
    have hh := ih (fun d l => Y d (l ++ [(prefixTime M f d xs,i)]))
      (fun l hl => hy _ (hl.append i (prefixTime_meas M f xs)))
    simp only [programLog_snoc,apply_ite (Y _)]
    exact Measurable.ite (prefixBuyer_meas M f (xs ++ [i]) i) hh (ih Y hy)

def beforePurchase (X : StateTest n) (d : Draws n) :=
  X (projectBirths xs.toFinset (prefixBirth M f d xs e)) (programLog M f d xs)

theorem beforePurchase_int {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Integrable (beforePurchase M f xs e X) (draws n) := by
  let := draws_probability n
  have hm : Measurable (beforePurchase M f xs e X) :=
    programLog_meas M f xs
      (fun d => X (projectBirths xs.toFinset (prefixBirth M f d xs e)))
      (fun l hl => h.1 ((project_meas _).comp (prefixBirth_meas M f xs e)) hl)
  exact Master.bounded hm (fun _ => h.2 _ _)

variable {M f xs e}

theorem beforePurchase_mean (hn : Nonnegative f) (hf : Submodular f)
    (hx : xs.Nodup) (he : e ∉ xs) {B : ℝ} {X : StateTest n} (h : Observes B X) :
    (∫ d, beforePurchase M f xs e X d ∂draws n) =
      ∫ d, countedAverage M f (cacheAfter M f d xs) xs.toFinset (outAfter M f d xs) e
        (prefixTime M f d xs) (fun c => X c (programLog M f d xs)) ∂draws n := by
  refine (resample_rows e (beforePurchase_int M f xs e h)).trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  unfold countedAverage
  apply congrArg rowAverage
  funext u v
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨hm,ho,hl⟩ := rows_prefix (M:=M) e x u v hn hf d hx he
  simp only [beforePurchase,hl,prefixBirth,hm,ho]
  have ht : prefixTime M f (replaceRows e x u v d) xs = prefixTime M f d xs := by
    unfold prefixTime
    rw [hm]; rfl
  rw [ht]
  rfl

end
end Secretary.General.Forecast.Rings
