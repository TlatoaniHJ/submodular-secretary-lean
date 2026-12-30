import Secretary.RingFixedTransition

/-! Measurability of the history weight and the arrival correction.
Both the event time and all previous purchase times can vary. -/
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

open Master.History (Path Observes StateTest update_meas)
variable (S : Items n)
variable {Ω : Type} [MeasurableSpace Ω] {a t : Ω → ℝ}
  {b : Ω → RaceRow n} {l : Ω → Calendar.Log n}

theorem timedIntegral_meas {g : Ω → ℝ → ℝ} (ha : Measurable a)
    (ht : Measurable t) (hg : Measurable (fun p : Ω × ℝ => g p.1 p.2)) :
    Measurable (fun w => ∫ y in a w..t w, g w y) := by
  have aux {r s : Ω → ℝ} (hr : Measurable r) (hs : Measurable s) :
      Measurable (fun w => ∫ y in Set.Ioc (r w) (s w), g w y) := by
    let F := fun p : Ω × ℝ => (Set.Ioc (r p.1) (s p.1)).indicator (g p.1) p.2
    have hm : Measurable F := by
      simp only [F,Set.indicator,Set.mem_Ioc]
      exact Measurable.ite ((measurableSet_lt (hr.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hs.comp measurable_fst))) hg measurable_const
    simpa only [F,integral_indicator measurableSet_Ioc] using
      (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
  exact (aux ha ht).sub (aux ht ha)

theorem frozenVisible_meas (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun w => General.visible S (b w) (t w)) := by
  refine measurable_finset_iff.mpr fun i => ?_
  simp only [General.visible,Finset.mem_filter]
  apply measurableSet_setOfPred.mp
  exact (MeasurableSet.const _).inter (measurableSet_le ((measurable_pi_apply i).comp hb)
    (ht.min measurable_const))

theorem closeLog_fixed (hl : Path l) (q : State n) :
    ∃ q', ∀ w, closeLog f q (l w) = q' := by
  induction hl generalizing q with
  | nil => exact ⟨q,fun _ => rfl⟩
  | cons i _ _ ih => exact ih (takeBuyer f q i)

theorem consistent_meas (hb : Measurable b) (hl : Path l) (q : State n) :
    MeasurableSet {w | consistentLog M f S (b w) q (l w)} := by
  induction hl generalizing q with
  | nil => simp [consistentLog,atPurchase]
  | cons i ht _ ih =>
    simp only [consistentLog,atPurchase,Set.ofPred_and]
    refine MeasurableSet.inter ?_ (ih (takeBuyer f q i))
    exact measurableSet_setOfPred.mpr ((measurable_of_countable (fun V =>
      i ∈ ((Arrival.nominees q.1 V (fun j => f (insert j q.2))).run M Finset.univ).1)).comp
        (frozenVisible_meas S hb ht))

theorem rankIntegral_meas (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun w => rankIntegral M S (b w) (t w)) := by
  apply timedIntegral_meas measurable_const ht
  have hm : Measurable speed := (measurable_id.min measurable_const).inv
  exact (hm.comp measurable_snd).mul ((measurable_of_countable
    (fun A => (M.rank A : ℝ))).comp (frozenVisible_meas S (hb.comp measurable_fst) measurable_snd))

theorem birthWeight_meas (hb : Measurable b) (ht : Measurable t) (hl : Path l) :
    Measurable (fun w => birthWeight M f S (b w) (t w) (l w)) :=
  Measurable.ite (consistent_meas M f S hb hl _) (rankIntegral_meas M S hb ht).neg.exp
    measurable_const

variable (e : Fin n) {B : ℝ} {X : StateTest n}

theorem acceptChange_meas (hb : Measurable b) (ht : Measurable t) (hl : Path l)
    (h : Observes B X) (ha : Measurable a) :
    Measurable (fun w => acceptChange M f S (b w) (l w) e (t w) X (a w)) := by
  have hm := update_meas hb e ha
  have h₁ := h.1 ((project_meas (insert e S)).comp hm) (hl.append e ht)
  have h₂ := h.1 ((project_meas (insert e S)).comp (update_meas hb e ht)) hl
  exact (birthWeight_meas M f _ hm ht (hl.append e ht)).mul (h₁.sub h₂)

theorem arrivalChange_meas (hb : Measurable b) (ht : Measurable t) (hl : Path l)
    (h : Observes B X) :
    Measurable (fun w => arrivalChange M f S (b w) (l w) e (t w) X) := by
  have hu : Measurable (fun w => horizon (t w)) := ht.min measurable_const
  apply (rankIntegral_meas M S hb ht).exp.mul
  apply hu.inv.mul
  exact timedIntegral_meas measurable_const hu
    (acceptChange_meas M f S e (hb.comp measurable_fst) (ht.comp measurable_fst)
      (hl.comp measurable_fst) h measurable_snd)

theorem purchaseStep_meas (hb : Measurable b) (ht : Measurable t) (hl : Path l)
    (h : Observes B X) :
    Measurable (fun w => purchaseStep M f S e (t w) X (b w) (l w)) :=
  Measurable.ite (measurableSet_lt measurable_const ht)
    (arrivalChange_meas M f S e hb ht hl h) measurable_const

end
end Secretary.General.Forecast.Rings
