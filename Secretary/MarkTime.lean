import Secretary.MarkIntegral
import Secretary.Distinguished

/-! Almost sure facts about a clock with iid uniform dates.
These facts hold for every independent mark distribution. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [MeasurableSpace α] [Inhabited α] (μ : Measure α)

open Residual (birthLaw unitBirth)

theorem rain_ae (r : ℝ≥0) {P : List α → Prop}
    (hm : ∀ n, MeasurableSet {u : Fin n → α | P (List.ofFn u)})
    (ha : ∀ n, ∀ᵐ u ∂(Measure.pi fun _ : Fin n => μ), P (List.ofFn u)) :
    ∀ᵐ l ∂(rain μ r), P l := by
  have h : MeasurableSet {l | P l} := by
    apply measurableSet_setOfPred.mpr
    apply list_cases measurable_id (fun _ l => P l)
    exact fun n _ hu => (measurableSet_setOfPred.mp (hm n)).comp hu
  have hc : MeasurableSet {l | ¬ P l} := h.compl
  rw [ae_iff,rain,Measure.bind_apply hc (measurable_of_countable _).aemeasurable]
  have hz (n : ℕ) : marks μ n {l | ¬ P l} = 0 := by
    rw [marks,Measure.map_apply (array_meas _) hc]
    exact ae_iff.mp (ha n)
  simp [hz]

abbrev Events (α : Type) := List (ℝ × α)

def timedLaw (r : ℝ≥0) := rain (unitBirth.prod μ) r

variable [IsProbabilityMeasure μ] (r : ℝ≥0)

instance timed_probability : IsProbabilityMeasure (timedLaw μ r) :=
  rain_probability _ _

omit [Inhabited α] in
theorem times_law (n : ℕ) :
    MeasurePreserving (fun v : Fin n → ℝ × α => fun j => (v j).1)
      (Measure.pi fun _ => unitBirth.prod μ) (birthLaw n) :=
  measurePreserving_pi _ _ (f := fun _ => Prod.fst) (fun _ => measurePreserving_fst)

theorem timed_distinct :
    ∀ᵐ l ∂(timedLaw μ r), (l.map Prod.fst).Nodup := by
  apply rain_ae
  · intro n
    simp only [List.map_ofFn,List.nodup_ofFn]
    have hh : MeasurableSet {u : Fin n → ℝ × α | ∀ i j, (u i).1 = (u j).1 → i = j} := by
      simp only [Set.ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      exact (measurableSet_eq_fun (measurable_pi_apply i).fst
        (measurable_pi_apply j).fst).imp (MeasurableSet.const _)
    exact hh
  · intro n
    simp only [List.map_ofFn,List.nodup_ofFn]
    exact (times_law μ n).quasiMeasurePreserving.ae (Master.no_ties n)

theorem timed_ae {P : ℝ → Prop} (hm : MeasurableSet {t | P t})
    (h : ∀ᵐ t ∂unitBirth, P t) : ∀ᵐ l ∂(timedLaw μ r), ∀ e ∈ l, P e.1 := by
  apply rain_ae
  · intro n
    simp only [List.forall_mem_ofFn_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hm.preimage (measurable_pi_apply i).fst
  · intro n
    simp only [List.forall_mem_ofFn_iff]
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_fst.comp (measurePreserving_eval
      (fun _ : Fin n => unitBirth.prod μ) i)).quasiMeasurePreserving.ae h

theorem timed_avoid (t : ℝ) : ∀ᵐ l ∂(timedLaw μ r), ∀ e ∈ l, e.1 ≠ t := by
  have : NullSingletonClass unitBirth := by unfold unitBirth; infer_instance
  exact timed_ae μ r (measurableSet_singleton t).compl (unitBirth.ae_ne t)

theorem timed_unit : ∀ᵐ l ∂(timedLaw μ r), ∀ e ∈ l, e.1 ∈ Set.Icc (0:ℝ) 1 :=
  timed_ae μ r measurableSet_Icc (ae_restrict_mem measurableSet_Icc)


end
end Secretary.RankStop
