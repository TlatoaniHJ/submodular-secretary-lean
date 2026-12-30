import SubmodularSecretary.Cardinality

/-! A private finite mixture of counted policies. Branches may have
different state types, seed spaces and private laws. Both outputs and
the entire ordered query trace are preserved by the tag. -/

open Finset MeasureTheory SubmodularSecretary SubmodularSecretary.Beyond
namespace Secretary.Mixture
noncomputable section
variable {ι : Type} {Ω : ι → Type} {n : ℕ}
variable (P : ∀ i, QueryPolicy (Ω i) n)

def policy : QueryPolicy (Σ i, Ω i) n where
  State := Σ i, (P i).State
  initial := fun u a => ⟨u.1,(P u.1).initial u.2 a⟩
  step := fun x S A e =>
    ((P x.1).step x.2 S A e).bind fun z => .done (⟨x.1,z.1⟩,z.2)

def tag (i : ι) (s : QueryState (P i)) : QueryState (policy P) :=
  ⟨⟨⟨i,s.core.memory⟩,s.core.seen,s.core.accepted⟩,s.calls⟩

theorem advance_tag (k : ℕ) (f : Objective n) (i : ι) (s : QueryState (P i)) (e : Fin n) :
    queryAdvance (policy P) k f (tag P i s) e = tag P i (queryAdvance (P i) k f s e) := by
  simp [queryAdvance,tag,policy,OracleProgram.run_bind,OracleProgram.run]

theorem execution (k : ℕ) (f : Objective n) (i : ι) (u : Ω i) (l : List (Fin n)) :
    queryRunList (policy P) k f ⟨i,u⟩ l = tag P i (queryRunList (P i) k f u l) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    unfold queryRunList at ih ⊢
    rw [List.foldl_append,List.foldl_append,ih]
    exact advance_tag P k f i _ e

theorem calls (k : ℕ) (f : Objective n) (i : ι) (u : Ω i) (π : Equiv.Perm (Fin n)) :
    queryCount (policy P) k f ⟨i,u⟩ π = queryCount (P i) k f u π := by
  rw [queryCount,execution]; rfl

theorem accepted (k : ℕ) (f : Objective n) (i : ι) (u : Ω i) (π : Equiv.Perm (Fin n)) :
    output (policy P).toPolicy k f ⟨i,u⟩ π = output (P i).toPolicy k f u π := by
  rw [output,output,← queryRunList_core,← queryRunList_core,execution]
  rfl

variable [ms : ∀ i, MeasurableSpace (Ω i)]

theorem embed (i : ι) : MeasurableEmbedding (Sigma.mk i : Ω i → Σ j, Ω j) := by
  refine ⟨fun x y h => by simpa using h,fun _ h => MeasurableSpace.measurableSet_iInf.mp h i,?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
  by_cases e : i = j
  · subst j
    rw [Set.preimage_image_eq _ (show Function.Injective (Sigma.mk i : Ω i → Σ j, Ω j)
      from fun x y h => by simpa using h)]
    exact hs
  · rw [show Sigma.mk j ⁻¹' (Sigma.mk i '' s) = (∅ : Set (Ω j)) by
          ext; simp [e]]
    exact MeasurableSet.empty

variable [Fintype ι] (w : ι → ℝ) (μ : ∀ i, Measure (Ω i))

def law : Measure (Σ i, Ω i) :=
  ∑ i, ENNReal.ofReal (w i) • (μ i).map (Sigma.mk i)

theorem probability (hp : ∀ i, IsProbabilityMeasure (μ i))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : IsProbabilityMeasure (law w μ) := by
  constructor
  rw [law,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.map_apply (embed _).measurable
    MeasurableSet.univ,Set.preimage_univ,measure_univ,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),hs,ENNReal.ofReal_one]

variable {k : ℕ}
omit [Fintype ι] in
theorem summand (ha : ∀ i, Admissible (μ i) (P i).toPolicy k)
    (f : Objective n) (π : Equiv.Perm (Fin n)) (i : ι) :
    Integrable (fun u => f (output (policy P).toPolicy k f u π))
      (ENNReal.ofReal (w i) • (μ i).map (Sigma.mk i)) := by
  apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
  apply (embed i).integrable_map_iff.mpr
  simpa only [Function.comp_def,accepted] using ha i f π

theorem admissible (ha : ∀ i, Admissible (μ i) (P i).toPolicy k) :
    Admissible (law w μ) (policy P).toPolicy k :=
  fun f π => integrable_finsetSum_measure.mpr (fun i _ => summand P w μ ha f π i)

theorem value (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, Admissible (μ i) (P i).toPolicy k)
    (f : Objective n) :
    expectedValue (law w μ) (policy P).toPolicy k f =
      ∑ i, w i * expectedValue (μ i) (P i).toPolicy k f := by
  have eq (π : Equiv.Perm (Fin n)) :
      (∫ u, f (output (policy P).toPolicy k f u π) ∂law w μ) =
        ∑ i, w i * ∫ u, f (output (P i).toPolicy k f u π) ∂μ i := by
    rw [law,integral_finsetSum_measure (fun i _ => summand P w μ ha f π i)]
    refine sum_congr rfl ?_
    intro i _
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i),(embed i).integral_map]
    simp only [accepted,smul_eq_mul]
  simp only [expectedValue,eq]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← mul_sum,mul_left_comm]

end
end Secretary.Mixture
