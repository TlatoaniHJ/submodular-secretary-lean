import Secretary.BudgetTrace
import Secretary.Budget
import Model

/-! Per-size witnesses may have different private seed spaces. Selection
uses only the public size and budget, before the objective is known. -/
open SubmodularSecretary Finset MeasureTheory
namespace Secretary.Budget
noncomputable section
open GeneralEveryK
variable {n : ℕ} {Ω α : Type}

def limit (n k : ℕ) := if k < 100 then (k+1)*n+1 else 5*n+1

structure Witness (n k : ℕ) (D : Prop) where
  Seed : Type
  ms : MeasurableSpace Seed
  law : @Measure Seed ms
  probability : @IsProbabilityMeasure Seed ms law
  policy : Beyond.QueryPolicy Seed n
  admissible : @Admissible Seed ms n law policy.toPolicy k
  calls : ∀ f seed π, Beyond.queryCount policy k f seed π ≤ limit n k
  value : D → ∀ f : Objective n, Nonnegative f → Submodular f →
    0.32337 * optimum k f ≤ @expectedValue Seed ms n law policy.toPolicy k f

theorem fromTree {k : ℕ} {D : Prop} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : QueryPolicy Ω n)
    (ha : Admissible μ P.compile k) (hq : P.QueryBound k (limit n k))
    (hv : D → ∀ f : Objective n, Nonnegative f → Submodular f →
      0.32337 * optimum k f ≤ expectedValue μ P.compile k f) :
    Nonempty (Witness n k D) := by
  refine ⟨⟨Ω,inferInstance,μ,inferInstance,traced P,?_,?_,?_⟩⟩
  · rw [traced_policy]
    exact ha
  · intro f z π
    rw [trace_count]
    exact hq f z π
  · rw [traced_policy]
    exact hv

theorem witness_record {k : ℕ} {D : Prop} (hd : D → k = 1 ∧ k ≤ n) :
    Nonempty (Witness n k D) := by
  refine ⟨⟨Beyond.ProbeSeed n,inferInstance,Beyond.poissonProbeLaw n,
    Beyond.poissonProbeLaw_probability n,record n,record_admissible n k,?_,?_⟩⟩
  · intro f seed π
    apply (record_calls n k f seed π).trans
    unfold limit
    split
    · rw [Nat.add_mul,one_mul]
      omega
    · omega
  · intro h f hn _
    obtain ⟨rfl,h1⟩ := hd h
    exact (mul_le_mul_of_nonneg_right margin.le (optimum_nonnegative 1 f hn)).trans
      (record_value n h1 f hn)

theorem assemble (D : ℕ → Prop)
    (hw : ∀ n k, Nonempty (Witness n k (D k ∧ k ≤ n))) :
    ∃ (Ω : ℕ → ℕ → Type) (ms : ∀ n k, MeasurableSpace (Ω n k))
      (law : ∀ n k, @Measure (Ω n k) (ms n k))
      (A : ∀ n k, Beyond.QueryPolicy (Ω n k) n),
      (∀ n k, @IsProbabilityMeasure (Ω n k) (ms n k) (law n k) ∧
        @Admissible (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k ∧
        ∀ f seed π, (output (A n k).toPolicy k f seed π).card ≤ k) ∧
      (∀ k n, D k → k ≤ n → ∀ f : Objective n, Nonnegative f → Submodular f →
        0.32337 * optimum k f ≤
          @expectedValue (Ω n k) (ms n k) n (law n k) (A n k).toPolicy k f) ∧
      ∀ n k f seed π, Beyond.queryCount (A n k) k f seed π ≤
        if k < 100 then (k+1)*n+1 else 5*n+1 := by
  let W := fun n k => Classical.choice (hw n k)
  exact ⟨fun n k => (W n k).Seed, fun n k => (W n k).ms, fun n k => (W n k).law,
    fun n k => (W n k).policy,
    fun n k => ⟨(W n k).probability,(W n k).admissible,output_cap _ k⟩,
    fun k n hd hk => (W n k).value ⟨hd,hk⟩, fun n k => (W n k).calls⟩

end
end Secretary.Budget
