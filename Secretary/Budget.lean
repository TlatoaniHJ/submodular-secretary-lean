import SubmodularSecretary.Limits
import SubmodularSecretary.Record

/-! The singleton and asymptotic branches, with one common query interpreter
and one independent tape law. The discrete singleton rule ignores the tape. -/

open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Budget
open SubmodularSecretary.GeneralEveryK
noncomputable section

def record (n : ℕ) : Beyond.QueryPolicy (Beyond.ProbeSeed n) n where
  State := (ℝ × List (Priority n)) × ℕ
  initial := fun _ b => ((b, []), 1)
  step := fun st seen _ e =>
    .query ⟨{e} ∩ seen,inter_subset_right⟩ fun v =>
      .done (((st.1.1,st.1.2 ++ [toLex (v,e)]),st.2+1),
        decide (singletonCutoff n ≤ st.1.2.length ∧ st.1.1 < v ∧
          ∀ w ∈ st.1.2, w < toLex (v,e)))

theorem record_policy (n : ℕ) :
    (record n).toPolicy = Paper.reseed (singletonPolicy n (singletonCutoff n)).compile
      (fun _ : Beyond.ProbeSeed n => ()) := by rfl

theorem record_calls (n k : ℕ) (f : Objective n) (seed : Beyond.ProbeSeed n)
    (π : Equiv.Perm (Fin n)) : Beyond.queryCount (record n) k f seed π ≤ n+1 := by
  have h := Beyond.queryCount_le (record n) k 1 (fun _ _ _ _ _ => trivial) f seed π
  simpa [Nat.add_comm] using h

theorem record_admissible (n k : ℕ) :
    Admissible (Beyond.poissonProbeLaw n) (record n).toPolicy k := by
  let := Beyond.poissonProbeLaw_probability n
  intro f π
  rw [record_policy]
  simp only [Paper.reseed_output]
  exact integrable_const _

theorem record_value (n : ℕ) (hn : 1 ≤ n) (f : Objective n) (hf : Nonnegative f) :
    Real.exp (-1) * optimum 1 f ≤
      expectedValue (Beyond.poissonProbeLaw n) (record n).toPolicy 1 f := by
  let := Beyond.poissonProbeLaw_probability n
  have hp : MeasurePreserving (fun _ : Beyond.ProbeSeed n => ())
      (Beyond.poissonProbeLaw n) singletonLaw := by
    refine ⟨measurable_const, ?_⟩
    simp [Measure.map_const,singletonLaw]
  rw [record_policy,Paper.reseed_expectedValue _ _ _ _ _ hp (singleton_admissible _ _)]
  exact (singletonRule n hn).2.2.2 f hf

theorem margin : 0.32337 < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  linarith [Real.exp_one_lt_three]

theorem large_rate (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℕ, ∀ k, K ≤ k →
      0.32337 ≤ Real.exp (-1) - C * (logBudget k)^2 / k := by
  let δ := Real.sqrt ((Real.exp (-1) - 0.32337)/(C+1))
  have hd : 0 < (Real.exp (-1) - 0.32337)/(C+1) :=
    div_pos (sub_pos.mpr margin) (by linarith)
  obtain ⟨K, h⟩ := eventually_logBudget_sqrt_le δ (Real.sqrt_pos.mpr hd)
  refine ⟨K, fun k hk => ?_⟩
  have hlog : 0 ≤ logBudget k := Real.log_nonneg (by simp)
  have hs := pow_le_pow_left₀ (div_nonneg hlog (Real.sqrt_nonneg _)) (h k hk) 2
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg k),show δ^2 = _ from Real.sq_sqrt hd.le] at hs
  have hc := (le_div_iff₀ (by linarith : 0 < C+1)).mp hs
  have hnon := div_nonneg (sq_nonneg (logBudget k)) (Nat.cast_nonneg (α := ℝ) k)
  rw [mul_div_assoc]
  nlinarith

end
end Secretary.Budget
