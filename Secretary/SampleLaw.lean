import Secretary.SampleUniform

/-! Probability law of the private sample size. Only the cardinality
of the seed is used by the policy. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

open MeasureTheory
variable (p : ℝ)

def sampleLaw (n : ℕ) : Measure (Items n) :=
  ∑ U : Items n, ENNReal.ofReal (sampleMass p univ U) • Measure.dirac U

theorem sampleMass_nonneg (hp : p ∈ Set.Icc (0:ℝ) 1) (U : Items n) :
    0 ≤ sampleMass p univ U := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold sampleMass
  positivity

theorem sampleLaw_probability (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw p n) := by
  have ht : (∑ U : Items n, sampleMass p univ U) = 1 := by
    simpa only [markMean,powerset_univ,mul_one] using markMean_const p (univ : Items n) 1
  constructor
  unfold sampleLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun U _ => sampleMass_nonneg p hp U),ht,
    ENNReal.ofReal_one]

theorem sample_integral (hp : p ∈ Set.Icc (0:ℝ) 1) (F : Items n → ℝ) :
    (∫ U, F U ∂sampleLaw p n) = markMean p univ F := by
  unfold sampleLaw markMean
  rw [integral_finsetSum_measure, powerset_univ]
  · apply sum_congr rfl
    intro U _
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (sampleMass_nonneg p hp U),
      smul_eq_mul]
  · intro U _
    exact Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top

theorem sample_admissible (hp : p ∈ Set.Icc (0:ℝ) 1) :
    Admissible (sampleLaw p n) (sampleTree b k n).compile k := by
  let := sampleLaw_probability p hp n
  exact fun _ _ => Integrable.of_finite

def samplePlay (a : ℕ) (l : List (Fin n)) :=
  f (poolBuy f ((positiveList b f (l.take a).toFinset (l.drop a)).take k))

theorem samplePlay_perm (U : Items n) (π : Equiv.Perm (Fin n)) :
    samplePlay b k f U.card ((List.finRange n).map π) =
      f (output (sampleTree b k n).compile k f U π) := by
  let l := (List.finRange n).map π
  have hu : (l.take U.card).length = U.card := by
    simp only [l,List.length_take,List.length_map,List.length_finRange]
    exact min_eq_left ((card_le_univ _).trans (by simp))
  have h := (sample_run b k f U _ (l.drop U.card) hu).1
  rw [List.take_append_drop] at h
  exact congrArg f h.symm

theorem sample_expectation (hp : p ∈ Set.Icc (0:ℝ) 1) :
    (∑ ω : SampleSpace n, sampleWeight p ω * samplePlay b k f ω.1.card (markedFirst ω)) =
      expectedValue (sampleLaw p n) (sampleTree b k n).compile k f := by
  rw [sample_uniform p (samplePlay b k f)]
  unfold expectedValue
  simp only [sample_integral p hp,markMean,powerset_univ,samplePlay_perm,uniform,one_div,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _


end
end Secretary.RankStop
