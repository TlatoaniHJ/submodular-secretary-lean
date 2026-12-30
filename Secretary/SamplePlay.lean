import Secretary.SampleLaw

/-! Expected value of the physical sample policy in terms of
independent Bernoulli marks and a uniform order. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

def positiveGain (s : Fin n → ℝ) (p : ℝ) :=
  ∑ ω : SampleSpace n, sampleWeight p ω *
    f (poolBuy f ((poolOrder (positives b (f ∅) s ω.1) ω.2).take k))

theorem positiveList_pool (U : Items n) (π : Equiv.Perm (Fin n)) :
    positiveList b f U (poolOrder (univ \ U) π) =
      poolOrder (positives b (f ∅) (fun i => f {i}) U) π := by
  unfold positiveList poolOrder
  rw [List.filter_filter]
  congr 1
  ext i
  simp [positives,qualifies]
  tauto

theorem samplePlay_eq (ω : SampleSpace n) :
    samplePlay b k f ω.1.card (markedFirst ω) =
      f (poolBuy f ((poolOrder (positives b (f ∅) (fun i => f {i}) ω.1) ω.2).take k)) := by
  have he : (poolOrder ω.1 ω.2).toFinset = ω.1 := by ext; simp [poolOrder_mem]
  unfold samplePlay markedFirst
  rw [← poolOrder_size ω.1 ω.2,List.take_left,List.drop_left,he,positiveList_pool]

theorem positiveGain_eq (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    positiveGain b k f (fun i => f {i}) p =
      expectedValue (sampleLaw p n) (sampleTree b k n).compile k f := by
  rw [← sample_expectation b k f p hp]
  simp only [positiveGain,samplePlay_eq]


end
end Secretary.RankStop
