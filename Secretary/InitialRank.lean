import Secretary.SampleRank
import Secretary.BirthLaw
import Secretary.Observe

/-! The initial contribution to the sampling-horizon inequality.
Each owner is present with probability t. The additional term is the
sampled exterior rank after contracting the sampled owners. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.Payments
open Residual Calendar
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z t : ℝ)

theorem mean_visible (P : Items n) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ b, ((P ∩ visible b t).card : ℝ) ∂birthLaw n) = t * P.card := by
  have he (b : Fin n → ℝ) : ((P ∩ visible b t).card : ℝ) =
      ∑ i ∈ P, if b i ≤ t then (1:ℝ) else 0 := by
    have hh : P ∩ visible b t = P.filter fun i => b i ≤ t := by ext; simp
    rw [hh,← sum_filter]
    simp
  have hi (i : Fin n) : Integrable (fun b => if b i ≤ t then (1:ℝ) else 0) (birthLaw n) :=
    (integrable_const (1:ℝ)).indicator (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hm (i : Fin n) : (∫ b, if b i ≤ t then (1:ℝ) else 0 ∂birthLaw n) = t := by
    simpa using separate i (fun _ => 1) t ht (by intros; rfl)
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [hm,mul_comm]

def extra (S : Items n) :=
  let P := ownerSet f (f O.toFinset) z O ∅ ∩ S
  let X := exterior f (f O.toFinset) z M O ∩ S
  M.rank (P ∪ X) - P.card

theorem independent_rank (A : Items n) (hi : M.indep A = true) : M.rank A = A.card :=
  (show Basis M A A from ⟨Subset.rfl,hi,fun _ ha hn => (hn ha).elim⟩).card.symm

theorem initial_mean (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep O.toFinset = true) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let P := ownerSet f (f O.toFinset) z O ∅
    (∫ b, (rank M ∅ (visible b t) P f (f O.toFinset) z : ℝ) ∂birthLaw n) = t * P.card ∧
    (∫ b, (rank M ∅ (visible b t) (population M f O z) f (f O.toFinset) z : ℝ) ∂birthLaw n) =
      t * P.card + ∫ b, (extra M f O z (visible b t) : ℝ) ∂birthLaw n := by
  let P := ownerSet f (f O.toFinset) z O ∅
  let X := exterior f (f O.toFinset) z M O
  have hI (S : Items n) : M.indep (P ∩ S) = true :=
    M.hereditary (inter_subset_left.trans (owner_subset f _ z O ∅)) hi
  have hP : P ⊆ population M f O z := subset_union_left
  have h₁ (S : Items n) : rank M ∅ S P f (f O.toFinset) z = (P ∩ S).card := by
    rw [initial_high M f O S P z hm hf hP, independent_rank M _ (hI S)]
  have h₂ (S : Items n) : rank M ∅ S (population M f O z) f (f O.toFinset) z =
      (P ∩ S).card + extra M f O z S := by
    rw [initial_high M f O S _ z hm hf Subset.rfl]
    change M.rank ((P ∪ X) ∩ S) = (P ∩ S).card + (M.rank (P ∩ S ∪ X ∩ S) - (P ∩ S).card)
    rw [union_inter_distrib_right,Nat.add_sub_of_le (M.rank_lower _ _ (hI S) subset_union_left)]
  have hj : Integrable (fun b => ((P ∩ visible b t).card : ℝ)) (birthLaw n) := by
    apply observable t []
    intro b c he _
    rw [he]
  have hk : Integrable (fun b => (extra M f O z (visible b t) : ℝ)) (birthLaw n) := by
    apply observable t []
    intro b c he _
    rw [he]
  dsimp only
  constructor
  · simp only [show ∀ S, rank M ∅ S (ownerSet f (f O.toFinset) z O ∅) f (f O.toFinset) z = (P ∩ S).card from h₁]
    exact mean_visible t P ht
  · simp only [h₂,Nat.cast_add]
    rw [integral_add hj hk,mean_visible t P ht]

end
end Secretary.Payments
