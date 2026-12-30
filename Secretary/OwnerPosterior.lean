import Secretary.DelayedBirth
import Secretary.RankDrift

/-! At a potential purchase, bound the expected number of newly low
unbought owners visible at horizon t. The event for a fixed owner i
is stable because every nominee causing this event is distinct from i. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (V z : ℝ) (O : List (Fin n))

def hits (i : Fin n) : Value n := fun A U =>
  ((roster M f A U).filter fun j => i ∈ lost M f V z O A j).card

theorem hits_stable (i : Fin n) : Stable M i (hits M f V z O i) := by
  constructor
  · intro A U
    exact Nat.cast_nonneg _
  · intro A U hi
    have h (j : Fin n) : i ∉ lost M f V z O A j :=
      fun hj => (mem_filter.mp hj).2.1 (mem_insert_of_mem hi)
    simp [hits,h]
  · intro A U ha hi hn
    apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hr,hl⟩ := mem_filter.mp hj
    have hne : j ≠ i := by
      rintro rfl
      exact (mem_filter.mp hl).2.1 (by simp)
    have hu := (mem_sdiff.mp ((nominee_basis M univ A U (fun i => f (insert i A))
      ha (subset_univ _) hi).1 hr)).1
    have hsub : A ⊆ U.erase i := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => hn (h ▸ hx),ha hx⟩
    exact mem_filter.mpr ⟨nominees_restrict M univ A (fun i => f (insert i A)) hsub
      (erase_subset _ _) (subset_univ _) hi
      (mem_inter.mpr ⟨hr,mem_erase.mpr ⟨hne,hu⟩⟩),hl⟩

def lostCount : Value n := fun A U =>
  ∑ j ∈ roster M f A U, ((lost M f V z O A j).card : ℝ)

def lostSample : Probe n := fun A U S =>
  ∑ j ∈ roster M f A U, ((lost M f V z O A j ∩ S).card : ℝ)

theorem hits_sum :
    (∑ i, current (hits M f V z O i)) = current (lostCount M f V z O) := by
  funext A U S
  simp only [Finset.sum_apply,current,hits,lostCount,← sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_boole]
  simp

theorem sampled_sum :
    (∑ i, sampled i (hits M f V z O i)) = lostSample M f V z O := by
  funext A U S
  simp only [Finset.sum_apply,sampled,hits,lostSample,← sum_boole]
  rw [← sum_filter,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_boole]
  congr 2
  ext i
  simp [and_comm]

theorem mean_sum (g : Fin n → Probe n) (D : Items n) (t s : ℝ) :
    mean M f (∑ i ∈ D, g i) t s = ∑ i ∈ D, mean M f (g i) t s := by
  induction D using Finset.induction_on with
  | empty => simp [mean_zero]
  | @insert i D hi ih => rw [sum_insert hi,sum_insert hi,mean_add,ih]

theorem owner_posterior (t s : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    mean M f (lostSample M f V z O) t s ≤
      t * mean M f (current (lostCount M f V z O)) t s := by
  rw [← sampled_sum,← hits_sum,mean_sum,mean_sum,mul_sum]
  exact sum_le_sum fun i _ => posterior M f i _ (hits_stable M f V z O i) t s ht

theorem sampled_damage (t s : ℝ) :
    mean M f (damage M f V z (ownerSet f V z O ∅)) t s ≤
      mean M f (lostSample M f V z O) t s := by
  apply mean_le
  intro A U S ha hi
  apply sum_le_sum
  intro j hj
  have hI := (chosen M f A U ha hi (show ring (roster M f A U) j = some j by
    simp [ring,hj])).2
  exact Nat.cast_le.mpr (owner_loss M f V z A S j O hI)

end
end Secretary.Master.Probe
