import Secretary.Shares

/-! Given the unlabelled birth times of a core, assign distinct
labels by a uniform permutation. Each slot receives the mean share. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def uniform (_p : Equiv.Perm α) := 1 / (Fintype.card (Equiv.Perm α) : ℝ)

theorem uniform_mass : (∑ p : Equiv.Perm α, uniform p) = 1 := by
  have h : 0 < (Fintype.card (Equiv.Perm α) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩)
  simp only [uniform,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem slot_average (q : α → ℝ) (i : α) :
    ∑ p : Equiv.Perm α, uniform p * q (p i) = (∑ j, q j) / Fintype.card α := by
  let a := fun j => ∑ p : Equiv.Perm α, uniform p * q (p j)
  have he (j : α) : a j = a i := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ ?_
    intro p
    simp [uniform,Equiv.Perm.mul_apply]
  have h : (Fintype.card α : ℝ) * a i = ∑ j, q j := by
    calc
      _ = ∑ j, a j := by simp [he]
      _ = ∑ p : Equiv.Perm α, uniform p * ∑ j, q j := by
        unfold a
        rw [sum_comm]
        exact sum_congr rfl fun p _ => by rw [← mul_sum,Equiv.sum_comp p]
      _ = _ := by rw [← sum_mul,uniform_mass,one_mul]
  have hp : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
  exact (eq_div_iff hp.ne').mpr
    ((mul_comm _ _).trans h)

variable {n : ℕ} (O : Items n) (S : Finset O)

def labels (p : Equiv.Perm O) : Items n :=
  S.map (p.toEmbedding.trans (Function.Embedding.subtype (· ∈ O)))

theorem labels_subset (p : Equiv.Perm O) : labels O S p ⊆ O := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact (p j).property

theorem labels_card (p : Equiv.Perm O) : (labels O S p).card = S.card := card_map _

theorem labels_mono (p : Equiv.Perm O) {S T : Finset O} (h : S ⊆ T) :
    labels O S p ⊆ labels O T p := map_subset_map.mpr h

theorem labels_average {f : Objective n} {q : Fin n → ℝ} (hq : Profiles.Shares f O q) :
    (S.card : ℝ) / O.card * f O ≤
      ∑ p : Equiv.Perm O, uniform p * f (labels O S p) := by
  have hq' : (∑ j : O, q j) = f O := by
    rw [univ_eq_attach,sum_attach,hq.total]
  calc
    _ = ∑ j ∈ S, ∑ p : Equiv.Perm O, uniform p * q (p j) := by
      have he (j : O) := slot_average (fun i : O => q i) j
      simp only [he,hq',Fintype.card_coe,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold uniform; positivity)
      have h := hq.lower _ (labels_subset O S p)
      rw [labels,sum_map] at h
      exact h

end
end Secretary.RankStop
