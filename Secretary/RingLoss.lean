import Secretary.RingGrowth
import Secretary.FixedScan

/-! A fixed-order matroid scan counts the owners lost to contraction
by an independent set of exterior labels. -/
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

open Payments.Track

def losses (P A D T : Items n) :=
  let J := (P \ A) ∩ T
  J \ counted M (P ∩ A ∪ D) J

variable {P A D S T : Items n}

theorem losses_subset : losses M P A D T ⊆ (P \ A) ∩ T := Finset.sdiff_subset

theorem losses_mono (hst : S ⊆ T) : losses M P A D S ⊆ losses M P A D T := by
  intro i hi
  have h := Finset.inter_subset_inter (Finset.Subset.refl (P \ A)) hst
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨h hx,fun hc => hn
    (scan_restrict M _ _ _ h (Finset.mem_inter.mpr ⟨hc,hx⟩))⟩

def contracted (P D T : Items n) : ℝ :=
  (M.rank (P ∩ T ∪ D) : ℝ) - M.rank (P ∩ T)

theorem losses_rank (hp : M.indep P = true) (hi : M.indep (P ∩ A ∪ D) = true)
    (hd : Disjoint (P ∩ A) D) (ha : A ⊆ T) :
    contracted M P D T + ((losses M P A D T).card : ℝ) = D.card := by
  have he : P ∩ T = P ∩ A ∪ ((P \ A) ∩ T) := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_sdiff]
    have : i ∈ A → i ∈ T := fun h => ha h
    tauto
  have hdis : Disjoint (P ∩ A) ((P \ A) ∩ T) := Finset.disjoint_left.mpr fun _ h h' =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h').1).2 (Finset.mem_inter.mp h).2
  have hu : P ∩ A ∪ D ∪ ((P \ A) ∩ T) = P ∩ T ∪ D := by rw [he]; ac_rfl
  have hc := scan_size M (P ∩ A ∪ D) ((P \ A) ∩ T)
  rw [hu,Payments.independent_rank M _ hi,Finset.card_union_of_disjoint hd] at hc
  have hh : counted M (P ∩ A ∪ D) ((P \ A) ∩ T) ⊆ (P \ A) ∩ T := Finset.filter_subset _ _
  have ht := Finset.card_sdiff_add_card_eq_card hh
  have hr := Payments.independent_rank M _ (M.hereditary
    (Finset.inter_subset_left (s₂:=T)) hp)
  have hb := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hdis] at hb
  have hd' : M.rank (P ∩ T ∪ D) + (losses M P A D T).card =
      M.rank (P ∩ T) + D.card := by
    simp only [losses]
    omega
  unfold contracted
  linarith only [show (M.rank (P ∩ T ∪ D) : ℝ) + (losses M P A D T).card =
    (M.rank (P ∩ T) : ℝ) + D.card by exact_mod_cast hd']

theorem losses_le (hp : M.indep P = true) (hi : M.indep (P ∩ A ∪ D) = true)
    (hd : Disjoint (P ∩ A) D) : ((losses M P A D univ).card : ℝ) ≤ D.card := by
  rw [← losses_rank M hp hi hd (Finset.subset_univ A)]
  exact le_add_of_nonneg_left (sub_nonneg.mpr (Nat.cast_le.mpr
    (M.rank_mono Finset.subset_union_left)))


end
end Secretary.General.Forecast.Rings
