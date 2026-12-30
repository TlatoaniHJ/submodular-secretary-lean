import Secretary.Generic
import Secretary.Profile

/-! First-stop value by layers and exclusion of outsiders when the
core fills all positions above a separating height. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

theorem above_mono (g : Fin n → ℝ) (z : ℝ) {S T : Items n} (h : S ⊆ T) :
    above S g z ⊆ above T g z :=
  filter_subset_filter _ h

theorem above_winners (ℓ : ℕ) (S : Items n) (g : Fin n → ℝ) (z : ℝ) :
    (above (winners ℓ S g) g z).card = min ℓ (above S g z).card := by
  by_cases hh : above S g z ⊆ winners ℓ S g
  · have he : above (winners ℓ S g) g z = above S g z := by
      refine Subset.antisymm (above_mono g z (winners_subset _ _ _)) ?_
      exact fun i hi => mem_filter.mpr ⟨hh hi,(mem_filter.mp hi).2⟩
    rw [he,min_eq_right ((card_le_card hh).trans (winners_card _ _ _))]
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp hh
  obtain ⟨his,hz,hv⟩ := mem_filter.mp hi
  obtain ⟨hc,hg⟩ := ranked ℓ S g i his ho
  have he : above (winners ℓ S g) g z = winners ℓ S g :=
    filter_true_of_mem fun j hj => ⟨hz,hv.trans (hg j hj)⟩
  have h := card_le_card (above_mono g z (winners_subset ℓ S g))
  rw [he,hc] at h ⊢
  exact (min_eq_left h).symm

def singles (i : Fin n) := f {i}

def firstGroup (e : Stop) (P : Items n) := winners e.rank P (singles f)

def opening (e : Stop) (P : Items n) (z : ℝ) : ℝ :=
  (min e.rank (above P (singles f) z).card : ℕ) / (e.rank : ℝ)

theorem height_mass (P : Items n) (g : Fin n → ℝ) (hg : ∀ i ∈ P, 0 ≤ g i) :
    Payments.Mass (height P g) (∑ i ∈ P, g i) := by
  have he : height P g = fun z => ∑ i ∈ P, Payments.layer (g i) z := by
    funext z
    simp [height,above,Payments.layer,Set.indicator]
  have hi (i : Fin n) (h : i ∈ P) := Payments.layer_mass (g i) (hg i h)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i h => (hi i h).1),?_⟩
  rw [integral_finsetSum _ (fun i h => (hi i h).1)]
  exact sum_congr rfl fun i h => (hi i h).2

theorem opening_value (e : Stop) (P : Items n) (hn : Nonnegative f) :
    Integrable (opening f e P) volume ∧
    (∫ z, opening f e P z) ≤ mean f ∅ e.rank (firstGroup f e P) := by
  have he : opening f e P = fun z => height (firstGroup f e P) (singles f) z / e.rank := by
    funext z
    rw [opening,height,firstGroup,above_winners]
  obtain ⟨hi,hv⟩ := height_mass (firstGroup f e P) (singles f) (fun i _ => hn _)
  rw [he]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,hv,mean]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum ?_) (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (hn ∅)))
  intro i _
  simp only [buy,insert_empty_eq,singles]
  split
  · exact le_rfl
  · exact le_of_not_gt ‹_›

def protectedCore (O C : Items n) (e : Stop) : Prop :=
  ∃ z, e.rank ≤ (above C (singles f) z).card ∧ above (univ \ O) (singles f) z = ∅

theorem opening_exclusion {O C P : Items n} {e : Stop}
    (hc : C ⊆ P) (hp : protectedCore f O C e) : firstGroup f e P ⊆ O := by
  obtain ⟨z,hz,ho⟩ := hp
  have h := hz.trans (card_le_card (above_mono (singles f) z hc))
  have he : above (firstGroup f e P) (singles f) z = firstGroup f e P := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [firstGroup,above_winners,min_eq_left h]
    exact winners_card _ _ _
  intro i hi
  by_contra hx
  have hm := (mem_filter.mp (he.symm ▸ hi : i ∈ above (firstGroup f e P) (singles f) z)).2
  have hh : i ∈ above (univ \ O) (singles f) z :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,hm⟩
  simp [ho] at hh

end
end Secretary.RankStop
