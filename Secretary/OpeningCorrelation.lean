import Secretary.OpeningIntegral

/-! A permutation inequality for nested sets of birth slots. An event
that is increasing in the number of distinguished labels in the
earlier slots is positively correlated with the number of any subset
of those distinguished labels in the later slots. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable {α : Type} [Fintype α] [DecidableEq α]

def hits (S A : Finset α) (p : Equiv.Perm α) := (S.filter fun i => p i ∈ A).card

def slot (A : Finset α) (D : Equiv.Perm α → ℝ) (i : α) :=
  ∑ p : Equiv.Perm α, uniform p * (if p i ∈ A then D p else 0)

theorem slot_sum (T A : Finset α) (D : Equiv.Perm α → ℝ) :
    ∑ i ∈ T, slot A D i = ∑ p : Equiv.Perm α, uniform p * (D p * (hits T A p : ℝ)) := by
  unfold slot
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum]
  simp [hits,← sum_filter,mul_comm]

theorem slot_mono (S A U : Finset α) (hu : U ⊆ A) (g : ℕ → ℝ) (hg : Monotone g)
    (i j : α) (hj : j ∉ S) :
    slot U (fun p => g (hits S A p)) j ≤ slot U (fun p => g (hits S A p)) i := by
  let τ := Equiv.mulRight (Equiv.swap i j)
  unfold slot
  rw [← Equiv.sum_comp τ (fun p => uniform p * (if p i ∈ U then g (hits S A p) else 0))]
  apply sum_le_sum
  intro p _
  have he : τ p i = p j := by simp [τ,Equiv.Perm.mul_apply]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by unfold uniform; positivity)
  split
  next h =>
    apply hg
    apply card_le_card
    intro x hx
    obtain ⟨hxs,hx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxs,?_⟩
    by_cases hxi : x = i
    · rw [hxi,he]
      exact hu h
    have hxj : x ≠ j := by rintro rfl; exact hj hxs
    simpa [τ,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne hxi hxj] using hx
  · exact le_rfl

theorem slot_comparison (T : Finset α) (a : α → ℝ)
    (h : ∀ i ∈ T, ∀ j ∉ T, a j ≤ a i) :
    (T.card : ℝ) * ∑ i, a i ≤ (Fintype.card α : ℝ) * ∑ i ∈ T, a i := by
  have hb : (T.card : ℝ) * ∑ j ∈ Tᶜ, a j ≤ (Tᶜ.card : ℝ) * ∑ i ∈ T, a i := by
    calc
      _ = ∑ _i ∈ T, ∑ j ∈ Tᶜ, a j := by simp
      _ ≤ ∑ i ∈ T, ∑ _j ∈ Tᶜ, a i :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j (mem_compl.mp hj)
      _ = _ := by simp [mul_sum]
  have he : (Fintype.card α : ℝ) = T.card + (Tᶜ.card : ℝ) := by
    exact_mod_cast (card_add_card_compl T).symm
  rw [← sum_add_sum_compl T a,he,mul_add,add_mul]
  exact add_le_add le_rfl hb

theorem correlated (S T A U : Finset α) (hst : S ⊆ T) (hu : U ⊆ A)
    (g : ℕ → ℝ) (hg : Monotone g) (hn : Nonempty α) :
    (∑ p : Equiv.Perm α, uniform p * g (hits S A p)) *
        ((T.card : ℝ) / Fintype.card α * U.card) ≤
      ∑ p : Equiv.Perm α, uniform p * (g (hits S A p) * (hits T U p : ℝ)) := by
  have h := slot_comparison T (slot U (fun p => g (hits S A p)))
    (fun i _ j hj => slot_mono S A U hu g hg i j (fun a => hj (hst a)))
  have he (p : Equiv.Perm α) : hits univ U p = U.card := by
    have hh : (univ.filter fun i => p i ∈ U).map p.toEmbedding = U := by
      ext x
      simp
    exact (card_map _).symm.trans (congrArg Finset.card hh)
  rw [slot_sum,slot_sum] at h
  simp only [he,← mul_assoc,← sum_mul] at h
  have hf : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hn)
  field_simp
  convert h using 1
  ring

end
end Secretary.RankStop
