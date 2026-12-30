import Secretary.SampleGain
import Secretary.Profile

/-! At each positive height, the threshold pool and the set of
labels reaching that height are nested. The two possibilities give
the admissible range for the number of core labels in the pool. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

open Profiles

def poolFits (cap a v g m : ℕ) : Prop :=
  (g ≤ a ∧ (m ≤ v ∨ v = cap)) ∨ (a ≤ g ∧ v ≤ m)

def credited (u a g : ℕ) := min u (g + u - a)

theorem pool_nested (s : Fin n → ℝ) (x : Fin n) (z : ℝ) :
    ahead s univ x ⊆ above univ s z ∨ above univ s z ⊆ ahead s univ x := by
  classical
  by_cases hz : 0 < z ∧ z ≤ s x
  · left
    intro i hi
    have h := (mem_filter.mp hi).2
    have hs : s x ≤ s i := le_of_not_gt (fun he => h (Or.inl he))
    exact mem_filter.mpr ⟨mem_univ _,hz.1,hz.2.trans hs⟩
  · right
    intro i hi
    obtain ⟨_,hi,he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _,fun h => hz ⟨hi,he.trans ?_⟩⟩
    rcases h with h|h
    · exact h.le
    · exact h.1.ge

theorem credited_le {Q A : Items n} (hq : Q ⊆ A) (h : G ⊆ A ∨ A ⊆ G) :
    credited Q.card A.card G.card ≤ (G ∩ Q).card := by
  unfold credited
  rcases h with h|h
  · have hs : G ∪ Q ⊆ A := union_subset h hq
    have hc := card_le_card hs
    have he := card_union_add_card_inter G Q
    omega
  · rw [inter_eq_right.mpr (hq.trans h)]
    exact min_le_left _ _

theorem fit_counts (cap : ℕ) {A B Q R : Items n} (hq : Q ⊆ A)
    (h : (G ⊆ A ∧ R ⊆ B) ∨ (A ⊆ G ∧ B ⊆ R)) :
    poolFits cap A.card (min cap B.card) G.card R.card ∧
      credited Q.card A.card G.card ≤ (G ∩ Q).card ∧
      min (min cap B.card) R.card ≤ (R ∩ B).card := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · refine ⟨Or.inl ⟨card_le_card h₁,?_⟩,credited_le hq (.inl h₁),?_⟩
    · have := card_le_card h₂
      omega
    · rw [inter_eq_left.mpr h₂]
      exact min_le_right _ _
  · refine ⟨Or.inr ⟨card_le_card h₁,(min_le_right _ _).trans (card_le_card h₂)⟩,
      credited_le hq (.inr h₁),?_⟩
    rw [inter_eq_right.mpr h₂]
    exact (min_le_left _ _).trans (min_le_right _ _)

theorem sample_fit (s q : Fin n → ℝ) (O : Items n) (x : Fin n)
    (hq : ∀ i ∈ O, q i ≤ s i) (cap : ℕ) (z : ℝ) :
    let P := ahead s univ x
    let C := P ∩ O
    let D := P \ C
    let a := (above O s z).card
    let v := min cap (above (univ \ O) s z).card
    poolFits cap a v C.card D.card ∧
      credited (shareCount O q z) a C.card ≤ (above C q z).card ∧
      min v D.card ≤ (above D s z).card := by
  let P := ahead s univ x
  let C := P ∩ O
  let D := P \ C
  have h : above O q z ⊆ above O s z := by
    intro i hi
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,hb,hc.trans (hq _ ha)⟩
  have ha : above O s z = above univ s z ∩ O := by ext; simp [above,and_comm]
  have hb : above (univ \ O) s z = above univ s z \ O := by ext; simp [above,and_comm]
  have hd : D = P \ O := by ext; simp [D,C]
  have ht : (C ⊆ above O s z ∧ D ⊆ above (univ \ O) s z) ∨
      (above O s z ⊆ C ∧ above (univ \ O) s z ⊆ D) := by
    rw [ha,hb,hd]
    rcases pool_nested s x z with hp|hp
    · exact Or.inl ⟨inter_subset_inter hp (Subset.refl O),sdiff_subset_sdiff hp (Subset.refl O)⟩
    · exact Or.inr ⟨inter_subset_inter hp (Subset.refl O),sdiff_subset_sdiff hp (Subset.refl O)⟩
  have hc : C ∩ above O q z = above C q z := by ext; simp only [C,above,mem_inter,mem_filter]; tauto
  have hr : D ∩ above (univ \ O) s z = above D s z := by
    rw [hd]
    ext
    simp only [mem_inter,mem_sdiff,mem_filter,above,mem_univ]
    tauto
  have he := fit_counts cap h ht
  rw [hc,hr] at he
  exact he


end
end Secretary.RankStop
