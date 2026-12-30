import Secretary.RingPacking

/-! Contraction losses are increasing in the weights and in the set of
earlier contractions. Summing over independent nominees costs at most
the value of the original extension. -/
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

variable (A T : Items n) (w : Fin n → ℝ)

def contraction (c : Fin n) := worth M A T w - worth M (insert c A) T w

theorem contraction_integral (ha : M.indep A = true) (hw : ∀ i, 0 ≤ w i)
    {c : Fin n} (hc : M.indep (insert c A) = true) :
    Integrable (fun v => extensionRank M A T w v - extensionRank M (insert c A) T w v) volume ∧
      (∫ v, extensionRank M A T w v - extensionRank M (insert c A) T w v) =
        contraction M A T w c := by
  obtain ⟨hi,he⟩ := worth_integral M A T w ha hw
  obtain ⟨hj,hg⟩ := worth_integral M (insert c A) T w hc hw
  exact ⟨hi.sub hj,by rw [integral_sub hi hj,he,hg,contraction]⟩

variable {A w} {c : Fin n}

theorem contraction_nonneg (hw : ∀ i, 0 ≤ w i) (hc : M.indep (insert c A) = true) :
    0 ≤ contraction M A T w c := by
  obtain ⟨hk,hi⟩ := packing_valid M (insert c A) T w hc
  exact sub_nonneg.mpr (worth_upper M A T w hw
    (hk.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert c A)))
    (M.hereditary (Finset.union_subset_union (Finset.subset_insert c A) Finset.Subset.rfl) hi))

theorem extensionRank_diff (h : c ∉ A) (v : ℝ) :
    extensionRank M A T w v - extensionRank M (insert c A) T w v =
      1 + (M.rank (A ∪ above T w v) : ℝ) - M.rank (insert c (A ∪ above T w v)) := by
  rw [extensionRank,extensionRank,Finset.card_insert_of_notMem h,Finset.insert_union,Nat.cast_add,
    Nat.cast_one]
  ring

theorem contraction_mono {B : Items n} {u : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : w ≤ u) (hab : A ⊆ B) (hc : c ∉ B)
    (hi : M.indep (insert c B) = true) :
    contraction M A T w c ≤ contraction M B T u c := by
  have hu : ∀ i, 0 ≤ u i := fun i => (hw i).trans (h i)
  have hb := M.hereditary (Finset.subset_insert _ _) hi
  obtain ⟨hi₁,he₁⟩ := contraction_integral M A T w (M.hereditary hab hb) hw
    (M.hereditary (Finset.insert_subset_insert c hab) hi)
  obtain ⟨hi₂,he₂⟩ := contraction_integral M B T u hb hu hi
  rw [← he₁,← he₂]
  refine integral_mono hi₁ hi₂ ?_
  intro v
  have hsub : above T w v ⊆ above T u v := by
    intro i he
    obtain ⟨ht,hl,hr⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨ht,hl,hr.trans (h i)⟩
  have hh := M.rank_increment (Finset.union_subset_union hab hsub) {c}
  simp only [Finset.union_singleton] at hh
  dsimp only
  rw [extensionRank_diff M T (fun h' => hc (hab h')) v,extensionRank_diff M T hc v]
  have he : (M.rank (insert c (B ∪ above T u v)) : ℝ) + M.rank (A ∪ above T w v) ≤
      M.rank (insert c (A ∪ above T w v)) + (M.rank (B ∪ above T u v) : ℝ) := by
    exact_mod_cast hh
  linarith only [he]

theorem contraction_sum_le (hw : ∀ i, 0 ≤ w i) {C : Items n}
    (hd : Disjoint A C) (hi : M.indep (A ∪ C) = true) :
    (∑ c ∈ C, contraction M A T w c) + worth M (A ∪ C) T w ≤ worth M A T w := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C hc ih =>
    have hn := Finset.disjoint_insert_right.mp hd
    rw [Finset.union_insert] at hi
    have hp := ih hn.2 (M.hereditary (Finset.subset_insert _ _) hi)
    have hne : c ∉ A ∪ C := fun hh => hc ((Finset.mem_union.mp hh).resolve_left hn.1)
    have he := contraction_mono M T hw le_rfl Finset.subset_union_left hne hi
    rw [Finset.sum_insert hc,Finset.union_insert]
    change contraction M A T w c ≤ worth M (A ∪ C) T w - worth M (insert c (A ∪ C)) T w at he
    linarith only [hp,he]

theorem contraction_sum (hw : ∀ i, 0 ≤ w i) {C : Items n}
    (hd : Disjoint A C) (hi : M.indep (A ∪ C) = true) :
    (∑ c ∈ C, contraction M A T w c) ≤ worth M A T w :=
  (le_add_of_nonneg_right (worth_nonneg M (A ∪ C) T w hw)).trans
    (contraction_sum_le M T hw hd hi)

theorem worth_step {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hi : M.indep (insert c A) = true) :
    worth M A T w ≤ worth M (insert c A) T u + contraction M A T w c +
      ∑ i ∈ T.erase c, max 0 (w i - u i) := by
  let K := packing M (insert c A) T w
  obtain ⟨hk,hk'⟩ := packing_valid M (insert c A) T w hi
  have h₁ := worth_upper M (insert c A) T u hu hk hk'
  have hsub : K ⊆ T.erase c := by
    intro i hh
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp (hk hh)
    exact Finset.mem_erase.mpr ⟨fun e => hn (Finset.mem_insert.mpr (.inl e)),ht⟩
  have h₂ : worth M (insert c A) T w - ∑ i ∈ K, u i ≤
      ∑ i ∈ T.erase c, max 0 (w i - u i) := by
    unfold worth
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum (fun i _ => le_max_right (0:ℝ) (w i - u i))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _)
  rw [contraction]
  dsimp only [K] at h₂
  linarith only [h₁,h₂]


end
end Secretary.General.Forecast.Rings
