import Secretary.OpeningAverage

/-! Combine the hypergeometric core sample with the binomial count
of a fixed set of high outsiders. Truncation of the latter is safe. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable (O : Items n) (e : Stop)
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → ℝ → Items n)

def binomial (t : ℝ) (v : ℕ) (g : ℕ → ℝ) :=
  ∑ b ∈ range (v+1), (v.choose b : ℝ) * t^b * (1-t)^(v-b) * g b

def BinOutside : Prop :=
  ∀ V ⊆ univ \ O, ∀ g : ℕ → ℝ, (∑ ω, w ω * g (V ∩ P ω e.time).card) =
    binomial e.time V.card g

def taken (h b : ℕ) : ℝ := (min e.rank (h+b) : ℕ) / (e.rank : ℝ)

theorem taken_le (z : ℝ) (V : Items n) (hv : V ⊆ above (univ \ O) (singles f) z)
    (S : Finset O) (p : Equiv.Perm O) (R : Items n) :
    taken e (hits S (marked O (singles f) z) p) (V ∩ R).card ≤
      opening f e (labels O S p ∪ (R \ O)) z := by
  rw [marked_hits,taken,opening]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply min_le_min_left
  have he : V ∩ R ⊆ above (R \ O) (singles f) z := by
    intro i hi
    obtain ⟨hm,hR⟩ := mem_inter.mp hi
    obtain ⟨ho,hz⟩ := mem_filter.mp (hv hm)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hR,(mem_sdiff.mp ho).2⟩,hz⟩
  have hd : Disjoint (above (labels O S p) (singles f) z) (above (R \ O) (singles f) z) := by
    apply disjoint_left.mpr
    intro i hi h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (labels_subset O S p (mem_filter.mp hi).1)
  simp only [above,filter_union] at hd ⊢
  rw [card_union_of_disjoint hd]
  exact Nat.add_le_add_left (card_le_card he) _

def startX (k c u a v : ℕ) :=
  hyp k a c (fun h => binomial e.time v (taken e h)) / u

theorem first_average (q : Fin n → ℝ) (z : ℝ) (cap : ℕ) (B : ℝ → Finset O)
    (hw : ∀ ω, 0 ≤ w ω) (hb : BinOutside O e w P) :
    startX e O.card (B e.time).card (shareCount O q z) (coreCount f O z)
        (outsiders f O cap z) * height O q z ≤
      ∑ p : Equiv.Perm O, uniform p *
        firstLayer f e w (fun ω => births O B P p ω e.time) z := by
  unfold startX
  change _ / (shareCount O q z : ℝ) * (shareCount O q z : ℝ) ≤ _
  by_cases hu : shareCount O q z = 0
  · rw [hu,Nat.cast_zero,mul_zero]
    refine sum_nonneg fun p _ => mul_nonneg (by unfold uniform; positivity) ?_
    refine sum_nonneg fun ω _ => mul_nonneg (hw ω) ?_
    unfold opening
    positivity
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hu)]
  obtain ⟨V,hv,he⟩ := exists_subset_card_eq (show outsiders f O cap z ≤
    (above (univ \ O) (singles f) z).card from min_le_right _ _)
  have hV : V ⊆ univ \ O := hv.trans (filter_subset _ _)
  have h := sample_hits (B e.time) (marked O (singles f) z)
    (fun h => binomial e.time V.card (taken e h))
  rw [Fintype.card_coe,marked_card,he] at h
  refine h.symm.trans_le (sum_le_sum ?_)
  intro p _
  apply mul_le_mul_of_nonneg_left _ (by unfold uniform; positivity)
  rw [← he,← hb V hV]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (taken_le f O e z V hv (B e.time) p (P ω e.time)) (hw ω)

end
end Secretary.RankStop
