import Secretary.OpeningCorrelation

/-! Uniform core permutations sample without replacement. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

variable {α : Type} [Fintype α] [DecidableEq α]

theorem transport (S T : Finset α) (h : S.card = T.card) :
    ∃ τ : Equiv.Perm α, S.map τ.toEmbedding = T := by
  let t : S ≃ T := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨t.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  change t.extendSubtype i ∈ T
  rw [Equiv.extendSubtype_apply_of_mem t i hi]
  exact (t ⟨i,hi⟩).property

theorem permutation_sample (S : Finset α) (g : Finset α → ℝ) :
    ∑ p : Equiv.Perm α, uniform p * g (S.map p.toEmbedding) =
      (∑ T ∈ powersetCard S.card univ, g T) / (Fintype.card α).choose S.card := by
  let F (T : Finset α) := ∑ p : Equiv.Perm α, uniform p * g (T.map p.toEmbedding)
  have he (T : Finset α) (h : T ∈ powersetCard S.card univ) : F T = F S := by
    obtain ⟨τ,rfl⟩ := transport S T (mem_powersetCard.mp h).2.symm
    refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_
    intro p
    rw [map_map]
    rfl
  have hj (p : Equiv.Perm α) :
      ∑ T ∈ powersetCard S.card univ, g (T.map p.toEmbedding) =
        ∑ T ∈ powersetCard S.card univ, g T := by
    apply sum_bijective p.finsetCongr p.finsetCongr.bijective
    · simp [mem_powersetCard]
    · intros; rfl
  have hp : (0:ℝ) < (Fintype.card α).choose S.card :=
    Nat.cast_pos.mpr (Nat.choose_pos (card_le_univ _))
  apply (eq_div_iff hp.ne').mpr
  calc
    _ = ∑ T ∈ powersetCard S.card univ, F T := by
      rw [sum_congr rfl he,sum_const,card_powersetCard,card_univ,nsmul_eq_mul,mul_comm]
    _ = _ := by
      unfold F
      rw [sum_comm]
      simp only [← mul_sum,hj,← sum_mul,uniform_mass,one_mul]

theorem intersection_count (A : Finset α) (c h : ℕ) (hh : h ≤ c) :
    ((powersetCard c univ).filter (fun T => (T ∩ A).card = h)).card =
      A.card.choose h * (Fintype.card α - A.card).choose (c-h) := by
  rw [← card_compl,← card_powersetCard,← card_powersetCard,← card_product]
  have split (U V : Finset α) (hu : U ⊆ A) (hv : V ⊆ Aᶜ) :
      (U ∪ V) ∩ A = U ∧ (U ∪ V) \ A = V := by
    have a (i : α) : i ∈ U → i ∈ A := fun hi => hu hi
    have b (i : α) : i ∈ V → i ∉ A := fun hi => mem_compl.mp (hv hi)
    constructor <;> ext <;> simp only [mem_inter,mem_union,mem_sdiff] <;> grind
  apply card_bij' (fun T _ => (T ∩ A,T \ A)) (fun p _ => p.1 ∪ p.2)
  · intro T ht
    obtain ⟨hc,he⟩ := mem_filter.mp ht
    have ht' := (mem_powersetCard.mp hc).2
    have hcnt := card_sdiff_add_card_inter T A
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨fun _ h => mem_compl.mpr (mem_sdiff.mp h).2,by dsimp; omega⟩⟩
  · rintro ⟨U,V⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    obtain ⟨⟨hu,hu'⟩,hv,hv'⟩ := hp
    have hd := (subset_compl_iff_disjoint_right.mp hv).symm.mono_left hu
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [card_union_of_disjoint hd,hu',hv']
      omega
    · rw [(split U V hu hv).1,hu']
  · intro T _
    rw [union_comm,sdiff_union_inter]
  · rintro ⟨U,V⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    exact Prod.ext (split U V hp.1.1 hp.2.1).1 (split U V hp.1.1 hp.2.1).2

def hyp (k a c : ℕ) (g : ℕ → ℝ) :=
  (∑ h ∈ range (c+1), ((a.choose h * (k-a).choose (c-h) : ℕ) : ℝ) * g h) / k.choose c

theorem sample_hits (S A : Finset α) (g : ℕ → ℝ) :
    ∑ p : Equiv.Perm α, uniform p * g (hits S A p) =
      hyp (Fintype.card α) A.card S.card g := by
  have he (p : Equiv.Perm α) : hits S A p = (S.map p.toEmbedding ∩ A).card := by
    have hm : S.map p.toEmbedding ∩ A = (S.map p.toEmbedding).filter fun i => i ∈ A := by
      ext; simp
    rw [hm,filter_map,card_map]
    rfl
  simp only [he]
  rw [permutation_sample S (fun T => g (T ∩ A).card),hyp]
  congr 1
  have hb (T : Finset α) (h : T ∈ powersetCard S.card univ) : (T ∩ A).card ∈ range (S.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp h).2))
  rw [← sum_fiberwise_of_maps_to hb]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_congr rfl (g := fun _ => g h) (fun T hT => congrArg g (mem_filter.mp hT).2),
    sum_const,nsmul_eq_mul,intersection_count A S.card h (Nat.le_of_lt_succ (mem_range.mp hh))]

end
end Secretary.RankStop
