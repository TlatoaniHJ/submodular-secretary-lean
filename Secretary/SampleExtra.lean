import Secretary.SamplePad

/-! Extend the already padded optimum by leaving additional low
dummies out of the core. The three profile counts do not change. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open Profiles
variable (m : ℕ)

variable (f : Objective n) (O : Items n) (q : Fin n → ℝ) {k : ℕ}

def zeroMore (u : Fin n → ℝ) (i : Fin (n+m)) := if h : i.val < n then u ⟨i.val,h⟩ else 0

theorem zeroMore_real (u : Fin n → ℝ) (i : Fin n) :
    zeroMore m u (Fin.castAdd m i) = u i := dite_eq_left i.isLt

theorem realPart_small (S : Items (n+m)) : (Profiles.realPart m S).card ≤ S.card := by
  rw [← card_map (Fin.castAddEmb m),realPart_section]
  exact card_le_card inter_subset_right

theorem optimum_map (ho : IsOptimum k f O) :
    IsOptimum k (pad m f) (O.map (Fin.castAddEmb m)) := by
  rw [IsOptimum,card_map,pad_map]
  exact ⟨ho.1,fun S h => ho.2 _ ((realPart_small m S).trans h)⟩

theorem shares_map (hq : Shares f O q) :
    Shares (pad m f) (O.map (Fin.castAddEmb m)) (zeroMore m q) := by
  constructor
  · rw [sum_map,pad_map]
    simp only [Fin.castAddEmb_apply,zeroMore_real,hq.total]
  intro C hc
  let S := Profiles.realPart m C
  have he : S.map (Fin.castAddEmb m) = C :=
    (realPart_section m C).trans (inter_eq_right.mpr (hc.trans (map_subset_map.mpr (subset_univ _))))
  have hs := map_subset_map.mp (he.symm ▸ hc :
    S.map (Fin.castAddEmb m) ⊆ O.map (Fin.castAddEmb m))
  rw [← he,sum_map,pad_map]
  simp only [Fin.castAddEmb_apply,zeroMore_real]
  exact hq.lower S hs

theorem above_map (z : ℝ) :
    above (O.map (Fin.castAddEmb m)) (zeroMore m q) z =
      (above O q z).map (Fin.castAddEmb m) := by
  unfold above
  rw [filter_map]
  simp only [Function.comp_def,Fin.castAddEmb_apply,zeroMore_real]

theorem above_rest (z : ℝ) :
    above (univ \ O.map (Fin.castAddEmb m)) (zeroMore m q) z =
      (above (univ \ O) q z).map (Fin.castAddEmb m) := by
  ext i
  by_cases h : i.val < n
  · obtain ⟨a,rfl⟩ : ∃ a : Fin n, i = Fin.castAdd m a := ⟨⟨i.val,h⟩,rfl⟩
    change (Fin.castAddEmb m) a ∈ _ ↔ (Fin.castAddEmb m) a ∈ _
    rw [mem_map']
    simp only [above,mem_filter,mem_sdiff,mem_univ,true_and,mem_map']
    rw [Fin.castAddEmb_apply,zeroMore_real]
  · have ha : i ∉ (above (univ \ O) q z).map (Fin.castAddEmb m) := by
      intro hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact h a.isLt
    refine iff_of_false ?_ ha
    intro hmem
    have he := (mem_filter.mp hmem).2
    rw [zeroMore,dite_eq_right h] at he
    exact he.1.not_ge he.2

theorem sampleReward_map (cap : ℕ) (R : Rate) (z : ℝ) :
    sampleReward (zeroMore m (fun i => f {i})) (zeroMore m q) (O.map (Fin.castAddEmb m)) cap R z =
      reward f O q cap R z := by
  simp only [sampleReward,reward,coreCount,outsiders,shareCount,height,above_map,above_rest,card_map]

end
end Secretary.RankStop
