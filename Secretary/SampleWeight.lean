import Secretary.SampleMass

/-! The joint weights of a sample set and an independent order.
Inside a threshold event, swapping any two higher-priority labels
preserves those weights and swaps the corresponding pool order. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

variable (p : ℝ) (T : Items n) (x : Fin n) (b : ℕ)

def sampleWeight (ω : SampleSpace n) := sampleMass p univ ω.1 * uniform ω.2

def thresholdWeight (ω : SampleSpace n) :=
  if thresholdEvent T x b ω.1 then sampleWeight p ω else 0

theorem sampleWeight_sum (H : Items n → ℝ) :
    (∑ ω : SampleSpace n, sampleWeight p ω * H ω.1) = markMean p univ H := by
  rw [Fintype.sum_prod_type]
  unfold sampleWeight markMean
  rw [powerset_univ]
  apply sum_congr rfl
  intro U _
  dsimp only
  rw [← sum_mul,← mul_sum,uniform_mass,mul_one]

theorem thresholdWeight_sum (hx : x ∉ T) :
    (∑ ω, thresholdWeight p T x b ω) = thresholdProb p T.card b := by
  rw [← threshold_mass p hx,← sampleWeight_sum p]
  simp [thresholdWeight,mul_ite]

theorem sampleWeight_pos (hp : p ∈ Set.Icc (0:ℝ) 1) (ω : SampleSpace n) :
    0 ≤ sampleWeight p ω := by
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold sampleWeight sampleMass uniform
  positivity

theorem thresholdWeight_pos (hp : p ∈ Set.Icc (0:ℝ) 1) (ω : SampleSpace n) :
    0 ≤ thresholdWeight p T x b ω := by
  unfold thresholdWeight
  split
  · exact sampleWeight_pos p hp ω
  · exact le_rfl

theorem thresholdWeight_map (e : Equiv.Perm (Fin n)) (he : ∀ i, e i ∈ T ↔ i ∈ T)
    (hx : e x = x) (ω : SampleSpace n) :
    thresholdWeight p T x b (sampleRelabel e ω) = thresholdWeight p T x b ω := by
  have hT : T.map e.toEmbedding = T := by
    ext i
    rw [mem_map_equiv,← he (e.symm i),e.apply_symm_apply]
  have h1 : T ∩ ω.1.map e.toEmbedding = (T ∩ ω.1).map e.toEmbedding := by
    rw [map_inter,hT]
  have h2 : e.symm x = x := e.symm_apply_eq.mpr hx.symm
  change thresholdWeight p T x b (ω.1.map e.toEmbedding,e * ω.2) = _
  simp only [thresholdWeight,thresholdEvent,sampleWeight,sampleMass,uniform,h1,card_map,mem_map_equiv,h2]

theorem threshold_exchange (hx : x ∉ T) :
    exchangeable T (thresholdWeight p T x b) (sampleOrder T) := by
  intro i hi r hr F
  let e := Equiv.swap i r
  have he (a : Fin n) : e a ∈ T ↔ a ∈ T := by
    by_cases h : a = i
    · simp [h,e,hi,hr]
    by_cases h' : a = r
    · simp [h',e,hi,hr]
    unfold e
    rw [Equiv.swap_apply_of_ne_of_ne h h']
  have he' : e x = x := Equiv.swap_apply_of_ne_of_ne
    (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  apply Fintype.sum_equiv (sampleRelabel e)
  intro ω
  rw [thresholdWeight_map p T x b e he he',sampleOrder_map e he]

theorem threshold_bound (hp : p ∈ Set.Icc (0:ℝ) 1) (hx : x ∉ T)
    (f : Objective n) (hn : Nonnegative f) (hf : Submodular f) (hG : G ⊆ T)
    (k : ℕ) :
    let j := min k (T.card-b)
    poolValue T G f (poolNumerator G.card (T \ G).card j) * thresholdProb p T.card b ≤
      poolScale (T \ G).card * (T.card.descFactorial j : ℝ) *
        ∑ ω, thresholdWeight p T x b ω * f (poolBuy f ((poolOrder (T \ ω.1) ω.2).take k)) := by
  dsimp only
  rw [← thresholdWeight_sum p T x b hx]
  apply le_trans (ordered_pool_bound _ _ (thresholdWeight_pos p T x b hp)
    (threshold_exchange p T x b hx) (sampleOrder_nodup T) (sampleOrder_set T)
    f hn hf hG ((min_le_right k _).trans (Nat.sub_le T.card b)))
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro ω _
  by_cases h : thresholdEvent T x b ω.1
  · have hc : (T \ ω.1).card = T.card - b := by rw [card_sdiff,inter_comm,h.2]
    rw [← hc,sampleOrder_take]
  · simp [thresholdWeight,h]


end
end Secretary.RankStop
