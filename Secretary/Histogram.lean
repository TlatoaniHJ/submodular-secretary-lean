import Secretary.WeightedLayers
import Secretary.TimeCells

/-! Second moment of weighted arrivals. The envelope counts all arrivals, so it can bound the grid errors without any measurability assumption on the selected sets. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Partition.Dyadic
noncomputable section
variable {n m : ℕ}

open scoped Classical

def histogram (m : ℕ) (w t : Fin n → ℝ) (i : Fin m) :=
  ∑ a, if t a ∈ cell i then w a else 0

theorem total_histogram (hm : 0 < m) (w t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i < 1) : total (histogram m w t) = total w := by
  unfold histogram total
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  obtain ⟨j,hj,hu⟩ := unique_cell hm (ht i)
  rw [sum_eq_single j]
  · exact ite_eq_left hj
  · exact fun b _ hb => ite_eq_right (fun h => hb (hu b h))
  · simp

theorem histogram_energy (m : ℕ) (w t : Fin n → ℝ) :
    energy (histogram m w t) = ∑ a, ∑ b, w a * w b * collide m a b t := by
  unfold energy histogram collide
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  by_cases ha : t a ∈ cell i <;> by_cases hb : t b ∈ cell i <;>
    simp [ha,hb,Set.indicator,together,mul_comm]

theorem histogram_int (m : ℕ) (w : Fin n → ℝ) :
    Integrable (fun t => energy (histogram m w t)) (uniformClocks n) := by
  simp only [histogram_energy]
  exact integrable_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    (collide_int m a b).const_mul _)

theorem histogram_bound (hm : 0 < m) (w : Fin n → ℝ) :
    (∫ t, energy (histogram m w t) ∂uniformClocks n) ≤ energy w + (total w)^2 / m := by
  simp only [histogram_energy]
  have h (a b : Fin n) := (collide_int m a b).const_mul (w a * w b)
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => h a b)]
  have hi (a : Fin n) : (∫ t, ∑ b, w a * w b * collide m a b t ∂uniformClocks n) =
      ∑ b, w a * w b * (if a = b then 1 else 1/(m:ℝ)) := by
    rw [integral_finsetSum _ (fun b _ => h a b)]
    simp only [integral_const_mul,collide_mean hm]
  simp only [hi]
  calc
    _ ≤ ∑ a, ∑ b, ((if a = b then (w a)^2 else 0) + w a * w b / m) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      by_cases he : a = b
      · subst b
        simp only [ite_true,mul_one,← sq]
        exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m))
      · simp [he,div_eq_mul_inv]
    _ = _ := by
      simp only [sum_add_distrib,← sum_div,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,
        total,sq,energy]

/-! Integrate a deterministic grid bound over the product of the policy seed and the independent arrival clocks. Only the aggregate payoff and the envelope require integrability. -/

variable {l : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def envelope (l : ℕ) (W : Fin m → Fin n → ℝ) (t : Fin n → ℝ) :=
  intensity fun i => histogram l (W i) t

theorem envelope_int (l : ℕ) (W : Fin m → Fin n → ℝ) :
    Integrable (envelope l W) (uniformClocks n) :=
  (integrable_finsetSum univ (fun i _ => histogram_int l (W i))).const_mul _

theorem envelope_mean (hl : 0 < l) (hm : 0 < m) (W : Fin m → Fin n → ℝ)
    {η : ℝ} (hW : ∀ i, energy (W i) + (total (W i))^2/l ≤ η) :
    (∫ t, envelope l W t ∂uniformClocks n) ≤ η := by
  unfold envelope intensity average
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => histogram_int l (W i))]
  exact (average_le (fun i => (histogram_bound hl (W i)).trans (hW i))).trans_eq
    (average_const hm η)

theorem aggregate_bound (hl : 0 < l) (hm : 0 < m) (W : Fin m → Fin n → ℝ)
    {η : ℝ} (hW : ∀ i, energy (W i) + (total (W i))^2/l ≤ η)
    (G : Ω × (Fin n → ℝ) → ℝ) (hi : Integrable G (μ.prod (uniformClocks n)))
    {a : ℝ} (h : ∀ s t, Function.Injective t → (∀ i, 0 ≤ t i ∧ t i < 1) →
      G (s,t) ≤ a + 3 * envelope l W t) :
    (∫ z, G z ∂μ.prod (uniformClocks n)) ≤ a + 3 * η := by
  have he : Integrable (fun z : Ω × (Fin n → ℝ) => envelope l W z.2)
      (μ.prod (uniformClocks n)) :=
    (measurePreserving_snd (μ := μ)).integrable_comp_of_integrable (envelope_int l W)
  have hu : G ≤ᵐ[μ.prod (uniformClocks n)] fun z => a + 3 * envelope l W z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (uniform_timestamps_distinct n),
      Measure.quasiMeasurePreserving_snd.ae (uniform_timestamps_interior n)]
      with z ht hj
    exact h _ _ ht hj
  apply le_trans (integral_mono_ae hi ((integrable_const a).add (he.const_mul 3)) hu)
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const a) (he.const_mul 3),integral_const_mul,
    integral_fun_snd (envelope l W)]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (envelope_mean hl hm W hW) (by norm_num)) _

end
end Secretary.Partition.Dyadic
