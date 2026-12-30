import Secretary.Partition
import Secretary.Separation

/-! Extraction of a positive-optimum instance from a finite prior.
The only integrability used of a policy is that of its final payoffs. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Partition
noncomputable section

variable {n : ℕ} {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
  (c : Parts n) (f : ι → Objective n) (w : ι → ℝ) (μ : Measure Ω)
  (P : TimedPolicy Ω n)

def mixedPayoff (z : Ω × (Fin n → ℝ)) :=
  ∑ i, w i * f i (timedOutput P n (f i) z.1 z.2)

theorem mixed_integrable (hp : FanBound.TimedAdmissible μ P n) :
    Integrable (mixedPayoff f w P) (μ.prod (uniformClocks n)) :=
  integrable_finsetSum _ (fun i _ => (hp (f i)).const_mul _)

theorem extract {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) (hs : (7 + ε) * δ < ε)
    (hf : ∀ i, CutSum (f i)) (hw : ∀ i, 0 ≤ w i)
    (hp : FanBound.TimedAdmissible μ P n)
    (S : ι → Items n) (hS : ∀ i, Feasible c (S i))
    (hoff : 1 - δ ≤ ∑ i, w i * f i (S i))
    (hon : (∫ z, mixedPayoff f w P z ∂μ.prod (uniformClocks n)) ≤ bound + 6*δ) :
    ∃ i O, Best c (f i) O ∧ 0 < f i O ∧ FanBound.timedValue μ P n (f i) ≤
      (bound + ε) * f i O := by
  have hb : 0 < bound + ε := add_pos bound_range.1 he
  have ha : bound + 6*δ < (bound + ε) * (1 - δ) := by
    nlinarith [bound_range.2]
  have hlt : (∫ z, mixedPayoff f w P z ∂μ.prod (uniformClocks n)) <
      (bound + ε) * ∑ i, w i * f i (S i) :=
    (hon.trans_lt ha).trans_le (mul_le_mul_of_nonneg_left hoff hb.le)
  unfold mixedPayoff at hlt
  rw [integral_finsetSum _ (fun i _ => (hp (f i)).const_mul (w i)),mul_sum] at hlt
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt hlt
  rw [integral_const_mul,mul_left_comm (bound + ε)] at hi
  have hval : FanBound.timedValue μ P n (f i) < (bound + ε) * f i (S i) :=
    lt_of_mul_lt_mul_left hi (hw i)
  obtain ⟨O,hO⟩ := best_exists c (f i)
  have h := hval.trans_le (mul_le_mul_of_nonneg_left (hO.2 _ (hS i)) hb.le)
  have hn : 0 ≤ FanBound.timedValue μ P n (f i) :=
    integral_nonneg (fun _ => (cut_properties (hf i)).2.1 _)
  exact ⟨i,O,hO,pos_of_mul_pos_right (hn.trans_lt h) hb.le,h.le⟩

end
end Secretary.Partition
