import Secretary.RowCover
import Secretary.RowScore

/-! A policy-independent finite prior. The separation weights describe the law biased by the maximum. Dividing by the maximum recovers the sampling law. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

theorem mixed_score (B r : ℝ) (hr : 0 < r) (he : secretaryEnvelope (n+1) < r) :
    ∃ (s : Finset (Levels n)) (w : s → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ X ∈ plans (n+1), ∑ i, w i * score B i.val X < r := by
  refine mixed_test (score B) ?_ ?_ ?_ hr ?_
  · intro i
    unfold score finiteAverage
    fun_prop
  · intro i X Y a b
    simp only [score,finiteAverage,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
      ← mul_sum]
    ring
  · intro i
    simp [score,finiteAverage]
  · intro X hx
    obtain ⟨T,h⟩ := score_bound hx B ((r-secretaryEnvelope (n+1))/4) (by linarith)
    exact ⟨T,by linarith⟩

def peak (B : ℝ) (T : Levels n) := B ^ (T.val.orderEmbOfFin T.property (Fin.last n))

theorem weight_facts {B : ℝ} (hB : 1 < B) (T : Levels n) (σ : Equiv.Perm (Fin (n+1))) :
    (∀ i, 0 ≤ weights B T σ i) ∧ 0 < peak B T ∧ weights B T σ (topIndex σ) = peak B T ∧
      ∀ i, i ≠ topIndex σ → weights B T σ i ≤ 1/B * peak B T := by
  obtain ⟨hw,hp,hm,hl,_⟩ := multiscale_maximum n B hB T.val T.property (Equiv.refl _) σ
  exact ⟨hw,hp,hm,hl⟩

theorem rescale {ι : Type} [Fintype ι] (w m : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∑ i, w i = 1) (hm : ∀ i, 0 < m i) :
    ∃ (p : ι → ℝ) (z : ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ 0 < z ∧
      ∀ i, p i * (z * m i) = w i := by
  let z := ∑ i, w i / m i
  have hz : 0 < z := by
    apply sum_pos'
    · exact fun i _ => div_nonneg (hw i) (hm i).le
    have hp' : ∃ i ∈ univ, 0 < w i := by
      by_contra! h
      exact (he.trans_gt zero_lt_one).not_ge (sum_nonpos h)
    obtain ⟨i,hi,hp⟩ := hp'
    exact ⟨i,hi,div_pos hp (hm i)⟩
  refine ⟨fun i => w i / m i / z,z,fun i => div_nonneg (div_nonneg (hw i) (hm i).le) hz.le,
    ?_,hz,?_⟩
  · rw [← sum_div,div_self hz.ne']
  · intro i
    rw [← mul_assoc,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ (hm i).ne']

theorem score_order (B : ℝ) (T : Levels n) (X : Plan (n+1)) (π : Equiv.Perm (Fin (n+1))) :
    finiteAverage (fun σ => entry X (weights B T σ) (topIndex σ) π) = score B T X := by
  let E := Equiv.mulRight π
  let G := fun σ => X (weights B T σ) (topIndex σ)
  have he (σ : Equiv.Perm (Fin (n+1))) : entry X (weights B T σ) (topIndex σ) π = G (E σ) := by
    have hw : weights B T σ ∘ π = weights B T (E σ) := by
      funext i
      simp only [Function.comp_apply,weights,fullWeights_apply B _ T.property]
      rfl
    unfold entry
    rw [hw]
    rfl
  simp only [he,finiteAverage]
  rw [Equiv.sum_comp E G]
  rfl

end
end Secretary.Partition.Row
