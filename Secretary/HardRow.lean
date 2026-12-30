import Secretary.RowLaw

/-! A finite hard row with mean maximum one. Its law is independent of the stopping rule, the order of the labels and the arrival times. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

/-- The sampling space includes the uniform assignment of ranks to labels. -/
structure Hard (k : ℕ) (r B : ℝ) where
  Ticket : Type
  [finite : Fintype Ticket]
  mass : Ticket → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1
  pay : Ticket → Fin k → ℝ
  best : Ticket → Fin k
  positive : ∀ i, 0 < pay i (best i)
  lower : ∀ i j, 0 ≤ pay i j
  gap : ∀ i j, j ≠ best i → pay i j ≤ 1/B * pay i (best i)
  mean : ∑ i, mass i * pay i (best i) = 1
  hard : ∀ (π : Equiv.Perm (Fin k)) X, X ∈ plans k →
    ∑ i, mass i * pay i (best i) * entry X (pay i) (best i) π < r

attribute [instance] Hard.finite

theorem rescaled_plan {X : Plan n} (hx : X ∈ plans n) (z : ℝ) :
    (fun w => X (z • w)) ∈ plans n := by
  refine ⟨⟨fun w i => hx.1.1 (z • w) i,fun w i => hx.1.2 (z • w) i⟩,fun w => hx.2.1 (z • w),?_⟩
  intro w v i hw
  apply hx.2.2
  intro j hj
  simp only [Pi.smul_apply, hw j hj]

theorem hard_at (B r : ℝ) (hB : 1 < B) (hr : 0 < r) (he : secretaryEnvelope (n+1) < r) :
    Nonempty (Hard (n+1) r B) := by
  classical
  obtain ⟨s,w,hw,he',hb⟩ := mixed_score B r hr he
  obtain ⟨p,z,hp,ht,hz,hw'⟩ := rescale w (fun i => peak B i.val) hw he'
    (fun i => (weight_facts hB i.val (Equiv.refl _)).2.1)
  let L := Equiv.Perm (Fin (n+1))
  let C := (Fintype.card L : ℝ)⁻¹
  have hC : 0 ≤ C := by unfold C; positivity
  have h₁ : (∑ _ : L, C) = 1 := by
    simp [C,show (Fintype.card L : ℝ) ≠ 0 by positivity]
  let W := fun i : s × L => z • weights B i.1.val i.2
  let J := fun i : s × L => topIndex i.2
  have hm (i : s × L) : W i (J i) = z * peak B i.1.val := by
    exact congrArg (z * ·) (weight_facts hB _ i.2).2.2.1
  have hm' (i : s × L) : p i.1 * C * W i (J i) = w i.1 * C := by
    rw [hm,mul_right_comm,hw']
  refine ⟨{ Ticket := s × L, finite := inferInstance, mass := fun i => p i.1 * C
            nonneg := fun i => mul_nonneg (hp _) hC, total := ?_, pay := W, best := J
            positive := ?_, lower := ?_, gap := ?_, mean := ?_, hard := ?_ }⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,h₁,mul_one,ht]
  · intro i
    rw [hm]
    exact mul_pos hz (weight_facts hB i.1.val i.2).2.1
  · intro i j
    exact mul_nonneg hz.le ((weight_facts hB i.1.val i.2).1 j)
  · intro i j hj
    rw [hm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((weight_facts hB i.1.val i.2).2.2.2 j hj) hz.le
  · simp only [hm',Fintype.sum_prod_type]
    simp only [← mul_sum,h₁,mul_one,he']
  · intro π X hx
    let Y : Plan (n+1) := fun w => X (z • w)
    have h (i : s) : (∑ σ : L, w i * C * entry X (W (i,σ)) (J (i,σ)) π) =
        w i * score B i.val Y := by
      rw [← score_order B i.val Y π,← mul_sum,mul_assoc]
      rfl
    simp only [hm',Fintype.sum_prod_type,h]
    exact hb Y (rescaled_plan hx z)

theorem hard_row (δ : ℝ) (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ B : ℝ, 1 < B → Nonempty (Hard k (1/Real.exp 1 + δ) B) := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  refine ⟨n+1,Nat.succ_pos _,fun B hB => hard_at _ _ hB (by positivity) ?_⟩
  apply (secretaryEnvelope_le _ (Nat.succ_pos n)).trans_lt
  rw [Real.exp_neg,← one_div,Nat.cast_succ]
  linarith

end
end Secretary.Partition.Row
