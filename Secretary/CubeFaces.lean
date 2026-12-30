import Secretary.CubeScale

/-! Decompose a growing cube into its faces using the almost surely unique largest coordinate. -/
open MeasureTheory Finset
namespace Secretary.Master.History.Cube
open Residual
noncomputable section
variable {n : ℕ} {s t B : ℝ} {F : (Fin n → ℝ) → ℝ}

def face (i : Fin n) (F : (Fin n → ℝ) → ℝ) (s : ℝ) (b : Fin n → ℝ) :=
  gate univ s F (Function.update b i s)

def edge (i : Fin n) (F : (Fin n → ℝ) → ℝ) (s t : ℝ) (b : Fin n → ℝ) :=
  if s < b i ∧ b i ≤ t then face i F (b i) b else 0

theorem face_meas (i : Fin n) (hm : Measurable F)
    {Ω : Type} [MeasurableSpace Ω] {v : Ω → ℝ} {c : Ω → Fin n → ℝ}
    (hv : Measurable v) (hc : Measurable c) :
    Measurable (fun x => face i F (v x) (c x)) := by
  have hu := update_meas hc i hv
  unfold face gate
  apply Measurable.ite _ (hm.comp hu) measurable_const
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le ((measurable_pi_apply j).comp hu) hv

theorem face_bound (i : Fin n) (hb : ∀ b, ‖F b‖ ≤ B) (v : ℝ) (b : Fin n → ℝ) :
    ‖face i F v b‖ ≤ B := by
  unfold face gate
  split
  · exact hb _
  · simpa using (norm_nonneg _).trans (hb b)

theorem edge_int (i : Fin n) (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    Integrable (edge i F s t) (birthLaw n) := by
  have h := measurable_pi_apply (X := fun _ : Fin n => ℝ) i
  unfold edge
  refine bounded (Measurable.ite ?_ (face_meas i hm h measurable_id) measurable_const)
    (B := B) ?_
  · exact (measurableSet_lt measurable_const h).inter (measurableSet_le h measurable_const)
  · intro b
    split
    · exact face_bound i hb _ _
    · simpa using (norm_nonneg _).trans (hb b)

theorem gate_split (hs : s ≤ t) (F : (Fin n → ℝ) → ℝ)
    (b : Fin n → ℝ) (h : Function.Injective b) :
    gate univ t F b - gate univ s F b = ∑ i, edge i F s t b := by
  by_cases he : (univ : Finset (Fin n)).Nonempty
  · obtain ⟨i,hi,hmax⟩ := univ.exists_max_image b he
    rw [sum_eq_single_of_mem i hi]
    · have hiff (a : ℝ) : (∀ j ∈ univ, b j ≤ a) ↔ b i ≤ a :=
        ⟨fun h => h i hi, fun h j hj => (hmax j hj).trans h⟩
      simp only [edge,face,Function.update_eq_self,gate,hiff,le_refl,ite_true]
      split_ifs <;> grind
    · intro j hj hji
      have hlt : b j < b i := lt_of_le_of_ne (hmax j hj) (h.ne hji)
      have hz : face j F (b j) b = 0 := by
        rw [face,Function.update_eq_self,gate,ite_eq_right_iff]
        exact fun hk => False.elim (hlt.not_ge (hk i hi))
      simp [edge,hz]
  · rw [not_nonempty_iff_eq_empty.mp he]
    simp [gate]

theorem face_eq (i : Fin n) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    (∫ b, face i F t b ∂birthLaw n) =
      t ^ n * (∫ b, F (Function.update (stretch univ t b) i t) ∂birthLaw n) / t := by
  have he : gate univ t (fun b => F (Function.update b i t)) = fun b =>
      if b i ≤ t then face i F t b else 0 := by
    ext b
    unfold face gate
    split_ifs <;> grind
  have h := scale univ ht (F := fun b => F (Function.update b i t))
    (hm.comp (update_meas measurable_id i measurable_const)) (B := B) (fun _ => hb _)
  rw [he,card_univ,Fintype.card_fin,separate i (face i F t) t ⟨ht.1.le,ht.2⟩
    (fun b u => by simp only [face,Function.update_idem])] at h
  exact (eq_div_iff ht.1.ne').mpr ((mul_comm _ _).trans h)

end
end Secretary.Master.History.Cube
