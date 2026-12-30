import Secretary.StopPattern

/-! Combine independently sampled core and outsider coordinates,
permuting the core alone. The resulting birth vector is still iid. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (O : Items n) (p : Equiv.Perm O)

def slotSet (b : Fin n → ℝ) (t : ℝ) : Finset O :=
  univ.filter fun i => b i ≤ t

theorem slots_mono (b : Fin n → ℝ) : Monotone (slotSet O b) := by
  intro t u h i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩

def interlace (b c : Fin n → ℝ) (i : Fin n) : ℝ :=
  if hi : i ∈ O then b (p.symm ⟨i,hi⟩) else c i

theorem slot_label (b : Fin n → ℝ) (t : ℝ) (i : O) :
    (i.val ∈ labels O (slotSet O b t) p) ↔ b (p.symm i) ≤ t := by
  simp only [labels,mem_map,slotSet,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,he⟩
    have h : p j = i := Subtype.ext he
    rwa [← h,Equiv.symm_apply_apply]
  · exact fun h => ⟨p.symm i,h,by simp⟩

theorem interlace_visible (b c : Fin n → ℝ) (t : ℝ) :
    visible (interlace O p b c) t =
      labels O (slotSet O b t) p ∪ (visible c t \ O) := by
  ext i
  by_cases h : i ∈ O
  · simpa [interlace,h] using (slot_label O p b t ⟨i,h⟩).symm
  · have a : i ∉ labels O (slotSet O b t) p := fun hi => h (labels_subset _ _ _ hi)
    simp [interlace,h,a]

theorem interlace_law :
    MeasurePreserving (Function.uncurry (interlace O p))
      ((birthLaw n).prod (birthLaw n)) (birthLaw n) := by
  let ρ : Equiv.Perm (Fin n) := Equiv.Perm.extendDomain p.symm (Equiv.refl ↥O)
  have hρ : MeasurePreserving (fun b : Fin n → ℝ => b ∘ ρ) (birthLaw n) (birthLaw n) := by
    simpa only [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',
      Equiv.symm_symm,Equiv.coe_fn_symm_mk,eq_rec_constant,birthLaw,Function.comp_def] using
      measurePreserving_piCongrLeft (fun _ : Fin n => unitBirth) ρ.symm
  let F (i : Fin n) := if i ∈ O then (Prod.fst : ℝ × ℝ → ℝ) else Prod.snd
  have hf (i : Fin n) : MeasurePreserving (F i) (unitBirth.prod unitBirth) unitBirth := by
    unfold F
    split
    · exact measurePreserving_fst
    · exact measurePreserving_snd
  have hm := (measurePreserving_pi _ _ hf).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => unitBirth) (fun _ => unitBirth)).symm.comp
      (hρ.prod (MeasurePreserving.id (birthLaw n))))
  have he : Function.uncurry (interlace O p) =
      fun z : (Fin n → ℝ) × (Fin n → ℝ) => fun i => F i (z.1 (ρ i),z.2 i) := by
    ext z i
    by_cases h : i ∈ O
    · have hi : ρ i = (p.symm ⟨i,h⟩).val :=
        Equiv.Perm.extendDomain_apply_image p.symm (Equiv.refl ↥O) ⟨i,h⟩
      simp [Function.uncurry,interlace,F,h,hi]
    · simp [Function.uncurry,interlace,F,h]
  rw [he]
  exact hm

theorem interlace_mean {g : (Fin n → ℝ) → ℝ} (hi : Integrable g (birthLaw n)) :
    Integrable (fun b => ∫ c, g (interlace O p b c) ∂birthLaw n) (birthLaw n) ∧
    (∫ b, ∫ c, g (interlace O p b c) ∂birthLaw n ∂birthLaw n) =
      ∫ b, g b ∂birthLaw n := by
  have hm := interlace_law O p
  have hi' := hm.integrable_comp_of_integrable hi
  refine ⟨hi'.integral_prod_left,?_⟩
  have he := integral_map (μ:=(birthLaw n).prod (birthLaw n)) hm.measurable.aemeasurable
    (f:=g) (by rw [hm.map_eq]; exact hi.aestronglyMeasurable)
  rw [hm.map_eq] at he
  exact (integral_prod _ hi').symm.trans he.symm

end
end Secretary.RankStop
